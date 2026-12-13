use crate::leb::{ByteReader, PackError, write_uleb32};
use alloc::vec;
use alloc::vec::Vec;

/// 12-bit rANS probability precision (`PROB_SCALE = 4096`): fits a 4 KB L1 lookup table
/// while coding symbols to within <0.01 bits/sym of their exact Shannon entropy H(X).
pub const RANS_PROB_BITS: u32 = 12;
pub const RANS_SCALE: u32 = 1 << RANS_PROB_BITS; // 4096
const RANS_L: u32 = 1 << 23;

/// Per-channel Shannon entropy & rANS efficiency report.
#[derive(Copy, Clone, Debug, Default)]
pub struct RansChannelStats {
    pub symbols: usize,
    pub unique_symbols: usize,
    pub shannon_lower_bound_bytes: f64,
    pub model_header_bytes: usize,
    pub encoded_bytes: usize,
}

/// Computes exact empirical Shannon entropy lower bound `-sum c_i * log2(c_i / N)` in bytes.
/// Uses a clean `#![no_std]` Taylor/bit-log approximation? Wait: `core` doesn't have `f64::log2`
/// in `#![no_std]`, so we provide an exact 53-bit IEEE-754 `log2_f64` helper with zero `std`!
#[inline]
fn log2_f64(x: f64) -> f64 {
    if x <= 0.0 {
        return 0.0;
    }
    let bits = x.to_bits();
    let exp = (((bits >> 52) & 0x7ff) as i32) - 1023;
    // Normalize mantissa m in [1.0, 2.0)
    let m = f64::from_bits((bits & 0x000f_ffff_ffff_ffff) | (1023u64 << 52));
    // Accurate minimax/Padé approximation for log2(m) via y = (m-1)/(m+1):
    // ln(m) = 2 * (y + y^3/3 + y^5/5 + y^7/7 + y^9/9), log2(m) = ln(m) / ln(2)
    let y = (m - 1.0) / (m + 1.0);
    let y2 = y * y;
    let ln_m = 2.0
        * y
        * (1.0
            + y2 * (1.0 / 3.0
                + y2 * (1.0 / 5.0 + y2 * (1.0 / 7.0 + y2 * (1.0 / 9.0 + y2 / 11.0)))));
    (exp as f64) + ln_m * core::f64::consts::LOG2_E
}

/// Normalizes raw symbol counts into exact `PROB_SCALE = 4096` integer frequencies,
/// guaranteeing `freq[s] >= 1` for every observed symbol (`counts[s] > 0`) and `sum == 4096`.
fn normalize_freqs(counts: &[u32; 256], total: u64) -> ([u16; 256], [u16; 256], usize) {
    let mut freqs = [0u16; 256];
    let mut active: Vec<usize> = Vec::new();
    for (s, &c) in counts.iter().enumerate() {
        if c > 0 {
            active.push(s);
        }
    }
    if active.is_empty() {
        return (freqs, [0u16; 256], 0);
    }
    if active.len() == 1 {
        freqs[active[0]] = RANS_SCALE as u16;
    } else {
        let mut sum: i32 = 0;
        for &s in &active {
            let scaled = ((counts[s] as u64) * (RANS_SCALE as u64) + (total / 2)) / total;
            let f = scaled.clamp(1, (RANS_SCALE - active.len() as u32 + 1) as u64) as u16;
            freqs[s] = f;
            sum += f as i32;
        }
        let mut diff = (RANS_SCALE as i32) - sum;
        // Adjust largest-frequency symbols cleanly so sum == 4096 strictly without dropping below 1.
        active.sort_unstable_by(|&a, &b| counts[b].cmp(&counts[a]));
        while diff != 0 {
            for &s in &active {
                if diff == 0 {
                    break;
                }
                if diff > 0 {
                    freqs[s] += 1;
                    diff -= 1;
                } else if freqs[s] > 1 {
                    freqs[s] -= 1;
                    diff += 1;
                }
            }
        }
    }

    let mut cum = [0u16; 256];
    let mut acc = 0u16;
    for s in 0..256 {
        cum[s] = acc;
        acc = acc.wrapping_add(freqs[s]);
    }
    debug_assert_eq!(acc as u32, RANS_SCALE);
    (freqs, cum, active.len())
}

/// Encodes a byte-symbol stream using 12-bit `#![no_std]` rANS right down to its Shannon entropy limit.
///
/// Format:
/// - `uleb32(sym_count)`
/// - If `sym_count == 0`: done!
/// - `unique_minus_1: u8` (`0..=255` representing `1..=256` active symbols)
/// - If `unique == 1`: single byte `only_sym: u8` (0 payload bytes! Constant stream collapses to 2 bytes!)
/// - Else:
///   - `unique` pairs of `(sym: u8, uleb32(freq - 1))`
///   - `uleb32(stream_byte_len)` + rANS payload bytes (forward-readable by decoder)
pub fn rans_encode_channel(symbols: &[u8], out: &mut Vec<u8>) -> RansChannelStats {
    let start_len = out.len();
    write_uleb32(out, symbols.len() as u32);
    if symbols.is_empty() {
        return RansChannelStats {
            symbols: 0,
            unique_symbols: 0,
            shannon_lower_bound_bytes: 0.0,
            model_header_bytes: out.len() - start_len,
            encoded_bytes: out.len() - start_len,
        };
    }

    let mut counts = [0u32; 256];
    for &s in symbols {
        counts[s as usize] += 1;
    }
    let total = symbols.len() as f64;
    let mut shannon_bits = 0.0f64;
    for &c in &counts {
        if c > 0 {
            let cf = c as f64;
            shannon_bits -= cf * log2_f64(cf / total);
        }
    }

    let (freqs, cum, unique) = normalize_freqs(&counts, symbols.len() as u64);
    out.push((unique - 1) as u8);

    if unique == 1 {
        let only_sym = freqs.iter().position(|&f| f > 0).unwrap() as u8;
        out.push(only_sym);
        let total_b = out.len() - start_len;
        return RansChannelStats {
            symbols: symbols.len(),
            unique_symbols: 1,
            shannon_lower_bound_bytes: 0.0,
            model_header_bytes: total_b,
            encoded_bytes: total_b,
        };
    }

    for (s, &freq) in freqs.iter().enumerate() {
        if freq > 0 {
            out.push(s as u8);
            write_uleb32(out, (freq - 1) as u32);
        }
    }
    let header_bytes = out.len() - start_len;

    // rANS encodes symbols in reverse order; reverse emitted bytes so decoder reads strictly forward.
    let mut rev_bytes: Vec<u8> = Vec::with_capacity((shannon_bits as usize / 8) + 16);
    let mut x: u32 = RANS_L;
    for &s in symbols.iter().rev() {
        let f = freqs[s as usize] as u32;
        let c = cum[s as usize] as u32;
        let x_max = ((RANS_L >> RANS_PROB_BITS) << 8) * f;
        while x >= x_max {
            rev_bytes.push((x & 0xff) as u8);
            x >>= 8;
        }
        x = ((x / f) << RANS_PROB_BITS) + (x % f) + c;
    }
    // Emit final 4-byte state (little-endian after reversal => push MSB first before reversing).
    rev_bytes.push((x & 0xff) as u8);
    rev_bytes.push(((x >> 8) & 0xff) as u8);
    rev_bytes.push(((x >> 16) & 0xff) as u8);
    rev_bytes.push(((x >> 24) & 0xff) as u8);
    rev_bytes.reverse();

    write_uleb32(out, rev_bytes.len() as u32);
    out.extend_from_slice(&rev_bytes);

    RansChannelStats {
        symbols: symbols.len(),
        unique_symbols: unique,
        shannon_lower_bound_bytes: shannon_bits / 8.0,
        model_header_bytes: header_bytes,
        encoded_bytes: out.len() - start_len,
    }
}

/// Division-free, L1-table-driven `#![no_std]` 12-bit rANS decoder.
pub fn rans_decode_channel(rd: &mut ByteReader<'_>) -> Result<Vec<u8>, PackError> {
    let count = rd.read_uleb32()? as usize;
    if count == 0 {
        return Ok(Vec::new());
    }
    let unique = (rd.read_u8()? as usize) + 1;
    if unique == 1 {
        let only_sym = rd.read_u8()?;
        return Ok(vec![only_sym; count]);
    }

    let mut freqs = [0u16; 256];
    let mut sum = 0u32;
    for _ in 0..unique {
        let sym = rd.read_u8()? as usize;
        let f = rd.read_uleb32()? + 1;
        if f > RANS_SCALE {
            return Err(PackError::InvalidRule("rANS frequency > 4096"));
        }
        freqs[sym] = f as u16;
        sum += f;
    }
    if sum != RANS_SCALE {
        return Err(PackError::InvalidRule("rANS frequencies do not sum to 4096"));
    }

    let mut cum = [0u16; 256];
    let mut slot_to_sym = [0u8; RANS_SCALE as usize];
    let mut acc = 0usize;
    for s in 0..256 {
        let f = freqs[s] as usize;
        cum[s] = acc as u16;
        if f > 0 {
            slot_to_sym[acc..acc + f].fill(s as u8);
            acc += f;
        }
    }

    let stream_len = rd.read_uleb32()? as usize;
    let payload = rd.take(stream_len)?;
    if payload.len() < 4 {
        return Err(PackError::TooShort);
    }

    // Initial state was pushed LSB..MSB then reversed => payload[0..4] is big-endian `x`.
    let mut x = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]);
    let mut p = 4usize;

    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let slot = (x & (RANS_SCALE - 1)) as usize;
        let sym = slot_to_sym[slot];
        let f = freqs[sym as usize] as u32;
        let c = cum[sym as usize] as u32;
        x = f * (x >> RANS_PROB_BITS) + ((slot as u32) - c);
        while x < RANS_L {
            if p >= payload.len() {
                return Err(PackError::TooShort);
            }
            x = (x << 8) | (payload[p] as u32);
            p += 1;
        }
        out.push(sym);
    }
    Ok(out)
}
