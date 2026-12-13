use crate::leb::PackError;
use alloc::vec::Vec;

/// Napier's *Mirabilis Abbreviatio* exact logarithmic split for `u32`:
/// - `0 -> (exp=0, bits=0, mant=0)`
/// - `1 -> (exp=1, bits=0, mant=0)`
/// - `v >= 2` with `k = floor(log2(v))` -> `(exp=k+1, bits=k, mant=v - 2^k)`
///
/// Separates low-entropy logarithmic scale (`exp ∈ 0..=32`, sent to rANS) from
/// high-entropy thermal mantissa bits (`k` bits, packed directly into a raw bitstream).
#[inline(always)]
pub const fn napier_split_u32(v: u32) -> (u8, u8, u32) {
    if v == 0 {
        (0, 0, 0)
    } else if v == 1 {
        (1, 0, 0)
    } else {
        let k = 31 - v.leading_zeros();
        let mant = v & ((1u32 << k) - 1);
        ((k + 1) as u8, k as u8, mant)
    }
}

/// Exact inverse of `napier_split_u32`.
#[inline(always)]
pub const fn napier_join_u32(exp: u8, mant: u32) -> u32 {
    if exp == 0 {
        0
    } else if exp == 1 {
        1
    } else {
        let k = (exp - 1) as u32;
        (1u32 << k) | mant
    }
}

/// Exact logarithmic split for `u64` (`exp ∈ 0..=64`).
#[inline(always)]
pub const fn napier_split_u64(v: u64) -> (u8, u8, u64) {
    if v == 0 {
        (0, 0, 0)
    } else if v == 1 {
        (1, 0, 0)
    } else {
        let k = 63 - v.leading_zeros();
        let mant = v & ((1u64 << k) - 1);
        ((k + 1) as u8, k as u8, mant)
    }
}

/// Exact inverse of `napier_split_u64`.
#[inline(always)]
pub const fn napier_join_u64(exp: u8, mant: u64) -> u64 {
    if exp == 0 {
        0
    } else if exp == 1 {
        1
    } else {
        let k = (exp - 1) as u32;
        (1u64 << k) | mant
    }
}

/// Zero-overhead LSB-first bit packer for Napier thermal mantissa bits.
#[derive(Default, Clone, Debug)]
pub struct BitWriter {
    pub bytes: Vec<u8>,
    acc: u64,
    bits: u32,
}

impl BitWriter {
    pub fn with_capacity(cap_bytes: usize) -> Self {
        Self {
            bytes: Vec::with_capacity(cap_bytes),
            acc: 0,
            bits: 0,
        }
    }

    #[inline(always)]
    pub fn write_bits(&mut self, val: u64, nbits: u8) {
        if nbits == 0 {
            return;
        }
        let n = nbits as u32;
        let masked = if n >= 64 { val } else { val & ((1u64 << n) - 1) };
        if self.bits + n <= 64 {
            self.acc |= masked << self.bits;
            self.bits += n;
            while self.bits >= 8 {
                self.bytes.push((self.acc & 0xff) as u8);
                self.acc >>= 8;
                self.bits -= 8;
            }
        } else {
            // Flush current whole bytes first, then append remaining bits cleanly.
            while self.bits >= 8 {
                self.bytes.push((self.acc & 0xff) as u8);
                self.acc >>= 8;
                self.bits -= 8;
            }
            let low = n.min(64 - self.bits);
            self.acc |= (masked & ((1u64 << low) - 1)) << self.bits;
            self.bits += low;
            while self.bits >= 8 {
                self.bytes.push((self.acc & 0xff) as u8);
                self.acc >>= 8;
                self.bits -= 8;
            }
            let rem = n - low;
            if rem > 0 {
                self.acc |= (masked >> low) << self.bits;
                self.bits += rem;
                while self.bits >= 8 {
                    self.bytes.push((self.acc & 0xff) as u8);
                    self.acc >>= 8;
                    self.bits -= 8;
                }
            }
        }
    }

    pub fn finish(mut self) -> Vec<u8> {
        while self.bits > 0 {
            self.bytes.push((self.acc & 0xff) as u8);
            self.acc >>= 8;
            self.bits = self.bits.saturating_sub(8);
        }
        self.bytes
    }
}

/// Zero-allocation LSB-first bit reader matching `BitWriter`.
pub struct BitReader<'a> {
    bytes: &'a [u8],
    byte_pos: usize,
    acc: u64,
    bits: u32,
}

impl<'a> BitReader<'a> {
    pub const fn new(bytes: &'a [u8]) -> Self {
        Self {
            bytes,
            byte_pos: 0,
            acc: 0,
            bits: 0,
        }
    }

    #[inline(always)]
    fn refill(&mut self, need: u32) {
        while self.bits < need && self.byte_pos < self.bytes.len() {
            self.acc |= (self.bytes[self.byte_pos] as u64) << self.bits;
            self.byte_pos += 1;
            self.bits += 8;
        }
    }

    #[inline(always)]
    pub fn read_bits(&mut self, nbits: u8) -> Result<u64, PackError> {
        if nbits == 0 {
            return Ok(0);
        }
        let n = nbits as u32;
        if n <= 56 {
            self.refill(n);
            if self.bits < n {
                return Err(PackError::TooShort);
            }
            let v = self.acc & ((1u64 << n) - 1);
            self.acc >>= n;
            self.bits -= n;
            Ok(v)
        } else {
            let lo = self.read_bits(32)?;
            let hi = self.read_bits((n - 32) as u8)?;
            Ok(lo | (hi << 32))
        }
    }
}

/// Fixed-capacity L1-resident Dirac Move-To-Front (MTF) impulse ring (`N` slots, zero heap).
/// Turns repeated references to hot shared nodes or `ConstId`s into 0-mantissa impulse indices.
#[derive(Clone, Debug)]
pub struct DiracMtf<const N: usize> {
    ring: [u32; N],
    len: usize,
}

impl<const N: usize> Default for DiracMtf<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> DiracMtf<N> {
    pub const fn new() -> Self {
        Self {
            ring: [u32::MAX; N],
            len: 0,
        }
    }

    /// Lookup `val`: if present at position `p`, moves it to front and returns `Some(p as u8)`.
    /// Otherwise inserts `val` at front (evicting tail if full) and returns `None`.
    #[inline(always)]
    pub fn lookup_or_insert(&mut self, val: u32) -> Option<u8> {
        for i in 0..self.len {
            if self.ring[i] == val {
                if i > 0 {
                    self.ring.copy_within(0..i, 1);
                    self.ring[0] = val;
                }
                return Some(i as u8);
            }
        }
        let copy_len = if self.len < N {
            let prev = self.len;
            self.len += 1;
            prev
        } else {
            N - 1
        };
        if copy_len > 0 {
            self.ring.copy_within(0..copy_len, 1);
        }
        self.ring[0] = val;
        None
    }

    /// Decoder-side MTF hit: fetches `ring[pos]` and moves it to front.
    #[inline(always)]
    pub fn fetch_and_promote(&mut self, pos: u8) -> Result<u32, PackError> {
        let p = pos as usize;
        if p >= self.len {
            return Err(PackError::OutOfBounds("DiracMtf ring"));
        }
        let val = self.ring[p];
        if p > 0 {
            self.ring.copy_within(0..p, 1);
            self.ring[0] = val;
        }
        Ok(val)
    }

    /// Decoder-side MTF miss: inserts newly decoded `val` at front.
    #[inline(always)]
    pub fn push_front(&mut self, val: u32) {
        let copy_len = if self.len < N {
            let prev = self.len;
            self.len += 1;
            prev
        } else {
            N - 1
        };
        if copy_len > 0 {
            self.ring.copy_within(0..copy_len, 1);
        }
        self.ring[0] = val;
    }
}
