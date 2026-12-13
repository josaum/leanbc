use alloc::vec::Vec;
use core::fmt;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PackError {
    TooShort,
    BadMagic,
    UnsupportedVersion(u16),
    ChecksumMismatch { expected: u64, actual: u64 },
    VarintOverflow,
    InvalidOpcode(u8),
    InvalidRefDelta { slot: u32, delta: u32 },
    InvalidRule(&'static str),
    OutOfBounds(&'static str),
}

impl fmt::Display for PackError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooShort => write!(f, "truncated lbc-pack stream"),
            Self::BadMagic => write!(f, "invalid lbc-pack magic header"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported lbc-pack version {v}"),
            Self::ChecksumMismatch { expected, actual } => {
                write!(f, "lbc-pack checksum mismatch: expected 0x{expected:016x}, got 0x{actual:016x}")
            }
            Self::VarintOverflow => write!(f, "LEB128 varint overflow"),
            Self::InvalidOpcode(op) => write!(f, "invalid opcode 0x{op:02x}"),
            Self::InvalidRefDelta { slot, delta } => {
                write!(f, "invalid backward ExprId delta {delta} at slot {slot}")
            }
            Self::InvalidRule(msg) => write!(f, "invalid grammar/pack rule: {msg}"),
            Self::OutOfBounds(what) => write!(f, "out-of-bounds index in {what}"),
        }
    }
}

#[inline]
pub fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// Write unsigned LEB128 varint (1 byte for 0..127, 2 bytes for 128..16383).
#[inline(always)]
pub fn write_uleb32(out: &mut Vec<u8>, mut v: u32) {
    while v >= 0x80 {
        out.push(((v as u8) & 0x7f) | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}

#[inline(always)]
pub fn write_uleb64(out: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        out.push(((v as u8) & 0x7f) | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}

#[derive(Clone, Copy)]
pub struct ByteReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> ByteReader<'a> {
    #[inline]
    pub const fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    #[inline]
    pub const fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    #[inline]
    pub fn read_u8(&mut self) -> Result<u8, PackError> {
        let b = *self.buf.get(self.pos).ok_or(PackError::TooShort)?;
        self.pos += 1;
        Ok(b)
    }

    #[inline]
    pub fn read_u16_le(&mut self) -> Result<u16, PackError> {
        let s = self.take(2)?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    }

    #[inline]
    pub fn read_u32_le(&mut self) -> Result<u32, PackError> {
        let s = self.take(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    #[inline]
    pub fn read_u64_le(&mut self) -> Result<u64, PackError> {
        let s = self.take(8)?;
        Ok(u64::from_le_bytes([
            s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
        ]))
    }

    #[inline]
    pub fn take(&mut self, n: usize) -> Result<&'a [u8], PackError> {
        let end = self.pos.checked_add(n).ok_or(PackError::TooShort)?;
        let s = self.buf.get(self.pos..end).ok_or(PackError::TooShort)?;
        self.pos = end;
        Ok(s)
    }

    #[inline(always)]
    pub fn read_uleb32(&mut self) -> Result<u32, PackError> {
        let mut out = 0u32;
        let mut shift = 0u32;
        loop {
            let b = self.read_u8()?;
            if shift >= 35 || (shift == 28 && (b & 0xf0) != 0) {
                return Err(PackError::VarintOverflow);
            }
            out |= ((b & 0x7f) as u32) << shift;
            if (b & 0x80) == 0 {
                return Ok(out);
            }
            shift += 7;
        }
    }

    #[inline(always)]
    pub fn read_uleb64(&mut self) -> Result<u64, PackError> {
        let mut out = 0u64;
        let mut shift = 0u32;
        loop {
            let b = self.read_u8()?;
            if shift >= 70 || (shift == 63 && (b & 0xfe) != 0) {
                return Err(PackError::VarintOverflow);
            }
            out |= ((b & 0x7f) as u64) << shift;
            if (b & 0x80) == 0 {
                return Ok(out);
            }
            shift += 7;
        }
    }
}
