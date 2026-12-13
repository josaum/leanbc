use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::fmt;

/// Pure `no_std` arbitrary-precision natural number with inline `u64` fast path.
/// Matches Lean 4 kernel `Nat` semantics exactly (including saturating subtraction
/// and `x / 0 = 0`, `x % 0 = x`).
#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub enum BigNat {
    Small(u64),
    /// Little-endian base-2^64 limbs; canonicalized so `len >= 2` and `last() != Some(&0)`.
    Big(Box<[u64]>),
}

impl BigNat {
    pub const ZERO: Self = Self::Small(0);
    pub const ONE: Self = Self::Small(1);

    #[inline]
    pub fn from_u64(v: u64) -> Self {
        Self::Small(v)
    }

    pub fn from_limbs(mut limbs: Vec<u64>) -> Self {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        match limbs.len() {
            0 => Self::Small(0),
            1 => Self::Small(limbs[0]),
            _ => Self::Big(limbs.into_boxed_slice()),
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        matches!(self, Self::Small(0))
    }

    #[inline]
    pub fn to_u64(&self) -> Option<u64> {
        match self {
            Self::Small(v) => Some(*v),
            Self::Big(_) => None,
        }
    }

    #[inline]
    pub fn to_usize(&self) -> Option<usize> {
        self.to_u64().and_then(|v| usize::try_from(v).ok())
    }

    pub fn limbs_as_slice<'a>(&'a self, scratch: &'a mut [u64; 1]) -> &'a [u64] {
        match self {
            Self::Small(0) => &[],
            Self::Small(v) => {
                scratch[0] = *v;
                &scratch[..]
            }
            Self::Big(b) => b,
        }
    }

    pub fn limbs_vec(&self) -> Vec<u64> {
        match self {
            Self::Small(0) => Vec::new(),
            Self::Small(v) => vec![*v],
            Self::Big(b) => b.to_vec(),
        }
    }

    pub fn succ(&self) -> Self {
        self.add(&Self::ONE)
    }

    pub fn pred(&self) -> Self {
        self.sub(&Self::ONE)
    }

    pub fn add(&self, other: &Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, other) {
            if let Some(s) = a.checked_add(*b) {
                return Self::Small(s);
            }
            let sum = (*a as u128) + (*b as u128);
            return Self::from_limbs(vec![sum as u64, (sum >> 64) as u64]);
        }
        let mut sa = [0u64; 1];
        let mut sb = [0u64; 1];
        let la = self.limbs_as_slice(&mut sa);
        let lb = other.limbs_as_slice(&mut sb);
        let n = la.len().max(lb.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u128;
        for i in 0..n {
            let av = *la.get(i).unwrap_or(&0) as u128;
            let bv = *lb.get(i).unwrap_or(&0) as u128;
            let s = av + bv + carry;
            out.push(s as u64);
            carry = s >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        Self::from_limbs(out)
    }

    /// Saturating subtraction (`a - b = 0` when `a <= b`).
    pub fn sub(&self, other: &Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, other) {
            return Self::Small(a.saturating_sub(*b));
        }
        if self <= other {
            return Self::ZERO;
        }
        let mut sa = [0u64; 1];
        let mut sb = [0u64; 1];
        let la = self.limbs_as_slice(&mut sa);
        let lb = other.limbs_as_slice(&mut sb);
        let mut out = Vec::with_capacity(la.len());
        let mut borrow = 0u128;
        for (i, &limb_a) in la.iter().enumerate() {
            let av = limb_a as u128;
            let bv = (*lb.get(i).unwrap_or(&0) as u128) + borrow;
            if av >= bv {
                out.push((av - bv) as u64);
                borrow = 0;
            } else {
                out.push(((1u128 << 64) + av - bv) as u64);
                borrow = 1;
            }
        }
        Self::from_limbs(out)
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::ZERO;
        }
        if let (Self::Small(a), Self::Small(b)) = (self, other) {
            if let Some(p) = a.checked_mul(*b) {
                return Self::Small(p);
            }
            let p = (*a as u128) * (*b as u128);
            return Self::from_limbs(vec![p as u64, (p >> 64) as u64]);
        }
        let mut sa = [0u64; 1];
        let mut sb = [0u64; 1];
        let la = self.limbs_as_slice(&mut sa);
        let lb = other.limbs_as_slice(&mut sb);
        // Keep the short factor in the outer loop. An all-zero row
        // contributes no products and cannot produce a carry.
        let (la, lb) = if la.len() <= lb.len() {
            (la, lb)
        } else {
            (lb, la)
        };
        let mut out = vec![0u64; la.len() + lb.len()];
        for (i, &av) in la.iter().enumerate() {
            if av == 0 {
                continue;
            }
            let mut carry = 0u128;
            for (j, &bv) in lb.iter().enumerate() {
                let prod = (av as u128) * (bv as u128) + (out[i + j] as u128) + carry;
                out[i + j] = prod as u64;
                carry = prod >> 64;
            }
            out[i + lb.len()] = carry as u64;
        }
        Self::from_limbs(out)
    }

    pub fn bit_len(&self) -> usize {
        match self {
            Self::Small(0) => 0,
            Self::Small(v) => (64 - v.leading_zeros()) as usize,
            Self::Big(b) => {
                let top = *b.last().unwrap_or(&0);
                (b.len() - 1) * 64 + (64 - top.leading_zeros()) as usize
            }
        }
    }

    fn get_bit(&self, idx: usize) -> bool {
        let limb = idx / 64;
        let bit = idx % 64;
        match self {
            Self::Small(v) => limb == 0 && ((v >> bit) & 1) != 0,
            Self::Big(b) => b.get(limb).is_some_and(|w| ((w >> bit) & 1) != 0),
        }
    }

    /// Division and remainder with Lean 4 convention: `x / 0 = 0`, `x % 0 = x`.
    pub fn div_rem(&self, rhs: &Self) -> (Self, Self) {
        if rhs.is_zero() {
            return (Self::ZERO, self.clone());
        }
        if let (Self::Small(a), Self::Small(b)) = (self, rhs) {
            return (Self::Small(a / b), Self::Small(a % b));
        }
        match self.cmp(rhs) {
            Ordering::Less => return (Self::ZERO, self.clone()),
            Ordering::Equal => return (Self::ONE, Self::ZERO),
            Ordering::Greater => {}
        }
        // Fast path when divisor fits in u64.
        if let Self::Small(d) = *rhs {
            let mut sa = [0u64; 1];
            let la = self.limbs_as_slice(&mut sa);
            let mut q = vec![0u64; la.len()];
            let mut rem = 0u128;
            let d128 = d as u128;
            for i in (0..la.len()).rev() {
                let cur = (rem << 64) | (la[i] as u128);
                q[i] = (cur / d128) as u64;
                rem = cur % d128;
            }
            return (Self::from_limbs(q), Self::Small(rem as u64));
        }
        // Binary long division for multi-limb divisor.
        let bits = self.bit_len();
        let mut q_limbs = vec![0u64; bits.div_ceil(64)];
        let mut rem = Self::ZERO;
        for i in (0..bits).rev() {
            rem = rem.shl_usize(1);
            if self.get_bit(i) {
                rem = rem.add(&Self::ONE);
            }
            if &rem >= rhs {
                rem = rem.sub(rhs);
                q_limbs[i / 64] |= 1u64 << (i % 64);
            }
        }
        (Self::from_limbs(q_limbs), rem)
    }

    pub fn div(&self, rhs: &Self) -> Self {
        self.div_rem(rhs).0
    }

    pub fn rem(&self, rhs: &Self) -> Self {
        self.div_rem(rhs).1
    }

    pub fn pow(&self, exp: &Self) -> Option<Self> {
        // Guard against pathological exponents (> 2^24) in kernel reduction.
        let e = exp.to_u64()?;
        if e == 0 {
            return Some(Self::ONE);
        }
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        if *self == Self::ONE {
            return Some(Self::ONE);
        }
        if e > (1 << 24) {
            return None;
        }
        let mut base = self.clone();
        let mut res = Self::ONE;
        let mut k = e;
        while k > 0 {
            if (k & 1) == 1 {
                res = res.mul(&base);
            }
            k >>= 1;
            if k > 0 {
                base = base.mul(&base);
            }
        }
        Some(res)
    }

    pub fn gcd(&self, other: &Self) -> Self {
        let mut a = self.clone();
        let mut b = other.clone();
        while !b.is_zero() {
            let r = a.rem(&b);
            a = b;
            b = r;
        }
        a
    }

    pub fn shl_usize(&self, shift: usize) -> Self {
        if self.is_zero() || shift == 0 {
            return self.clone();
        }
        if let Self::Small(v) = *self
            && shift < 64 && (v >> (64 - shift)) == 0 {
                return Self::Small(v << shift);
            }
        let word_shift = shift / 64;
        let bit_shift = shift % 64;
        let mut sa = [0u64; 1];
        let la = self.limbs_as_slice(&mut sa);
        let mut out = vec![0u64; la.len() + word_shift + 1];
        if bit_shift == 0 {
            for (i, &w) in la.iter().enumerate() {
                out[i + word_shift] = w;
            }
        } else {
            let mut carry = 0u64;
            for (i, &w) in la.iter().enumerate() {
                out[i + word_shift] = (w << bit_shift) | carry;
                carry = w >> (64 - bit_shift);
            }
            out[la.len() + word_shift] = carry;
        }
        Self::from_limbs(out)
    }

    pub fn shr_usize(&self, shift: usize) -> Self {
        if self.is_zero() || shift == 0 {
            return self.clone();
        }
        if let Self::Small(v) = *self {
            return if shift >= 64 {
                Self::ZERO
            } else {
                Self::Small(v >> shift)
            };
        }
        let word_shift = shift / 64;
        let bit_shift = shift % 64;
        let mut sa = [0u64; 1];
        let la = self.limbs_as_slice(&mut sa);
        if word_shift >= la.len() {
            return Self::ZERO;
        }
        let mut out = vec![0u64; la.len() - word_shift];
        if bit_shift == 0 {
            out.copy_from_slice(&la[word_shift..]);
        } else {
            for i in 0..out.len() {
                let lo = la[i + word_shift] >> bit_shift;
                let hi = la
                    .get(i + word_shift + 1)
                    .map_or(0, |&w| w << (64 - bit_shift));
                out[i] = lo | hi;
            }
        }
        Self::from_limbs(out)
    }

    pub fn bitwise_and(&self, other: &Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, other) {
            return Self::Small(a & b);
        }
        let mut sa = [0u64; 1];
        let mut sb = [0u64; 1];
        let la = self.limbs_as_slice(&mut sa);
        let lb = other.limbs_as_slice(&mut sb);
        let n = la.len().min(lb.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            out.push(la[i] & lb[i]);
        }
        Self::from_limbs(out)
    }

    pub fn bitwise_or(&self, other: &Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, other) {
            return Self::Small(a | b);
        }
        let mut sa = [0u64; 1];
        let mut sb = [0u64; 1];
        let la = self.limbs_as_slice(&mut sa);
        let lb = other.limbs_as_slice(&mut sb);
        let (long, short) = if la.len() >= lb.len() {
            (la, lb)
        } else {
            (lb, la)
        };
        let mut out = long.to_vec();
        for (x, y) in out.iter_mut().zip(short) {
            *x |= *y;
        }
        Self::from_limbs(out)
    }

    pub fn bitwise_xor(&self, other: &Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, other) {
            return Self::Small(a ^ b);
        }
        let mut sa = [0u64; 1];
        let mut sb = [0u64; 1];
        let la = self.limbs_as_slice(&mut sa);
        let lb = other.limbs_as_slice(&mut sb);
        let (long, short) = if la.len() >= lb.len() {
            (la, lb)
        } else {
            (lb, la)
        };
        let mut out = long.to_vec();
        for (x, y) in out.iter_mut().zip(short) {
            *x ^= *y;
        }
        Self::from_limbs(out)
    }
}

impl Ord for BigNat {
    fn cmp(&self, other: &Self) -> Ordering {
        if let (Self::Small(a), Self::Small(b)) = (self, other) {
            return a.cmp(b);
        }
        let mut sa = [0u64; 1];
        let mut sb = [0u64; 1];
        let la = self.limbs_as_slice(&mut sa);
        let lb = other.limbs_as_slice(&mut sb);
        la.len().cmp(&lb.len()).then_with(|| {
            for i in (0..la.len()).rev() {
                match la[i].cmp(&lb[i]) {
                    Ordering::Equal => continue,
                    ord => return ord,
                }
            }
            Ordering::Equal
        })
    }
}

impl PartialOrd for BigNat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for BigNat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Self::Small(v) = self {
            return write!(f, "{v}");
        }
        let mut cur = self.clone();
        let ten_e18 = Self::Small(1_000_000_000_000_000_000);
        let mut chunks = Vec::new();
        while !cur.is_zero() {
            let (q, r) = cur.div_rem(&ten_e18);
            chunks.push(r.to_u64().unwrap_or(0));
            cur = q;
        }
        if let Some((last, rest)) = chunks.split_last() {
            write!(f, "{last}")?;
            for c in rest.iter().rev() {
                write!(f, "{c:018}")?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn big_nat_arithmetic_roundtrip() {
        let a = BigNat::from_limbs(vec![0xfedc_ba98_7654_3210, 0x1234_5678_9abc_def0]);
        let b = BigNat::from_limbs(vec![0x1111_2222_3333_4444, 0x0000_0000_0000_0005]);
        let prod = a.mul(&b);
        let (q, r) = prod.div_rem(&b);
        assert_eq!(q, a);
        assert_eq!(r, BigNat::ZERO);
        assert_eq!(a.add(&b).sub(&b), a);
        assert_eq!(b.sub(&a), BigNat::ZERO);
        assert_eq!(a.div(&BigNat::ZERO), BigNat::ZERO);
        assert_eq!(a.rem(&BigNat::ZERO), a);
    }

    #[test]
    fn sparse_multiplication_and_unequal_width_bitwise_ops_preserve_high_words() {
        let a = BigNat::from_limbs(vec![u64::MAX, 0, 1]);
        let b = BigNat::from_limbs(vec![u64::MAX, u64::MAX, 0, 1]);
        let expected = b.shl_usize(128).add(&b.shl_usize(64)).sub(&b);
        assert_eq!(a.mul(&b), expected);
        assert_eq!(b.mul(&a), expected);
        let union = BigNat::from_limbs(vec![u64::MAX, u64::MAX, 1, 1]);
        let xor = BigNat::from_limbs(vec![0, u64::MAX, 1, 1]);
        assert_eq!(a.bitwise_or(&b), union);
        assert_eq!(b.bitwise_or(&a), union);
        assert_eq!(a.bitwise_xor(&b), xor);
        assert_eq!(b.bitwise_xor(&a), xor);
        assert_eq!(a.bitwise_xor(&a), BigNat::ZERO);
    }

    #[test]
    fn big_nat_pow_gcd_shifts() {
        let two = BigNat::from_u64(2);
        let p = two.pow(&BigNat::from_u64(130)).unwrap();
        assert_eq!(p.bit_len(), 131);
        assert_eq!(p.shr_usize(130), BigNat::ONE);
        assert_eq!(BigNat::ONE.shl_usize(130), p);
        assert_eq!(BigNat::from_u64(1071).gcd(&BigNat::from_u64(462)), BigNat::from_u64(21));
    }
}
