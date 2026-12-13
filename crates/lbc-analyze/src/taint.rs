use alloc::vec::Vec;

/// Fixed 256-bit inline transitive axiom taint mask + sorted sparse spill for corpora
/// with >252 non-standard/custom axioms.
///
/// Bit layout:
/// - bit 0: `propext`
/// - bit 1: `Classical.choice`
/// - bit 2: `Quot.sound`
/// - bit 3: `sorryAx`
/// - bits 4..255: custom/non-standard axioms inline (sequentially assigned)
/// - bits 256+: sorted `spill: Vec<u32>`
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AxiomTaint {
    pub words: [u64; 4],
    pub spill: Vec<u32>,
}

impl AxiomTaint {
    pub const BIT_PROPEXT: u32 = 0;
    pub const BIT_CHOICE: u32 = 1;
    pub const BIT_QUOT_SOUND: u32 = 2;
    pub const BIT_SORRY_AX: u32 = 3;
    pub const FIRST_CUSTOM_AXIOM_BIT: u32 = 4;

    pub const STD_MASK: u64 = 0b0111; // propext | Classical.choice | Quot.sound
    pub const SORRY_MASK: u64 = 0b1000;

    #[inline(always)]
    pub fn set_bit(&mut self, bit: u32) {
        if bit < 256 {
            self.words[(bit >> 6) as usize] |= 1u64 << (bit & 63);
        } else if let Err(pos) = self.spill.binary_search(&bit) {
            self.spill.insert(pos, bit);
        }
    }

    #[inline(always)]
    pub fn has_bit(&self, bit: u32) -> bool {
        if bit < 256 {
            (self.words[(bit >> 6) as usize] & (1u64 << (bit & 63))) != 0
        } else {
            self.spill.binary_search(&bit).is_ok()
        }
    }

    /// 4-instruction bitwise OR on the 256-bit fast path, plus sorted spill merge when non-empty.
    #[inline(always)]
    pub fn or_assign(&mut self, other: &Self) {
        self.words[0] |= other.words[0];
        self.words[1] |= other.words[1];
        self.words[2] |= other.words[2];
        self.words[3] |= other.words[3];
        if !other.spill.is_empty() {
            for &b in &other.spill {
                if let Err(pos) = self.spill.binary_search(&b) {
                    self.spill.insert(pos, b);
                }
            }
        }
    }

    #[inline(always)]
    pub fn uses_propext(&self) -> bool {
        (self.words[0] & (1u64 << Self::BIT_PROPEXT)) != 0
    }

    #[inline(always)]
    pub fn uses_choice(&self) -> bool {
        (self.words[0] & (1u64 << Self::BIT_CHOICE)) != 0
    }

    #[inline(always)]
    pub fn uses_quot_sound(&self) -> bool {
        (self.words[0] & (1u64 << Self::BIT_QUOT_SOUND)) != 0
    }

    #[inline(always)]
    pub fn uses_std_axioms(&self) -> bool {
        (self.words[0] & Self::STD_MASK) != 0
    }

    #[inline(always)]
    pub fn uses_sorry(&self) -> bool {
        (self.words[0] & Self::SORRY_MASK) != 0
    }

    #[inline(always)]
    pub fn uses_custom_axiom(&self) -> bool {
        (self.words[0] & !0xFu64) != 0
            || (self.words[1] | self.words[2] | self.words[3]) != 0
            || !self.spill.is_empty()
    }

    /// Collect all set custom-axiom indices (`bit - FIRST_CUSTOM_AXIOM_BIT`).
    pub fn custom_axiom_indices(&self, out: &mut Vec<usize>) {
        let mut w0 = self.words[0] & !0xFu64;
        while w0 != 0 {
            let b = w0.trailing_zeros();
            out.push((b - Self::FIRST_CUSTOM_AXIOM_BIT) as usize);
            w0 &= w0 - 1;
        }
        for wi in 1..4 {
            let mut w = self.words[wi];
            let base = (wi as u32) * 64;
            while w != 0 {
                let b = base + w.trailing_zeros();
                out.push((b - Self::FIRST_CUSTOM_AXIOM_BIT) as usize);
                w &= w - 1;
            }
        }
        for &b in &self.spill {
            if b >= Self::FIRST_CUSTOM_AXIOM_BIT {
                out.push((b - Self::FIRST_CUSTOM_AXIOM_BIT) as usize);
            }
        }
    }
}

pub mod decl_flags {
    pub const IS_THEOREM: u16 = 1 << 0;
    pub const IS_AXIOM: u16 = 1 << 1;
    pub const IS_CUSTOM_AXIOM: u16 = 1 << 2;
    pub const USES_STD_AXIOM: u16 = 1 << 3;
    pub const USES_CUSTOM_AXIOM: u16 = 1 << 4;
    pub const USES_SORRY: u16 = 1 << 5;
    /// Heuristic: a leading `Lam` binder with `BinderInfo::Default` in a `TheoremVal` proof body
    /// never references its bound variable (`bvar 0`) inside its body.
    pub const UNUSED_PROOF_HYP: u16 = 1 << 6;
    /// Heuristic: peeled `Pi` target head is `False` or `Not`.
    pub const IS_REFUTATION: u16 = 1 << 7;
    /// Heuristic: `Def` body (after peeling `Lam`) is `True`, `Empty`, or literal `0`.
    pub const TRIVIAL_DEF_BODY: u16 = 1 << 8;
}
