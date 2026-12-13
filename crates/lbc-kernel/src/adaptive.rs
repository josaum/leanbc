use lbc_isa::ConstId;
use lbc_vm::VmCaches;

/// Single 64-byte cache-line telemetry block for metric back-reaction ("Horizon Melting").
///
/// Tracks cache probe stress, crystallized vs. ephemeral WHNF hits, Order-2 co-unfold hits,
/// horizon melts, and total `ScratchArena` expressions pruned by apoptosis.
#[repr(C, align(64))]
#[derive(Copy, Clone, Default, Debug)]
pub struct AdaptiveMetrics {
    pub cache_lookups: u64,
    pub cache_probes: u64,
    pub perm_whnf_hits: u64,
    pub scratch_whnf_hits: u64,
    pub whnf_misses: u64,
    pub co_unfold_hits: u64,
    pub horizon_melts: u64,
    pub exprs_pruned: u64,
}

const _: () = assert!(core::mem::size_of::<AdaptiveMetrics>() == 64);
const _: () = assert!(core::mem::align_of::<AdaptiveMetrics>() == 64);

/// Order-2 Walsh Epistasis co-unfold bitset (`[u64; 64]`, 512 bytes, L1-resident).
///
/// Tracks pairs of distinct definition heads `(c1, c2)` that historically had to unfold
/// together inside `is_def_eq` before closing a definitional equality goal. When a coupled
/// pair is encountered again, `is_def_eq` unfolds both heads in lockstep in 1 lookup instead
/// of oscillating through intermediate `whnf_core` + `try_same_head_args` round-trips.
///
/// Strictly advisory: never alters typing acceptance, only delta-unfold scheduling.
#[derive(Clone, Debug)]
pub struct CoUnfoldTable {
    bits: [u64; 64],
}

impl Default for CoUnfoldTable {
    fn default() -> Self {
        Self::new()
    }
}

impl CoUnfoldTable {
    #[inline(always)]
    pub const fn new() -> Self {
        Self { bits: [0u64; 64] }
    }

    #[inline(always)]
    const fn slot(id: ConstId) -> usize {
        ((id.0.wrapping_mul(0x9e37_79b9)) >> 26) as usize & 63
    }

    #[inline(always)]
    pub fn is_coupled(&self, a: ConstId, b: ConstId) -> bool {
        if a == b {
            return false;
        }
        let sa = Self::slot(a);
        let sb = Self::slot(b);
        (self.bits[sa] & (1u64 << sb)) != 0
    }

    #[inline]
    pub fn record(&mut self, a: ConstId, b: ConstId) {
        if a == b {
            return;
        }
        let sa = Self::slot(a);
        let sb = Self::slot(b);
        // Prevent hash-collision saturation by clearing overly dense rows before setting.
        if self.bits[sa].count_ones() >= 24 {
            self.bits[sa] = 0;
        }
        if self.bits[sb].count_ones() >= 24 {
            self.bits[sb] = 0;
        }
        self.bits[sa] |= 1u64 << sb;
        self.bits[sb] |= 1u64 << sa;
    }

    /// Decay saturated rows on horizon melt while preserving sparse high-signal couplings.
    #[inline]
    pub fn decay(&mut self) {
        for word in &mut self.bits {
            if word.count_ones() >= 8 {
                *word = 0;
            }
        }
    }

    #[inline(always)]
    pub fn clear(&mut self) {
        self.bits = [0u64; 64];
    }
}

/// Fixed-capacity `#![no_std]` self-inverse XOR rollback stack (zero heap allocations).
///
/// Speculative bitmask mutations push `(slot, old_val ^ new_val)` and restore state in reverse
/// via `state[slot] ^= delta` (exact involution: `(x ^ d) ^ d == x`).
#[derive(Clone, Debug)]
pub struct XorUndoStack<const N: usize> {
    deltas: [(u16, u64); N],
    len: usize,
}

impl<const N: usize> Default for XorUndoStack<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> XorUndoStack<N> {
    #[inline(always)]
    pub const fn new() -> Self {
        Self {
            deltas: [(0, 0); N],
            len: 0,
        }
    }

    #[inline(always)]
    pub const fn mark(&self) -> usize {
        self.len
    }

    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.len
    }

    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Mutate `state[slot] = new_val`, recording the self-inverse XOR delta.
    #[inline(always)]
    pub fn apply(&mut self, state: &mut [u64], slot: usize, new_val: u64) -> bool {
        if self.len >= N || slot >= state.len() || slot > u16::MAX as usize {
            return false;
        }
        let delta = state[slot] ^ new_val;
        if delta != 0 {
            state[slot] ^= delta;
            self.deltas[self.len] = (slot as u16, delta);
            self.len += 1;
        }
        true
    }

    /// Replay XOR deltas in reverse back to `mark`, restoring exact prior state in O(k) cycles.
    #[inline(always)]
    pub fn rollback_to(&mut self, state: &mut [u64], mark: usize) {
        while self.len > mark {
            self.len -= 1;
            let (slot, delta) = self.deltas[self.len];
            state[slot as usize] ^= delta;
        }
    }

    #[inline(always)]
    pub fn commit(&mut self) {
        self.len = 0;
    }
}

/// Adaptive cache & unfold controller ("Horizon Melting") with zero TCB soundness impact.
///
/// - **Crystallize (low probe variance):** keeps `VmCaches::perm_whnf` warm across declarations
///   so closed `PermArena` terms resolve in O(1) without recomputing WHNF.
/// - **Melt (collision or footprint spike):** bumps `perm_whnf` generation in O(1) and decays
///   noisy `CoUnfoldTable` rows whenever average probe length exceeds `probe_melt_threshold_x10 / 10`
///   or `perm_whnf` exceeds L2-friendly `max_perm_whnf_entries`.
#[derive(Clone, Debug)]
pub struct AdaptiveCtrl {
    pub metrics: AdaptiveMetrics,
    pub co_unfold: CoUnfoldTable,
    win_lookups: u64,
    win_probes: u64,
    pub max_perm_whnf_entries: usize,
    pub probe_melt_threshold_x10: u64,
}

impl Default for AdaptiveCtrl {
    fn default() -> Self {
        Self::new()
    }
}

impl AdaptiveCtrl {
    pub const fn new() -> Self {
        Self {
            metrics: AdaptiveMetrics {
                cache_lookups: 0,
                cache_probes: 0,
                perm_whnf_hits: 0,
                scratch_whnf_hits: 0,
                whnf_misses: 0,
                co_unfold_hits: 0,
                horizon_melts: 0,
                exprs_pruned: 0,
            },
            co_unfold: CoUnfoldTable::new(),
            win_lookups: 0,
            win_probes: 0,
            max_perm_whnf_entries: 16_384,
            probe_melt_threshold_x10: 35, // 3.5 probes/lookup triggers O(1) horizon melt
        }
    }

    /// Absorb `VmCaches` rolling window telemetry and trigger O(1) horizon melting if cache
    /// stress or footprint crosses threshold.
    #[inline]
    pub fn sync_and_maybe_melt(&mut self, vm_caches: &mut VmCaches) {
        let dl = vm_caches.win_lookups;
        let dp = vm_caches.win_probes;
        self.metrics.cache_lookups += dl;
        self.metrics.cache_probes += dp;
        self.metrics.perm_whnf_hits += vm_caches.win_perm_hits;
        self.metrics.scratch_whnf_hits += vm_caches.win_scratch_hits;
        self.metrics.whnf_misses += vm_caches.win_misses;

        vm_caches.win_lookups = 0;
        vm_caches.win_probes = 0;
        vm_caches.win_perm_hits = 0;
        vm_caches.win_scratch_hits = 0;
        vm_caches.win_misses = 0;

        self.win_lookups += dl;
        self.win_probes += dp;

        let over_cap = vm_caches.perm_whnf.len() > self.max_perm_whnf_entries;
        let high_stress = self.win_lookups >= 512
            && self.win_probes.saturating_mul(10)
                > self.win_lookups.saturating_mul(self.probe_melt_threshold_x10);

        if over_cap || high_stress {
            vm_caches.melt_perm();
            self.co_unfold.decay();
            self.metrics.horizon_melts += 1;
            self.win_lookups = 0;
            self.win_probes = 0;
        } else if self.win_lookups >= 4096 {
            // Exponentially age the rolling window so future stress spikes trigger promptly.
            self.win_lookups >>= 1;
            self.win_probes >>= 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lbc_isa::ExprId;

    #[test]
    fn adaptive_metrics_is_single_cache_line() {
        assert_eq!(core::mem::size_of::<AdaptiveMetrics>(), 64);
        assert_eq!(core::mem::align_of::<AdaptiveMetrics>(), 64);
    }

    #[test]
    fn xor_undo_stack_exact_self_inverse_rollback() {
        let mut state = [0x1234_5678_9abc_def0u64, 0xfedc_ba98_7654_3210, 42, 0];
        let orig = state;
        let mut undo: XorUndoStack<16> = XorUndoStack::new();

        let m0 = undo.mark();
        assert!(undo.apply(&mut state, 0, 0xffff_0000_ffff_0000));
        assert!(undo.apply(&mut state, 2, 999));
        let m1 = undo.mark();
        let mid = state;
        assert!(undo.apply(&mut state, 0, 0x0000_1111_2222_3333));
        assert!(undo.apply(&mut state, 1, 7));
        assert!(undo.apply(&mut state, 3, 1 << 63));

        undo.rollback_to(&mut state, m1);
        assert_eq!(state, mid);
        undo.rollback_to(&mut state, m0);
        assert_eq!(state, orig);
        assert!(undo.is_empty());
    }

    #[test]
    fn co_unfold_table_symmetric_and_bounded() {
        let mut tbl = CoUnfoldTable::new();
        let a = ConstId(10);
        let b = ConstId(42);
        assert!(!tbl.is_coupled(a, b));
        assert!(!tbl.is_coupled(a, a));
        tbl.record(a, b);
        assert!(tbl.is_coupled(a, b));
        assert!(tbl.is_coupled(b, a));
        tbl.clear();
        assert!(!tbl.is_coupled(a, b));
    }

    #[test]
    fn horizon_melting_triggers_on_probe_stress_and_preserves_calm_cache() {
        let mut ctrl = AdaptiveCtrl::new();
        let mut caches = VmCaches::new();
        caches.perm_whnf.insert(ExprId(7), ExprId(9));

        // Calm window: 1.1 probes/lookup -> stays crystallized!
        caches.win_lookups = 600;
        caches.win_probes = 660;
        caches.win_perm_hits = 500;
        ctrl.sync_and_maybe_melt(&mut caches);
        assert_eq!(ctrl.metrics.horizon_melts, 0);
        assert_eq!(caches.perm_whnf.get(ExprId(7)), Some(ExprId(9)));

        // Stress spike: 7.0 probes/lookup pushes cumulative rolling avg to 4.05 > 3.5 -> O(1) melt!
        caches.win_lookups = 600;
        caches.win_probes = 4200;
        ctrl.sync_and_maybe_melt(&mut caches);
        assert_eq!(ctrl.metrics.horizon_melts, 1);
        assert_eq!(caches.perm_whnf.get(ExprId(7)), None);
    }
}
