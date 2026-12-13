use core::slice;
#[cfg(feature = "analyze")]
use lbc_analyze::{CorpusIndex, PreApoptosisAnalyzer};
#[cfg(feature = "analyze")]
use lbc_isa::ConstId;
use lbc_kernel::{KernelScratch, LbcStreamSession, StreamLbcError, VerifyOptions};

/// C ABI zero-trace verification + streaming analysis + adaptive apoptosis telemetry
/// (matches `include/leanbc.h`).
#[repr(C)]
#[derive(Copy, Clone, Default, Debug)]
pub struct LbcVerifyResult {
    /// `0` = verified OK, `1` = invalid `.lbc` format, `2` = kernel verification failed, `3` = null pointer.
    pub status: u32,
    pub decls_verified: u32,
    pub axioms_count: u32,
    pub defs_count: u32,
    pub theorems_count: u32,
    pub inductives_count: u32,
    pub unsafe_count: u32,
    pub sorry_tainted_count: u32,
    pub bytecode_calls: u64,
    pub bytecode_steps: u64,
    pub nat_fast_ops: u64,
    pub rec_reductions: u64,
    pub exprs_pruned: u64,
    pub perm_whnf_hits: u64,
    pub co_unfold_hits: u64,
    pub horizon_melts: u64,
}

/// C ABI per-declaration interpretive digest (matches `include/leanbc.h`).
#[repr(C)]
#[derive(Copy, Clone, Default, Debug)]
pub struct LbcDeclDigestFfi {
    pub const_id: u32,
    pub flags: u16,
    pub _pad: u16,
    pub dag_nodes: u32,
    /// Explicit 4-byte reserved slot (always 0) aligning `taint_words` to offset 16.
    pub _reserved: u32,
    pub taint_words: [u64; 4],
}

const _: () = assert!(core::mem::size_of::<LbcDeclDigestFfi>() == 48);
const _: () = assert!(core::mem::offset_of!(LbcDeclDigestFfi, taint_words) == 16);

/// Reusable opaque verification workspace for zero-steady-state-allocation C/WASM streaming.
pub struct LbcSession {
    scratch: KernelScratch,
    #[cfg(feature = "analyze")]
    corpus: CorpusIndex,
    #[cfg(feature = "analyze")]
    analyzer: PreApoptosisAnalyzer,
}

#[inline]
fn fill_result(
    res: Result<(lbc_kernel::StreamAnalysis, lbc_kernel::VmStats, lbc_kernel::AdaptiveMetrics), StreamLbcError>,
    out: *mut LbcVerifyResult,
) -> u32 {
    match res {
        Ok((analysis, vm_stats, adaptive)) => {
            if !out.is_null() {
                unsafe {
                    *out = LbcVerifyResult {
                        status: 0,
                        decls_verified: analysis.total_decls,
                        axioms_count: analysis.axioms,
                        defs_count: analysis.defs,
                        theorems_count: analysis.theorems,
                        inductives_count: analysis.inductives,
                        unsafe_count: analysis.unsafe_decls,
                        sorry_tainted_count: analysis.sorry_tainted_decls,
                        bytecode_calls: vm_stats.bytecode_calls,
                        bytecode_steps: vm_stats.bytecode_steps,
                        nat_fast_ops: vm_stats.nat_fast_ops,
                        rec_reductions: vm_stats.rec_reductions,
                        exprs_pruned: adaptive.exprs_pruned,
                        perm_whnf_hits: adaptive.perm_whnf_hits,
                        co_unfold_hits: adaptive.co_unfold_hits,
                        horizon_melts: adaptive.horizon_melts,
                    };
                }
            }
            0
        }
        Err(err) => {
            let code = match err {
                StreamLbcError::Format(_) => 1,
                StreamLbcError::Kernel(_) => 2,
            };
            if !out.is_null() {
                unsafe {
                    *out = LbcVerifyResult {
                        status: code,
                        ..Default::default()
                    };
                }
            }
            code
        }
    }
}

/// Allocate a reusable streaming kernel workspace (caches + adaptive controller survive across calls).
#[unsafe(no_mangle)]
pub extern "C" fn lbc_session_new() -> *mut LbcSession {
    Box::into_raw(Box::new(LbcSession {
        scratch: KernelScratch::new(),
        #[cfg(feature = "analyze")]
        corpus: CorpusIndex::new(),
        #[cfg(feature = "analyze")]
        analyzer: PreApoptosisAnalyzer::new(),
    }))
}

/// Verify an in-memory `.lbc` buffer using a reusable workspace. Digests become
/// available only after the entire bundle passes. Any error invalidates them.
///
/// # Safety
/// Non-null pointers must denote an exclusive live session from `lbc_session_new()`,
/// `len` readable input bytes and a writable result respectively.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lbc_session_verify_lbc(
    session: *mut LbcSession,
    ptr: *const u8,
    len: usize,
    out: *mut LbcVerifyResult,
) -> u32 {
    // Invalidate the previous bundle even when the caller supplies a null input.
    #[cfg(feature = "analyze")]
    if let Some(sess) = unsafe { session.as_mut() } {
        sess.corpus.clear();
    }
    if session.is_null() || ptr.is_null() {
        if !out.is_null() {
            unsafe {
                *out = LbcVerifyResult {
                    status: 3,
                    ..Default::default()
                };
            }
        }
        return 3;
    }
    let sess = unsafe { &mut *session };
    let bytes = unsafe { slice::from_raw_parts(ptr, len) };
    #[cfg(feature = "analyze")]
    let res = {
        let corpus = &mut sess.corpus;
        let analyzer = &mut sess.analyzer;
        let result = LbcStreamSession::verify_lbc_slice_with_scratch_cb(
            bytes,
            &mut sess.scratch,
            VerifyOptions::default(),
            |arena, decls, wk, i| {
                analyzer.analyze_and_record(arena, wk, corpus, &decls[i]);
            },
        );
        if result.is_err() {
            // The callback may already have recorded a verified prefix.
            corpus.clear();
        }
        result
    };
    #[cfg(not(feature = "analyze"))]
    let res = LbcStreamSession::verify_lbc_slice_with_scratch(
        bytes,
        &mut sess.scratch,
        VerifyOptions::default(),
    );
    fill_result(res, out)
}

/// Number of digests from the last call, or zero if that call failed.
/// Returns `0` if `session` is null or if `lbc-ffi` was built without the `analyze` feature.
///
/// # Safety
/// `session` must be null or a valid pointer returned by `lbc_session_new()`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lbc_session_digest_count(session: *const LbcSession) -> u32 {
    if session.is_null() {
        return 0;
    }
    #[cfg(feature = "analyze")]
    {
        let sess = unsafe { &*session };
        sess.corpus.digests.iter().filter(|d| d.is_some()).count() as u32
    }
    #[cfg(not(feature = "analyze"))]
    {
        0
    }
}

/// Copy the interpretive digest for `const_id` into `*out`.
/// Returns `0` on success, `1` if `const_id` has no digest, `2` if `analyze` feature is disabled,
/// or `-1` on null pointer.
///
/// # Safety
/// `session` must come from `lbc_session_new()`; `out` must be a valid writable pointer.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lbc_session_get_digest(
    session: *const LbcSession,
    const_id: u32,
    out: *mut LbcDeclDigestFfi,
) -> i32 {
    if session.is_null() || out.is_null() {
        return -1;
    }
    #[cfg(feature = "analyze")]
    {
        let sess = unsafe { &*session };
        match sess.corpus.get(ConstId(const_id)) {
            Some(d) => {
                unsafe {
                    *out = LbcDeclDigestFfi {
                        const_id: d.const_id.0,
                        flags: d.flags,
                        _pad: 0,
                        dag_nodes: d.dag_nodes,
                        _reserved: 0,
                        taint_words: d.taint.words,
                    };
                }
                0
            }
            None => 1,
        }
    }
    #[cfg(not(feature = "analyze"))]
    {
        let _ = const_id;
        2
    }
}

/// Destroy a reusable `LbcSession` allocated by `lbc_session_new()`.
///
/// # Safety
/// `session` must be null or a valid pointer returned by `lbc_session_new()` (freed at most once).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lbc_session_free(session: *mut LbcSession) {
    if !session.is_null() {
        let _ = unsafe { Box::from_raw(session) };
    }
}

/// 100% in-memory, zero-trace `.lbc` streaming verifier and analyzer (one-shot entrypoint).
///
/// # Safety
/// `ptr` must point to at least `len` readable bytes; `out` (if non-null) must be a valid writable pointer.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lbc_verify_bundle(
    ptr: *const u8,
    len: usize,
    out: *mut LbcVerifyResult,
) -> u32 {
    if ptr.is_null() {
        if !out.is_null() {
            unsafe {
                *out = LbcVerifyResult {
                    status: 3,
                    ..Default::default()
                };
            }
        }
        return 3;
    }
    let bytes = unsafe { slice::from_raw_parts(ptr, len) };
    fill_result(
        LbcStreamSession::verify_lbc_slice(bytes, VerifyOptions::default()),
        out,
    )
}

/// Linear-memory allocator export for `wasm32-unknown-unknown` hosts.
#[unsafe(no_mangle)]
pub extern "C" fn lbc_wasm_alloc(len: usize) -> *mut u8 {
    let mut buf = Vec::<u8>::with_capacity(len);
    let ptr = buf.as_mut_ptr();
    core::mem::forget(buf);
    ptr
}

/// Linear-memory deallocator export for `wasm32-unknown-unknown` hosts.
///
/// # Safety
/// `ptr` and `len` must match a prior `lbc_wasm_alloc(len)` call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lbc_wasm_dealloc(ptr: *mut u8, len: usize) {
    if !ptr.is_null() {
        let _ = unsafe { Vec::from_raw_parts(ptr, 0, len) };
    }
}

/// Compact WASM entrypoint: returns `decls_verified` on success, or `0x8000_0000 | status` on error.
///
/// # Safety
/// `ptr` must point to `len` readable bytes in WASM linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lbc_wasm_verify(ptr: *const u8, len: usize) -> u32 {
    let mut res = LbcVerifyResult::default();
    let code = unsafe { lbc_verify_bundle(ptr, len, &mut res) };
    if code == 0 {
        res.decls_verified
    } else {
        0x8000_0000 | code
    }
}

#[cfg(all(test, feature = "analyze"))]
mod tests {
    use super::*;
    use lbc_analyze::decl_flags;
    use lbc_isa::decl::{AxiomVal, ConstantHeader, TheoremVal};
    use lbc_isa::{BinderInfo, Bundle, ConstantInfo};

    fn bundle_a_bytes(valid_proof: bool) -> Vec<u8> {
        let mut b = Bundle::new();
        let prop = b.arena.mk_sort(b.arena.lvl_zero());
        let p_id = ConstId(0);
        let hp_id = ConstId(1);
        let t_id = ConstId(2);
        let p_c = b.arena.mk_const(p_id, &[]);
        let hp_c = b.arena.mk_const(hp_id, &[]);
        b.decls.push(ConstantInfo::Axiom(AxiomVal {
            header: ConstantHeader {
                id: p_id,
                name: b.arena.mk_name_path("P"),
                level_params: vec![],
                ty: prop,
            },
            is_unsafe: false,
        }));
        b.decls.push(ConstantInfo::Axiom(AxiomVal {
            header: ConstantHeader {
                id: hp_id,
                name: b.arena.mk_name_path("hp"),
                level_params: vec![],
                ty: p_c,
            },
            is_unsafe: false,
        }));
        b.decls.push(ConstantInfo::Thm(TheoremVal {
            header: ConstantHeader {
                id: t_id,
                name: b.arena.mk_name_path("t"),
                level_params: vec![],
                ty: p_c,
            },
            value: if valid_proof { hp_c } else { p_c },
        }));
        b.encode()
    }

    fn bundle_b_axiom_free_bytes() -> Vec<u8> {
        // `theorem idp : ∀ (Q : Prop), Q -> Q := fun Q h => h`
        let mut b = Bundle::new();
        let prop = b.arena.mk_sort(b.arena.lvl_zero());
        let q_n = b.arena.mk_name_path("Q");
        let h_n = b.arena.mk_name_path("h");
        let b0 = b.arena.mk_bvar(0);
        let b1 = b.arena.mk_bvar(1);
        let pi_inner = b.arena.mk_pi(h_n, b0, b1, BinderInfo::Default);
        let ty = b.arena.mk_pi(q_n, prop, pi_inner, BinderInfo::Default);
        let lam_inner = b.arena.mk_lam(h_n, b0, b0, BinderInfo::Default);
        let val = b.arena.mk_lam(q_n, prop, lam_inner, BinderInfo::Default);
        b.decls.push(ConstantInfo::Thm(TheoremVal {
            header: ConstantHeader {
                id: ConstId(0),
                name: b.arena.mk_name_path("idp"),
                level_params: vec![],
                ty,
            },
            value: val,
        }));
        b.encode()
    }

    #[test]
    fn failed_verification_withholds_partial_and_previous_digests() {
        let good = bundle_a_bytes(true);
        // Two valid axioms precede the final theorem with a bad proof.
        let bad = bundle_a_bytes(false);
        let sess = lbc_session_new();
        let mut result = LbcVerifyResult::default();
        let mut digest = LbcDeclDigestFfi::default();
        unsafe {
            for (ptr, len, status) in [
                (bad.as_ptr(), bad.len(), 2),
                (good.as_ptr(), 1, 1),
                (core::ptr::null(), 0, 3),
            ] {
                assert_eq!(lbc_session_verify_lbc(sess, good.as_ptr(), good.len(), &mut result), 0);
                assert_eq!(lbc_session_digest_count(sess), 3);
                assert_eq!(lbc_session_verify_lbc(sess, ptr, len, &mut result), status);
                assert_eq!(result.status, status);
                assert_eq!(result.decls_verified, 0);
                assert_eq!(lbc_session_digest_count(sess), 0);
                assert_eq!(lbc_session_get_digest(sess, 0, &mut digest), 1);
                assert!((*sess).corpus.dep_pool.is_empty());
                assert!((*sess).corpus.custom_axioms.is_empty());
            }
            lbc_session_free(sess);
        }
    }

    #[test]
    fn session_reuse_clears_taint_reuses_corpus_buffers_and_guards_nulls() {
        let a = bundle_a_bytes(true);
        let b = bundle_b_axiom_free_bytes();
        let sess = lbc_session_new();
        assert!(!sess.is_null());

        unsafe {
            // Null pointer error paths
            let mut d = LbcDeclDigestFfi::default();
            assert_eq!(lbc_session_digest_count(core::ptr::null()), 0);
            assert_eq!(lbc_session_get_digest(core::ptr::null(), 0, &mut d), -1);
            assert_eq!(lbc_session_get_digest(sess, 0, core::ptr::null_mut()), -1);

            // 1. Verify Bundle A (2 custom axioms + theorem `t`)
            let mut res = LbcVerifyResult::default();
            let st_a = lbc_session_verify_lbc(sess, a.as_ptr(), a.len(), &mut res);
            assert_eq!(st_a, 0);
            assert_eq!(res.status, 0);
            assert_eq!(lbc_session_digest_count(sess), 3);
            assert_eq!(lbc_session_get_digest(sess, 2, &mut d), 0);
            assert_eq!(d._reserved, 0);
            assert_ne!(d.flags & decl_flags::USES_CUSTOM_AXIOM, 0);

            // 2. Verify Bundle B (axiom-free) on the SAME session: zero cross-bundle taint leakage!
            let st_b = lbc_session_verify_lbc(sess, b.as_ptr(), b.len(), &mut res);
            assert_eq!(st_b, 0);
            assert_eq!(lbc_session_digest_count(sess), 1);
            {
                let sref = &*sess;
                assert!(sref.corpus.custom_axioms.is_empty());
                assert!(sref.corpus.axiom_bit.iter().all(|&x| x == u32::MAX));
            }
            assert_eq!(lbc_session_get_digest(sess, 0, &mut d), 0);
            let taint_flags = decl_flags::IS_AXIOM
                | decl_flags::USES_STD_AXIOM
                | decl_flags::USES_CUSTOM_AXIOM
                | decl_flags::USES_SORRY;
            assert_eq!(d.flags & taint_flags, 0, "stale taint leaked into Bundle B");
            assert_eq!(d.taint_words, [0; 4]);
            assert_eq!(lbc_session_get_digest(sess, 1, &mut d), 1);
            assert_eq!(lbc_session_get_digest(sess, 2, &mut d), 1);

            // 3. Corpus buffer reuse: verify A again, snapshot capacities, verify A a third time.
            assert_eq!(lbc_session_verify_lbc(sess, a.as_ptr(), a.len(), &mut res), 0);
            let (cap_digests, cap_deps) = {
                let sref = &*sess;
                (sref.corpus.digests.capacity(), sref.corpus.dep_pool.capacity())
            };
            assert_eq!(lbc_session_verify_lbc(sess, a.as_ptr(), a.len(), &mut res), 0);
            {
                let sref = &*sess;
                assert_eq!(sref.corpus.digests.capacity(), cap_digests);
                assert_eq!(sref.corpus.dep_pool.capacity(), cap_deps);
            }

            lbc_session_free(sess);
        }
    }
}
