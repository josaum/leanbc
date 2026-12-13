use crate::adaptive::AdaptiveMetrics;
use crate::analysis::StreamAnalysis;
use crate::checker::{
    KernelScratch, VerifyOptions, register_names, verify_all_topological, verify_decl_streaming,
};
use crate::error::KernelError;
use alloc::vec::Vec;
use lbc_isa::bytecode::CodeBuilder;
use lbc_isa::{Arena, Bundle, ConstId, ConstMetaTable, ConstantInfo, FormatError, GenMap, NameId};
use lbc_vm::{VmStats, WellKnown, WellKnownNames, recompile_trusted_bytecode};

/// `#![no_std]` zero-trace, 100% in-memory streaming proofcheck + analysis session.
///
/// Accepts decoded `.lbc` bundles or incremental declarations directly in RAM,
/// verifying and analyzing each declaration in-place inside `ScratchArena` with O(1) apoptosis,
/// `ConstMetaTable` Holland-schema dispatch, and adaptive horizon melting.
pub struct LbcStreamSession {
    pub arena: Arena,
    pub code: CodeBuilder,
    pub decls: Vec<ConstantInfo>,
    pub meta: ConstMetaTable,
    pub wk: WellKnown,
    pub wk_names: WellKnownNames,
    pub sorry_name: NameId,
    pub scratch: KernelScratch,
    pub analysis: StreamAnalysis,
    pub opts: VerifyOptions,
    pub verified_up_to: usize,
    names: GenMap<NameId, ConstId>,
}

impl Default for LbcStreamSession {
    fn default() -> Self {
        Self::new(VerifyOptions::default())
    }
}

impl LbcStreamSession {
    pub fn new(opts: VerifyOptions) -> Self {
        let mut arena = Arena::new();
        let wk_names = WellKnownNames::intern(&mut arena);
        let sorry_name = arena.mk_name_path("sorryAx");
        Self {
            arena,
            code: CodeBuilder::new(),
            decls: Vec::new(),
            meta: ConstMetaTable::with_capacity(256),
            wk: WellKnown::default(),
            wk_names,
            sorry_name,
            scratch: KernelScratch::new(),
            analysis: StreamAnalysis::new(),
            opts,
            verified_up_to: 0,
            names: GenMap::placeholder(),
        }
    }

    /// Push a single declaration into the in-memory stream (call `flush_verify` when
    /// a mutual block / module batch is ready).
    ///
    /// Callers must push inductives before their constructors and operations so structural
    /// `WellKnown` validation resolves `Nat`/`String`/`Eq` before dependent ops.
    #[inline]
    pub fn push_decl(&mut self, decl: ConstantInfo) {
        let cid = decl.header().id;
        let tag = self.wk.register_decl(&self.arena, &self.wk_names, &decl);
        self.meta.set(cid, ConstMetaTable::pack_decl(&decl, tag));
        self.decls.push(decl);
    }

    /// Immediately verify & analyze all newly pushed declarations (`verified_up_to..decls.len()`),
    /// failing fast on the very first unsound declaration.
    pub fn flush_verify(&mut self) -> Result<usize, KernelError> {
        let start = self.verified_up_to;
        let end = self.decls.len();
        register_names(&self.arena, &self.decls, start, &mut self.names)?;
        self.analysis.reserve_decls(end);
        for i in start..end {
            self.analysis
                .observe_decl(&self.arena, &self.decls[i], Some(self.sorry_name));
            verify_decl_streaming(
                &mut self.arena,
                &self.decls,
                &self.meta,
                &self.code.words,
                &self.wk,
                &mut self.scratch,
                i,
                self.opts,
            )?;
            self.verified_up_to = i + 1;
        }
        Ok(end - start)
    }

    /// Verify and analyze a serialized `.lbc` binary slice directly in memory (zero disk I/O),
    /// invoking `on_verified(arena, decls, wk, idx)` immediately after each declaration passes
    /// kernel checking and its transient verification `ScratchArena` nodes have been wiped by
    /// per-declaration apoptosis (`Bundle::decode` places all decoded `.lbc` declaration bodies
    /// in `PermArena`, so `decls[idx]` remains readable inside `on_verified` while `scratch_exprs`
    /// is empty).
    pub fn verify_lbc_slice_with_scratch_cb<F>(
        bytes: &[u8],
        scratch: &mut KernelScratch,
        opts: VerifyOptions,
        mut on_verified: F,
    ) -> Result<(StreamAnalysis, VmStats, AdaptiveMetrics), StreamLbcError>
    where
        F: FnMut(&Arena, &[ConstantInfo], &WellKnown, usize),
    {
        let mut bundle = Bundle::decode(bytes).map_err(StreamLbcError::Format)?;
        // Never execute untrusted `.lbc` bytecode — recompile inside the TCB from verified terms!
        bundle.code = recompile_trusted_bytecode(&bundle.arena, &mut bundle.decls);
        let (wk, meta) = WellKnown::resolve_with_meta(&bundle.arena, &bundle.decls);
        let sorry_name = bundle.arena.lookup_name_path("sorryAx");
        // Fresh bundle has fresh ExprId namespace -> O(1) generation-bump wipe of caches.
        scratch.vm_caches.clear();
        scratch.vm_stats = VmStats::default();
        scratch.adaptive = crate::adaptive::AdaptiveCtrl::new();
        let mut analysis = StreamAnalysis::new();
        analysis.reserve_decls(bundle.decls.len());

        let decls = &bundle.decls;
        verify_all_topological(
            &mut bundle.arena,
            decls,
            &meta,
            &bundle.code,
            &wk,
            scratch,
            opts,
            |arena, i| {
                analysis.observe_decl(arena, &decls[i], sorry_name);
                on_verified(arena, decls, &wk, i);
            },
        )
        .map_err(StreamLbcError::Kernel)?;
        Ok((analysis, scratch.vm_stats, scratch.adaptive.metrics))
    }

    /// Verify and analyze a serialized `.lbc` binary slice directly in memory (zero disk I/O),
    /// reusing an existing `KernelScratch` workspace to keep steady-state allocations at zero.
    pub fn verify_lbc_slice_with_scratch(
        bytes: &[u8],
        scratch: &mut KernelScratch,
        opts: VerifyOptions,
    ) -> Result<(StreamAnalysis, VmStats, AdaptiveMetrics), StreamLbcError> {
        Self::verify_lbc_slice_with_scratch_cb(bytes, scratch, opts, |_, _, _, _| {})
    }

    /// Verify and analyze a serialized `.lbc` binary slice directly in memory (zero disk I/O).
    pub fn verify_lbc_slice(
        bytes: &[u8],
        opts: VerifyOptions,
    ) -> Result<(StreamAnalysis, VmStats, AdaptiveMetrics), StreamLbcError> {
        let mut scratch = KernelScratch::new();
        Self::verify_lbc_slice_with_scratch(bytes, &mut scratch, opts)
    }
}

#[derive(Clone, Debug)]
pub enum StreamLbcError {
    Format(FormatError),
    Kernel(KernelError),
}
