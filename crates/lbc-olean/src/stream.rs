use crate::reader::{OLEAN_HEADER_SIZE, OLEAN_MAGIC, OleanError, OleanHeader, OleanReader};
use lbc_analyze::{CorpusIndex, PreApoptosisAnalyzer};
use lbc_isa::bytecode::CodeBuilder;
use lbc_isa::decl::ConstantHeader;
use lbc_isa::{
    Arena, AxiomVal, BigNat, BinderInfo, CM_KIND_AXIOM, CodeOffset, ConstId, ConstMetaTable,
    ConstantInfo, ConstructorVal, DefinitionSafety, DefinitionVal, ExprId, GenMap, InductiveVal,
    LevelId, LevelNode, NameId, NameNode, OpaqueVal, QuotKind, QuotVal, RecursorRule, RecursorVal,
    ReducibilityHints, TheoremVal,
};
use lbc_kernel::{
    AdaptiveMetrics, KernelError, KernelScratch, StreamAnalysis, VerifyOptions, finish_decl,
    verify_decl_in_scratch,
};
use lbc_vm::{CompileScratch, VmStats, WellKnown, WellKnownNames, compile_chunk};
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

const LEAN_MAX_CTOR_TAG: u8 = 243;
const LEAN_ARRAY_TAG: u8 = 246;
const LEAN_STRING_TAG: u8 = 249;
const LEAN_MPZ_TAG: u8 = 250;

#[derive(Debug)]
pub enum StreamError {
    Olean(OleanError),
    Kernel(KernelError),
    MissingImport { module: String, imported_by: PathBuf },
}

impl fmt::Display for StreamError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Olean(e) => write!(f, "{e}"),
            Self::Kernel(e) => write!(f, "{e}"),
            Self::MissingImport {
                module,
                imported_by,
            } => write!(
                f,
                "missing imported module `{module}` (imported by {})",
                imported_by.display()
            ),
        }
    }
}

impl std::error::Error for StreamError {}

impl From<OleanError> for StreamError {
    fn from(e: OleanError) -> Self {
        Self::Olean(e)
    }
}

impl From<KernelError> for StreamError {
    fn from(e: KernelError) -> Self {
        Self::Kernel(e)
    }
}

#[derive(Copy, Clone, Default, Debug)]
pub struct StreamSummary {
    pub modules_streamed: usize,
    pub private_parts_streamed: usize,
    pub decls_compiled: usize,
    pub decls_verified: usize,
    /// Proofs deferred while their referenced declarations are scheduled.
    pub proofs_deferred: usize,
    /// Kernel attempts interrupted by an unseen forward reference.
    pub forward_retries: usize,
    /// Persistent `PermArena` expression nodes surviving after apoptosis.
    pub expr_nodes: usize,
    /// Peak transient `ScratchArena` expression nodes across any single declaration.
    pub peak_scratch_exprs: usize,
    /// Total transient + proof-body expression nodes annihilated in O(1) by apoptosis.
    pub total_exprs_pruned: u64,
    pub code_words: usize,
    pub olean_bytes_processed: usize,
    pub vm_stats: VmStats,
    pub adaptive: AdaptiveMetrics,
}

/// Pre-apoptosis per-declaration observation event emitted while `ScratchArena`
/// theorem/opaque bodies are still live in `Arena`.
pub struct DeclProfileEvent<'a> {
    pub const_id: ConstId,
    pub decl: &'a ConstantInfo,
    pub vm_steps: u64,
    /// Subset of vm_steps executed with suspended arguments.
    pub lazy_steps: u64,
    /// Subset of lazy_steps that resumed ordinary evaluation.
    pub lazy_fallback_steps: u64,
    /// Kernel and VM normalization requests, including fast paths.
    pub whnf_calls: u64,
    pub bytecode_calls: u64,
    /// Raw table reads. A request may touch both tiers or use neither.
    pub cache_lookups: u64,
    /// Logical cache outcomes, including VM continuations.
    pub whnf_hits: u64,
    pub whnf_misses: u64,
    /// Scratch nodes across all attempts, including deferred proof decodes.
    pub scratch_exprs: u64,
    /// Kernel attempts, excluding scheduling passes that only decoded the body.
    pub attempts: u32,
    /// Verification only, excluding decoding, analysis, and the observer.
    pub verify_time: Duration,
    pub result: Result<(), &'a KernelError>,
}

// Retain counters only for interrupted declarations, never their scratch IDs.
// A dependency's work belongs to its own event, even during a nested retry.
#[derive(Default, Clone, Copy)]
struct DeclWork {
    vm_steps: u64,
    lazy_steps: u64,
    lazy_fallback_steps: u64,
    whnf_calls: u64,
    bytecode_calls: u64,
    cache_lookups: u64,
    whnf_hits: u64,
    whnf_misses: u64,
    scratch_exprs: u64,
    attempts: u32,
    verify_time: Duration,
}

impl DeclWork {
    fn event<'a>(
        self,
        const_id: ConstId,
        decl: &'a ConstantInfo,
        result: Result<(), &'a KernelError>,
    ) -> DeclProfileEvent<'a> {
        DeclProfileEvent {
            const_id,
            decl,
            vm_steps: self.vm_steps,
            lazy_steps: self.lazy_steps,
            lazy_fallback_steps: self.lazy_fallback_steps,
            whnf_calls: self.whnf_calls,
            bytecode_calls: self.bytecode_calls,
            cache_lookups: self.cache_lookups,
            whnf_hits: self.whnf_hits,
            whnf_misses: self.whnf_misses,
            scratch_exprs: self.scratch_exprs,
            attempts: self.attempts,
            verify_time: self.verify_time,
            result,
        }
    }
}

type ProfileObserver<'cb> = (&'cb mut dyn FnMut(&Arena, &WellKnown, DeclProfileEvent<'_>), bool);

#[derive(Copy, Clone, Debug)]
struct Region<'a> {
    base_addr: u64,
    data: &'a [u8],
}

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
struct ObjLoc {
    region: u16,
    off: u32,
}

impl ObjLoc {
    #[inline(always)]
    fn pack(self) -> u64 {
        ((self.region as u64) << 32) | (self.off as u64)
    }
}

#[derive(Copy, Clone, Debug)]
enum LeanVal {
    Scalar(usize),
    Obj(ObjLoc),
}

impl Default for LeanVal {
    fn default() -> Self {
        Self::Scalar(0)
    }
}

#[derive(Copy, Clone, Debug)]
struct ObjHeader {
    m_other: u8,
    m_tag: u8,
}

/// Zero-AST direct byte-slice view over a module's layered `.olean` + `.olean.server` + `.olean.private`
/// buffers in RAM. Never allocates `RawModule`, `RawExpr`, `RawLevel`, `RawName`, or `String`.
struct DirectView<'a> {
    regions: [Region<'a>; 3],
    region_count: usize,
}

impl<'a> DirectView<'a> {
    fn new(
        public: &'a [u8],
        server: Option<&'a [u8]>,
        private: Option<&'a [u8]>,
    ) -> Result<(Self, OleanHeader, Option<OleanHeader>), OleanError> {
        let empty = Region {
            base_addr: 0,
            data: &[],
        };
        let mut regions = [empty; 3];
        let pub_hdr = Self::parse_hdr(public)?;
        regions[0] = Region {
            base_addr: pub_hdr.base_addr,
            data: public,
        };
        let mut count = 1usize;
        if let Some(srv) = server {
            let sh = Self::parse_hdr(srv)?;
            regions[count] = Region {
                base_addr: sh.base_addr,
                data: srv,
            };
            count += 1;
        }
        let priv_hdr = if let Some(prv) = private {
            let ph = Self::parse_hdr(prv)?;
            regions[count] = Region {
                base_addr: ph.base_addr,
                data: prv,
            };
            count += 1;
            Some(ph)
        } else {
            None
        };
        Ok((
            Self {
                regions,
                region_count: count,
            },
            pub_hdr,
            priv_hdr,
        ))
    }

    #[inline]
    fn parse_hdr(data: &[u8]) -> Result<OleanHeader, OleanError> {
        if data.len() < OLEAN_HEADER_SIZE {
            return Err(OleanError::TooShort);
        }
        if &data[0..5] != OLEAN_MAGIC {
            return Err(OleanError::BadMagic);
        }
        if data[5] != 2 {
            return Err(OleanError::UnsupportedVersion(data[5]));
        }
        OleanReader::parse_header(data)
    }

    #[inline(always)]
    fn reg_bytes(&self, loc: ObjLoc) -> &'a [u8] {
        self.regions[loc.region as usize].data
    }

    #[inline(always)]
    fn u8_at(&self, loc: ObjLoc, delta: usize) -> Result<u8, OleanError> {
        self.reg_bytes(loc)
            .get(loc.off as usize + delta)
            .copied()
            .ok_or(OleanError::TooShort)
    }

    #[inline(always)]
    fn u32_at(&self, loc: ObjLoc, delta: usize) -> Result<u32, OleanError> {
        let off = loc.off as usize + delta;
        let s = self
            .reg_bytes(loc)
            .get(off..off + 4)
            .ok_or(OleanError::TooShort)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    #[inline(always)]
    fn i32_at(&self, loc: ObjLoc, delta: usize) -> Result<i32, OleanError> {
        let off = loc.off as usize + delta;
        let s = self
            .reg_bytes(loc)
            .get(off..off + 4)
            .ok_or(OleanError::TooShort)?;
        Ok(i32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    #[inline(always)]
    fn u64_at(&self, loc: ObjLoc, delta: usize) -> Result<u64, OleanError> {
        let off = loc.off as usize + delta;
        let s = self
            .reg_bytes(loc)
            .get(off..off + 8)
            .ok_or(OleanError::TooShort)?;
        Ok(u64::from_le_bytes(s.try_into().unwrap()))
    }

    #[inline(always)]
    fn ptr_to_loc(&self, raw: u64) -> Result<ObjLoc, OleanError> {
        for (idx, reg) in self.regions[..self.region_count].iter().enumerate() {
            if let Some(off_u64) = raw.checked_sub(reg.base_addr) {
                let off = off_u64 as usize;
                if off >= 0x58 && off + 8 <= reg.data.len() {
                    if (off & 7) != 0 {
                        return Err(OleanError::UnalignedOffset(off));
                    }
                    return Ok(ObjLoc {
                        region: idx as u16,
                        off: off as u32,
                    });
                }
            }
        }
        Err(OleanError::InvalidPointer(raw))
    }

    #[inline(always)]
    fn ptr_to_val(&self, raw: u64) -> Result<LeanVal, OleanError> {
        if (raw & 1) == 1 {
            return Ok(LeanVal::Scalar((raw >> 1) as usize));
        }
        Ok(LeanVal::Obj(self.ptr_to_loc(raw)?))
    }

    #[inline(always)]
    fn obj_header(&self, loc: ObjLoc) -> Result<ObjHeader, OleanError> {
        let off = loc.off as usize;
        let b = self
            .reg_bytes(loc)
            .get(off + 6..off + 8)
            .ok_or(OleanError::TooShort)?;
        Ok(ObjHeader {
            m_other: b[0],
            m_tag: b[1],
        })
    }

    #[inline(always)]
    fn expect_obj(&self, v: LeanVal, expected: &'static str) -> Result<(ObjLoc, ObjHeader), OleanError> {
        match v {
            LeanVal::Scalar(s) => Err(OleanError::UnexpectedScalar { expected, val: s }),
            LeanVal::Obj(loc) => Ok((loc, self.obj_header(loc)?)),
        }
    }

    #[inline(always)]
    fn ctor_obj(&self, loc: ObjLoc, idx: usize) -> Result<LeanVal, OleanError> {
        let raw = self.u64_at(loc, 8 + idx * 8)?;
        self.ptr_to_val(raw)
    }

    #[inline(always)]
    fn ctor_scalar_delta(num_objs: u8) -> usize {
        8 + (num_objs as usize) * 8
    }

    fn read_array_into(&self, v: LeanVal, out: &mut Vec<LeanVal>) -> Result<(), OleanError> {
        out.clear();
        let (loc, hdr) = self.expect_obj(v, "Array")?;
        if hdr.m_tag != LEAN_ARRAY_TAG {
            return Err(OleanError::UnexpectedTag {
                expected: "LeanArray",
                actual: hdr.m_tag,
                off: loc.off as usize,
            });
        }
        let size = self.u64_at(loc, 8)? as usize;
        out.reserve(size.min(65536));
        for i in 0..size {
            let raw = self.u64_at(loc, 24 + i * 8)?;
            out.push(self.ptr_to_val(raw)?);
        }
        Ok(())
    }

    fn read_list_into(&self, mut v: LeanVal, out: &mut Vec<LeanVal>) -> Result<(), OleanError> {
        out.clear();
        loop {
            match v {
                LeanVal::Scalar(0) => return Ok(()),
                LeanVal::Scalar(s) => {
                    return Err(OleanError::UnexpectedScalar {
                        expected: "List.nil",
                        val: s,
                    });
                }
                LeanVal::Obj(loc) => {
                    let hdr = self.obj_header(loc)?;
                    if hdr.m_tag != 1 || hdr.m_other != 2 {
                        return Err(OleanError::UnexpectedTag {
                            expected: "List.cons",
                            actual: hdr.m_tag,
                            off: loc.off as usize,
                        });
                    }
                    out.push(self.ctor_obj(loc, 0)?);
                    v = self.ctor_obj(loc, 1)?;
                }
            }
        }
    }

    /// Zero-copy `&'a str` view directly into the `.olean` buffer!
    #[inline]
    fn read_str_slice(&self, v: LeanVal) -> Result<&'a str, OleanError> {
        let (loc, hdr) = self.expect_obj(v, "String")?;
        if hdr.m_tag != LEAN_STRING_TAG {
            return Err(OleanError::UnexpectedTag {
                expected: "LeanString",
                actual: hdr.m_tag,
                off: loc.off as usize,
            });
        }
        let size = self.u64_at(loc, 8)? as usize;
        let byte_len = size.saturating_sub(1);
        let start = loc.off as usize + 32;
        let end = start.checked_add(byte_len).ok_or(OleanError::TooShort)?;
        let bytes = self
            .reg_bytes(loc)
            .get(start..end)
            .ok_or(OleanError::TooShort)?;
        std::str::from_utf8(bytes).map_err(|_| OleanError::InvalidUtf8(loc.off as usize))
    }

    fn read_nat(&self, v: LeanVal) -> Result<BigNat, OleanError> {
        match v {
            LeanVal::Scalar(s) => Ok(BigNat::from_u64(s as u64)),
            LeanVal::Obj(loc) => {
                let hdr = self.obj_header(loc)?;
                if hdr.m_tag != LEAN_MPZ_TAG {
                    return Err(OleanError::UnexpectedTag {
                        expected: "LeanMPZ",
                        actual: hdr.m_tag,
                        off: loc.off as usize,
                    });
                }
                let mp_size = self.i32_at(loc, 12)?;
                let limb_count = mp_size.unsigned_abs() as usize;
                let mp_d = self.u64_at(loc, 16)?;
                if limb_count == 0 {
                    return Ok(BigNat::ZERO);
                }
                let limbs_loc = self.ptr_to_loc(mp_d)?;
                let mut limbs = Vec::with_capacity(limb_count);
                for i in 0..limb_count {
                    limbs.push(self.u64_at(limbs_loc, i * 8)?);
                }
                Ok(BigNat::from_limbs(limbs))
            }
        }
    }

    #[inline]
    fn read_u32_nat(&self, v: LeanVal) -> Result<u32, OleanError> {
        match v {
            LeanVal::Scalar(s) => u32::try_from(s)
                .map_err(|_| OleanError::InvalidScalarField("u32 Nat overflow", 0)),
            other => {
                let n = self.read_nat(other)?;
                n.to_u64()
                    .and_then(|x| u32::try_from(x).ok())
                    .ok_or(OleanError::InvalidScalarField("u32 Nat overflow", 0))
            }
        }
    }

    fn read_hints(&self, v: LeanVal) -> Result<ReducibilityHints, OleanError> {
        match v {
            LeanVal::Scalar(0) => Ok(ReducibilityHints::Opaque),
            LeanVal::Scalar(1) => Ok(ReducibilityHints::Abbrev),
            LeanVal::Scalar(s) => Err(OleanError::UnexpectedScalar {
                expected: "ReducibilityHints",
                val: s,
            }),
            LeanVal::Obj(loc) => {
                let hdr = self.obj_header(loc)?;
                match hdr.m_tag {
                    0 => Ok(ReducibilityHints::Opaque),
                    1 => Ok(ReducibilityHints::Abbrev),
                    2 => {
                        let sdelta = Self::ctor_scalar_delta(hdr.m_other);
                        Ok(ReducibilityHints::Regular(self.u32_at(loc, sdelta)?))
                    }
                    t => Err(OleanError::UnexpectedTag {
                        expected: "ReducibilityHints",
                        actual: t,
                        off: loc.off as usize,
                    }),
                }
            }
        }
    }

    /// Extract the `ModuleData.imports` array element names directly without decoding constants.
    fn module_constants_and_imports(
        &self,
        root_ptr: u64,
        imports_out: &mut Vec<LeanVal>,
        consts_out: &mut Vec<LeanVal>,
    ) -> Result<(), OleanError> {
        let root_val = self.ptr_to_val(root_ptr)?;
        let (loc, hdr) = self.expect_obj(root_val, "ModuleData")?;
        if hdr.m_tag > LEAN_MAX_CTOR_TAG || hdr.m_other != 5 {
            return Err(OleanError::UnexpectedTag {
                expected: "ModuleData(5 objs)",
                actual: hdr.m_tag,
                off: loc.off as usize,
            });
        }
        self.read_array_into(self.ctor_obj(loc, 0)?, imports_out)?;
        self.read_array_into(self.ctor_obj(loc, 2)?, consts_out)?;
        Ok(())
    }
}

/// 100% streaming, zero-AST, zero-trace, in-memory Lean 4 bytecode compiler, analyzer, and proofchecker.
///
/// Streams `.olean` (+ `.olean.server` + `.olean.private`) byte buffers straight into `Arena`,
/// compiles definitions & recursor rules to call-by-name ZAM bytecode, computes live transitive
/// axiom/safety analysis, and verifies every declaration incrementally with instant fail-fast.
pub struct OleanStreamSession {
    pub arena: Arena,
    pub code: CodeBuilder,
    pub decls: Vec<ConstantInfo>,
    pub meta: ConstMetaTable,
    pub wk: WellKnown,
    pub wk_names: WellKnownNames,
    pub sorry_name: NameId,
    pub scratch: KernelScratch,
    pub analysis: StreamAnalysis,
    pub corpus: CorpusIndex,
    pub opts: VerifyOptions,
    pub verify_enabled: bool,
    pub analyze_enabled: bool,
    pub digest_enabled: bool,
    pub summary: StreamSummary,
    /// `ConstId`s belonging to the most recently ingested module (entry module after `stream_module_graph`).
    pub last_module_consts: Vec<ConstId>,
    /// Canonical `.olean` paths already ingested & verified in this session (enables O(1)
    /// cross-paper Mathlib/PaperLib deduplication in `stream_module_graph_incremental`).
    pub visited_modules: HashSet<PathBuf>,
    /// Per-module declaration `ConstId` lists for already-visited modules.
    pub module_consts: HashMap<PathBuf, Vec<ConstId>>,

    dummy_sort: ExprId,
    analyzer: PreApoptosisAnalyzer,
    // Persistent O(1)-lookup symbol table across streamed modules.
    name_to_const: GenMap<NameId, ConstId>,
    // Reusable O(1)-clear per-module & per-declaration decoding/compilation caches (ZERO realloc!).
    obj_name_cache: GenMap<u64, NameId>,
    obj_lvl_cache: GenMap<u64, LevelId>,
    obj_expr_cache: GenMap<u64, ExprId>,
    lp_pos: Vec<(NameId, u16)>,
    compile_scratch: CompileScratch,
    unresolved_const: Option<ConstId>,
    /// Persistent bitset of kernel-verified `ConstId`s across streamed modules.
    verified_bits: Vec<u64>,
    /// Per-`ConstId` DFS state (`0 = unvisited, 1 = visiting, 2 = verified`) for cycle detection.
    verify_state: Vec<u8>,
}

impl Default for OleanStreamSession {
    fn default() -> Self {
        Self::new(VerifyOptions::default())
    }
}

impl OleanStreamSession {
    pub fn new(opts: VerifyOptions) -> Self {
        let mut arena = Arena::new();
        let wk_names = WellKnownNames::intern(&mut arena);
        let sorry_name = arena.mk_name_path("sorryAx");
        let dummy_sort = arena.mk_sort(arena.lvl_zero());
        Self {
            arena,
            code: CodeBuilder::new(),
            decls: Vec::with_capacity(4096),
            meta: ConstMetaTable::with_capacity(4096),
            wk: WellKnown::default(),
            wk_names,
            sorry_name,
            scratch: KernelScratch::new(),
            analysis: StreamAnalysis::new(),
            corpus: CorpusIndex::new(),
            opts,
            verify_enabled: true,
            analyze_enabled: true,
            digest_enabled: false,
            summary: StreamSummary::default(),
            last_module_consts: Vec::new(),
            visited_modules: HashSet::with_capacity(4096),
            module_consts: HashMap::with_capacity(4096),
            dummy_sort,
            analyzer: PreApoptosisAnalyzer::new(),
            name_to_const: GenMap::with_capacity(8192),
            obj_name_cache: GenMap::with_capacity(4096),
            obj_lvl_cache: GenMap::with_capacity(512),
            obj_expr_cache: GenMap::with_capacity(2048),
            lp_pos: Vec::with_capacity(16),
            compile_scratch: CompileScratch::new(),
            unresolved_const: None,
            verified_bits: vec![0u64; 128],
            verify_state: Vec::with_capacity(4096),
        }
    }

    /// Stream a single module directly from in-memory `.olean` (+ optional `.olean.server` + `.olean.private`)
    /// byte slices: decodes straight into `Arena`, compiles bytecode, analyzes, and proofchecks immediately!
    ///
    /// Zero disk writes, zero intermediate `RawModule` AST, zero traces.
    pub fn ingest_olean_bytes(
        &mut self,
        public: &[u8],
        server: Option<&[u8]>,
        private: Option<&[u8]>,
    ) -> Result<usize, StreamError> {
        self.ingest_olean_bytes_inner(public, server, private, None)
    }

    fn ingest_olean_bytes_inner(
        &mut self,
        public: &[u8],
        server: Option<&[u8]>,
        private: Option<&[u8]>,
        mut observer: Option<ProfileObserver<'_>>,
    ) -> Result<usize, StreamError> {
        let (view, pub_hdr, priv_hdr) = DirectView::new(public, server, private)?;
        self.summary.modules_streamed += 1;
        self.summary.olean_bytes_processed +=
            public.len() + server.map_or(0, |s| s.len()) + private.map_or(0, |p| p.len());
        if private.is_some() {
            self.summary.private_parts_streamed += 1;
        }

        // O(1) clear per-module object-offset name cache (names don't depend on declaration level params!).
        self.obj_name_cache.clear();

        let mut pub_imports = Vec::new();
        let mut pub_consts = Vec::new();
        view.module_constants_and_imports(pub_hdr.root_ptr, &mut pub_imports, &mut pub_consts)?;

        let mut priv_imports = Vec::new();
        let mut priv_consts = Vec::new();
        if let Some(ph) = priv_hdr {
            view.module_constants_and_imports(ph.root_ptr, &mut priv_imports, &mut priv_consts)?;
        }

        // Pass 1 (pointer-level merge, ZERO Expr decoding):
        // Intern each constant's NameId, resolve `.olean.private` overrides on raw `ObjLoc`s,
        // and reserve dense `ConstId` slots so intra-module mutual references resolve in O(1).
        struct SlotEntry {
            ci_val: LeanVal,
            ci_tag: u8,
            name_id: NameId,
            const_id: ConstId,
            is_new: bool,
            seen_private: bool,
        }

        let mut batch: Vec<SlotEntry> = Vec::with_capacity(pub_consts.len() + priv_consts.len());
        let mut local_slot: GenMap<NameId, u32> =
            GenMap::with_capacity((pub_consts.len() + priv_consts.len() + 16) * 2);
        let mut new_count = 0usize;

        // Detect duplicates within each layer before publishing any slots.
        // A private body may refine a public stub exactly once.
        for (private, constants) in [(false, &pub_consts), (true, &priv_consts)] {
            for &cv in constants {
                let (ci_loc, ci_hdr) = view.expect_obj(cv, "ConstantInfo")?;
                let inner = view.ctor_obj(ci_loc, 0)?;
                let (vloc, _) = view.expect_obj(inner, "ConstantInfo.*Val")?;
                let cval_val = view.ctor_obj(vloc, 0)?;
                let (cv_loc, _) = view.expect_obj(cval_val, "ConstantVal")?;
                let nid = self.intern_name_direct(&view, view.ctor_obj(cv_loc, 0)?)?;

                if let Some(bidx) = local_slot.get(nid) {
                    let slot = &mut batch[bidx as usize];
                    if !private || slot.seen_private {
                        return Err(
                            OleanError::DuplicateDeclaration(self.arena.format_name(nid)).into(),
                        );
                    }
                    slot.seen_private = true;
                    // Def/Thm bodies replace public stubs. Opaque bodies only
                    // replace a public Axiom or Opaque.
                    if matches!(ci_hdr.m_tag, 1 | 2)
                        || (matches!(slot.ci_tag, 0 | 3) && ci_hdr.m_tag == 3)
                    {
                        slot.ci_val = cv;
                        slot.ci_tag = ci_hdr.m_tag;
                    }
                    continue;
                }
                let (cid, is_new) = match self.name_to_const.get(nid) {
                    Some(existing) => (existing, false),
                    None => {
                        let cid = ConstId((self.decls.len() + new_count) as u32);
                        new_count += 1;
                        (cid, true)
                    }
                };
                local_slot.insert(nid, batch.len() as u32);
                batch.push(SlotEntry {
                    ci_val: cv,
                    ci_tag: ci_hdr.m_tag,
                    name_id: nid,
                    const_id: cid,
                    is_new,
                    seen_private: private,
                });
            }
        }

        let dummy_sort = self.dummy_sort;
        let mut has_override = false;
        self.decls.reserve(new_count);
        for entry in &batch {
            if entry.is_new {
                self.name_to_const.insert(entry.name_id, entry.const_id);
                debug_assert_eq!(self.decls.len(), entry.const_id.0 as usize);
                self.decls.push(ConstantInfo::Axiom(AxiomVal {
                    header: ConstantHeader {
                        id: entry.const_id,
                        name: entry.name_id,
                        level_params: Vec::new(),
                        ty: dummy_sort,
                    },
                    is_unsafe: false,
                }));
                self.meta.set(entry.const_id, CM_KIND_AXIOM);
            } else {
                has_override = true;
            }
        }

        // Pass 2 (ZERO intermediate AST + Proof-Body Deferral):
        // Decode persistent interface (types, Def bodies, Rec rules) into `PermArena`,
        // compile bytecode inline via TCB compiler, pack 64-bit `ConstMeta` descriptors, and defer
        // `TheoremVal`/`OpaqueVal` proof bodies so they expand strictly into `ScratchArena`
        // during their own verification turn and undergo O(1) apoptosis immediately afterward!
        self.unresolved_const = None;
        let mut list_scratch = Vec::new();
        let mut deferred_bodies: Vec<Option<LeanVal>> = Vec::with_capacity(batch.len());
        for entry in &batch {
            let (ci, deferred_body) = self.decode_and_compile_const(
                &view,
                entry.ci_val,
                entry.name_id,
                entry.const_id,
                &mut list_scratch,
            )?;
            self.decls[entry.const_id.0 as usize] = ci;
            deferred_bodies.push(deferred_body);
            self.summary.decls_compiled += 1;
        }

        // 3-pass WellKnown + ConstMeta registration (Induct/Quot -> Ctor -> rest) so
        // HashMap-ordered `.olean` batches always resolve `Nat`/`String`/`Eq` before their
        // constructors and native Nat.* operations.
        for phase in 0..3u8 {
            for entry in &batch {
                let idx = entry.const_id.0 as usize;
                let d = &self.decls[idx];
                if phase == 0 && self.verify_enabled {
                    lbc_kernel::inductive::check_rec_slot(
                        &self.arena,
                        &self.decls,
                        &self.name_to_const,
                        d,
                    )?;
                }
                let matches_phase = match phase {
                    0 => matches!(d, ConstantInfo::Induct(_) | ConstantInfo::Quot(_)),
                    1 => matches!(d, ConstantInfo::Ctor(_)),
                    _ => !matches!(
                        d,
                        ConstantInfo::Induct(_) | ConstantInfo::Quot(_) | ConstantInfo::Ctor(_)
                    ),
                };
                if matches_phase {
                    let tag = self.wk.register_decl(&self.arena, &self.wk_names, d);
                    self.meta.set(entry.const_id, ConstMetaTable::pack_decl(d, tag));
                }
            }
        }

        // Strict verification mode: NEVER accept silently stubbed missing imports as axioms!
        if self.verify_enabled
            && let Some(missing) = self.unresolved_const.take() {
                return Err(StreamError::Kernel(KernelError::UnknownConst(missing)));
            }

        // If a cross-module override updated a previously seen ConstId, melt crystallized `perm_whnf`.
        if has_override {
            self.scratch.melt_perm_cache();
        }

        // Pass 3 (Demand-driven topological verification + Proof-Body Apoptosis):
        // Handles Lean's HashMap `.olean` ordering while strictly enforcing acyclicity
        // (self-references and dependency cycles fail fast with `ForwardOrSelfRef`).
        if self.analyze_enabled {
            self.analysis.reserve_decls(self.decls.len());
        }
        if self.digest_enabled {
            self.corpus.reserve_decls(self.decls.len());
        }
        let need_words = self.decls.len().div_ceil(64) + 1;
        if self.verified_bits.len() < need_words {
            self.verified_bits.resize(need_words, 0);
        }
        if self.verify_state.len() < self.decls.len() {
            self.verify_state.resize(self.decls.len(), 0);
        }
        // Reset state for any replaced/overridden entries in this batch.
        let mut batch_deferred: GenMap<ConstId, LeanVal> =
            GenMap::with_capacity((batch.len() + 16) * 2);
        for (entry, deferred_body) in batch.iter().zip(deferred_bodies) {
            let idx = entry.const_id.0 as usize;
            self.verify_state[idx] = 0;
            self.verified_bits[idx >> 6] &= !(1u64 << (idx & 63));
            if let Some(vp) = deferred_body {
                batch_deferred.insert(entry.const_id, vp);
            }
        }

        if !self.verify_enabled {
            if self.analyze_enabled || self.digest_enabled || observer.is_some() {
                for entry in &batch {
                    let idx = entry.const_id.0 as usize;
                    if let Some(val_ptr) = batch_deferred.get(entry.const_id) {
                        self.lp_pos.clear();
                        for (i, &lpn) in self.decls[idx].header().level_params.iter().enumerate() {
                            self.lp_pos.push((lpn, i as u16));
                        }
                        self.obj_lvl_cache.clear();
                        self.obj_expr_cache.clear();
                        let prev_scratch = self.arena.enter_scratch();
                        let body_eid = self.decode_expr_direct(&view, val_ptr)?;
                        match &mut self.decls[idx] {
                            ConstantInfo::Thm(v) => v.value = body_eid,
                            ConstantInfo::Opaque(v) => v.value = body_eid,
                            _ => {}
                        }
                        if self.analyze_enabled {
                            self.analysis.observe_decl(
                                &self.arena,
                                &self.decls[idx],
                                Some(self.sorry_name),
                            );
                        }
                        if self.digest_enabled {
                            self.analyzer.analyze_and_record(
                                &self.arena,
                                &self.wk,
                                &mut self.corpus,
                                &self.decls[idx],
                            );
                        }
                        if let Some((cb, _)) = observer.as_mut() {
                            cb(
                                &self.arena,
                                &self.wk,
                                DeclWork {
                                    scratch_exprs: self.arena.scratch_exprs.len() as u64,
                                    ..Default::default()
                                }
                                .event(
                                    entry.const_id,
                                    &self.decls[idx],
                                    Ok(()),
                                ),
                            );
                        }
                        match &mut self.decls[idx] {
                            ConstantInfo::Thm(v) => v.value = dummy_sort,
                            ConstantInfo::Opaque(v) => v.value = dummy_sort,
                            _ => {}
                        }
                        self.arena.set_scratch_mode(prev_scratch);
                        let pruned = self.arena.apoptosis();
                        self.scratch.adaptive.metrics.exprs_pruned += pruned as u64;
                    } else {
                        if self.analyze_enabled {
                            self.analysis.observe_decl(
                                &self.arena,
                                &self.decls[idx],
                                Some(self.sorry_name),
                            );
                        }
                        if self.digest_enabled {
                            self.analyzer.analyze_and_record(
                                &self.arena,
                                &self.wk,
                                &mut self.corpus,
                                &self.decls[idx],
                            );
                        }
                        if let Some((cb, _)) = observer.as_mut() {
                            cb(
                                &self.arena,
                                &self.wk,
                                DeclWork {
                                    scratch_exprs: self.arena.scratch_exprs.len() as u64,
                                    ..Default::default()
                                }
                                .event(
                                    entry.const_id,
                                    &self.decls[idx],
                                    Ok(()),
                                ),
                            );
                        }
                    }
                }
            }
        } else {
            // Order batch by declaration phase (Induct -> Ctor -> Rec -> Axiom/Quot -> Def -> Opaque/Thm)
            // to minimize demand-driven DFS retries while strictly checking every dependency.
            let mut order: Vec<usize> = batch.iter().map(|e| e.const_id.0 as usize).collect();
            order.sort_by_key(|&idx| match &self.decls[idx] {
                ConstantInfo::Axiom(_) => 0u8,
                ConstantInfo::Induct(_) => 1,
                ConstantInfo::Ctor(_) => 2,
                ConstantInfo::Rec(_) => 3,
                ConstantInfo::Quot(_) => 4,
                ConstantInfo::Def(_) => 5,
                ConstantInfo::Opaque(_) => 6,
                ConstantInfo::Thm(_) => 7,
            });

            let mut stack: Vec<usize> = Vec::with_capacity(64);
            let mut pending = Vec::new();
            let mut interrupted = HashMap::<usize, DeclWork>::new();
            for root_idx in order {
                if self.verify_state[root_idx] == 2 {
                    continue;
                }
                stack.push(root_idx);
                while let Some(&idx) = stack.last() {
                    if self.verify_state[idx] == 2 {
                        stack.pop();
                        continue;
                    }
                    let first_visit = self.verify_state[idx] == 0;
                    self.verify_state[idx] = 1;
                    let cid = ConstId(idx as u32);

                    let prev_scratch = if let Some(val_ptr) = batch_deferred.get(cid) {
                        self.lp_pos.clear();
                        for (i, &lpn) in self.decls[idx].header().level_params.iter().enumerate() {
                            self.lp_pos.push((lpn, i as u16));
                        }
                        self.obj_lvl_cache.clear();
                        self.obj_expr_cache.clear();
                        self.unresolved_const = None;
                        let ps = self.arena.enter_scratch();
                        let body_eid = match self.decode_expr_direct(&view, val_ptr) {
                            Ok(eid) => eid,
                            Err(e) => {
                                self.arena.set_scratch_mode(ps);
                                finish_decl(&mut self.arena, &mut self.scratch);
                                return Err(e.into());
                            }
                        };
                        if let Some(missing) = self.unresolved_const.take() {
                            self.arena.set_scratch_mode(ps);
                            finish_decl(&mut self.arena, &mut self.scratch);
                            return Err(StreamError::Kernel(KernelError::UnknownConst(missing)));
                        }
                        match &mut self.decls[idx] {
                            ConstantInfo::Thm(v) => v.value = body_eid,
                            ConstantInfo::Opaque(v) => v.value = body_eid,
                            _ => {}
                        }
                        Some(ps)
                    } else {
                        None
                    };

                    if first_visit {
                        self.scratch.collect_pending_refs(
                            &self.arena,
                            &self.decls[idx],
                            &self.verify_state,
                            &mut pending,
                        );
                        if !pending.is_empty() {
                            // Siblings remain unseen until popped. Never retain a scratch
                            // proof while verifying another declaration.
                            stack.extend(pending.drain(..).rev());
                            if let Some(ps) = prev_scratch {
                                self.summary.proofs_deferred += 1;
                                if observer.is_some() {
                                    interrupted.entry(idx).or_default().scratch_exprs +=
                                        self.arena.scratch_exprs.len() as u64;
                                }
                                self.release_body(idx, ps);
                                finish_decl(&mut self.arena, &mut self.scratch);
                            }
                            continue;
                        }
                    }

                    let before = self.scratch.vm_stats;
                    let start = observer.as_ref().map(|_| Instant::now());
                    let vres = verify_decl_in_scratch(
                        &mut self.arena,
                        &self.decls,
                        &self.meta,
                        &self.code.words,
                        &self.wk,
                        &mut self.scratch,
                        Some(&self.verified_bits),
                        idx,
                        self.opts,
                    );
                    let work = start.map(|t| {
                        let elapsed = t.elapsed();
                        let mut work = interrupted.remove(&idx).unwrap_or_default();
                        let after = self.scratch.vm_stats;
                        // finish_decl drains the current cache window.
                        let caches = &self.scratch.vm_caches;
                        work.vm_steps += after.steps() - before.steps();
                        work.lazy_steps += after.lazy_steps - before.lazy_steps;
                        work.lazy_fallback_steps +=
                            after.lazy_fallback_steps - before.lazy_fallback_steps;
                        work.whnf_calls += after.whnf_calls - before.whnf_calls;
                        work.bytecode_calls += after.bytecode_calls - before.bytecode_calls;
                        work.cache_lookups += caches.win_lookups;
                        work.whnf_hits += caches.win_perm_hits + caches.win_scratch_hits;
                        work.whnf_misses += caches.win_misses;
                        work.scratch_exprs += self.arena.scratch_exprs.len() as u64;
                        work.attempts += 1;
                        work.verify_time += elapsed;
                        work
                    });

                    match vres {
                        Ok(()) => {
                            self.verify_state[idx] = 2;
                            self.verified_bits[idx >> 6] |= 1u64 << (idx & 63);
                            self.summary.decls_verified += 1;
                            if self.analyze_enabled {
                                self.analysis.observe_decl(
                                    &self.arena,
                                    &self.decls[idx],
                                    Some(self.sorry_name),
                                );
                            }
                            if self.digest_enabled {
                                self.analyzer.analyze_and_record(
                                    &self.arena,
                                    &self.wk,
                                    &mut self.corpus,
                                    &self.decls[idx],
                                );
                            }
                            if let (Some((cb, _)), Some(work)) = (observer.as_mut(), work) {
                                cb(
                                    &self.arena,
                                    &self.wk,
                                    work.event(cid, &self.decls[idx], Ok(())),
                                );
                            }
                            if let Some(ps) = prev_scratch {
                                self.release_body(idx, ps);
                            }
                            finish_decl(&mut self.arena, &mut self.scratch);
                            stack.pop();
                        }
                        Err(e) => {
                            let is_retryable_forward = match &e {
                                KernelError::ForwardOrSelfRef { target, .. } => {
                                    let tidx = target.0 as usize;
                                    tidx < self.decls.len() && self.verify_state[tidx] == 0
                                }
                                _ => false,
                            };
                            let mut swallow_err = false;
                            if let (Some((cb, cont)), Some(work)) = (observer.as_mut(), work) {
                                if is_retryable_forward {
                                    interrupted.insert(idx, work);
                                } else {
                                    cb(
                                        &self.arena,
                                        &self.wk,
                                        work.event(cid, &self.decls[idx], Err(&e)),
                                    );
                                    swallow_err = *cont;
                                }
                            }
                            if let Some(ps) = prev_scratch {
                                self.release_body(idx, ps);
                            }
                            finish_decl(&mut self.arena, &mut self.scratch);
                            if swallow_err {
                                self.verify_state[idx] = 2;
                                self.verified_bits[idx >> 6] |= 1u64 << (idx & 63);
                                stack.pop();
                            } else {
                                match e {
                                    KernelError::ForwardOrSelfRef { target, .. } => {
                                        let tidx = target.0 as usize;
                                        if tidx < self.decls.len() && self.verify_state[tidx] == 0 {
                                            self.summary.forward_retries += 1;
                                            stack.push(tidx);
                                        } else {
                                            return Err(StreamError::Kernel(
                                                KernelError::ForwardOrSelfRef { decl: cid, target },
                                            ));
                                        }
                                    }
                                    other => return Err(other.into()),
                                }
                            }
                        }
                    }
                }
            }
        }

        self.summary.expr_nodes = self.arena.exprs.len();
        self.summary.peak_scratch_exprs = self.arena.peak_scratch_exprs;
        self.summary.total_exprs_pruned = self.arena.total_exprs_pruned;
        self.summary.code_words = self.code.words.len();
        self.summary.vm_stats = self.scratch.vm_stats;
        self.summary.adaptive = self.scratch.adaptive.metrics;
        self.last_module_consts = batch.iter().map(|e| e.const_id).collect();
        Ok(batch.len())
    }

    /// Resolve a dotted Lean constant name (e.g. `"Init.Data.Nat.add_comm"`) to its streamed `ConstId`.
    pub fn const_id_by_name(&self, dotted: &str) -> Option<ConstId> {
        let nid = self.arena.lookup_name_path(dotted)?;
        self.name_to_const.get(nid)
    }

    /// Borrow the streamed persistent environment components together for offline
    /// discovery, TCB rewrite certification (`certify_rewrite`), and structural lifting.
    pub fn env_parts_mut(
        &mut self,
    ) -> (
        &mut Arena,
        &[ConstantInfo],
        &ConstMetaTable,
        &[u32],
        &WellKnown,
        &mut KernelScratch,
    ) {
        (
            &mut self.arena,
            &self.decls,
            &self.meta,
            &self.code.words,
            &self.wk,
            &mut self.scratch,
        )
    }

    /// Streams an `.olean` and all its transitive imports, **reusing** `self.visited_modules`
    /// across calls so a shared `Init + Mathlib + PaperLib` spine is verified **once** and every
    /// subsequent paper/module verifies only its incremental delta in milliseconds.
    pub fn stream_module_graph_incremental(
        &mut self,
        entry_olean: &Path,
        search_paths: &[PathBuf],
    ) -> Result<StreamSummary, StreamError> {
        let mut visited = core::mem::take(&mut self.visited_modules);
        let mut visiting: HashSet<PathBuf> = HashSet::new();
        let res = self.stream_dfs(entry_olean, search_paths, &mut visited, &mut visiting, None);
        self.visited_modules = visited;
        res?;
        let canon = std::fs::canonicalize(entry_olean).unwrap_or_else(|_| entry_olean.to_path_buf());
        if let Some(cids) = self.module_consts.get(&canon) {
            self.last_module_consts = cids.clone();
        }
        Ok(self.summary)
    }

    /// Incremental variant of [`Self::stream_module_graph_profile`] that reuses `self.visited_modules`
    /// across multiple entry `.olean`s in a corpus run.
    pub fn stream_module_graph_incremental_profile<F>(
        &mut self,
        entry_olean: &Path,
        search_paths: &[PathBuf],
        continue_on_error: bool,
        mut on_decl: F,
    ) -> Result<StreamSummary, StreamError>
    where
        F: FnMut(&Arena, &WellKnown, DeclProfileEvent<'_>),
    {
        let mut visited = core::mem::take(&mut self.visited_modules);
        let mut visiting: HashSet<PathBuf> = HashSet::new();
        let res = self.stream_dfs(
            entry_olean,
            search_paths,
            &mut visited,
            &mut visiting,
            Some((&mut on_decl, continue_on_error)),
        );
        self.visited_modules = visited;
        res?;
        let canon = std::fs::canonicalize(entry_olean).unwrap_or_else(|_| entry_olean.to_path_buf());
        if let Some(cids) = self.module_consts.get(&canon) {
            self.last_module_consts = cids.clone();
        }
        Ok(self.summary)
    }

    /// Streams an `.olean` and all its transitive imports in topological dependency order,
    /// reading each module's bytes into RAM, compiling → analyzing → proofchecking immediately,
    /// and releasing raw `.olean` bytes before advancing to the next module.
    pub fn stream_module_graph(
        &mut self,
        entry_olean: &Path,
        search_paths: &[PathBuf],
    ) -> Result<StreamSummary, StreamError> {
        let mut visited: HashSet<PathBuf> = HashSet::new();
        let mut visiting: HashSet<PathBuf> = HashSet::new();
        self.stream_dfs(entry_olean, search_paths, &mut visited, &mut visiting, None)?;
        Ok(self.summary)
    }

    /// Streams an `.olean` module graph invoking `on_decl` right before per-declaration
    /// apoptosis wipes `ScratchArena`. When `continue_on_error` is true, kernel verification
    /// errors on individual declarations are delivered to `on_decl` without aborting the stream.
    pub fn stream_module_graph_profile<F>(
        &mut self,
        entry_olean: &Path,
        search_paths: &[PathBuf],
        continue_on_error: bool,
        mut on_decl: F,
    ) -> Result<StreamSummary, StreamError>
    where
        F: FnMut(&Arena, &WellKnown, DeclProfileEvent<'_>),
    {
        let mut visited: HashSet<PathBuf> = HashSet::new();
        let mut visiting: HashSet<PathBuf> = HashSet::new();
        self.stream_dfs(
            entry_olean,
            search_paths,
            &mut visited,
            &mut visiting,
            Some((&mut on_decl, continue_on_error)),
        )?;
        Ok(self.summary)
    }

    fn stream_dfs(
        &mut self,
        path: &Path,
        search_paths: &[PathBuf],
        visited: &mut HashSet<PathBuf>,
        visiting: &mut HashSet<PathBuf>,
        mut observer: Option<ProfileObserver<'_>>,
    ) -> Result<(), StreamError> {
        let canon = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
        if visited.contains(&canon) || visiting.contains(&canon) {
            return Ok(());
        }
        visiting.insert(canon.clone());

        // Read ONLY the import names first (or read module bytes into RAM, recurse on imports,
        // then ingest — wait: reading import headers first avoids holding parent bytes across DFS!).
        let pub_bytes = crate::mmap::read_file(&canon)
            .map_err(|e| OleanError::Io(format!("{}: {e}", canon.display())))?;
        let srv_path = PathBuf::from(format!("{}.server", canon.display()));
        let priv_path = PathBuf::from(format!("{}.private", canon.display()));
        let srv_bytes = if srv_path.exists() {
            Some(
                crate::mmap::read_file(&srv_path)
                    .map_err(|e| OleanError::Io(format!("{}: {e}", srv_path.display())))?,
            )
        } else {
            None
        };
        let priv_bytes = if priv_path.exists() {
            Some(
                crate::mmap::read_file(&priv_path)
                    .map_err(|e| OleanError::Io(format!("{}: {e}", priv_path.display())))?,
            )
        } else {
            None
        };

        // Extract direct import module paths before recursing.
        let mut import_paths: Vec<PathBuf> = Vec::new();
        {
            let (view, pub_hdr, priv_hdr) =
                DirectView::new(&pub_bytes, srv_bytes.as_deref(), priv_bytes.as_deref())?;
            let mut imps = Vec::new();
            let mut dummy_consts = Vec::new();
            view.module_constants_and_imports(pub_hdr.root_ptr, &mut imps, &mut dummy_consts)?;
            for iv in &imps {
                let (iloc, _) = view.expect_obj(*iv, "Import")?;
                let mod_name = self.format_name_direct(&view, view.ctor_obj(iloc, 0)?)?;
                if let Some(p) = resolve_mod(search_paths, &mod_name) {
                    import_paths.push(p);
                } else if self.verify_enabled && !mod_name.is_empty() {
                    return Err(StreamError::MissingImport {
                        module: mod_name,
                        imported_by: canon,
                    });
                }
            }
            if let Some(ph) = priv_hdr {
                view.module_constants_and_imports(ph.root_ptr, &mut imps, &mut dummy_consts)?;
                for iv in &imps {
                    let (iloc, _) = view.expect_obj(*iv, "Import")?;
                    let mod_name = self.format_name_direct(&view, view.ctor_obj(iloc, 0)?)?;
                    if let Some(p) = resolve_mod(search_paths, &mod_name) {
                        import_paths.push(p);
                    } else if self.verify_enabled && !mod_name.is_empty() {
                        return Err(StreamError::MissingImport {
                            module: mod_name,
                            imported_by: canon,
                        });
                    }
                }
            }
        }

        // Recurse on dependencies first so every dependency is already compiled & verified!
        for dep in import_paths {
            let sub_obs = observer
                .as_mut()
                .map(|(cb, cont)| (&mut **cb as &mut dyn FnMut(&Arena, &WellKnown, DeclProfileEvent<'_>), *cont));
            self.stream_dfs(&dep, search_paths, visited, visiting, sub_obs)?;
        }

        // Now ingest this module directly from RAM -> Arena -> bytecode -> analyze -> proofcheck,
        // then drop `pub_bytes`/`srv_bytes`/`priv_bytes` immediately on return!
        self.ingest_olean_bytes_inner(
            &pub_bytes,
            srv_bytes.as_deref(),
            priv_bytes.as_deref(),
            observer,
        )?;
        self.module_consts
            .insert(canon.clone(), self.last_module_consts.clone());
        visiting.remove(&canon);
        visited.insert(canon);
        Ok(())
    }

    fn format_name_direct(&self, view: &DirectView<'_>, mut v: LeanVal) -> Result<String, OleanError> {
        let mut segs: Vec<&str> = Vec::new();
        loop {
            match v {
                LeanVal::Scalar(0) => break,
                LeanVal::Scalar(_) => break,
                LeanVal::Obj(loc) => {
                    let hdr = view.obj_header(loc)?;
                    if hdr.m_tag == 1 {
                        let s = view.read_str_slice(view.ctor_obj(loc, 1)?)?;
                        segs.push(s);
                        v = view.ctor_obj(loc, 0)?;
                    } else {
                        break;
                    }
                }
            }
        }
        segs.reverse();
        Ok(segs.join("."))
    }

    fn intern_name_direct(&mut self, view: &DirectView<'_>, v: LeanVal) -> Result<NameId, OleanError> {
        match v {
            LeanVal::Scalar(0) => Ok(NameId(0)),
            LeanVal::Scalar(s) => Err(OleanError::UnexpectedScalar {
                expected: "Name.anonymous",
                val: s,
            }),
            LeanVal::Obj(loc) => {
                let key = loc.pack();
                if let Some(nid) = self.obj_name_cache.get(key) {
                    return Ok(nid);
                }
                let hdr = view.obj_header(loc)?;
                let nid = match hdr.m_tag {
                    1 => {
                        let parent = self.intern_name_direct(view, view.ctor_obj(loc, 0)?)?;
                        let s = view.read_str_slice(view.ctor_obj(loc, 1)?)?;
                        self.arena.mk_name_str(parent, s)
                    }
                    2 => {
                        let parent = self.intern_name_direct(view, view.ctor_obj(loc, 0)?)?;
                        let n = view.read_nat(view.ctor_obj(loc, 1)?)?;
                        if let Some(u) = n.to_u64() {
                            self.arena.intern_name(NameNode::Num { parent, n: u })
                        } else {
                            let bid = self.arena.intern_bignat(n);
                            self.arena.intern_name(NameNode::BigNum { parent, n: bid })
                        }
                    }
                    t => {
                        return Err(OleanError::UnexpectedTag {
                            expected: "Name",
                            actual: t,
                            off: loc.off as usize,
                        });
                    }
                };
                self.obj_name_cache.insert(key, nid);
                Ok(nid)
            }
        }
    }

    #[inline]
    fn release_body(&mut self, idx: usize, prev_scratch: bool) {
        match &mut self.decls[idx] {
            ConstantInfo::Thm(v) => v.value = self.dummy_sort,
            ConstantInfo::Opaque(v) => v.value = self.dummy_sort,
            _ => {}
        }
        self.arena.set_scratch_mode(prev_scratch);
    }

    fn resolve_const_id(&mut self, nid: NameId) -> ConstId {
        if let Some(cid) = self.name_to_const.get(nid) {
            return cid;
        }
        let cid = ConstId(self.decls.len() as u32);
        if self.unresolved_const.is_none() {
            self.unresolved_const = Some(cid);
        }
        self.name_to_const.insert(nid, cid);
        self.decls.push(ConstantInfo::Axiom(AxiomVal {
            header: ConstantHeader {
                id: cid,
                name: nid,
                level_params: Vec::new(),
                ty: self.dummy_sort,
            },
            is_unsafe: false,
        }));
        self.meta.set(cid, CM_KIND_AXIOM);
        cid
    }

    fn decode_level_direct(&mut self, view: &DirectView<'_>, v: LeanVal) -> Result<LevelId, OleanError> {
        match v {
            LeanVal::Scalar(0) => Ok(LevelId(0)),
            LeanVal::Scalar(s) => Err(OleanError::UnexpectedScalar {
                expected: "Level.zero",
                val: s,
            }),
            LeanVal::Obj(loc) => {
                let key = loc.pack();
                if let Some(lid) = self.obj_lvl_cache.get(key) {
                    return Ok(lid);
                }
                let hdr = view.obj_header(loc)?;
                let lid = match hdr.m_tag {
                    0 => LevelId(0),
                    1 => {
                        let u = self.decode_level_direct(view, view.ctor_obj(loc, 0)?)?;
                        self.arena.lvl_succ(u)
                    }
                    2 => {
                        let u = self.decode_level_direct(view, view.ctor_obj(loc, 0)?)?;
                        let v = self.decode_level_direct(view, view.ctor_obj(loc, 1)?)?;
                        // Preserve the serialized level tree for Lean's offset-sensitive normalization.
                        self.arena.intern_level(LevelNode::Max(u, v))
                    }
                    3 => {
                        let u = self.decode_level_direct(view, view.ctor_obj(loc, 0)?)?;
                        let v = self.decode_level_direct(view, view.ctor_obj(loc, 1)?)?;
                        self.arena.intern_level(LevelNode::IMax(u, v))
                    }
                    4 | 5 => {
                        let nid = self.intern_name_direct(view, view.ctor_obj(loc, 0)?)?;
                        if let Some(&(_, pos)) = self.lp_pos.iter().find(|&&(n, _)| n == nid) {
                            self.arena.lvl_param(pos)
                        } else {
                            self.arena.intern_level(LevelNode::ParamName(nid))
                        }
                    }
                    t => {
                        return Err(OleanError::UnexpectedTag {
                            expected: "Level",
                            actual: t,
                            off: loc.off as usize,
                        });
                    }
                };
                self.obj_lvl_cache.insert(key, lid);
                Ok(lid)
            }
        }
    }

    fn decode_expr_direct(&mut self, view: &DirectView<'_>, v: LeanVal) -> Result<ExprId, OleanError> {
        let (loc, hdr) = view.expect_obj(v, "Expr")?;
        let key = loc.pack();
        if let Some(eid) = self.obj_expr_cache.get(key) {
            return Ok(eid);
        }
        let eid = match hdr.m_tag {
            0 => {
                let idx = view.read_u32_nat(view.ctor_obj(loc, 0)?)?;
                self.arena.mk_bvar(idx)
            }
            1 | 2 => {
                let nid = self.intern_name_direct(view, view.ctor_obj(loc, 0)?)?;
                self.arena.mk_fvar(nid.0)
            }
            3 => {
                let u = self.decode_level_direct(view, view.ctor_obj(loc, 0)?)?;
                self.arena.mk_sort(u)
            }
            4 => {
                let nid = self.intern_name_direct(view, view.ctor_obj(loc, 0)?)?;
                let cid = self.resolve_const_id(nid);
                let mut lv_vals = Vec::new();
                view.read_list_into(view.ctor_obj(loc, 1)?, &mut lv_vals)?;
                let mut ls = Vec::with_capacity(lv_vals.len());
                for lv in lv_vals {
                    ls.push(self.decode_level_direct(view, lv)?);
                }
                self.arena.mk_const(cid, &ls)
            }
            5 => {
                let f = self.decode_expr_direct(view, view.ctor_obj(loc, 0)?)?;
                let a = self.decode_expr_direct(view, view.ctor_obj(loc, 1)?)?;
                self.arena.mk_app(f, a)
            }
            6 => {
                let name = self.intern_name_direct(view, view.ctor_obj(loc, 0)?)?;
                let ty = self.decode_expr_direct(view, view.ctor_obj(loc, 1)?)?;
                let body = self.decode_expr_direct(view, view.ctor_obj(loc, 2)?)?;
                let sdelta = DirectView::ctor_scalar_delta(hdr.m_other);
                let bi = BinderInfo::from_u8(view.u8_at(loc, sdelta + 8)?);
                self.arena.mk_lam(name, ty, body, bi)
            }
            7 => {
                let name = self.intern_name_direct(view, view.ctor_obj(loc, 0)?)?;
                let ty = self.decode_expr_direct(view, view.ctor_obj(loc, 1)?)?;
                let body = self.decode_expr_direct(view, view.ctor_obj(loc, 2)?)?;
                let sdelta = DirectView::ctor_scalar_delta(hdr.m_other);
                let bi = BinderInfo::from_u8(view.u8_at(loc, sdelta + 8)?);
                self.arena.mk_pi(name, ty, body, bi)
            }
            8 => {
                let name = self.intern_name_direct(view, view.ctor_obj(loc, 0)?)?;
                let ty = self.decode_expr_direct(view, view.ctor_obj(loc, 1)?)?;
                let val = self.decode_expr_direct(view, view.ctor_obj(loc, 2)?)?;
                let body = self.decode_expr_direct(view, view.ctor_obj(loc, 3)?)?;
                let sdelta = DirectView::ctor_scalar_delta(hdr.m_other);
                let nondep = view.u8_at(loc, sdelta + 8)? != 0;
                self.arena.mk_let(name, ty, val, body, nondep)
            }
            9 => {
                let (lloc, lhdr) = view.expect_obj(view.ctor_obj(loc, 0)?, "Literal")?;
                match lhdr.m_tag {
                    0 => {
                        let n = view.read_nat(view.ctor_obj(lloc, 0)?)?;
                        self.arena.mk_lit_nat(n)
                    }
                    1 => {
                        let s = view.read_str_slice(view.ctor_obj(lloc, 0)?)?;
                        let sid = self.arena.intern_str(s);
                        self.arena.mk_lit_str(sid)
                    }
                    t => {
                        return Err(OleanError::UnexpectedTag {
                            expected: "Literal",
                            actual: t,
                            off: lloc.off as usize,
                        });
                    }
                }
            }
            10 => {
                // MData: transparent wrapper, unwrap immediately!
                let inner = self.decode_expr_direct(view, view.ctor_obj(loc, 1)?)?;
                self.obj_expr_cache.insert(key, inner);
                return Ok(inner);
            }
            11 => {
                let tn = self.intern_name_direct(view, view.ctor_obj(loc, 0)?)?;
                let cid = self.resolve_const_id(tn);
                let idx = view.read_u32_nat(view.ctor_obj(loc, 1)?)?;
                let se = self.decode_expr_direct(view, view.ctor_obj(loc, 2)?)?;
                self.arena.mk_proj(cid, idx, se)
            }
            t => {
                return Err(OleanError::UnexpectedTag {
                    expected: "Expr",
                    actual: t,
                    off: loc.off as usize,
                });
            }
        };
        self.obj_expr_cache.insert(key, eid);
        Ok(eid)
    }

    fn decode_and_compile_const(
        &mut self,
        view: &DirectView<'_>,
        ci_val: LeanVal,
        name_id: NameId,
        const_id: ConstId,
        list_scratch: &mut Vec<LeanVal>,
    ) -> Result<(ConstantInfo, Option<LeanVal>), OleanError> {
        let (loc, hdr) = view.expect_obj(ci_val, "ConstantInfo")?;
        let inner = view.ctor_obj(loc, 0)?;
        let (vloc, vhdr) = view.expect_obj(inner, "ConstantInfo.*Val")?;
        let sdelta = DirectView::ctor_scalar_delta(vhdr.m_other);

        // Decode ConstantVal { name, levelParams, type }
        let (cv_loc, _) = view.expect_obj(view.ctor_obj(vloc, 0)?, "ConstantVal")?;
        view.read_list_into(view.ctor_obj(cv_loc, 1)?, list_scratch)?;
        self.lp_pos.clear();
        let mut level_params = Vec::with_capacity(list_scratch.len());
        for (i, &lv) in list_scratch.iter().enumerate() {
            let lpn = self.intern_name_direct(view, lv)?;
            level_params.push(lpn);
            self.lp_pos.push((lpn, i as u16));
        }

        // O(1) generation-bump clear for per-declaration level & expr caches!
        self.obj_lvl_cache.clear();
        self.obj_expr_cache.clear();

        let ty = self.decode_expr_direct(view, view.ctor_obj(cv_loc, 2)?)?;
        let header = ConstantHeader {
            id: const_id,
            name: name_id,
            level_params,
            ty,
        };

        let mut deferred_body = None;
        let ci = match hdr.m_tag {
            0 => ConstantInfo::Axiom(AxiomVal {
                header,
                is_unsafe: view.u8_at(vloc, sdelta)? != 0,
            }),
            1 => {
                let value = self.decode_expr_direct(view, view.ctor_obj(vloc, 1)?)?;
                let hints = view.read_hints(view.ctor_obj(vloc, 2)?)?;
                let sb = view.u8_at(vloc, sdelta)?;
                let safety = DefinitionSafety::from_u8(sb)
                    .ok_or(OleanError::InvalidScalarField("DefinitionSafety", sb))?;
                let code = self.compile_chunk_reuse(value);
                ConstantInfo::Def(DefinitionVal {
                    header,
                    value,
                    code,
                    hints,
                    safety,
                })
            }
            2 => {
                // Proof-body apoptosis: defer decoding proof body to ScratchArena in Pass 3!
                deferred_body = Some(view.ctor_obj(vloc, 1)?);
                ConstantInfo::Thm(TheoremVal {
                    header,
                    value: self.dummy_sort,
                })
            }
            3 => {
                // Opaque body is never unfolded in CIC -> defer to ScratchArena in Pass 3!
                deferred_body = Some(view.ctor_obj(vloc, 1)?);
                let is_unsafe = view.u8_at(vloc, sdelta)? != 0;
                ConstantInfo::Opaque(OpaqueVal {
                    header,
                    value: self.dummy_sort,
                    is_unsafe,
                })
            }
            4 => {
                let kb = view.u8_at(vloc, sdelta)?;
                let kind =
                    QuotKind::from_u8(kb).ok_or(OleanError::InvalidScalarField("QuotKind", kb))?;
                ConstantInfo::Quot(QuotVal { header, kind })
            }
            5 => {
                let num_params = view.read_u32_nat(view.ctor_obj(vloc, 1)?)?;
                let num_indices = view.read_u32_nat(view.ctor_obj(vloc, 2)?)?;
                view.read_list_into(view.ctor_obj(vloc, 3)?, list_scratch)?;
                let mut all = Vec::with_capacity(list_scratch.len());
                for &nv in list_scratch.iter() {
                    let n = self.intern_name_direct(view, nv)?;
                    all.push(self.resolve_const_id(n));
                }
                view.read_list_into(view.ctor_obj(vloc, 4)?, list_scratch)?;
                let mut ctors = Vec::with_capacity(list_scratch.len());
                for &nv in list_scratch.iter() {
                    let n = self.intern_name_direct(view, nv)?;
                    ctors.push(self.resolve_const_id(n));
                }
                let num_nested = view.read_u32_nat(view.ctor_obj(vloc, 5)?)?;
                let is_rec = view.u8_at(vloc, sdelta)? != 0;
                let is_unsafe = view.u8_at(vloc, sdelta + 1)? != 0;
                let is_reflexive = view.u8_at(vloc, sdelta + 2)? != 0;
                ConstantInfo::Induct(InductiveVal {
                    header,
                    num_params,
                    num_indices,
                    all,
                    ctors,
                    num_nested,
                    is_rec,
                    is_unsafe,
                    is_reflexive,
                })
            }
            6 => {
                let ind_n = self.intern_name_direct(view, view.ctor_obj(vloc, 1)?)?;
                let induct = self.resolve_const_id(ind_n);
                let cidx = view.read_u32_nat(view.ctor_obj(vloc, 2)?)?;
                let num_params = view.read_u32_nat(view.ctor_obj(vloc, 3)?)?;
                let num_fields = view.read_u32_nat(view.ctor_obj(vloc, 4)?)?;
                let is_unsafe = view.u8_at(vloc, sdelta)? != 0;
                ConstantInfo::Ctor(ConstructorVal {
                    header,
                    induct,
                    cidx,
                    num_params,
                    num_fields,
                    is_unsafe,
                })
            }
            7 => {
                view.read_list_into(view.ctor_obj(vloc, 1)?, list_scratch)?;
                let mut all = Vec::with_capacity(list_scratch.len());
                for &nv in list_scratch.iter() {
                    let n = self.intern_name_direct(view, nv)?;
                    all.push(self.resolve_const_id(n));
                }
                let num_params = view.read_u32_nat(view.ctor_obj(vloc, 2)?)?;
                let num_indices = view.read_u32_nat(view.ctor_obj(vloc, 3)?)?;
                let num_motives = view.read_u32_nat(view.ctor_obj(vloc, 4)?)?;
                let num_minors = view.read_u32_nat(view.ctor_obj(vloc, 5)?)?;
                let mut rule_vals = Vec::new();
                view.read_list_into(view.ctor_obj(vloc, 6)?, &mut rule_vals)?;
                let mut rules = Vec::with_capacity(rule_vals.len());
                for rv in rule_vals {
                    let (rloc, _) = view.expect_obj(rv, "RecursorRule")?;
                    let cn = self.intern_name_direct(view, view.ctor_obj(rloc, 0)?)?;
                    let ctor = self.resolve_const_id(cn);
                    let nfields = view.read_u32_nat(view.ctor_obj(rloc, 1)?)?;
                    let rhs = self.decode_expr_direct(view, view.ctor_obj(rloc, 2)?)?;
                    let rhs_code = self.compile_chunk_reuse(rhs);
                    rules.push(RecursorRule {
                        ctor,
                        nfields,
                        rhs,
                        rhs_code,
                    });
                }
                let k = view.u8_at(vloc, sdelta)? != 0;
                let is_unsafe = view.u8_at(vloc, sdelta + 1)? != 0;
                ConstantInfo::Rec(RecursorVal {
                    header,
                    all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules,
                    k,
                    is_unsafe,
                })
            }
            t => {
                return Err(OleanError::UnexpectedTag {
                    expected: "ConstantInfo",
                    actual: t,
                    off: loc.off as usize,
                });
            }
        };
        Ok((ci, deferred_body))
    }

    /// Zero-allocation reusable call-by-name TCB bytecode compiler for a single expression chunk.
    #[inline]
    fn compile_chunk_reuse(&mut self, root: ExprId) -> CodeOffset {
        compile_chunk(&self.arena, root, &mut self.code, &mut self.compile_scratch)
    }
}

fn resolve_mod(search_paths: &[PathBuf], mod_name: &str) -> Option<PathBuf> {
    let mut rel = PathBuf::new();
    for seg in mod_name.split('.') {
        rel.push(seg);
    }
    rel.set_extension("olean");
    for root in search_paths {
        let cand = root.join(&rel);
        if cand.exists() {
            return Some(cand);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::loader::default_lean_search_paths;

    #[test]
    fn streaming_in_memory_compile_analyze_verify_prelude() {
        let handle = std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn(|| {
                let paths = default_lean_search_paths();
                let Some(prelude) = paths
                    .iter()
                    .map(|p| p.join("Init/Prelude.olean"))
                    .find(|p| p.exists())
                else {
                    return;
                };
                let mut sess = OleanStreamSession::new(VerifyOptions::default());
                let summary = sess
                    .stream_module_graph(&prelude, &paths)
                    .expect("stream Init/Prelude");
                assert_eq!(summary.modules_streamed, 1);
                assert_eq!(summary.decls_compiled, summary.decls_verified);
                assert!(summary.decls_verified >= 2000);
                assert!(sess.analysis.theorems > 100);
                assert!(sess.analysis.defs > 500);
                assert_eq!(sess.analysis.sorry_tainted_decls, 0);
            })
            .unwrap();
        handle.join().unwrap();
    }

    #[test]
    fn symbolic_nat_offsets_from_prelude() {
        let paths = default_lean_search_paths();
        let Some(prelude) = paths
            .iter()
            .map(|p| p.join("Init/Prelude.olean"))
            .find(|p| p.exists())
        else {
            return;
        };
        std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn(move || {
                let mut sess = OleanStreamSession::default();
                sess.stream_module_graph(&prelude, &paths).unwrap();
                let mut scratch = KernelScratch::new();
                let mut tc = lbc_kernel::TypeChecker::new(
                    &mut sess.arena,
                    &sess.decls,
                    &sess.meta,
                    &sess.code.words,
                    &sess.wk,
                    &mut scratch,
                    sess.opts,
                );
                let nat = tc.arena.mk_const(tc.wk.nat.unwrap(), &[]);
                let add = tc.arena.mk_const(tc.wk.nat_add.unwrap(), &[]);
                let x = tc.push_local(nat, None);
                let mut plus = |a, n| {
                    let f = tc.arena.mk_app(add, a);
                    let k = tc.arena.mk_lit_nat(BigNat::from_u64(n));
                    tc.arena.mk_app(f, k)
                };
                // The symbolic equality in SwissTable's resize budget proof.
                let inner = plus(x, 8);
                let nested = plus(inner, 4115);
                let flat = plus(x, 4123);
                let extra = plus(x, 4124);
                assert!(tc.is_def_eq(nested, flat).unwrap());
                assert!(!tc.is_def_eq(extra, nested).unwrap());

                // Nat.add reduces on its second argument. Commutativity needs a proof.
                let eight = tc.arena.mk_lit_nat(BigNat::from_u64(8));
                let left = tc.arena.mk_app(add, eight);
                let swapped = tc.arena.mk_app(left, x);
                assert!(!tc.is_def_eq(inner, swapped).unwrap());
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn olean_pre_apoptosis_digest_sees_live_theorem_proof_bodies() {
        let handle = std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn(|| {
                let paths = default_lean_search_paths();
                let Some(prelude) = paths
                    .iter()
                    .map(|p| p.join("Init/Prelude.olean"))
                    .find(|p| p.exists())
                else {
                    return;
                };
                let mut sess = OleanStreamSession::new(VerifyOptions::default());
                sess.digest_enabled = true;
                sess.stream_module_graph(&prelude, &paths)
                    .expect("stream Init/Prelude with digest_enabled");

                // Apoptosis must have wiped ScratchArena cleanly after the last declaration.
                assert_eq!(sess.arena.scratch_exprs.len(), 0);

                let mut total_thms = 0usize;
                let mut rich_thms = 0usize;
                for &cid in &sess.last_module_consts {
                    if matches!(sess.decls[cid.0 as usize], ConstantInfo::Thm(_)) {
                        total_thms += 1;
                        let d = sess.corpus.get(cid).expect("digest missing for theorem");
                        if d.dag_nodes > 1 && !d.proof_deps.is_empty() {
                            rich_thms += 1;
                        }
                    }
                }
                assert!(
                    total_thms > 100,
                    "expected >100 theorems in Init/Prelude, got {total_thms}"
                );
                assert!(
                    rich_thms * 10 >= total_thms * 9,
                    "expected >=90% of theorems to have dag_nodes > 1 and non-empty proof_deps \
                     (analyzer may have run after dummy_sort reset or apoptosis): {rich_thms}/{total_thms}"
                );
            })
            .unwrap();
        handle.join().unwrap();
    }

    // Decoding the live Init graph needs the same debug stack as the
    // other toolchain-backed integration tests in this module.
    fn with_lean_stack(check: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn(check)
            .unwrap()
            .join()
            .unwrap();
    }

    fn with_prelude(check: impl FnOnce(&mut OleanStreamSession) + Send + 'static) {
        let paths = default_lean_search_paths();
        let Some(prelude) = paths
            .iter()
            .map(|p| p.join("Init/Prelude.olean"))
            .find(|p| p.exists())
        else {
            return;
        };
        with_lean_stack(move || {
            let mut sess = OleanStreamSession::default();
            sess.stream_module_graph(&prelude, &paths).unwrap();
            check(&mut sess);
        });
    }

    #[test]
    fn case_comparison_respects_branch_selection_and_shared_fuel() {
        with_prelude(|sess| {
            let and = sess.const_id_by_name("Bool.and").unwrap();
            let or = sess.const_id_by_name("Bool.or").unwrap();
            let bool_ty = sess.const_id_by_name("Bool").unwrap();
            let yes = sess.const_id_by_name("Bool.true").unwrap();
            let no = sess.const_id_by_name("Bool.false").unwrap();
            let id = sess.const_id_by_name("id").unwrap();
            let a = &mut sess.arena;
            let one = a.lvl_succ(a.lvl_zero());
            let bool_ty = a.mk_const(bool_ty, &[]);
            let yes = a.mk_const(yes, &[]);
            let no = a.mk_const(no, &[]);
            let id = a.mk_const(id, &[one]);
            let alias = a.mk_app(id, bool_ty);
            let wrapped_no = a.mk_app(alias, no);
            let slow_yes = (0..400).fold(yes, |e, _| a.mk_app(alias, e));

            for compiled in [true, false] {
                if !compiled {
                    for op in [and, or] {
                        let decl = &mut sess.decls[op.0 as usize];
                        let ConstantInfo::Def(def) = decl else {
                            panic!("expected definition")
                        };
                        def.code = CodeOffset::NONE;
                        sess.meta
                            .set(op, ConstMetaTable::pack_decl(decl, sess.wk.tag_for(op)));
                    }
                }
                for (op, discard, select) in [(and, no, yes), (or, yes, no)] {
                    let op = a.mk_const(op, &[]);
                    let skip = a.mk_app(op, discard);
                    let left = a.mk_app(skip, slow_yes);
                    let right = a.mk_app(skip, no);
                    let nested_l = a.mk_app(op, left);
                    let nested_r = a.mk_app(op, right);
                    let outer_l = a.mk_app(nested_l, no);
                    let outer_r = a.mk_app(nested_r, slow_yes);
                    let take = a.mk_app(op, select);
                    let taken_l = a.mk_app(take, slow_yes);
                    let taken_r = a.mk_app(take, no);
                    let shared = a.mk_app(op, slow_yes);
                    let same_l = a.mk_app(shared, no);
                    let same_r = a.mk_app(shared, wrapped_no);

                    let mut compare = |t, s, fuel_per_decl| {
                        let mut scratch = KernelScratch::new();
                        let mut tc = lbc_kernel::TypeChecker::new(
                            a,
                            &sess.decls,
                            &sess.meta,
                            &sess.code.words,
                            &sess.wk,
                            &mut scratch,
                            VerifyOptions {
                                fuel_per_decl,
                                ..sess.opts
                            },
                        );
                        tc.is_def_eq(t, s)
                    };
                    // The discarded argument alone would exhaust this budget.
                    assert!(matches!(
                        compare(slow_yes, no, 512),
                        Err(KernelError::Vm {
                            err: lbc_vm::VmError::OutOfFuel,
                            ..
                        })
                    ));
                    assert_eq!(compare(left, right, 512), Ok(true));
                    assert_eq!(compare(outer_r, outer_l, 512), Ok(true));
                    // The probe must leave enough fuel to compare by congruence.
                    assert_eq!(compare(same_l, same_r, 512), Ok(true));
                    assert_eq!(compare(same_l, same_r, 100), Ok(true));
                    assert!(matches!(
                        compare(taken_l, taken_r, 512),
                        Err(KernelError::Vm {
                            err: lbc_vm::VmError::OutOfFuel,
                            ..
                        })
                    ));
                    assert_eq!(compare(taken_l, taken_r, 100_000), Ok(false));
                }
            }
        });
    }

    #[test]
    fn suspended_projection_keeps_the_chosen_field_at_the_requested_transparency() {
        with_prelude(|sess| {
            let prod_id = sess.const_id_by_name("Prod").unwrap();
            let ctor = sess.const_id_by_name("Prod.mk").unwrap();
            let id = sess.const_id_by_name("id").unwrap();
            let a = &mut sess.arena;
            let zero = a.lvl_zero();
            let one = a.lvl_succ(zero);
            let nat = a.mk_const(sess.wk.nat.unwrap(), &[]);
            let add = a.mk_const(sess.wk.nat_add.unwrap(), &[]);
            let five = a.mk_lit_nat(BigNat::from_u64(5));
            let ten = a.mk_lit_nat(BigNat::from_u64(10));
            let sum = [five, five].into_iter().fold(add, |f, x| a.mk_app(f, x));
            let prod = a.mk_const(prod_id, &[zero, zero]);
            let ty = [nat, nat].into_iter().fold(prod, |f, x| a.mk_app(f, x));
            let mk = a.mk_const(ctor, &[zero, zero]);
            let pair = [nat, nat, sum, five]
                .into_iter()
                .fold(mk, |f, x| a.mk_app(f, x));
            let id = a.mk_const(id, &[one]);
            let closed = [ty, pair].into_iter().fold(id, |f, x| a.mk_app(f, x));
            let fst = a.mk_proj(prod_id, 0, closed);
            let snd = a.mk_proj(prod_id, 1, closed);
            let empty = lbc_vm::CertifiedRewriteTable::new();
            for lazy in [true, false] {
                let mut caches = lbc_vm::VmCaches::new();
                let mut vm = lbc_vm::Vm::new(
                    &sess.decls,
                    &sess.meta,
                    &sess.code.words,
                    &sess.wk,
                    &mut caches,
                    lbc_vm::VmConfig { fuel: 1000 },
                );
                // An installed rewrite table always uses the ordinary VM.
                if !lazy {
                    vm.rewrites = Some(&empty);
                }
                assert_eq!(vm.whnf_core(a, fst), Ok(sum));
                assert_eq!(vm.whnf(a, fst), Ok(ten));
                assert_eq!(vm.whnf(a, snd), Ok(five));
                assert_eq!(vm.stats.lazy_steps > 0, lazy);
            }
            let mut caches = lbc_vm::VmCaches::new();
            let mut vm = lbc_vm::Vm::new(
                &sess.decls,
                &sess.meta,
                &sess.code.words,
                &sess.wk,
                &mut caches,
                lbc_vm::VmConfig { fuel: 2 },
            );
            assert_eq!(vm.whnf(a, fst), Err(lbc_vm::VmError::OutOfFuel));
            assert_eq!(vm.fuel, 0);
            assert!(vm.caches.probe_whnf_cache(a, fst, true).is_none());
        });
    }

    #[test]
    fn suspended_recursor_preserves_extra_arguments_and_exact_cache_prefix() {
        with_prelude(|sess| {
            let fst_id = sess.const_id_by_name("Prod.fst").unwrap();
            let ctor = sess.const_id_by_name("Prod.mk").unwrap();
            let rec_id = sess.const_id_by_name("Nat.rec").unwrap();
            let a = &mut sess.arena;
            let u = a.lvl_zero();
            let v = a.lvl_succ(u);
            let nat = a.mk_const(sess.wk.nat.unwrap(), &[]);
            let add = a.mk_const(sess.wk.nat_add.unwrap(), &[]);
            let rec = a.mk_const(rec_id, &[v]);
            let fst = a.mk_const(fst_id, &[u, u]);
            let mk = a.mk_const(ctor, &[u, u]);
            let n = a.mk_name_path("n");
            let bi = BinderInfo::Default;
            let var = a.mk_bvar(0);
            let outer = a.mk_bvar(1);
            let zero = a.mk_lit_nat(BigNat::ZERO);
            let fun_ty = a.mk_pi(n, nat, nat, bi);
            let motive = a.mk_lam(n, nat, nat, bi);
            let keep_index = a.mk_lam(n, nat, outer, bi);
            let step = a.mk_lam(n, nat, keep_index, bi);
            let empty = lbc_vm::CertifiedRewriteTable::new();
            for lazy in [true, false] {
                let mut caches = lbc_vm::VmCaches::new();
                let mut vm = lbc_vm::Vm::new(
                    &sess.decls,
                    &sess.meta,
                    &sess.code.words,
                    &sess.wk,
                    &mut caches,
                    lbc_vm::VmConfig { fuel: 100_000 },
                );
                if !lazy {
                    vm.rewrites = Some(&empty);
                }
                for first in [7, 9] {
                    let base = a.mk_lit_nat(BigNat::from_u64(first));
                    let body = [motive, base, step, var]
                        .into_iter()
                        .fold(rec, |f, x| a.mk_app(f, x));
                    let fun = a.mk_lam(n, nat, body, bi);
                    let pair = [fun_ty, nat, fun, zero]
                        .into_iter()
                        .fold(mk, |f, x| a.mk_app(f, x));
                    let prefix = [fun_ty, nat, pair]
                        .into_iter()
                        .fold(fst, |f, x| a.mk_app(f, x));
                    for i in 0..6 {
                        let index = a.mk_lit_nat(BigNat::from_u64(i));
                        let alias = a.mk_let(n, nat, index, var, false);
                        let call = a.mk_app(prefix, alias);
                        let sum = [call, zero].into_iter().fold(add, |f, x| a.mk_app(f, x));
                        let expected = if i == 0 {
                            base
                        } else {
                            a.mk_lit_nat(BigNat::from_u64(i - 1))
                        };
                        assert_eq!(vm.whnf(a, sum), Ok(expected));
                        if lazy {
                            let normalized = a.mk_app(prefix, index);
                            assert_eq!(
                                vm.caches.probe_whnf_cache(a, normalized, true),
                                Some(expected)
                            );
                            assert_eq!(vm.whnf_core(a, normalized), Ok(normalized));
                        }
                    }
                }
                assert_eq!(vm.stats.lazy_steps > 0, lazy);
            }
        });
    }

    #[test]
    fn recursor_cache_uses_the_normalized_index_and_the_exact_branches() {
        with_prelude(|sess| {
            let rec_id = sess.const_id_by_name("Nat.rec").unwrap();
            let a = &mut sess.arena;
            let zero = a.lvl_zero();
            let one = a.lvl_succ(zero);
            let nat = a.mk_const(sess.wk.nat.unwrap(), &[]);
            let n = a.mk_name_path("n");
            let rec = a.mk_const(rec_id, &[one]);
            let motive = a.mk_lam(n, nat, nat, BinderInfo::Default);
            let var = a.mk_bvar(0);
            let ih = a.mk_lam(n, nat, var, BinderInfo::Default);
            let step = a.mk_lam(n, nat, ih, BinderInfo::Default);
            let z = a.mk_lit_nat(BigNat::ZERO);
            let alias = a.mk_let(n, nat, z, var, false);
            let seven = a.mk_lit_nat(BigNat::from_u64(7));
            let eight = a.mk_lit_nat(BigNat::from_u64(8));
            let mut caches = lbc_vm::VmCaches::new();
            let mut vm = lbc_vm::Vm::new(
                &sess.decls,
                &sess.meta,
                &sess.code.words,
                &sess.wk,
                &mut caches,
                lbc_vm::VmConfig { fuel: 1000 },
            );
            for (base, index, reductions) in [(seven, alias, 1), (seven, z, 1), (eight, alias, 2)] {
                let call = [motive, base, step, index]
                    .into_iter()
                    .fold(rec, |f, x| a.mk_app(f, x));
                assert_eq!(vm.whnf(a, call), Ok(base));
                assert_eq!(vm.stats.rec_reductions, reductions);
            }
        });
    }

    #[test]
    fn nested_arithmetic_keeps_only_the_result_until_an_operand_is_reused() {
        with_prelude(|sess| {
            let a = &mut sess.arena;
            let add = a.mk_const(sess.wk.nat_add.unwrap(), &[]);
            let big = BigNat::ONE.shl_usize(130);
            let x = a.mk_lit_nat(big.clone());
            let one = a.mk_lit_nat(BigNat::ONE);
            let f = a.mk_app(add, x);
            let inner = a.mk_app(f, one);
            let plus = a.mk_app(add, inner);
            let start = a.big_nats.len();
            let mut caches = lbc_vm::VmCaches::new();
            let mut vm = lbc_vm::Vm::new(
                &sess.decls,
                &sess.meta,
                &sess.code.words,
                &sess.wk,
                &mut caches,
                lbc_vm::VmConfig { fuel: 1000 },
            );
            for (arg, retained) in [(2, 1), (3, 3), (4, 4)] {
                let literal = a.mk_lit_nat(BigNat::from_u64(arg));
                let sum = a.mk_app(plus, literal);
                let result = vm.whnf(a, sum).unwrap();
                assert_eq!(a.big_nats.len(), start + retained);
                assert_eq!(result, a.mk_lit_nat(big.add(&BigNat::from_u64(arg + 1))));
            }
        });
    }

    #[test]
    fn nested_large_operands_reuse_numbers_but_top_level_results_are_literals() {
        with_prelude(|sess| {
            let a = &mut sess.arena;
            let add = a.mk_const(sess.wk.nat_add.unwrap(), &[]);
            let big = BigNat::ONE.shl_usize(4096);
            let x = a.mk_lit_nat(big.clone());
            let one = a.mk_lit_nat(BigNat::ONE);
            let f = a.mk_app(add, x);
            let inner = a.mk_app(f, one);
            let plus = a.mk_app(add, inner);
            let start = a.big_nats.len();
            let mut caches = lbc_vm::VmCaches::new();
            let mut vm = lbc_vm::Vm::new(
                &sess.decls,
                &sess.meta,
                &sess.code.words,
                &sess.wk,
                &mut caches,
                lbc_vm::VmConfig { fuel: 1000 },
            );
            for arg in 2..=4 {
                let literal = a.mk_lit_nat(BigNat::from_u64(arg));
                let sum = a.mk_app(plus, literal);
                let result = vm.whnf(a, sum).unwrap();
                assert_eq!(result, a.mk_lit_nat(big.add(&BigNat::from_u64(arg + 1))));
            }
            assert_eq!(a.big_nats.len(), start + 3);
            assert_eq!(vm.stats.nat_fast_ops, 4);
            assert_eq!(vm.whnf_core(a, inner).unwrap(), inner);
            let result = vm.whnf(a, inner).unwrap();
            assert_eq!(result, a.mk_lit_nat(big.succ()));
            assert_eq!(a.big_nats.len(), start + 4);
        });
    }

    #[test]
    fn profile_accounts_for_forward_retries_once_and_retains_no_live_proofs() {
        let paths = default_lean_search_paths();
        let Some(prelude) = paths
            .iter()
            .map(|p| p.join("Init/Prelude.olean"))
            .find(|p| p.exists())
        else {
            return;
        };
        with_lean_stack(move || {
            let mut sess = OleanStreamSession::default();
            let mut ids = HashSet::new();
            let mut totals = DeclWork::default();
            let summary = sess
                .stream_module_graph_profile(&prelude, &paths, false, |a, _, ev| {
                    ev.result.unwrap();
                    assert!(ids.insert(ev.const_id));
                    assert!(ev.scratch_exprs >= a.scratch_exprs.len() as u64);
                    assert!(ev.cache_lookups >= ev.whnf_hits + ev.whnf_misses);
                    totals.scratch_exprs += ev.scratch_exprs;
                    totals.vm_steps += ev.vm_steps;
                    assert!(ev.lazy_steps <= ev.vm_steps);
                    totals.lazy_steps += ev.lazy_steps;
                    assert!(ev.lazy_fallback_steps <= ev.lazy_steps);
                    totals.lazy_fallback_steps += ev.lazy_fallback_steps;
                    totals.whnf_calls += ev.whnf_calls;
                    totals.bytecode_calls += ev.bytecode_calls;
                    totals.cache_lookups += ev.cache_lookups;
                    totals.whnf_misses += ev.whnf_misses;
                    totals.whnf_hits += ev.whnf_hits;
                    totals.attempts += ev.attempts;
                })
                .unwrap();
            assert_eq!(ids.len(), summary.decls_verified);
            assert!(summary.proofs_deferred > 0);
            assert_eq!(
                totals.attempts as usize,
                summary.decls_verified + summary.forward_retries
            );
            assert_eq!(totals.scratch_exprs, summary.total_exprs_pruned);
            assert_eq!(totals.vm_steps, summary.vm_stats.steps());
            assert_eq!(totals.lazy_steps, summary.vm_stats.lazy_steps);
            assert_eq!(totals.lazy_fallback_steps, summary.vm_stats.lazy_fallback_steps);
            assert_eq!(totals.whnf_calls, summary.vm_stats.whnf_calls);
            assert_eq!(totals.bytecode_calls, summary.vm_stats.bytecode_calls);
            assert_ne!(totals.whnf_calls, totals.bytecode_calls);
            assert_eq!(totals.cache_lookups, summary.adaptive.cache_lookups);
            assert_eq!(totals.whnf_misses, summary.adaptive.whnf_misses);
            assert_eq!(
                totals.whnf_hits,
                summary.adaptive.perm_whnf_hits + summary.adaptive.scratch_whnf_hits
            );
            assert!(sess.arena.scratch_exprs.is_empty());
        });
    }

    #[test]
    fn private_opaque_upgrades_public_axiom_stub_without_taint() {
        with_lean_stack(check_private_opaque);
    }

    fn check_private_opaque() {
        let paths = default_lean_search_paths();
        let Some(defs) = paths
            .iter()
            .map(|p| p.join("Init/Data/String/Defs.olean"))
            .find(|p| p.exists())
        else {
            return;
        };
        let mut sess = OleanStreamSession::new(VerifyOptions::default());
        sess.verify_enabled = false;
        sess.analyze_enabled = false;
        sess.digest_enabled = true;
        sess.stream_module_graph(&defs, &paths)
            .expect("stream Init/Data/String/Defs");

        let cid = sess
            .const_id_by_name("String.Internal.append")
            .expect("String.Internal.append must exist in Init.Data.String.Defs");
        assert!(
            matches!(sess.decls[cid.0 as usize], ConstantInfo::Opaque(_)),
            "expected .olean.private to upgrade public Axiom stub to Opaque, got {:?}",
            sess.decls[cid.0 as usize]
        );
        let d = sess
            .corpus
            .get(cid)
            .expect("digest missing for String.Internal.append");
        assert!(
            !d.taint.uses_custom_axiom(),
            "String.Internal.append must not be tainted as a custom axiom"
        );
    }

    #[test]
    fn incremental_corpus_session_skips_already_verified_spine() {
        let paths = default_lean_search_paths();
        let Some(prelude) = paths
            .iter()
            .map(|p| p.join("Init/Prelude.olean"))
            .find(|p| p.exists())
        else {
            return;
        };
        with_lean_stack(move || {
            let mut sess = OleanStreamSession::new(VerifyOptions::default());
            sess.digest_enabled = true;
            let s1 = sess
                .stream_module_graph_incremental(&prelude, &paths)
                .expect("first incremental stream");
            assert!(s1.modules_streamed >= 1 && s1.decls_verified > 100);
            let first_consts = sess.last_module_consts.len();

            // Second call on the same entry must skip 100% of already-verified modules in O(1).
            let s2 = sess
                .stream_module_graph_incremental(&prelude, &paths)
                .expect("second incremental stream");
            assert_eq!(s2.modules_streamed, s1.modules_streamed);
            assert_eq!(s2.decls_verified, s1.decls_verified);
            assert_eq!(sess.last_module_consts.len(), first_consts);
        });
    }

    #[test]
    fn missing_import_fails_fast_with_exact_module_name() {
        let paths = default_lean_search_paths();
        let Some(core_mod) = paths
            .iter()
            .map(|p| p.join("Init/Core.olean"))
            .find(|p| p.exists())
        else {
            return;
        };
        let mut sess = OleanStreamSession::new(VerifyOptions::default());
        sess.verify_enabled = true;
        let err = sess
            .stream_module_graph_incremental(&core_mod, &[])
            .expect_err("expected MissingImport when search_paths is empty");
        match err {
            StreamError::MissingImport { module, .. } => {
                assert!(
                    module.starts_with("Init."),
                    "expected missing Init.* import, got `{module}`"
                );
            }
            other => panic!("expected MissingImport(Init.*), got {other:?}"),
        }
        assert_eq!(sess.summary.modules_streamed, 0);
    }
}
