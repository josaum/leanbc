use lbc_isa::{BigNat, BinderInfo, DefinitionSafety, QuotKind, ReducibilityHints};
use std::collections::HashMap;
use std::fmt;

pub const OLEAN_MAGIC: &[u8; 5] = b"olean";
pub const OLEAN_HEADER_SIZE: usize = 96;

const LEAN_MAX_CTOR_TAG: u8 = 243;
const LEAN_ARRAY_TAG: u8 = 246;
const LEAN_STRING_TAG: u8 = 249;
const LEAN_MPZ_TAG: u8 = 250;

#[derive(Debug, Clone)]
pub enum OleanError {
    TooShort,
    BadMagic,
    UnsupportedVersion(u8),
    InvalidPointer(u64),
    UnalignedOffset(usize),
    UnexpectedTag { expected: &'static str, actual: u8, off: usize },
    UnexpectedScalar { expected: &'static str, val: usize },
    InvalidUtf8(usize),
    InvalidScalarField(&'static str, u8),
    DuplicateDeclaration(String),
    Io(String),
}

impl fmt::Display for OleanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooShort => write!(f, "truncated .olean file"),
            Self::BadMagic => write!(f, "invalid .olean magic"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported .olean format version {v}"),
            Self::InvalidPointer(p) => write!(f, "out-of-bounds .olean pointer 0x{p:016x}"),
            Self::UnalignedOffset(o) => write!(f, "unaligned .olean object offset 0x{o:x}"),
            Self::UnexpectedTag { expected, actual, off } => {
                write!(f, "expected {expected}, got tag {actual} at offset 0x{off:x}")
            }
            Self::UnexpectedScalar { expected, val } => {
                write!(f, "expected {expected}, got tagged scalar {val}")
            }
            Self::InvalidUtf8(o) => write!(f, "invalid UTF-8 string at offset 0x{o:x}"),
            Self::InvalidScalarField(what, v) => write!(f, "invalid {what} scalar value {v}"),
            Self::DuplicateDeclaration(name) => write!(f, "duplicate declaration `{name}`"),
            Self::Io(msg) => write!(f, "I/O error: {msg}"),
        }
    }
}

impl std::error::Error for OleanError {}

#[derive(Debug, Clone)]
pub struct OleanHeader {
    pub version: u8,
    pub flags: u8,
    pub lean_version: String,
    pub git_hash: String,
    pub base_addr: u64,
    pub root_ptr: u64,
}

#[derive(Copy, Clone, Debug)]
struct Region<'a> {
    base_addr: u64,
    data: &'a [u8],
}

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
struct ObjLoc {
    region: usize,
    off: usize,
}

#[derive(Copy, Clone, Debug)]
enum LeanVal {
    Scalar(usize),
    Obj(ObjLoc),
}

#[derive(Copy, Clone, Debug)]
struct ObjHeader {
    m_cs_sz: u16,
    m_other: u8,
    m_tag: u8,
}

// ---- Decoded Raw AST (arena-indexed inside RawModule to preserve DAG sharing) ----

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct RawNameId(pub u32);
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct RawLevelId(pub u32);
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct RawExprId(pub u32);

#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub enum RawName {
    Anonymous,
    Str(RawNameId, String),
    Num(RawNameId, BigNat),
}

#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub enum RawLevel {
    Zero,
    Succ(RawLevelId),
    Max(RawLevelId, RawLevelId),
    IMax(RawLevelId, RawLevelId),
    Param(RawNameId),
    MVar(RawNameId),
}

#[derive(Clone, Debug)]
pub enum RawExpr {
    BVar(BigNat),
    FVar(RawNameId),
    MVar(RawNameId),
    Sort(RawLevelId),
    Const(RawNameId, Vec<RawLevelId>),
    App(RawExprId, RawExprId),
    Lam {
        name: RawNameId,
        ty: RawExprId,
        body: RawExprId,
        bi: BinderInfo,
    },
    ForallE {
        name: RawNameId,
        ty: RawExprId,
        body: RawExprId,
        bi: BinderInfo,
    },
    LetE {
        name: RawNameId,
        ty: RawExprId,
        val: RawExprId,
        body: RawExprId,
        nondep: bool,
    },
    LitNat(BigNat),
    LitStr(String),
    Proj {
        type_name: RawNameId,
        idx: u32,
        struct_expr: RawExprId,
    },
}

#[derive(Clone, Debug)]
pub struct RawImport {
    pub module: RawNameId,
    pub import_all: bool,
    pub is_exported: bool,
    pub is_meta: bool,
}

#[derive(Clone, Debug)]
pub struct RawConstantVal {
    pub name: RawNameId,
    pub level_params: Vec<RawNameId>,
    pub ty: RawExprId,
}

#[derive(Clone, Debug)]
pub struct RawRecursorRule {
    pub ctor: RawNameId,
    pub nfields: u32,
    pub rhs: RawExprId,
}

#[derive(Clone, Debug)]
pub enum RawConstantInfo {
    Axiom {
        val: RawConstantVal,
        is_unsafe: bool,
    },
    Def {
        val: RawConstantVal,
        value: RawExprId,
        hints: ReducibilityHints,
        safety: DefinitionSafety,
        all: Vec<RawNameId>,
    },
    Thm {
        val: RawConstantVal,
        value: RawExprId,
        all: Vec<RawNameId>,
    },
    Opaque {
        val: RawConstantVal,
        value: RawExprId,
        is_unsafe: bool,
        all: Vec<RawNameId>,
    },
    Quot {
        val: RawConstantVal,
        kind: QuotKind,
    },
    Induct {
        val: RawConstantVal,
        num_params: u32,
        num_indices: u32,
        all: Vec<RawNameId>,
        ctors: Vec<RawNameId>,
        num_nested: u32,
        is_rec: bool,
        is_unsafe: bool,
        is_reflexive: bool,
    },
    Ctor {
        val: RawConstantVal,
        induct: RawNameId,
        cidx: u32,
        num_params: u32,
        num_fields: u32,
        is_unsafe: bool,
    },
    Rec {
        val: RawConstantVal,
        all: Vec<RawNameId>,
        num_params: u32,
        num_indices: u32,
        num_motives: u32,
        num_minors: u32,
        rules: Vec<RawRecursorRule>,
        k: bool,
        is_unsafe: bool,
    },
}

impl RawConstantInfo {
    pub fn val(&self) -> &RawConstantVal {
        match self {
            Self::Axiom { val, .. }
            | Self::Def { val, .. }
            | Self::Thm { val, .. }
            | Self::Opaque { val, .. }
            | Self::Quot { val, .. }
            | Self::Induct { val, .. }
            | Self::Ctor { val, .. }
            | Self::Rec { val, .. } => val,
        }
    }
}

#[derive(Clone, Debug)]
pub struct RawModule {
    pub header: OleanHeader,
    pub is_module: bool,
    pub imports: Vec<RawImport>,
    pub constants: Vec<RawConstantInfo>,
    pub names: Vec<RawName>,
    pub levels: Vec<RawLevel>,
    pub exprs: Vec<RawExpr>,
    pub shared_expr_hits: usize,
}

impl RawModule {
    pub fn format_name(&self, id: RawNameId) -> String {
        let mut parts = Vec::new();
        let mut cur = id;
        let mut guard = 0;
        while guard < 1024 {
            guard += 1;
            match &self.names[cur.0 as usize] {
                RawName::Anonymous => break,
                RawName::Str(p, s) => {
                    parts.push(s.clone());
                    cur = *p;
                }
                RawName::Num(p, n) => {
                    parts.push(format!("{n}"));
                    cur = *p;
                }
            }
        }
        parts.reverse();
        if parts.is_empty() {
            String::from("[anonymous]")
        } else {
            parts.join(".")
        }
    }
}

pub struct OleanReader<'a> {
    /// Layered compacted regions (`.olean`, optional `.olean.server`, optional `.olean.private`).
    regions: Vec<Region<'a>>,
    header: OleanHeader,
    names: Vec<RawName>,
    name_cache: HashMap<ObjLoc, RawNameId>,
    anon_id: RawNameId,
    levels: Vec<RawLevel>,
    level_cache: HashMap<ObjLoc, RawLevelId>,
    zero_lvl_id: RawLevelId,
    exprs: Vec<RawExpr>,
    expr_cache: HashMap<ObjLoc, RawExprId>,
    shared_expr_hits: usize,
}

impl<'a> OleanReader<'a> {
    pub fn parse_header(data: &'a [u8]) -> Result<OleanHeader, OleanError> {
        if data.len() < OLEAN_HEADER_SIZE {
            return Err(OleanError::TooShort);
        }
        if &data[0..5] != OLEAN_MAGIC {
            return Err(OleanError::BadMagic);
        }
        let version = data[5];
        if version != 2 {
            return Err(OleanError::UnsupportedVersion(version));
        }
        let flags = data[6];
        let lean_version = trim_nul_str(&data[7..40]);
        let git_hash = trim_nul_str(&data[40..80]);
        let base_addr = u64::from_le_bytes(data[80..88].try_into().unwrap());
        let root_ptr = u64::from_le_bytes(data[88..96].try_into().unwrap());
        Ok(OleanHeader {
            version,
            flags,
            lean_version,
            git_hash,
            base_addr,
            root_ptr,
        })
    }

    pub fn parse_module(data: &'a [u8]) -> Result<RawModule, OleanError> {
        Self::parse_module_with_parents(data, &[])
    }

    /// Parses a `.olean` (or `.olean.private`) whose internal pointers may also target
    /// earlier compacted regions (`parent_slices`, e.g. `.olean` and `.olean.server`).
    pub fn parse_module_with_parents(
        primary: &'a [u8],
        parent_slices: &[&'a [u8]],
    ) -> Result<RawModule, OleanError> {
        let header = Self::parse_header(primary)?;
        let mut regions = Vec::with_capacity(1 + parent_slices.len());
        regions.push(Region {
            base_addr: header.base_addr,
            data: primary,
        });
        for &ps in parent_slices {
            let ph = Self::parse_header(ps)?;
            regions.push(Region {
                base_addr: ph.base_addr,
                data: ps,
            });
        }
        let reader = Self {
            regions,
            header,
            names: vec![RawName::Anonymous],
            name_cache: HashMap::new(),
            anon_id: RawNameId(0),
            levels: vec![RawLevel::Zero],
            level_cache: HashMap::new(),
            zero_lvl_id: RawLevelId(0),
            exprs: Vec::new(),
            expr_cache: HashMap::new(),
            shared_expr_hits: 0,
        };
        reader.decode_root()
    }

    #[inline]
    fn reg_bytes(&self, loc: ObjLoc) -> &'a [u8] {
        self.regions[loc.region].data
    }

    #[inline]
    fn u8_at(&self, loc: ObjLoc, delta: usize) -> Result<u8, OleanError> {
        self.reg_bytes(loc)
            .get(loc.off + delta)
            .copied()
            .ok_or(OleanError::TooShort)
    }

    #[inline]
    fn u16_at(&self, loc: ObjLoc, delta: usize) -> Result<u16, OleanError> {
        let s = self
            .reg_bytes(loc)
            .get(loc.off + delta..loc.off + delta + 2)
            .ok_or(OleanError::TooShort)?;
        Ok(u16::from_le_bytes(s.try_into().unwrap()))
    }

    #[inline]
    fn u32_at(&self, loc: ObjLoc, delta: usize) -> Result<u32, OleanError> {
        let s = self
            .reg_bytes(loc)
            .get(loc.off + delta..loc.off + delta + 4)
            .ok_or(OleanError::TooShort)?;
        Ok(u32::from_le_bytes(s.try_into().unwrap()))
    }

    #[inline]
    fn i32_at(&self, loc: ObjLoc, delta: usize) -> Result<i32, OleanError> {
        let s = self
            .reg_bytes(loc)
            .get(loc.off + delta..loc.off + delta + 4)
            .ok_or(OleanError::TooShort)?;
        Ok(i32::from_le_bytes(s.try_into().unwrap()))
    }

    #[inline]
    fn u64_at(&self, loc: ObjLoc, delta: usize) -> Result<u64, OleanError> {
        let s = self
            .reg_bytes(loc)
            .get(loc.off + delta..loc.off + delta + 8)
            .ok_or(OleanError::TooShort)?;
        Ok(u64::from_le_bytes(s.try_into().unwrap()))
    }

    #[inline]
    fn ptr_to_loc(&self, raw: u64) -> Result<ObjLoc, OleanError> {
        for (idx, reg) in self.regions.iter().enumerate() {
            if let Some(off_u64) = raw.checked_sub(reg.base_addr)
                && let Ok(off) = usize::try_from(off_u64)
                    && off >= 0x58 && off + 8 <= reg.data.len() {
                        if (off & 7) != 0 {
                            return Err(OleanError::UnalignedOffset(off));
                        }
                        return Ok(ObjLoc { region: idx, off });
                    }
        }
        Err(OleanError::InvalidPointer(raw))
    }

    #[inline]
    fn ptr_to_val(&self, raw: u64) -> Result<LeanVal, OleanError> {
        if (raw & 1) == 1 {
            return Ok(LeanVal::Scalar((raw >> 1) as usize));
        }
        Ok(LeanVal::Obj(self.ptr_to_loc(raw)?))
    }

    #[inline]
    fn obj_header(&self, loc: ObjLoc) -> Result<ObjHeader, OleanError> {
        let m_cs_sz = self.u16_at(loc, 4)?;
        let m_other = self.u8_at(loc, 6)?;
        let m_tag = self.u8_at(loc, 7)?;
        Ok(ObjHeader {
            m_cs_sz,
            m_other,
            m_tag,
        })
    }

    #[inline]
    fn expect_obj(&self, v: LeanVal, expected: &'static str) -> Result<(ObjLoc, ObjHeader), OleanError> {
        match v {
            LeanVal::Scalar(s) => Err(OleanError::UnexpectedScalar { expected, val: s }),
            LeanVal::Obj(loc) => Ok((loc, self.obj_header(loc)?)),
        }
    }

    #[inline]
    fn ctor_obj(&self, loc: ObjLoc, idx: usize) -> Result<LeanVal, OleanError> {
        let raw = self.u64_at(loc, 8 + idx * 8)?;
        self.ptr_to_val(raw)
    }

    #[inline]
    fn ctor_scalar_delta(num_objs: u8) -> usize {
        8 + (num_objs as usize) * 8
    }

    fn read_array(&self, v: LeanVal) -> Result<Vec<LeanVal>, OleanError> {
        let (loc, hdr) = self.expect_obj(v, "Array")?;
        if hdr.m_tag != LEAN_ARRAY_TAG {
            return Err(OleanError::UnexpectedTag {
                expected: "LeanArray",
                actual: hdr.m_tag,
                off: loc.off,
            });
        }
        let size = self.u64_at(loc, 8)? as usize;
        let mut out = Vec::with_capacity(size.min(65536));
        for i in 0..size {
            let raw = self.u64_at(loc, 24 + i * 8)?;
            out.push(self.ptr_to_val(raw)?);
        }
        Ok(out)
    }

    fn read_list(&self, mut v: LeanVal) -> Result<Vec<LeanVal>, OleanError> {
        let mut out = Vec::new();
        loop {
            match v {
                LeanVal::Scalar(0) => return Ok(out),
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
                            off: loc.off,
                        });
                    }
                    out.push(self.ctor_obj(loc, 0)?);
                    v = self.ctor_obj(loc, 1)?;
                }
            }
        }
    }

    fn read_string(&self, v: LeanVal) -> Result<String, OleanError> {
        let (loc, hdr) = self.expect_obj(v, "String")?;
        if hdr.m_tag != LEAN_STRING_TAG {
            return Err(OleanError::UnexpectedTag {
                expected: "LeanString",
                actual: hdr.m_tag,
                off: loc.off,
            });
        }
        let size = self.u64_at(loc, 8)? as usize; // includes trailing NUL
        let byte_len = size.saturating_sub(1);
        let start = loc.off + 32;
        let end = start.checked_add(byte_len).ok_or(OleanError::TooShort)?;
        let bytes = self
            .reg_bytes(loc)
            .get(start..end)
            .ok_or(OleanError::TooShort)?;
        let s = std::str::from_utf8(bytes).map_err(|_| OleanError::InvalidUtf8(loc.off))?;
        Ok(String::from(s))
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
                        off: loc.off,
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

    fn read_u32_nat(&self, v: LeanVal) -> Result<u32, OleanError> {
        let n = self.read_nat(v)?;
        n.to_u64()
            .and_then(|x| u32::try_from(x).ok())
            .ok_or(OleanError::InvalidScalarField("u32 Nat overflow", 0))
    }

    fn read_name(&mut self, v: LeanVal) -> Result<RawNameId, OleanError> {
        match v {
            LeanVal::Scalar(0) => Ok(self.anon_id),
            LeanVal::Scalar(s) => Err(OleanError::UnexpectedScalar {
                expected: "Name.anonymous",
                val: s,
            }),
            LeanVal::Obj(loc) => {
                if let Some(&id) = self.name_cache.get(&loc) {
                    return Ok(id);
                }
                let hdr = self.obj_header(loc)?;
                let node = match hdr.m_tag {
                    1 => {
                        let parent = self.read_name(self.ctor_obj(loc, 0)?)?;
                        let s = self.read_string(self.ctor_obj(loc, 1)?)?;
                        RawName::Str(parent, s)
                    }
                    2 => {
                        let parent = self.read_name(self.ctor_obj(loc, 0)?)?;
                        let n = self.read_nat(self.ctor_obj(loc, 1)?)?;
                        RawName::Num(parent, n)
                    }
                    t => {
                        return Err(OleanError::UnexpectedTag {
                            expected: "Name",
                            actual: t,
                            off: loc.off,
                        });
                    }
                };
                let id = RawNameId(self.names.len() as u32);
                self.names.push(node);
                self.name_cache.insert(loc, id);
                Ok(id)
            }
        }
    }

    fn read_level(&mut self, v: LeanVal) -> Result<RawLevelId, OleanError> {
        match v {
            LeanVal::Scalar(0) => Ok(self.zero_lvl_id),
            LeanVal::Scalar(s) => Err(OleanError::UnexpectedScalar {
                expected: "Level.zero",
                val: s,
            }),
            LeanVal::Obj(loc) => {
                if let Some(&id) = self.level_cache.get(&loc) {
                    return Ok(id);
                }
                let hdr = self.obj_header(loc)?;
                let node = match hdr.m_tag {
                    0 => RawLevel::Zero,
                    1 => {
                        let u = self.read_level(self.ctor_obj(loc, 0)?)?;
                        RawLevel::Succ(u)
                    }
                    2 => {
                        let u = self.read_level(self.ctor_obj(loc, 0)?)?;
                        let v = self.read_level(self.ctor_obj(loc, 1)?)?;
                        RawLevel::Max(u, v)
                    }
                    3 => {
                        let u = self.read_level(self.ctor_obj(loc, 0)?)?;
                        let v = self.read_level(self.ctor_obj(loc, 1)?)?;
                        RawLevel::IMax(u, v)
                    }
                    4 => {
                        let n = self.read_name(self.ctor_obj(loc, 0)?)?;
                        RawLevel::Param(n)
                    }
                    5 => {
                        let n = self.read_name(self.ctor_obj(loc, 0)?)?;
                        RawLevel::MVar(n)
                    }
                    t => {
                        return Err(OleanError::UnexpectedTag {
                            expected: "Level",
                            actual: t,
                            off: loc.off,
                        });
                    }
                };
                let id = RawLevelId(self.levels.len() as u32);
                self.levels.push(node);
                self.level_cache.insert(loc, id);
                Ok(id)
            }
        }
    }

    fn read_expr(&mut self, v: LeanVal) -> Result<RawExprId, OleanError> {
        let (loc, hdr) = self.expect_obj(v, "Expr")?;
        if let Some(&id) = self.expr_cache.get(&loc) {
            self.shared_expr_hits += 1;
            return Ok(id);
        }
        let expr = match hdr.m_tag {
            0 => {
                let idx = self.read_nat(self.ctor_obj(loc, 0)?)?;
                RawExpr::BVar(idx)
            }
            1 => {
                let n = self.read_name(self.ctor_obj(loc, 0)?)?;
                RawExpr::FVar(n)
            }
            2 => {
                let n = self.read_name(self.ctor_obj(loc, 0)?)?;
                RawExpr::MVar(n)
            }
            3 => {
                let u = self.read_level(self.ctor_obj(loc, 0)?)?;
                RawExpr::Sort(u)
            }
            4 => {
                let name = self.read_name(self.ctor_obj(loc, 0)?)?;
                let us_vals = self.read_list(self.ctor_obj(loc, 1)?)?;
                let mut us = Vec::with_capacity(us_vals.len());
                for lv in us_vals {
                    us.push(self.read_level(lv)?);
                }
                RawExpr::Const(name, us)
            }
            5 => {
                let f = self.read_expr(self.ctor_obj(loc, 0)?)?;
                let a = self.read_expr(self.ctor_obj(loc, 1)?)?;
                RawExpr::App(f, a)
            }
            6 => {
                let name = self.read_name(self.ctor_obj(loc, 0)?)?;
                let ty = self.read_expr(self.ctor_obj(loc, 1)?)?;
                let body = self.read_expr(self.ctor_obj(loc, 2)?)?;
                let sdelta = Self::ctor_scalar_delta(hdr.m_other);
                let bi_byte = self.u8_at(loc, sdelta + 8)?;
                RawExpr::Lam {
                    name,
                    ty,
                    body,
                    bi: BinderInfo::from_u8(bi_byte),
                }
            }
            7 => {
                let name = self.read_name(self.ctor_obj(loc, 0)?)?;
                let ty = self.read_expr(self.ctor_obj(loc, 1)?)?;
                let body = self.read_expr(self.ctor_obj(loc, 2)?)?;
                let sdelta = Self::ctor_scalar_delta(hdr.m_other);
                let bi_byte = self.u8_at(loc, sdelta + 8)?;
                RawExpr::ForallE {
                    name,
                    ty,
                    body,
                    bi: BinderInfo::from_u8(bi_byte),
                }
            }
            8 => {
                let name = self.read_name(self.ctor_obj(loc, 0)?)?;
                let ty = self.read_expr(self.ctor_obj(loc, 1)?)?;
                let val = self.read_expr(self.ctor_obj(loc, 2)?)?;
                let body = self.read_expr(self.ctor_obj(loc, 3)?)?;
                let sdelta = Self::ctor_scalar_delta(hdr.m_other);
                let nondep = self.u8_at(loc, sdelta + 8)? != 0;
                RawExpr::LetE {
                    name,
                    ty,
                    val,
                    body,
                    nondep,
                }
            }
            9 => {
                let (lloc, lhdr) = self.expect_obj(self.ctor_obj(loc, 0)?, "Literal")?;
                match lhdr.m_tag {
                    0 => RawExpr::LitNat(self.read_nat(self.ctor_obj(lloc, 0)?)?),
                    1 => RawExpr::LitStr(self.read_string(self.ctor_obj(lloc, 0)?)?),
                    t => {
                        return Err(OleanError::UnexpectedTag {
                            expected: "Literal",
                            actual: t,
                            off: lloc.off,
                        });
                    }
                }
            }
            10 => {
                let inner = self.read_expr(self.ctor_obj(loc, 1)?)?;
                self.expr_cache.insert(loc, inner);
                return Ok(inner);
            }
            11 => {
                let type_name = self.read_name(self.ctor_obj(loc, 0)?)?;
                let idx = self.read_u32_nat(self.ctor_obj(loc, 1)?)?;
                let struct_expr = self.read_expr(self.ctor_obj(loc, 2)?)?;
                RawExpr::Proj {
                    type_name,
                    idx,
                    struct_expr,
                }
            }
            t => {
                return Err(OleanError::UnexpectedTag {
                    expected: "Expr",
                    actual: t,
                    off: loc.off,
                });
            }
        };
        let id = RawExprId(self.exprs.len() as u32);
        self.exprs.push(expr);
        self.expr_cache.insert(loc, id);
        Ok(id)
    }

    fn read_name_list(&mut self, v: LeanVal) -> Result<Vec<RawNameId>, OleanError> {
        let vals = self.read_list(v)?;
        let mut out = Vec::with_capacity(vals.len());
        for nv in vals {
            out.push(self.read_name(nv)?);
        }
        Ok(out)
    }

    fn read_constant_val(&mut self, v: LeanVal) -> Result<RawConstantVal, OleanError> {
        let (loc, hdr) = self.expect_obj(v, "ConstantVal")?;
        if hdr.m_tag != 0 || hdr.m_other != 3 {
            return Err(OleanError::UnexpectedTag {
                expected: "ConstantVal",
                actual: hdr.m_tag,
                off: loc.off,
            });
        }
        let name = self.read_name(self.ctor_obj(loc, 0)?)?;
        let level_params = self.read_name_list(self.ctor_obj(loc, 1)?)?;
        let ty = self.read_expr(self.ctor_obj(loc, 2)?)?;
        Ok(RawConstantVal {
            name,
            level_params,
            ty,
        })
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
                        let height = self.u32_at(loc, sdelta)?;
                        Ok(ReducibilityHints::Regular(height))
                    }
                    t => Err(OleanError::UnexpectedTag {
                        expected: "ReducibilityHints",
                        actual: t,
                        off: loc.off,
                    }),
                }
            }
        }
    }

    fn read_constant_info(&mut self, v: LeanVal) -> Result<RawConstantInfo, OleanError> {
        let (loc, hdr) = self.expect_obj(v, "ConstantInfo")?;
        let inner = self.ctor_obj(loc, 0)?;
        let (vloc, vhdr) = self.expect_obj(inner, "ConstantInfo.*Val")?;
        let sdelta = Self::ctor_scalar_delta(vhdr.m_other);
        let cval = self.read_constant_val(self.ctor_obj(vloc, 0)?)?;

        match hdr.m_tag {
            0 => {
                let is_unsafe = self.u8_at(vloc, sdelta)? != 0;
                Ok(RawConstantInfo::Axiom {
                    val: cval,
                    is_unsafe,
                })
            }
            1 => {
                let value = self.read_expr(self.ctor_obj(vloc, 1)?)?;
                let hints = self.read_hints(self.ctor_obj(vloc, 2)?)?;
                let all = self.read_name_list(self.ctor_obj(vloc, 3)?)?;
                let sb = self.u8_at(vloc, sdelta)?;
                let safety = DefinitionSafety::from_u8(sb)
                    .ok_or(OleanError::InvalidScalarField("DefinitionSafety", sb))?;
                Ok(RawConstantInfo::Def {
                    val: cval,
                    value,
                    hints,
                    safety,
                    all,
                })
            }
            2 => {
                let value = self.read_expr(self.ctor_obj(vloc, 1)?)?;
                let all = self.read_name_list(self.ctor_obj(vloc, 2)?)?;
                Ok(RawConstantInfo::Thm {
                    val: cval,
                    value,
                    all,
                })
            }
            3 => {
                let value = self.read_expr(self.ctor_obj(vloc, 1)?)?;
                let all = self.read_name_list(self.ctor_obj(vloc, 2)?)?;
                let is_unsafe = self.u8_at(vloc, sdelta)? != 0;
                Ok(RawConstantInfo::Opaque {
                    val: cval,
                    value,
                    is_unsafe,
                    all,
                })
            }
            4 => {
                let kb = self.u8_at(vloc, sdelta)?;
                let kind =
                    QuotKind::from_u8(kb).ok_or(OleanError::InvalidScalarField("QuotKind", kb))?;
                Ok(RawConstantInfo::Quot { val: cval, kind })
            }
            5 => {
                let num_params = self.read_u32_nat(self.ctor_obj(vloc, 1)?)?;
                let num_indices = self.read_u32_nat(self.ctor_obj(vloc, 2)?)?;
                let all = self.read_name_list(self.ctor_obj(vloc, 3)?)?;
                let ctors = self.read_name_list(self.ctor_obj(vloc, 4)?)?;
                let num_nested = self.read_u32_nat(self.ctor_obj(vloc, 5)?)?;
                let is_rec = self.u8_at(vloc, sdelta)? != 0;
                let is_unsafe = self.u8_at(vloc, sdelta + 1)? != 0;
                let is_reflexive = self.u8_at(vloc, sdelta + 2)? != 0;
                Ok(RawConstantInfo::Induct {
                    val: cval,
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
                let induct = self.read_name(self.ctor_obj(vloc, 1)?)?;
                let cidx = self.read_u32_nat(self.ctor_obj(vloc, 2)?)?;
                let num_params = self.read_u32_nat(self.ctor_obj(vloc, 3)?)?;
                let num_fields = self.read_u32_nat(self.ctor_obj(vloc, 4)?)?;
                let is_unsafe = self.u8_at(vloc, sdelta)? != 0;
                Ok(RawConstantInfo::Ctor {
                    val: cval,
                    induct,
                    cidx,
                    num_params,
                    num_fields,
                    is_unsafe,
                })
            }
            7 => {
                let all = self.read_name_list(self.ctor_obj(vloc, 1)?)?;
                let num_params = self.read_u32_nat(self.ctor_obj(vloc, 2)?)?;
                let num_indices = self.read_u32_nat(self.ctor_obj(vloc, 3)?)?;
                let num_motives = self.read_u32_nat(self.ctor_obj(vloc, 4)?)?;
                let num_minors = self.read_u32_nat(self.ctor_obj(vloc, 5)?)?;
                let rule_vals = self.read_list(self.ctor_obj(vloc, 6)?)?;
                let mut rules = Vec::with_capacity(rule_vals.len());
                for rv in rule_vals {
                    let (rloc, rhdr) = self.expect_obj(rv, "RecursorRule")?;
                    if rhdr.m_tag != 0 || rhdr.m_other != 3 {
                        return Err(OleanError::UnexpectedTag {
                            expected: "RecursorRule",
                            actual: rhdr.m_tag,
                            off: rloc.off,
                        });
                    }
                    let ctor = self.read_name(self.ctor_obj(rloc, 0)?)?;
                    let nfields = self.read_u32_nat(self.ctor_obj(rloc, 1)?)?;
                    let rhs = self.read_expr(self.ctor_obj(rloc, 2)?)?;
                    rules.push(RawRecursorRule { ctor, nfields, rhs });
                }
                let k = self.u8_at(vloc, sdelta)? != 0;
                let is_unsafe = self.u8_at(vloc, sdelta + 1)? != 0;
                Ok(RawConstantInfo::Rec {
                    val: cval,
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
            t => Err(OleanError::UnexpectedTag {
                expected: "ConstantInfo",
                actual: t,
                off: loc.off,
            }),
        }
    }

    fn decode_root(mut self) -> Result<RawModule, OleanError> {
        let root_val = self.ptr_to_val(self.header.root_ptr)?;
        let (loc, hdr) = self.expect_obj(root_val, "ModuleData")?;
        if hdr.m_tag > LEAN_MAX_CTOR_TAG || hdr.m_other != 5 {
            return Err(OleanError::UnexpectedTag {
                expected: "ModuleData(5 objs)",
                actual: hdr.m_tag,
                off: loc.off,
            });
        }
        let sdelta = Self::ctor_scalar_delta(hdr.m_other);
        let is_module = if sdelta < hdr.m_cs_sz as usize {
            self.u8_at(loc, sdelta)? != 0
        } else {
            false
        };

        let import_vals = self.read_array(self.ctor_obj(loc, 0)?)?;
        let mut imports = Vec::with_capacity(import_vals.len());
        for iv in import_vals {
            let (iloc, ihdr) = self.expect_obj(iv, "Import")?;
            let module = self.read_name(self.ctor_obj(iloc, 0)?)?;
            let isdelta = Self::ctor_scalar_delta(ihdr.m_other);
            let avail = (ihdr.m_cs_sz as usize).saturating_sub(isdelta);
            let import_all = avail >= 1 && self.u8_at(iloc, isdelta)? != 0;
            let is_exported = avail >= 2 && self.u8_at(iloc, isdelta + 1)? != 0;
            let is_meta = avail >= 3 && self.u8_at(iloc, isdelta + 2)? != 0;
            imports.push(RawImport {
                module,
                import_all,
                is_exported,
                is_meta,
            });
        }

        let const_vals = self.read_array(self.ctor_obj(loc, 2)?)?;
        let mut constants = Vec::with_capacity(const_vals.len());
        for cv in const_vals {
            constants.push(self.read_constant_info(cv)?);
        }

        Ok(RawModule {
            header: self.header,
            is_module,
            imports,
            constants,
            names: self.names,
            levels: self.levels,
            exprs: self.exprs,
            shared_expr_hits: self.shared_expr_hits,
        })
    }
}

fn trim_nul_str(bytes: &[u8]) -> String {
    let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
    String::from_utf8_lossy(&bytes[..end]).into_owned()
}
