use crate::arena::{
    Arena, BigNatId, ConstId, ExprId, ExprNode, ExprTag, LevelId, LevelNode, NameId, NameNode,
    StrId,
};
use crate::bytecode::CodeOffset;
use crate::decl::{
    AxiomVal, ConstantHeader, ConstantInfo, ConstructorVal, DefinitionSafety, DefinitionVal,
    InductiveVal, OpaqueVal, QuotKind, QuotVal, RecursorRule, RecursorVal, ReducibilityHints,
    TheoremVal,
};
use crate::nat::BigNat;
use alloc::vec::Vec;
use core::fmt;

pub const LBC_MAGIC: [u8; 4] = *b"LBC\0";
pub const LBC_VERSION: u16 = 1;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FormatError {
    TooShort,
    BadMagic,
    UnsupportedVersion(u16),
    ChecksumMismatch { expected: u64, actual: u64 },
    InvalidUtf8,
    NonCanonicalName,
    InvalidTag(&'static str, u8),
    OutOfBounds(&'static str),
}

impl fmt::Display for FormatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooShort => write!(f, "truncated .lbc stream"),
            Self::BadMagic => write!(f, "invalid .lbc magic header"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported .lbc version {v}"),
            Self::ChecksumMismatch { expected, actual } => {
                write!(f, ".lbc checksum mismatch: expected 0x{expected:016x}, got 0x{actual:016x}")
            }
            Self::InvalidUtf8 => write!(f, "invalid UTF-8 in string pool"),
            Self::NonCanonicalName => write!(f, "non-canonical name in .lbc pool"),
            Self::InvalidTag(what, tag) => write!(f, "invalid {what} tag {tag}"),
            Self::OutOfBounds(what) => write!(f, "out-of-bounds index in {what}"),
        }
    }
}

/// Complete self-contained `.lbc` proof bundle.
#[derive(Clone, Debug)]
pub struct Bundle {
    pub arena: Arena,
    pub code: Vec<u32>,
    pub decls: Vec<ConstantInfo>,
}

impl Default for Bundle {
    fn default() -> Self {
        Self::new()
    }
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    fn new() -> Self {
        Self { buf: Vec::new() }
    }
    fn u8(&mut self, v: u8) {
        self.buf.push(v);
    }
    fn u16(&mut self, v: u16) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }
    fn u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }
    fn u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }
    fn bytes(&mut self, s: &[u8]) {
        self.buf.extend_from_slice(s);
    }
    fn header(&mut self, h: &ConstantHeader) {
        self.u32(h.id.0);
        self.u32(h.name.0);
        self.u32(h.level_params.len() as u32);
        for &lp in &h.level_params {
            self.u32(lp.0);
        }
        self.u32(h.ty.0);
    }
}

struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }
    fn take(&mut self, n: usize) -> Result<&'a [u8], FormatError> {
        let end = self.pos.checked_add(n).ok_or(FormatError::TooShort)?;
        if end > self.buf.len() {
            return Err(FormatError::TooShort);
        }
        let s = &self.buf[self.pos..end];
        self.pos = end;
        Ok(s)
    }
    fn u8(&mut self) -> Result<u8, FormatError> {
        Ok(self.take(1)?[0])
    }
    fn u16(&mut self) -> Result<u16, FormatError> {
        Ok(u16::from_le_bytes(self.take(2)?.try_into().unwrap()))
    }
    fn u32(&mut self) -> Result<u32, FormatError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn u64(&mut self) -> Result<u64, FormatError> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn header(&mut self) -> Result<ConstantHeader, FormatError> {
        let id = ConstId(self.u32()?);
        let name = NameId(self.u32()?);
        let lp_len = self.u32()? as usize;
        let mut level_params = Vec::with_capacity(lp_len.min(1024));
        for _ in 0..lp_len {
            level_params.push(NameId(self.u32()?));
        }
        let ty = ExprId(self.u32()?);
        Ok(ConstantHeader {
            id,
            name,
            level_params,
            ty,
        })
    }
}

impl Bundle {
    pub fn new() -> Self {
        Self {
            arena: Arena::new(),
            code: Vec::new(),
            decls: Vec::new(),
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut w = Writer::new();
        // Header (16 bytes): magic(4) + version(2) + flags(2) + checksum(8 placeholder)
        w.bytes(&LBC_MAGIC);
        w.u16(LBC_VERSION);
        w.u16(0);
        w.u64(0); // patched after body is written

        // 1. String pool
        w.u32(self.arena.str_bytes.len() as u32);
        w.bytes(&self.arena.str_bytes);
        w.u32(self.arena.str_spans.len() as u32);
        for &(off, len) in &self.arena.str_spans {
            w.u32(off);
            w.u32(len);
        }

        // 2. BigNat pool
        w.u32(self.arena.big_nats.len() as u32);
        for bn in &self.arena.big_nats {
            let limbs = bn.limbs_vec();
            w.u32(limbs.len() as u32);
            for l in limbs {
                w.u64(l);
            }
        }

        // 3. Name pool
        w.u32(self.arena.names.len() as u32);
        for &n in &self.arena.names {
            match n {
                NameNode::Anonymous => w.u8(0),
                NameNode::Str { parent, s } => {
                    w.u8(1);
                    w.u32(parent.0);
                    w.u32(s.0);
                }
                NameNode::Num { parent, n } => {
                    w.u8(2);
                    w.u32(parent.0);
                    w.u64(n);
                }
                NameNode::BigNum { parent, n } => {
                    w.u8(3);
                    w.u32(parent.0);
                    w.u32(n.0);
                }
            }
        }

        // 4. Level pool
        w.u32(self.arena.levels.len() as u32);
        for &l in &self.arena.levels {
            match l {
                LevelNode::Zero => w.u8(0),
                LevelNode::Succ(u) => {
                    w.u8(1);
                    w.u32(u.0);
                }
                LevelNode::Max(u, v) => {
                    w.u8(2);
                    w.u32(u.0);
                    w.u32(v.0);
                }
                LevelNode::IMax(u, v) => {
                    w.u8(3);
                    w.u32(u.0);
                    w.u32(v.0);
                }
                LevelNode::Param(idx) => {
                    w.u8(4);
                    w.u16(idx);
                }
                LevelNode::ParamName(n) => {
                    w.u8(5);
                    w.u32(n.0);
                }
            }
        }

        // 5. Expr pool + extra u32 pool
        w.u32(self.arena.exprs.len() as u32);
        for e in &self.arena.exprs {
            w.u8(e.tag as u8);
            w.u8(e.flags);
            w.u16(e.loose_bvars);
            w.u32(e.hash);
            w.u32(e.a);
            w.u32(e.b);
        }
        w.u32(self.arena.extra.len() as u32);
        for &x in &self.arena.extra {
            w.u32(x);
        }

        // 6. Bytecode `.code` section
        w.u32(self.code.len() as u32);
        for &word in &self.code {
            w.u32(word);
        }

        // 7. Declarations
        w.u32(self.decls.len() as u32);
        for d in &self.decls {
            match d {
                ConstantInfo::Axiom(v) => {
                    w.u8(0);
                    w.header(&v.header);
                    w.u8(v.is_unsafe as u8);
                }
                ConstantInfo::Def(v) => {
                    w.u8(1);
                    w.header(&v.header);
                    w.u32(v.value.0);
                    w.u32(v.code.0);
                    match v.hints {
                        ReducibilityHints::Opaque => {
                            w.u8(0);
                            w.u32(0);
                        }
                        ReducibilityHints::Abbrev => {
                            w.u8(1);
                            w.u32(0);
                        }
                        ReducibilityHints::Regular(h) => {
                            w.u8(2);
                            w.u32(h);
                        }
                    }
                    w.u8(v.safety as u8);
                }
                ConstantInfo::Thm(v) => {
                    w.u8(2);
                    w.header(&v.header);
                    w.u32(v.value.0);
                }
                ConstantInfo::Opaque(v) => {
                    w.u8(3);
                    w.header(&v.header);
                    w.u32(v.value.0);
                    w.u8(v.is_unsafe as u8);
                }
                ConstantInfo::Quot(v) => {
                    w.u8(4);
                    w.header(&v.header);
                    w.u8(v.kind as u8);
                }
                ConstantInfo::Induct(v) => {
                    w.u8(5);
                    w.header(&v.header);
                    w.u32(v.num_params);
                    w.u32(v.num_indices);
                    w.u32(v.all.len() as u32);
                    for &c in &v.all {
                        w.u32(c.0);
                    }
                    w.u32(v.ctors.len() as u32);
                    for &c in &v.ctors {
                        w.u32(c.0);
                    }
                    w.u32(v.num_nested);
                    w.u8(v.is_rec as u8);
                    w.u8(v.is_unsafe as u8);
                    w.u8(v.is_reflexive as u8);
                }
                ConstantInfo::Ctor(v) => {
                    w.u8(6);
                    w.header(&v.header);
                    w.u32(v.induct.0);
                    w.u32(v.cidx);
                    w.u32(v.num_params);
                    w.u32(v.num_fields);
                    w.u8(v.is_unsafe as u8);
                }
                ConstantInfo::Rec(v) => {
                    w.u8(7);
                    w.header(&v.header);
                    w.u32(v.all.len() as u32);
                    for &c in &v.all {
                        w.u32(c.0);
                    }
                    w.u32(v.num_params);
                    w.u32(v.num_indices);
                    w.u32(v.num_motives);
                    w.u32(v.num_minors);
                    w.u32(v.rules.len() as u32);
                    for r in &v.rules {
                        w.u32(r.ctor.0);
                        w.u32(r.nfields);
                        w.u32(r.rhs.0);
                        w.u32(r.rhs_code.0);
                    }
                    w.u8(v.k as u8);
                    w.u8(v.is_unsafe as u8);
                }
            }
        }

        let checksum = fnv1a_64(&w.buf[16..]);
        w.buf[8..16].copy_from_slice(&checksum.to_le_bytes());
        w.buf
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, FormatError> {
        if bytes.len() < 16 {
            return Err(FormatError::TooShort);
        }
        let mut r = Reader::new(bytes);
        if r.take(4)? != LBC_MAGIC {
            return Err(FormatError::BadMagic);
        }
        let version = r.u16()?;
        if version != LBC_VERSION {
            return Err(FormatError::UnsupportedVersion(version));
        }
        let _flags = r.u16()?;
        let expected = r.u64()?;
        let actual = fnv1a_64(&bytes[16..]);
        if expected != actual {
            return Err(FormatError::ChecksumMismatch { expected, actual });
        }

        let mut arena = Arena::new();
        arena.str_bytes.clear();
        arena.str_spans.clear();
        arena.big_nats.clear();
        arena.names.clear();
        arena.levels.clear();
        arena.exprs.clear();
        arena.extra.clear();

        // 1. String pool
        let str_bytes_len = r.u32()? as usize;
        let sb = r.take(str_bytes_len)?;
        arena.str_bytes.extend_from_slice(sb);
        let str_count = r.u32()? as usize;
        arena.str_spans.reserve(str_count.min(65536));
        for _ in 0..str_count {
            let off = r.u32()?;
            let len = r.u32()?;
            let end = (off as usize)
                .checked_add(len as usize)
                .ok_or(FormatError::OutOfBounds("str_spans"))?;
            if end > arena.str_bytes.len() {
                return Err(FormatError::OutOfBounds("str_spans"));
            }
            core::str::from_utf8(&arena.str_bytes[off as usize..end])
                .map_err(|_| FormatError::InvalidUtf8)?;
            arena.str_spans.push((off, len));
        }

        // 2. BigNat pool
        let bn_count = r.u32()? as usize;
        arena.big_nats.reserve(bn_count.min(4096));
        for _ in 0..bn_count {
            let limbs_len = r.u32()? as usize;
            let mut limbs = Vec::with_capacity(limbs_len.min(4096));
            for _ in 0..limbs_len {
                limbs.push(r.u64()?);
            }
            arena.big_nats.push(BigNat::from_limbs(limbs));
        }

        // 3. Name pool
        let name_count = r.u32()? as usize;
        arena.names.reserve(name_count.min(65536));
        for _ in 0..name_count {
            let tag = r.u8()?;
            let node = match tag {
                0 => NameNode::Anonymous,
                1 => NameNode::Str {
                    parent: NameId(r.u32()?),
                    s: StrId(r.u32()?),
                },
                2 => NameNode::Num {
                    parent: NameId(r.u32()?),
                    n: r.u64()?,
                },
                3 => NameNode::BigNum {
                    parent: NameId(r.u32()?),
                    n: BigNatId(r.u32()?),
                },
                t => return Err(FormatError::InvalidTag("Name", t)),
            };
            arena.names.push(node);
        }

        // 4. Level pool
        let level_count = r.u32()? as usize;
        arena.levels.reserve(level_count.min(65536));
        for _ in 0..level_count {
            let tag = r.u8()?;
            let node = match tag {
                0 => LevelNode::Zero,
                1 => LevelNode::Succ(LevelId(r.u32()?)),
                2 => LevelNode::Max(LevelId(r.u32()?), LevelId(r.u32()?)),
                3 => LevelNode::IMax(LevelId(r.u32()?), LevelId(r.u32()?)),
                4 => LevelNode::Param(r.u16()?),
                5 => LevelNode::ParamName(NameId(r.u32()?)),
                t => return Err(FormatError::InvalidTag("Level", t)),
            };
            arena.levels.push(node);
        }

        // 5. Expr pool + extra
        let expr_count = r.u32()? as usize;
        arena.exprs.reserve(expr_count.min(65536));
        for _ in 0..expr_count {
            let tag_byte = r.u8()?;
            let tag = ExprTag::from_u8(tag_byte).ok_or(FormatError::InvalidTag("Expr", tag_byte))?;
            let flags = r.u8()?;
            let loose_bvars = r.u16()?;
            let hash = r.u32()?;
            let a = r.u32()?;
            let b = r.u32()?;
            arena.exprs.push(ExprNode {
                tag,
                flags,
                loose_bvars,
                hash,
                a,
                b,
            });
        }
        let extra_count = r.u32()? as usize;
        arena.extra.reserve(extra_count.min(65536));
        for _ in 0..extra_count {
            arena.extra.push(r.u32()?);
        }

        // Validate strict bottom-up DAG acyclicity & bounds on Name/Level/Expr pools.
        if !matches!(arena.names.first(), Some(NameNode::Anonymous)) {
            return Err(FormatError::OutOfBounds("Name[0] != Anonymous"));
        }
        if !matches!(arena.levels.first(), Some(LevelNode::Zero)) {
            return Err(FormatError::OutOfBounds("Level[0] != Zero"));
        }
        if arena.exprs.len() >= (1usize << 31) {
            return Err(FormatError::OutOfBounds("Expr pool exceeds 2^31"));
        }
        for (i, &n) in arena.names.iter().enumerate() {
            match n {
                NameNode::Anonymous => {}
                NameNode::Str { parent, s } => {
                    if (parent.0 as usize) >= i || (s.0 as usize) >= arena.str_spans.len() {
                        return Err(FormatError::OutOfBounds("Name"));
                    }
                }
                NameNode::Num { parent, .. } => {
                    if (parent.0 as usize) >= i {
                        return Err(FormatError::OutOfBounds("Name"));
                    }
                }
                NameNode::BigNum { parent, n } => {
                    if (parent.0 as usize) >= i || (n.0 as usize) >= arena.big_nats.len() {
                        return Err(FormatError::OutOfBounds("Name"));
                    }
                }
            }
        }
        for (i, &l) in arena.levels.iter().enumerate() {
            match l {
                LevelNode::Zero | LevelNode::Param(_) => {}
                LevelNode::Succ(u) => {
                    if (u.0 as usize) >= i {
                        return Err(FormatError::OutOfBounds("Level"));
                    }
                }
                LevelNode::Max(u, v) | LevelNode::IMax(u, v) => {
                    if (u.0 as usize) >= i || (v.0 as usize) >= i {
                        return Err(FormatError::OutOfBounds("Level"));
                    }
                }
                LevelNode::ParamName(n) => {
                    if (n.0 as usize) >= arena.names.len() {
                        return Err(FormatError::OutOfBounds("Level"));
                    }
                }
            }
        }
        for (i, &e) in arena.exprs.iter().enumerate() {
            match e.tag {
                ExprTag::BVar | ExprTag::FVar | ExprTag::LitNatSmall => {}
                ExprTag::Sort => {
                    if (e.a as usize) >= arena.levels.len() {
                        return Err(FormatError::OutOfBounds("Expr.Sort"));
                    }
                }
                ExprTag::Const => {
                    let len = (e.a >> 24) as usize;
                    if len > 0 {
                        let start = e.b as usize;
                        let end = start
                            .checked_add(len)
                            .ok_or(FormatError::OutOfBounds("Expr.Const"))?;
                        if end > arena.extra.len() {
                            return Err(FormatError::OutOfBounds("Expr.Const"));
                        }
                        for &raw_l in &arena.extra[start..end] {
                            if (raw_l as usize) >= arena.levels.len() {
                                return Err(FormatError::OutOfBounds("Expr.Const.levels"));
                            }
                        }
                    }
                }
                ExprTag::App => {
                    if (e.a as usize) >= i || (e.b as usize) >= i {
                        return Err(FormatError::OutOfBounds("Expr.App"));
                    }
                }
                ExprTag::Lam | ExprTag::Pi => {
                    let start = e.b as usize;
                    let end = start
                        .checked_add(2)
                        .ok_or(FormatError::OutOfBounds("Expr.Binder"))?;
                    if (e.a as usize) >= arena.names.len()
                        || end > arena.extra.len()
                        || (arena.extra[start] as usize) >= i
                        || (arena.extra[start + 1] as usize) >= i
                    {
                        return Err(FormatError::OutOfBounds("Expr.Binder"));
                    }
                }
                ExprTag::Let => {
                    let start = e.b as usize;
                    let end = start
                        .checked_add(3)
                        .ok_or(FormatError::OutOfBounds("Expr.Let"))?;
                    if (e.a as usize) >= arena.names.len()
                        || end > arena.extra.len()
                        || (arena.extra[start] as usize) >= i
                        || (arena.extra[start + 1] as usize) >= i
                        || (arena.extra[start + 2] as usize) >= i
                    {
                        return Err(FormatError::OutOfBounds("Expr.Let"));
                    }
                }
                ExprTag::LitNatBig => {
                    if (e.a as usize) >= arena.big_nats.len() {
                        return Err(FormatError::OutOfBounds("Expr.LitNatBig"));
                    }
                }
                ExprTag::LitStr => {
                    if (e.a as usize) >= arena.str_spans.len() {
                        return Err(FormatError::OutOfBounds("Expr.LitStr"));
                    }
                }
                ExprTag::Proj => {
                    let start = e.b as usize;
                    let end = start
                        .checked_add(2)
                        .ok_or(FormatError::OutOfBounds("Expr.Proj"))?;
                    if end > arena.extra.len() || (arena.extra[start + 1] as usize) >= i {
                        return Err(FormatError::OutOfBounds("Expr.Proj"));
                    }
                }
            }
        }
        arena.rebuild_indices();

        // The kernel keys declaration uniqueness and generated names by
        // interned ID. A serialized pool must not give one name several IDs.
        let mut big_components = alloc::collections::BTreeMap::new();
        for (i, &node) in arena.names.iter().enumerate() {
            let canonical = match node {
                NameNode::Str { s, .. } => arena.lookup_str(arena.get_str(s)) == Some(s),
                NameNode::BigNum { n, .. } => {
                    let value = arena.get_bignat(n);
                    value.to_u64().is_none() && *big_components.entry(value).or_insert(n) == n
                }
                _ => true,
            };
            if !canonical || arena.lookup_name(node) != Some(NameId(i as u32)) {
                return Err(FormatError::NonCanonicalName);
            }
        }

        // 6. Code section
        let code_len = r.u32()? as usize;
        let mut code = Vec::with_capacity(code_len.min(65536));
        for _ in 0..code_len {
            code.push(r.u32()?);
        }

        // 7. Declarations
        let decl_count = r.u32()? as usize;
        let mut decls = Vec::with_capacity(decl_count.min(16384));
        for _ in 0..decl_count {
            let tag = r.u8()?;
            let header = r.header()?;
            let ci = match tag {
                0 => ConstantInfo::Axiom(AxiomVal {
                    header,
                    is_unsafe: r.u8()? != 0,
                }),
                1 => {
                    let value = ExprId(r.u32()?);
                    let code_off = CodeOffset(r.u32()?);
                    let htag = r.u8()?;
                    let hval = r.u32()?;
                    let hints = match htag {
                        0 => ReducibilityHints::Opaque,
                        1 => ReducibilityHints::Abbrev,
                        2 => ReducibilityHints::Regular(hval),
                        t => return Err(FormatError::InvalidTag("ReducibilityHints", t)),
                    };
                    let sb = r.u8()?;
                    let safety = DefinitionSafety::from_u8(sb)
                        .ok_or(FormatError::InvalidTag("DefinitionSafety", sb))?;
                    ConstantInfo::Def(DefinitionVal {
                        header,
                        value,
                        code: code_off,
                        hints,
                        safety,
                    })
                }
                2 => ConstantInfo::Thm(TheoremVal {
                    header,
                    value: ExprId(r.u32()?),
                }),
                3 => ConstantInfo::Opaque(OpaqueVal {
                    header,
                    value: ExprId(r.u32()?),
                    is_unsafe: r.u8()? != 0,
                }),
                4 => {
                    let kb = r.u8()?;
                    let kind =
                        QuotKind::from_u8(kb).ok_or(FormatError::InvalidTag("QuotKind", kb))?;
                    ConstantInfo::Quot(QuotVal { header, kind })
                }
                5 => {
                    let num_params = r.u32()?;
                    let num_indices = r.u32()?;
                    let all_len = r.u32()? as usize;
                    let mut all = Vec::with_capacity(all_len.min(256));
                    for _ in 0..all_len {
                        all.push(ConstId(r.u32()?));
                    }
                    let ctors_len = r.u32()? as usize;
                    let mut ctors = Vec::with_capacity(ctors_len.min(1024));
                    for _ in 0..ctors_len {
                        ctors.push(ConstId(r.u32()?));
                    }
                    let num_nested = r.u32()?;
                    let is_rec = r.u8()? != 0;
                    let is_unsafe = r.u8()? != 0;
                    let is_reflexive = r.u8()? != 0;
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
                6 => ConstantInfo::Ctor(ConstructorVal {
                    header,
                    induct: ConstId(r.u32()?),
                    cidx: r.u32()?,
                    num_params: r.u32()?,
                    num_fields: r.u32()?,
                    is_unsafe: r.u8()? != 0,
                }),
                7 => {
                    let all_len = r.u32()? as usize;
                    let mut all = Vec::with_capacity(all_len.min(256));
                    for _ in 0..all_len {
                        all.push(ConstId(r.u32()?));
                    }
                    let num_params = r.u32()?;
                    let num_indices = r.u32()?;
                    let num_motives = r.u32()?;
                    let num_minors = r.u32()?;
                    let rules_len = r.u32()? as usize;
                    let mut rules = Vec::with_capacity(rules_len.min(1024));
                    for _ in 0..rules_len {
                        rules.push(RecursorRule {
                            ctor: ConstId(r.u32()?),
                            nfields: r.u32()?,
                            rhs: ExprId(r.u32()?),
                            rhs_code: CodeOffset(r.u32()?),
                        });
                    }
                    let k = r.u8()? != 0;
                    let is_unsafe = r.u8()? != 0;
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
                t => return Err(FormatError::InvalidTag("ConstantInfo", t)),
            };
            decls.push(ci);
        }

        // Validate all declaration indices, IDs, and ExprId bounds (rejects dangling/forged IDs).
        for (idx, d) in decls.iter().enumerate() {
            let h = d.header();
            if h.id.0 as usize != idx
                || (h.name.0 as usize) >= arena.names.len()
                || (h.ty.0 as usize) >= arena.exprs.len()
            {
                return Err(FormatError::OutOfBounds("ConstantHeader"));
            }
            for &lp in &h.level_params {
                if (lp.0 as usize) >= arena.names.len() {
                    return Err(FormatError::OutOfBounds("ConstantHeader.level_params"));
                }
            }
            match d {
                ConstantInfo::Axiom(_) | ConstantInfo::Quot(_) => {}
                ConstantInfo::Def(v) => {
                    if (v.value.0 as usize) >= arena.exprs.len() {
                        return Err(FormatError::OutOfBounds("Def.value"));
                    }
                }
                ConstantInfo::Thm(v) => {
                    if (v.value.0 as usize) >= arena.exprs.len() {
                        return Err(FormatError::OutOfBounds("Thm.value"));
                    }
                }
                ConstantInfo::Opaque(v) => {
                    if (v.value.0 as usize) >= arena.exprs.len() {
                        return Err(FormatError::OutOfBounds("Opaque.value"));
                    }
                }
                ConstantInfo::Induct(v) => {
                    for &c in v.all.iter().chain(v.ctors.iter()) {
                        if (c.0 as usize) >= decls.len() {
                            return Err(FormatError::OutOfBounds("Induct.refs"));
                        }
                    }
                }
                ConstantInfo::Ctor(v) => {
                    if (v.induct.0 as usize) >= decls.len() {
                        return Err(FormatError::OutOfBounds("Ctor.induct"));
                    }
                }
                ConstantInfo::Rec(v) => {
                    for &c in &v.all {
                        if (c.0 as usize) >= decls.len() {
                            return Err(FormatError::OutOfBounds("Rec.all"));
                        }
                    }
                    for rule in &v.rules {
                        if (rule.ctor.0 as usize) >= decls.len()
                            || (rule.rhs.0 as usize) >= arena.exprs.len()
                        {
                            return Err(FormatError::OutOfBounds("Rec.rule"));
                        }
                    }
                }
            }
        }

        Ok(Self { arena, code, decls })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::BinderInfo;
    use crate::bytecode::{CodeBuilder, Op};

    #[test]
    fn bundle_encode_decode_roundtrip() {
        let mut b = Bundle::new();
        let nat_name = b.arena.mk_name_path("Nat");
        let zero = b.arena.lvl_zero();
        let one = b.arena.lvl_succ(zero);
        let type0 = b.arena.mk_sort(one);
        let nat_c = b.arena.mk_const(ConstId(0), &[]);
        let x_name = b.arena.mk_name_path("x");
        let b0 = b.arena.mk_bvar(0);
        let id_fn = b.arena.mk_lam(x_name, nat_c, b0, BinderInfo::Default);

        let mut cb = CodeBuilder::new();
        let entry = cb.pos();
        cb.emit(Op::Grab, 1);
        cb.emit_word(id_fn.0);
        cb.emit(Op::Access, 0);
        cb.emit(Op::Return, 0);
        b.code = cb.words;

        b.decls.push(ConstantInfo::Axiom(AxiomVal {
            header: ConstantHeader {
                id: ConstId(0),
                name: nat_name,
                level_params: Vec::new(),
                ty: type0,
            },
            is_unsafe: false,
        }));
        b.decls.push(ConstantInfo::Def(DefinitionVal {
            header: ConstantHeader {
                id: ConstId(1),
                name: b.arena.mk_name_path("idNat"),
                level_params: Vec::new(),
                ty: b.arena.mk_pi(x_name, nat_c, nat_c, BinderInfo::Default),
            },
            value: id_fn,
            code: entry,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
        }));

        let encoded = b.encode();
        let decoded = Bundle::decode(&encoded).expect("decode failed");
        assert_eq!(decoded.decls, b.decls);
        assert_eq!(decoded.code, b.code);
        assert_eq!(decoded.encode(), encoded);
    }

    #[test]
    fn decode_rejects_self_and_forward_expr_references() {
        // 1. Self-referential App node (`a == self_idx`)
        let mut b_self = Bundle::new();
        let self_idx = b_self.arena.exprs.len() as u32;
        b_self.arena.exprs.push(ExprNode {
            tag: ExprTag::App,
            flags: 0,
            loose_bvars: 0,
            hash: 0,
            a: self_idx,
            b: self_idx,
        });
        let err = Bundle::decode(&b_self.encode()).unwrap_err();
        assert!(matches!(err, FormatError::OutOfBounds(_)), "got {err:?}");

        // 2. Forward-referential App node (`a == i + 1`)
        let mut b_fwd = Bundle::new();
        let i0 = b_fwd.arena.exprs.len() as u32;
        b_fwd.arena.exprs.push(ExprNode {
            tag: ExprTag::App,
            flags: 0,
            loose_bvars: 0,
            hash: 0,
            a: i0 + 1,
            b: i0 + 1,
        });
        let z = b_fwd.arena.lvl_zero();
        b_fwd.arena.exprs.push(ExprNode {
            tag: ExprTag::Sort,
            flags: 0,
            loose_bvars: 0,
            hash: 0,
            a: z.0,
            b: 0,
        });
        let err = Bundle::decode(&b_fwd.encode()).unwrap_err();
        assert!(matches!(err, FormatError::OutOfBounds(_)), "got {err:?}");
    }

    #[test]
    fn decode_rejects_aliases_of_interned_names() {
        let mut b = Bundle::new();
        let name = b.arena.mk_name_path("P");
        let node = b.arena.names[name.0 as usize];
        b.arena.names.push(node);
        assert!(matches!(
            Bundle::decode(&b.encode()),
            Err(FormatError::NonCanonicalName)
        ));

        b.arena.names.pop();
        let NameNode::Str { parent, s } = node else {
            unreachable!()
        };
        let alias = StrId(b.arena.str_spans.len() as u32);
        b.arena.str_spans.push(b.arena.str_spans[s.0 as usize]);
        b.arena.names.push(NameNode::Str { parent, s: alias });
        assert!(matches!(
            Bundle::decode(&b.encode()),
            Err(FormatError::NonCanonicalName)
        ));
    }

    #[test]
    fn decode_rejects_invalid_utf8_string_literal() {
        let mut b = Bundle::new();
        let off = b.arena.str_bytes.len() as u32;
        b.arena.str_bytes.extend_from_slice(&[0xff, 0xfe]);
        let bad_sid = StrId(b.arena.str_spans.len() as u32);
        b.arena.str_spans.push((off, 2));
        let _ = b.arena.mk_lit_str(bad_sid);
        let encoded = b.encode();
        let err = Bundle::decode(&encoded).unwrap_err();
        assert!(matches!(err, FormatError::InvalidUtf8), "got {err:?}");
    }
}
