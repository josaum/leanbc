use crate::dag_codec::{
    CORE_TAG_COUNT, CompiledGrammarRule, DagCodecSpec, MAX_GRAMMAR_HOLES, MAX_PAT_NODES,
    read_pat_node, write_pat_node,
};
use crate::leb::{ByteReader, PackError, fnv1a_64, write_uleb32, write_uleb64};
use alloc::vec::Vec;
use lbc_isa::{ConstId, ExprId};
use lbc_vm::RewriteRule;

pub const LBCP_MAGIC: [u8; 4] = *b"LBCP";
pub const LBCP_VERSION: u16 = 1;

#[repr(u8)]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum CarrierKind {
    PeanoU64 = 1,
    UnboxedWrapper = 2,
    NewtypeTransparent = 3,
    EnumTagU8 = 4,
    UnitZeroSized = 5,
    EmptyUninhabited = 6,
}

impl CarrierKind {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::PeanoU64),
            2 => Some(Self::UnboxedWrapper),
            3 => Some(Self::NewtypeTransparent),
            4 => Some(Self::EnumTagU8),
            5 => Some(Self::UnitZeroSized),
            6 => Some(Self::EmptyUninhabited),
            _ => None,
        }
    }
}

/// Compact Layer-3 hardware carrier lifting entry inside a Certified Extension Pack.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct PackedCarrier {
    pub const_id: ConstId,
    pub kind: CarrierKind,
    /// Arity for `EnumTagU8`, or `carrier_field_idx` for `UnboxedWrapper`.
    pub aux: u16,
    /// Bitmask of constructor fields erased as `Prop` invariants by proof irrelevance.
    pub erased_prop_mask: u64,
    /// Transitive root inductive `ConstId` (e.g. `UInt64 -> BitVec -> Fin -> Nat`).
    pub transitive_root: ConstId,
}

/// Complete portable 3-Layer Certified Extension Pack:
/// - Layer 1 + Layer C: `dag_spec` (DAG Re-Pair grammar rules + 1-instruction Holland Schemas)
/// - Layer 2: `rewrites` (candidate/certified semantic rewrites `L ↦ R`; MUST be re-verified via
///   `lbc_kernel::certify_and_insert_rewrite` at load time so packs add 0 bytes of TCB trust)
/// - Layer 3: `carriers` (zero-name structural algebraic lifting table)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtensionPack {
    pub dag_spec: DagCodecSpec,
    pub rewrites: Vec<RewriteRule>,
    pub carriers: Vec<PackedCarrier>,
}

/// Encodes all 3 layers of an `ExtensionPack` into a compact, self-checksummed `.lbcp` binary.
pub fn encode_extension_pack(pack: &ExtensionPack) -> Vec<u8> {
    let mut out = Vec::with_capacity(256 + pack.rewrites.len() * 24 + pack.carriers.len() * 10);
    out.extend_from_slice(&LBCP_MAGIC);
    out.extend_from_slice(&LBCP_VERSION.to_le_bytes());

    // Section 1: Layer 1 + Layer C (Holland Schemas + DAG Re-Pair Grammar Rules)
    out.extend_from_slice(&pack.dag_spec.core_opcodes);
    for &(m, v) in &pack.dag_spec.holland_schemas {
        out.push(m);
        out.push(v);
    }
    out.push(pack.dag_spec.rules.len() as u8);
    for r in &pack.dag_spec.rules {
        out.push(r.opcode);
        out.push(r.hole_count);
        out.push(r.nodes.len() as u8);
        for &p in &r.nodes {
            write_pat_node(&mut out, p);
        }
    }

    // Section 2: Layer 2 Semantic Rewrite Rules (to be TCB-certified via `is_def_eq` on load)
    write_uleb32(&mut out, pack.rewrites.len() as u32);
    for rw in &pack.rewrites {
        write_uleb32(&mut out, rw.head_const.0);
        write_uleb32(&mut out, rw.num_lparams as u32);
        out.push(rw.hole_types.len() as u8);
        for &ht in &rw.hole_types {
            write_uleb32(&mut out, ht.0);
        }
        out.push(rw.lhs_args.len() as u8);
        for &la in &rw.lhs_args {
            write_uleb32(&mut out, la.0);
        }
        write_uleb32(&mut out, rw.rhs.0);
    }

    // Section 3: Layer 3 Structural Algebraic Carriers
    write_uleb32(&mut out, pack.carriers.len() as u32);
    for c in &pack.carriers {
        write_uleb32(&mut out, c.const_id.0);
        out.push(c.kind as u8);
        write_uleb32(&mut out, c.aux as u32);
        write_uleb64(&mut out, c.erased_prop_mask);
        write_uleb32(&mut out, c.transitive_root.0);
    }

    let csum = fnv1a_64(&out);
    out.extend_from_slice(&csum.to_le_bytes());
    out
}

/// Decodes a `.lbcp` binary blob with FNV-1a 64 integrity checking (`#![no_std]`).
pub fn decode_extension_pack(bytes: &[u8]) -> Result<ExtensionPack, PackError> {
    if bytes.len() < 8 + 4 + 2 + CORE_TAG_COUNT + 16 + 1 {
        return Err(PackError::TooShort);
    }
    let body = &bytes[..bytes.len() - 8];
    let expected = u64::from_le_bytes(bytes[bytes.len() - 8..].try_into().unwrap());
    let actual = fnv1a_64(body);
    if expected != actual {
        return Err(PackError::ChecksumMismatch { expected, actual });
    }

    let mut rd = ByteReader::new(body);
    if rd.take(4)? != LBCP_MAGIC {
        return Err(PackError::BadMagic);
    }
    let ver = rd.read_u16_le()?;
    if ver != LBCP_VERSION {
        return Err(PackError::UnsupportedVersion(ver));
    }

    let mut core_opcodes = [0u8; CORE_TAG_COUNT];
    core_opcodes.copy_from_slice(rd.take(CORE_TAG_COUNT)?);
    let mut holland_schemas = [(0u8, 0u8); 8];
    for slot in &mut holland_schemas {
        slot.0 = rd.read_u8()?;
        slot.1 = rd.read_u8()?;
    }

    let rule_count = rd.read_u8()? as usize;
    let mut rules = Vec::with_capacity(rule_count);
    for _ in 0..rule_count {
        let opcode = rd.read_u8()?;
        let hole_count = rd.read_u8()?;
        let pat_len = rd.read_u8()? as usize;
        if (hole_count as usize) > MAX_GRAMMAR_HOLES || pat_len == 0 || pat_len > MAX_PAT_NODES {
            return Err(PackError::InvalidRule("pack grammar rule bounds"));
        }
        let mut nodes = Vec::with_capacity(pat_len);
        for _ in 0..pat_len {
            nodes.push(read_pat_node(&mut rd)?);
        }
        rules.push(CompiledGrammarRule {
            opcode,
            hole_count,
            nodes,
        });
    }

    let rw_count = rd.read_uleb32()? as usize;
    let mut rewrites = Vec::with_capacity(rw_count);
    for _ in 0..rw_count {
        let head_const = ConstId(rd.read_uleb32()?);
        let num_lparams = u16::try_from(rd.read_uleb32()?)
            .map_err(|_| PackError::InvalidRule("num_lparams overflow"))?;
        let nholes = rd.read_u8()? as usize;
        if nholes > MAX_GRAMMAR_HOLES {
            return Err(PackError::InvalidRule("rewrite hole count > 8"));
        }
        let mut hole_types = Vec::with_capacity(nholes);
        for _ in 0..nholes {
            hole_types.push(ExprId(rd.read_uleb32()?));
        }
        let nargs = rd.read_u8()? as usize;
        let mut lhs_args = Vec::with_capacity(nargs);
        for _ in 0..nargs {
            lhs_args.push(ExprId(rd.read_uleb32()?));
        }
        let rhs = ExprId(rd.read_uleb32()?);
        rewrites.push(RewriteRule {
            head_const,
            num_lparams,
            hole_types,
            lhs_args,
            rhs,
        });
    }

    let carrier_count = rd.read_uleb32()? as usize;
    let mut carriers = Vec::with_capacity(carrier_count);
    for _ in 0..carrier_count {
        let const_id = ConstId(rd.read_uleb32()?);
        let kind_raw = rd.read_u8()?;
        let kind = CarrierKind::from_u8(kind_raw)
            .ok_or(PackError::InvalidRule("unknown algebraic carrier kind"))?;
        let aux = u16::try_from(rd.read_uleb32()?)
            .map_err(|_| PackError::InvalidRule("carrier aux overflow"))?;
        let erased_prop_mask = rd.read_uleb64()?;
        let transitive_root = ConstId(rd.read_uleb32()?);
        carriers.push(PackedCarrier {
            const_id,
            kind,
            aux,
            erased_prop_mask,
            transitive_root,
        });
    }

    Ok(ExtensionPack {
        dag_spec: DagCodecSpec {
            core_opcodes,
            rules,
            holland_schemas,
        },
        rewrites,
        carriers,
    })
}
