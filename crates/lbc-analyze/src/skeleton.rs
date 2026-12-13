use crate::digest::CorpusIndex;
use crate::taint::decl_flags;
use core::fmt::{self, Write};
use lbc_isa::{Arena, ConstId, ConstantInfo, ExprId, ExprKind};

/// Losslessly extrude a compact, proof-free canonical skeleton directly from `PermArena`
/// for auditing multi-page formalizations without tactic noise.
///
/// Prints machine-audited badges (`CUSTOM_AXIOM_TAINT`, `SORRY_TAINT`, `UNUSED_HYP`,
/// `REFUTATION`, `TRIVIAL_BODY`, `std=...`, `nodes=...`), canonical types, `def` bodies,
/// and `inductive` constructors, while omitting pruned `theorem` proof terms.
pub fn export_skeleton<W: Write>(
    arena: &Arena,
    decls: &[ConstantInfo],
    index: &CorpusIndex,
    ids: &[ConstId],
    out: &mut W,
) -> fmt::Result {
    for &cid in ids {
        let Some(decl) = decls.get(cid.0 as usize) else {
            continue;
        };
        let h = decl.header();

        // Emit machine-audited badge header line.
        write!(out, "-- [id={}", cid.0)?;
        if let Some(d) = index.get(cid) {
            if (d.flags & decl_flags::USES_CUSTOM_AXIOM) != 0 {
                write!(out, " CUSTOM_AXIOM_TAINT")?;
            }
            if (d.flags & decl_flags::USES_SORRY) != 0 {
                write!(out, " SORRY_TAINT")?;
            }
            if (d.flags & decl_flags::UNUSED_PROOF_HYP) != 0 {
                write!(out, " UNUSED_HYP")?;
            }
            if (d.flags & decl_flags::IS_REFUTATION) != 0 {
                write!(out, " REFUTATION")?;
            }
            if (d.flags & decl_flags::TRIVIAL_DEF_BODY) != 0 {
                write!(out, " TRIVIAL_BODY")?;
            }
            if d.taint.uses_std_axioms() {
                write!(out, " std=")?;
                let mut first = true;
                if d.taint.uses_propext() {
                    write!(out, "propext")?;
                    first = false;
                }
                if d.taint.uses_choice() {
                    if !first {
                        write!(out, ",")?;
                    }
                    write!(out, "choice")?;
                    first = false;
                }
                if d.taint.uses_quot_sound() {
                    if !first {
                        write!(out, ",")?;
                    }
                    write!(out, "quot")?;
                }
            }
            writeln!(out, " nodes={}]", d.dag_nodes)?;
        } else {
            writeln!(out, "]")?;
        }

        write!(out, "{} {}", decl.kind_str(), arena.format_name(h.name))?;
        if !h.level_params.is_empty() {
            write!(out, ".{{")?;
            for (i, &lp) in h.level_params.iter().enumerate() {
                if i > 0 {
                    write!(out, ", ")?;
                }
                write!(out, "{}", arena.format_name(lp))?;
            }
            write!(out, "}}")?;
        }
        write!(out, " : ")?;
        write_perm_expr(arena, decls, h.ty, out, 0)?;

        match decl {
            ConstantInfo::Def(v) => {
                write!(out, " := ")?;
                write_perm_expr(arena, decls, v.value, out, 0)?;
                writeln!(out, "\n")?;
            }
            ConstantInfo::Induct(v) => {
                writeln!(out)?;
                for &ctor_id in &v.ctors {
                    if let Some(ConstantInfo::Ctor(cv)) = decls.get(ctor_id.0 as usize) {
                        write!(out, "  | {} : ", arena.format_name(cv.header.name))?;
                        write_perm_expr(arena, decls, cv.header.ty, out, 0)?;
                        writeln!(out)?;
                    }
                }
                writeln!(out)?;
            }
            // Theorems, Opaques, Axioms, Quots, Ctors, Recs: type-only canonical interface.
            _ => {
                writeln!(out, "\n")?;
            }
        }
    }
    Ok(())
}

fn write_perm_expr<W: Write>(
    arena: &Arena,
    decls: &[ConstantInfo],
    id: ExprId,
    out: &mut W,
    depth: u32,
) -> fmt::Result {
    assert!(
        !id.is_scratch(),
        "export_skeleton must read exclusively from PermArena (got scratch ExprId #{})",
        id.0
    );
    match arena.expr_kind(id) {
        ExprKind::BVar(idx) => {
            if idx < depth {
                write!(out, "x{}", depth - 1 - idx)
            } else {
                write!(out, "#{}", idx)
            }
        }
        ExprKind::FVar(fid) => write!(out, "fvar_{fid}"),
        ExprKind::Sort(u) => write!(out, "Sort({})", arena.format_level(u)),
        ExprKind::Const { id: cid, levels } => {
            if let Some(d) = decls.get(cid.0 as usize) {
                write!(out, "{}", arena.format_name(d.header().name))?;
            } else {
                write!(out, "#c{}", cid.0)?;
            }
            if !levels.is_empty() {
                write!(out, ".{{")?;
                for (i, &l) in levels.iter().enumerate() {
                    if i > 0 {
                        write!(out, ", ")?;
                    }
                    write!(out, "{}", arena.format_level(l))?;
                }
                write!(out, "}}")?;
            }
            Ok(())
        }
        ExprKind::App { fn_expr, arg } => {
            write!(out, "(")?;
            write_perm_expr(arena, decls, fn_expr, out, depth)?;
            write!(out, " ")?;
            write_perm_expr(arena, decls, arg, out, depth)?;
            write!(out, ")")
        }
        ExprKind::Lam {
            binder_type, body, ..
        } => {
            write!(out, "(fun x{depth} : ")?;
            write_perm_expr(arena, decls, binder_type, out, depth)?;
            write!(out, " => ")?;
            write_perm_expr(arena, decls, body, out, depth + 1)?;
            write!(out, ")")
        }
        ExprKind::Pi {
            binder_type, body, ..
        } => {
            write!(out, "(∀ x{depth} : ")?;
            write_perm_expr(arena, decls, binder_type, out, depth)?;
            write!(out, ", ")?;
            write_perm_expr(arena, decls, body, out, depth + 1)?;
            write!(out, ")")
        }
        ExprKind::Let { ty, val, body, .. } => {
            write!(out, "(let x{depth} : ")?;
            write_perm_expr(arena, decls, ty, out, depth)?;
            write!(out, " := ")?;
            write_perm_expr(arena, decls, val, out, depth)?;
            write!(out, "; ")?;
            write_perm_expr(arena, decls, body, out, depth + 1)?;
            write!(out, ")")
        }
        ExprKind::LitNatSmall(v) => write!(out, "{v}"),
        ExprKind::LitNatBig(bid) => write!(out, "{}", arena.get_bignat(bid)),
        ExprKind::LitStr(sid) => write!(out, "{:?}", arena.get_str(sid)),
        ExprKind::Proj {
            field_idx,
            struct_expr,
            ..
        } => {
            write_perm_expr(arena, decls, struct_expr, out, depth)?;
            write!(out, ".{field_idx}")
        }
    }
}
