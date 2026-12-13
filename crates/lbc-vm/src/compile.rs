use alloc::vec::Vec;
use lbc_isa::bytecode::CodeBuilder;
use lbc_isa::{Arena, CodeOffset, ConstantInfo, ExprId, ExprKind, Op};

/// `#![no_std]` reusable scratch buffers for TCB bytecode compilation (zero steady-state allocs).
#[derive(Clone, Default, Debug)]
pub struct CompileScratch {
    args: Vec<ExprId>,
    deferred: Vec<(usize, ExprId)>,
}

impl CompileScratch {
    pub fn new() -> Self {
        Self {
            args: Vec::with_capacity(32),
            deferred: Vec::with_capacity(64),
        }
    }
}

/// Compile a single expression root into call-by-name ZAM bytecode inside `cb` (TCB-verified).
///
/// Only compiles `PermArena` roots with `ExprId`s fitting in 24-bit immediates; returns
/// `CodeOffset::NONE` if any sub-expression exceeds the 24-bit encoding range (falling back
/// safely to tree interpretation in `lbc-vm`).
pub fn compile_chunk(
    arena: &Arena,
    root: ExprId,
    cb: &mut CodeBuilder,
    scratch: &mut CompileScratch,
) -> CodeOffset {
    if arena.exprs.len() >= (1 << 24) || arena.levels.len() >= (1 << 24) {
        return CodeOffset::NONE;
    }
    let entry = cb.pos();
    scratch.deferred.clear();

    let (arity, body) = peel_lams(arena, root);
    if arity > 0 {
        cb.emit(Op::Grab, arity);
        cb.emit_word(root.0);
    }
    compile_body(arena, body, true, cb, &mut scratch.args, &mut scratch.deferred);
    cb.emit(Op::Return, 0);

    let mut i = 0;
    while i < scratch.deferred.len() {
        let (patch_idx, lam_expr) = scratch.deferred[i];
        i += 1;
        let sub_entry = cb.pos();
        cb.words[patch_idx] = sub_entry.0;
        let (sub_arity, sub_body) = peel_lams(arena, lam_expr);
        cb.emit(Op::Grab, sub_arity.max(1));
        cb.emit_word(lam_expr.0);
        compile_body(
            arena,
            sub_body,
            true,
            cb,
            &mut scratch.args,
            &mut scratch.deferred,
        );
        cb.emit(Op::Return, 0);
    }
    entry
}

/// Recompile ALL `Def.value` and `Rec.rules[i].rhs` bytecode chunks inside the TCB,
/// completely discarding untrusted `.lbc` bytecode sections so bytecode can never diverge
/// from the kernel-verified expression terms.
pub fn recompile_trusted_bytecode(arena: &Arena, decls: &mut [ConstantInfo]) -> Vec<u32> {
    let mut cb = CodeBuilder::new();
    let mut scratch = CompileScratch::new();
    for d in decls.iter_mut() {
        match d {
            ConstantInfo::Def(v) => {
                v.code = compile_chunk(arena, v.value, &mut cb, &mut scratch);
            }
            ConstantInfo::Rec(v) => {
                for rule in &mut v.rules {
                    rule.rhs_code = compile_chunk(arena, rule.rhs, &mut cb, &mut scratch);
                }
            }
            _ => {}
        }
    }
    cb.words
}

#[inline]
fn peel_lams(arena: &Arena, mut e: ExprId) -> (u32, ExprId) {
    let mut arity = 0u32;
    while let ExprKind::Lam { body, .. } = arena.expr_kind(e) {
        arity += 1;
        e = body;
    }
    (arity, e)
}

fn compile_body(
    arena: &Arena,
    e: ExprId,
    tail: bool,
    cb: &mut CodeBuilder,
    args_buf: &mut Vec<ExprId>,
    deferred: &mut Vec<(usize, ExprId)>,
) {
    match arena.expr_kind(e) {
        ExprKind::BVar(idx) => cb.emit(Op::Access, idx),
        ExprKind::FVar(_) => cb.emit(Op::EvalExpr, e.0),
        ExprKind::Sort(l) => cb.emit(Op::Sort, l.0),
        ExprKind::Const { id, .. } => {
            cb.emit(Op::Const, id.0);
            cb.emit_word(e.0);
        }
        ExprKind::LitNatSmall(v) if v < (1 << 24) => cb.emit(Op::NatSmall, v as u32),
        ExprKind::LitNatSmall(_) | ExprKind::LitNatBig(_) | ExprKind::LitStr(_) => {
            cb.emit(Op::LitExpr, e.0);
        }
        ExprKind::Pi { .. } => cb.emit(Op::MakePi, e.0),
        ExprKind::Lam { .. } => {
            cb.emit(Op::Closure, e.0);
            let patch_idx = cb.words.len();
            cb.emit_word(0);
            deferred.push((patch_idx, e));
        }
        ExprKind::Let { val, body, .. } => {
            emit_lazy_arg(arena, val, cb);
            cb.emit(Op::LetPush, 0);
            compile_body(arena, body, tail, cb, args_buf, deferred);
            if !tail {
                cb.emit(Op::EnvPop, 1);
            }
        }
        ExprKind::Proj {
            type_id,
            field_idx,
            struct_expr,
        } => {
            compile_body(arena, struct_expr, false, cb, args_buf, deferred);
            cb.emit(Op::Proj, field_idx);
            cb.emit_word(type_id.0);
        }
        ExprKind::App { .. } => {
            let start = args_buf.len();
            let mut head = e;
            while let ExprKind::App { fn_expr, arg } = arena.expr_kind(head) {
                args_buf.push(arg);
                head = fn_expr;
            }
            let argc = args_buf.len() - start;
            // A tail call with lambda branches can share a single environment
            // and substitute all arguments in one pass. Leave long application
            // spines on the iterative bytecode path.
            if tail
                && argc <= 16
                && matches!(
                    arena.expr_kind(head),
                    ExprKind::Const { .. } | ExprKind::BVar(_)
                )
                && args_buf[start..]
                    .iter()
                    .any(|&arg| matches!(arena.expr_kind(arg), ExprKind::Lam { .. }))
            {
                args_buf.truncate(start);
                cb.emit(Op::EvalExpr, e.0);
                return;
            }
            for &arg in &args_buf[start..] {
                emit_lazy_arg(arena, arg, cb);
                cb.emit(Op::Push, 0);
            }
            args_buf.truncate(start);
            compile_body(arena, head, false, cb, args_buf, deferred);
            let op = if tail { Op::TailApply } else { Op::Apply };
            cb.emit(op, argc as u32);
        }
    }
}

#[inline(always)]
fn emit_lazy_arg(arena: &Arena, arg: ExprId, cb: &mut CodeBuilder) {
    match arena.expr_kind(arg) {
        ExprKind::BVar(idx) => cb.emit(Op::Access, idx),
        ExprKind::Sort(l) => cb.emit(Op::Sort, l.0),
        ExprKind::LitNatSmall(v) if v < (1 << 24) => cb.emit(Op::NatSmall, v as u32),
        ExprKind::LitNatSmall(_) | ExprKind::LitNatBig(_) | ExprKind::LitStr(_) => {
            cb.emit(Op::LitExpr, arg.0);
        }
        ExprKind::Const { id, .. } => {
            cb.emit(Op::Const, id.0);
            cb.emit_word(arg.0);
        }
        _ => cb.emit(Op::EvalExpr, arg.0),
    }
}
