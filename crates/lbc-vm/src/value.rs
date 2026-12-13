use crate::subst::instantiate_env;
use alloc::boxed::Box;
use alloc::vec::Vec;
use lbc_isa::{Arena, BigNat, CodeOffset, ConstId, ExprId, LevelId, StrId};

#[derive(Clone, Debug)]
pub enum NeutralHead {
    FVar(u32),
    Const {
        id: ConstId,
        levels: Vec<LevelId>,
    },
    Sort(LevelId),
    LitStr(StrId),
    Proj {
        type_id: ConstId,
        field_idx: u32,
        struct_val: Box<VmVal>,
    },
    Pi {
        origin: ExprId,
        env: Vec<VmVal>,
        lvl_args: Vec<LevelId>,
    },
}

/// Open-term runtime value manipulated by the ZAM bytecode reduction VM.
#[derive(Clone, Debug)]
pub enum VmVal {
    /// Lazy unreduced arena expression (used for unevaluated arguments/spines).
    Expr(ExprId),
    /// Unboxed arbitrary-precision natural number literal.
    Nat(BigNat),
    /// Lazy call-by-name thunk capturing a subexpression with its lexical environment.
    Thunk {
        expr: ExprId,
        env: Vec<VmVal>,
        lvl_args: Vec<LevelId>,
    },
    /// Compiled bytecode lambda closure retaining its source `origin` ExprId for exact readback.
    Closure {
        /// PC immediately after the `GRAB` instruction.
        code: CodeOffset,
        /// Remaining arguments required to saturate this `GRAB` frame.
        remaining: u32,
        /// Source `Lam` expression corresponding to the remaining binders.
        origin: ExprId,
        /// Captured De Bruijn environment (`[outermost, ..., innermost]`).
        env: Vec<VmVal>,
        /// Captured declaration universe level arguments.
        lvl_args: Vec<LevelId>,
    },
    /// Stuck / neutral WHNF application spine `(head spine[0] spine[1] ...)`.
    Neutral {
        head: NeutralHead,
        spine: Vec<VmVal>,
    },
}

impl VmVal {
    /// Readback (`quote`): converts any VM value back into a canonical hash-consed `ExprId`.
    pub fn quote(&self, arena: &mut Arena) -> ExprId {
        match self {
            Self::Expr(e) => *e,
            Self::Nat(n) => arena.mk_lit_nat(n.clone()),
            Self::Thunk {
                expr: origin,
                env,
                lvl_args,
            }
            | Self::Closure {
                origin,
                env,
                lvl_args,
                ..
            } => instantiate_env(arena, *origin, env, lvl_args, |a, v| v.quote(a)),
            Self::Neutral { head, spine } => {
                let mut cur = match head {
                    NeutralHead::FVar(id) => arena.mk_fvar(*id),
                    NeutralHead::Const { id, levels } => arena.mk_const(*id, levels),
                    NeutralHead::Sort(l) => arena.mk_sort(*l),
                    NeutralHead::LitStr(s) => arena.mk_lit_str(*s),
                    NeutralHead::Proj {
                        type_id,
                        field_idx,
                        struct_val,
                    } => {
                        let se = struct_val.quote(arena);
                        arena.mk_proj(*type_id, *field_idx, se)
                    }
                    NeutralHead::Pi {
                        origin,
                        env,
                        lvl_args,
                    } => instantiate_env(arena, *origin, env, lvl_args, |a, v| v.quote(a)),
                };
                for arg in spine {
                    let ae = arg.quote(arena);
                    cur = arena.mk_app(cur, ae);
                }
                cur
            }
        }
    }
}
