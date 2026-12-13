use alloc::string::String;
use core::fmt;
use lbc_isa::{Arena, ConstId, ExprId, NameId};
use lbc_vm::VmError;

/// The C/WASM API only reports status codes. Let status-only builds omit
/// the name formatter while keeping all checks and error variants intact.
#[inline]
pub(crate) fn diagnostic_name(arena: &Arena, name: NameId) -> String {
    if cfg!(feature = "diagnostic-names") {
        arena.format_name(name)
    } else {
        String::new()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum KernelError {
    Vm {
        const_name: String,
        err: VmError,
    },
    UnknownConst(ConstId),
    DuplicateDeclaration(String),
    UnexpectedBVar(u32),
    UnknownFVar(u32),
    LevelArityMismatch {
        const_id: ConstId,
        expected: usize,
        actual: usize,
    },
    DuplicateLevelParam(ConstId),
    UnboundLevelParam(ConstId),
    FreeVarInInput(ConstId),
    LooseBVarInInput(ConstId),
    ForwardOrSelfRef {
        decl: ConstId,
        target: ConstId,
    },
    InvalidConstructor {
        name: String,
        reason: &'static str,
    },
    ExpectedSort(ExprId),
    ExpectedPi {
        const_name: String,
        got: ExprId,
    },
    TypeMismatch {
        const_name: String,
        expected: ExprId,
        actual: ExprId,
    },
    InvalidProj {
        type_id: ConstId,
        field_idx: u32,
        reason: &'static str,
    },
    PropEliminationForbidden {
        const_name: String,
        detail: &'static str,
    },
    UnsafeDependency {
        safe_const: String,
        unsafe_dep: ConstId,
    },
    InvalidInductive {
        name: String,
        reason: &'static str,
    },
    NonStrictlyPositive {
        induct: String,
        ctor: String,
    },
    InvalidRecursor {
        name: String,
        reason: &'static str,
    },
    InvalidQuot {
        name: String,
        reason: &'static str,
    },
    MissingWellKnown(&'static str),
    RecursionLimit(&'static str),
}

impl From<VmError> for KernelError {
    fn from(err: VmError) -> Self {
        Self::Vm {
            const_name: String::new(),
            err,
        }
    }
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Vm { const_name, err } => {
                if const_name.is_empty() {
                    write!(f, "VM error: {err}")
                } else {
                    write!(f, "VM error in `{const_name}`: {err}")
                }
            }
            Self::UnknownConst(c) => write!(f, "unknown constant {c}"),
            Self::DuplicateDeclaration(name) => write!(f, "duplicate declaration `{name}`"),
            Self::UnexpectedBVar(i) => write!(f, "unbound de Bruijn index #{i}"),
            Self::UnknownFVar(i) => write!(f, "unknown local fvar #{i}"),
            Self::LevelArityMismatch {
                const_id,
                expected,
                actual,
            } => write!(
                f,
                "universe level arity mismatch for {const_id}: expected {expected}, got {actual}"
            ),
            Self::DuplicateLevelParam(c) => write!(f, "duplicate universe parameter in {c}"),
            Self::UnboundLevelParam(c) => write!(f, "unbound universe parameter in {c}"),
            Self::FreeVarInInput(c) => write!(f, "unexpected free variable in top-level declaration {c}"),
            Self::LooseBVarInInput(c) => write!(f, "unbound de Bruijn variable in top-level declaration {c}"),
            Self::ForwardOrSelfRef { decl, target } => {
                write!(f, "forbidden self/forward reference from {decl} to {target}")
            }
            Self::InvalidConstructor { name, reason } => {
                write!(f, "invalid constructor `{name}`: {reason}")
            }
            Self::ExpectedSort(e) => write!(f, "expected Sort, got expr #{}", e.0),
            Self::ExpectedPi { const_name, got } => {
                write!(f, "expected Pi type in `{const_name}`, got expr #{}", got.0)
            }
            Self::TypeMismatch {
                const_name,
                expected,
                actual,
            } => write!(
                f,
                "type mismatch in `{const_name}`: expected expr #{}, got expr #{}",
                expected.0, actual.0
            ),
            Self::InvalidProj {
                type_id,
                field_idx,
                reason,
            } => write!(f, "invalid projection {type_id}.{field_idx}: {reason}"),
            Self::PropEliminationForbidden { const_name, detail } => {
                write!(f, "illegal Prop elimination in `{const_name}`: {detail}")
            }
            Self::UnsafeDependency {
                safe_const,
                unsafe_dep,
            } => write!(
                f,
                "safe declaration `{safe_const}` depends on unsafe constant {unsafe_dep}"
            ),
            Self::InvalidInductive { name, reason } => {
                write!(f, "invalid inductive `{name}`: {reason}")
            }
            Self::NonStrictlyPositive { induct, ctor } => {
                write!(
                    f,
                    "strict positivity violation for `{induct}` in constructor `{ctor}`"
                )
            }
            Self::InvalidRecursor { name, reason } => {
                write!(f, "invalid recursor `{name}`: {reason}")
            }
            Self::InvalidQuot { name, reason } => write!(f, "invalid quotient `{name}`: {reason}"),
            Self::MissingWellKnown(what) => write!(f, "missing well-known type `{what}`"),
            Self::RecursionLimit(c) => write!(f, "kernel recursion depth limit exceeded in `{c}`"),
        }
    }
}
