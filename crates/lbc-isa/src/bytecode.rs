use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

/// Word offset into `Bundle::code` (`u32::MAX` denotes no compiled bytecode).
#[repr(transparent)]
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
pub struct CodeOffset(pub u32);

impl CodeOffset {
    pub const NONE: Self = Self(u32::MAX);
    #[inline]
    pub fn is_none(self) -> bool {
        self.0 == u32::MAX
    }
}

/// Fixed 32-bit instruction word:
/// `[op: u8 (bits 24..32) | imm24: u24 (bits 0..24)]`.
/// Instructions needing extra operands consume 1+ following raw `u32` words.
#[repr(transparent)]
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct Instr(pub u32);

#[repr(u8)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Op {
    /// `acc = env[env.len() - 1 - imm24]` (De Bruijn index 0 = top of env).
    Access = 0x01,
    /// Push `acc` onto the operand stack.
    Push = 0x02,
    /// `acc = Neutral(Const(const_id, instantiated_lvls), [])`.
    /// `imm24 = const_id`; followed by 1 word: `expr_id` (carrying level args).
    Const = 0x03,
    /// `acc = Sort(instantiated_lvl)`. `imm24 = level_id`.
    Sort = 0x04,
    /// `acc = LitNat(imm24)` (inline fast path for small natural numbers `< 2^24`).
    NatSmall = 0x05,
    /// `acc = LitNat(expr_id)` or `LitStr(expr_id)`. `imm24 = expr_id`.
    LitExpr = 0x06,
    /// `acc = Closure { code: next_word, origin: imm24, env }`.
    Closure = 0x07,
    /// ZAM multi-argument entry: if `imm24` args exist before stack mark, move them into `env`;
    /// otherwise return a partial `Closure` capturing remaining args.
    /// Followed by 1 word: `origin_expr_id`.
    Grab = 0x08,
    /// Apply `acc` to `imm24` arguments on the operand stack (topmost = first arg).
    Apply = 0x09,
    /// Tail-call variant of `Apply` (reuses stack frame when calling a closure).
    TailApply = 0x0A,
    /// Push `acc` into `env` (ζ-reduction for `let`).
    LetPush = 0x0B,
    /// Pop `imm24` entries from `env`.
    EnvPop = 0x0C,
    /// `acc = Pi { origin: imm24, env }`.
    MakePi = 0x0D,
    /// Project field `imm24` from struct `acc` (followed by 1 word: `type_const_id`).
    Proj = 0x0E,
    /// Execute a compiled `ExprId` directly via `acc` fallback (`imm24 = expr_id`).
    EvalExpr = 0x0F,
    /// Kernel-sound `Nat` primitive op (`imm24 = NatOp as u32`, pops 1 or 2 args).
    NatOp = 0x10,
    /// Return `acc` from current bytecode chunk / WHNF frame.
    Return = 0x11,
}

impl Op {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0x01 => Some(Self::Access),
            0x02 => Some(Self::Push),
            0x03 => Some(Self::Const),
            0x04 => Some(Self::Sort),
            0x05 => Some(Self::NatSmall),
            0x06 => Some(Self::LitExpr),
            0x07 => Some(Self::Closure),
            0x08 => Some(Self::Grab),
            0x09 => Some(Self::Apply),
            0x0A => Some(Self::TailApply),
            0x0B => Some(Self::LetPush),
            0x0C => Some(Self::EnvPop),
            0x0D => Some(Self::MakePi),
            0x0E => Some(Self::Proj),
            0x0F => Some(Self::EvalExpr),
            0x10 => Some(Self::NatOp),
            0x11 => Some(Self::Return),
            _ => None,
        }
    }

    #[inline]
    pub fn extra_words(self) -> usize {
        match self {
            Self::Const | Self::Closure | Self::Grab | Self::Proj => 1,
            _ => 0,
        }
    }
}

#[repr(u8)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum NatOp {
    Add = 0,
    Sub = 1,
    Mul = 2,
    Div = 3,
    Mod = 4,
    Pow = 5,
    Beq = 6,
    Ble = 7,
    Gcd = 8,
    Land = 9,
    Lor = 10,
    Xor = 11,
    ShiftLeft = 12,
    ShiftRight = 13,
}

impl NatOp {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Add),
            1 => Some(Self::Sub),
            2 => Some(Self::Mul),
            3 => Some(Self::Div),
            4 => Some(Self::Mod),
            5 => Some(Self::Pow),
            6 => Some(Self::Beq),
            7 => Some(Self::Ble),
            8 => Some(Self::Gcd),
            9 => Some(Self::Land),
            10 => Some(Self::Lor),
            11 => Some(Self::Xor),
            12 => Some(Self::ShiftLeft),
            13 => Some(Self::ShiftRight),
            _ => None,
        }
    }
}

impl Instr {
    #[inline]
    pub const fn pack(op: Op, imm24: u32) -> Self {
        Self(((op as u32) << 24) | (imm24 & 0x00ff_ffff))
    }

    #[inline]
    pub fn op(self) -> Option<Op> {
        Op::from_u8((self.0 >> 24) as u8)
    }

    #[inline]
    pub const fn imm24(self) -> u32 {
        self.0 & 0x00ff_ffff
    }
}

/// Emit helper for building `.code` sections.
#[derive(Default, Clone, Debug)]
pub struct CodeBuilder {
    pub words: Vec<u32>,
}

impl CodeBuilder {
    pub fn new() -> Self {
        Self { words: Vec::new() }
    }

    #[inline]
    pub fn pos(&self) -> CodeOffset {
        CodeOffset(self.words.len() as u32)
    }

    #[inline]
    pub fn emit(&mut self, op: Op, imm24: u32) {
        self.words.push(Instr::pack(op, imm24).0);
    }

    #[inline]
    pub fn emit_word(&mut self, w: u32) {
        self.words.push(w);
    }
}

/// Disassemble a bytecode chunk starting at `start` until `RETURN` (or `max_insns`).
pub fn disasm_chunk(code: &[u32], start: CodeOffset, max_insns: usize) -> String {
    if start.is_none() || (start.0 as usize) >= code.len() {
        return String::from("<no bytecode>");
    }
    let mut out = String::new();
    let mut pc = start.0 as usize;
    let mut count = 0usize;
    while pc < code.len() && count < max_insns {
        let addr = pc;
        let instr = Instr(code[pc]);
        pc += 1;
        count += 1;
        let imm = instr.imm24();
        match instr.op() {
            Some(Op::Access) => out.push_str(&format!("{addr:06x}: ACCESS     bvar({imm})\n")),
            Some(Op::Push) => out.push_str(&format!("{addr:06x}: PUSH\n")),
            Some(Op::Const) => {
                let expr_id = code.get(pc).copied().unwrap_or(0);
                pc += 1;
                out.push_str(&format!("{addr:06x}: CONST      #c{imm} (expr={expr_id})\n"));
            }
            Some(Op::Sort) => out.push_str(&format!("{addr:06x}: SORT       lvl({imm})\n")),
            Some(Op::NatSmall) => out.push_str(&format!("{addr:06x}: NAT_SMALL  {imm}\n")),
            Some(Op::LitExpr) => out.push_str(&format!("{addr:06x}: LIT_EXPR   expr({imm})\n")),
            Some(Op::Closure) => {
                let target = code.get(pc).copied().unwrap_or(0);
                pc += 1;
                out.push_str(&format!(
                    "{addr:06x}: CLOSURE    @0x{target:06x} (origin=expr({imm}))\n"
                ));
            }
            Some(Op::Grab) => {
                let origin = code.get(pc).copied().unwrap_or(0);
                pc += 1;
                out.push_str(&format!(
                    "{addr:06x}: GRAB       arity={imm} (origin=expr({origin}))\n"
                ));
            }
            Some(Op::Apply) => out.push_str(&format!("{addr:06x}: APPLY      argc={imm}\n")),
            Some(Op::TailApply) => out.push_str(&format!("{addr:06x}: TAIL_APPLY argc={imm}\n")),
            Some(Op::LetPush) => out.push_str(&format!("{addr:06x}: LET_PUSH\n")),
            Some(Op::EnvPop) => out.push_str(&format!("{addr:06x}: ENV_POP    n={imm}\n")),
            Some(Op::MakePi) => out.push_str(&format!("{addr:06x}: MAKE_PI    expr({imm})\n")),
            Some(Op::Proj) => {
                let type_cid = code.get(pc).copied().unwrap_or(0);
                pc += 1;
                out.push_str(&format!("{addr:06x}: PROJ       #c{type_cid}.{imm}\n"));
            }
            Some(Op::EvalExpr) => out.push_str(&format!("{addr:06x}: EVAL_EXPR  expr({imm})\n")),
            Some(Op::NatOp) => out.push_str(&format!("{addr:06x}: NAT_OP     op={imm}\n")),
            Some(Op::Return) => {
                out.push_str(&format!("{addr:06x}: RETURN\n"));
                break;
            }
            None => {
                out.push_str(&format!("{addr:06x}: <INVALID 0x{:08x}>\n", instr.0));
                break;
            }
        }
    }
    out
}
