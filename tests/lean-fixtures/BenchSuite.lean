prelude
import Init.Core

-- Comprehensive Lean 4.36 differential verification & benchmark fixture for leanbc.
set_option maxRecDepth 4096

-- 1. Universe polymorphism (Sort u, max, imax)
universe u v
def polyId {α : Sort u} (x : α) : α := x
def polyConst {α : Sort u} {β : Sort v} (a : α) (_ : β) : α := a
theorem polyId_eq {α : Sort u} (x : α) : polyId x = x := rfl

-- 2. Structures, projections, structure-eta, lambda-eta
structure Pair (α : Type u) (β : Type v) where
  fst : α
  snd : β

theorem pair_eta {α : Type u} {β : Type v} (p : Pair α β) :
    Pair.mk p.fst p.snd = p := rfl

theorem lam_eta {α : Type u} {β : Type v} (f : α → β) :
    (fun x => f x) = f := rfl

-- 3. Proof irrelevance & K-like reduction on Eq.rec
theorem proof_irrel_test (P : Prop) (h1 h2 : P) : h1 = h2 := rfl

theorem k_rule_test {α : Type u} (a : α) (h : a = a) (P : α → Type v) (x : P a) :
    @Eq.rec α a (fun b _ => P b) x a h = x := rfl

-- 4. Mutual & indexed inductives
mutual
  inductive MyEven : Nat → Prop
    | zero : MyEven 0
    | succ {n} : MyOdd n → MyEven (n + 1)
  inductive MyOdd : Nat → Prop
    | succ {n} : MyEven n → MyOdd (n + 1)
end

theorem four_is_even : MyEven 4 :=
  MyEven.succ (MyOdd.succ (MyEven.succ (MyOdd.succ MyEven.zero)))

inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)

def vecHead {α : Type u} {n : Nat} : Vec α (n + 1) → α
  | Vec.cons x _ => x

theorem vec_head_eq : vecHead (Vec.cons 42 (Vec.cons 7 Vec.nil)) = 42 := rfl

-- 5. Quotients (Quot.lift computation)
def mod2Rel (a b : Nat) : Prop := a % 2 = b % 2
def Mod2 : Type := Quot mod2Rel
def mod2Val : Mod2 → Nat :=
  Quot.lift (fun n => n % 2) (fun _ _ h => h)

theorem quot_lift_comp : mod2Val (Quot.mk mod2Rel 17) = 1 := rfl

-- 6. Large (>128-bit) LeanMPZ arithmetic
def bigA : Nat := 0x123456789abcdef0fedcba9876543210
def bigB : Nat := 0x0fedcba9876543210123456789abcdef
theorem big_nat_mul_div : Nat.div (Nat.mul bigA bigB) bigB = bigA := rfl
theorem big_nat_mul_mod : Nat.mod (Nat.add (Nat.mul bigA bigB) 123456789) bigB = 123456789 := rfl

-- 7. Structural computational reflection (Ackermann, modular exponentiation, Fibonacci)
def ackStep (f : Nat → Nat) : Nat → Nat
  | 0 => f 1
  | n + 1 => f (ackStep f n)

def ack : Nat → Nat → Nat
  | 0, n => Nat.succ n
  | m + 1, n => ackStep (ack m) n

theorem ack_2_4 : ack 2 4 = 11 := rfl
theorem ack_3_1 : ack 3 1 = 13 := rfl

def modPowAux (m : Nat) : Nat → Nat → Nat → Nat
  | 0, acc, _ => acc
  | k + 1, acc, b => modPowAux m k (Nat.mod (Nat.mul acc b) m) b

def modPow (base exp m : Nat) : Nat :=
  modPowAux m exp 1 (Nat.mod base m)

theorem fermat_little_31 : modPow 3 30 31 = 1 := rfl
theorem fermat_little_97 : modPow 3 96 97 = 1 := rfl

def fibAux : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | n + 1, a, b => fibAux n b (Nat.add a b)

def fib (n : Nat) : Nat := fibAux n 0 1
theorem fib_30 : fib 30 = 832040 := rfl
theorem fib_80 : fib 80 = 23416728348467685 := rfl

-- 8. Private helper + theorem (exercises Lean 4.36 .olean.private)
private def secretAdd (x y : Nat) : Nat := x + y + 1
private theorem secretAdd_check : secretAdd 20 21 = 42 := rfl
theorem publicUsesPrivate : secretAdd 100 200 = 301 := rfl
