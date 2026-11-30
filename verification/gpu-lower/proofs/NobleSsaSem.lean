import Std.Tactic.BVDecide

/-!
# Formal Denotational Semantics of `noble-ssa/0` (`GPU-HW-45A`)

Total, UB-free, poison-free `BitVec 64` denotational semantics for all 12 scalar
operations of `noble-ssa/0` matching `tools/noble-gpu-lower/src/nssa_module.rs`
and `tools/noble-gpu-lower/src/ssa_surface.rs` bit-for-bit:

1. `i64.add` — wrapping 64-bit two's complement addition (`a + b`)
2. `i64.sub` — wrapping 64-bit two's complement subtraction (`a - b`)
3. `i64.mul` — wrapping 64-bit two's complement multiplication (`a * b`)
4. `i64.neg` — wrapping 64-bit two's complement negation (`0#64 - a`)
5. `i64.xor` — bitwise XOR (`a ^^^ b`)
6. `i64.and` — bitwise AND (`a &&& b`)
7. `i64.or`  — bitwise OR (`a ||| b`)
8. `i64.shl` — left shift with shift amount masked `& 63` (`a <<< (b &&& 63#64)`)
9. `i64.shr` — logical unsigned right shift with shift amount masked `& 63` (`a >>> (b &&& 63#64)`)
10. `i64.lt` — signed less-than returning `1#64` or `0#64` (`if BitVec.slt a b then 1#64 else 0#64`)
11. `i64.eq` — equality returning `1#64` or `0#64` (`if a == b then 1#64 else 0#64`)
12. `if`     — branch selecting `then` when `cond != 0#64` else `else`

All definitions are marked `@[simp]` so concrete `Program` / `Expr` terms reduce
directly to pure `BitVec 64` expressions suitable for Lean 4.35 `bv_decide`.
-/

namespace NobleSsaSem

/-- An operand in a `noble-ssa/0` statement: either an SSA variable ID or a 64-bit immediate. -/
inductive Operand where
  | var (id : Nat)
  | imm (val : BitVec 64)
  deriving Repr, DecidableEq

/-- The 10 binary scalar `i64` operations of `noble-ssa/0`. -/
inductive BinOp where
  | add
  | sub
  | mul
  | xor
  | and
  | or
  | shl
  | shr
  | lt
  | eq
  deriving Repr, DecidableEq

/-- The unary scalar `i64` operation of `noble-ssa/0`. -/
inductive UnOp where
  | neg
  deriving Repr, DecidableEq

/-- Structured SSA statements of `noble-ssa/0`, including nested `if` blocks. -/
inductive Stmt where
  | bin (dst : Nat) (op : BinOp) (lhs rhs : Operand)
  | un (dst : Nat) (op : UnOp) (arg : Operand)
  | ite (dst : Nat) (cond : Operand)
        (thenStmts : List Stmt) (thenYield : Operand)
        (elseStmts : List Stmt) (elseYield : Operand)
  deriving Repr

/-- A scalar `noble-ssa/0` function body: a sequence of SSA statements plus the returned operand.
Function parameters `%p0, %p1, ...` occupy variable IDs `0, 1, ...` in order. -/
structure Program where
  stmts : List Stmt
  ret : Operand
  deriving Repr

/-- Expression-tree AST covering all 12 `noble-ssa/0` operations directly. -/
inductive Expr where
  | param (idx : Nat)
  | imm (val : BitVec 64)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  | xor (a b : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | shl (a b : Expr)
  | shr (a b : Expr)
  | lt (a b : Expr)
  | eq (a b : Expr)
  | ite (cond thenE elseE : Expr)
  deriving Repr, DecidableEq

/-- Runtime SSA environment mapping variable IDs to 64-bit bitvectors. -/
abbrev Env := List (Nat × BitVec 64)

/-- Total lookup in the SSA environment (defaults to `0#64` if unbound). -/
@[simp] def lookupEnv : Env → Nat → BitVec 64
  | [], _ => 0#64
  | (k, v) :: rest, id => match Nat.beq k id with | true => v | false => lookupEnv rest id

/-- Build initial parameter bindings `[(0, a0), (1, a1), ...]` from an argument list. -/
@[simp] def initEnvAux (idx : Nat) : List (BitVec 64) → Env
  | [] => []
  | v :: rest => (idx, v) :: initEnvAux (Nat.succ idx) rest

/-- Build the initial SSA environment from positional function arguments. -/
@[simp] def initEnv (args : List (BitVec 64)) : Env :=
  initEnvAux 0 args

/-- Total `BitVec 64` semantics for all 10 binary `noble-ssa/0` ops. -/
@[simp] def evalBinOp : BinOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .xor, a, b => a ^^^ b
  | .and, a, b => a &&& b
  | .or,  a, b => a ||| b
  | .shl, a, b => a <<< (b &&& 63#64)
  | .shr, a, b => a >>> (b &&& 63#64)
  | .lt,  a, b => cond (BitVec.slt a b) 1#64 0#64
  | .eq,  a, b => cond (a == b) 1#64 0#64

/-- Total `BitVec 64` semantics for unary `noble-ssa/0` ops. -/
@[simp] def evalUnOp : UnOp → BitVec 64 → BitVec 64
  | .neg, a => 0#64 - a

/-- Evaluate an operand in an SSA environment. -/
@[simp] def evalOperand (env : Env) : Operand → BitVec 64
  | .var id => lookupEnv env id
  | .imm v  => v

mutual
  /-- Evaluate a single `noble-ssa/0` statement, extending the SSA environment. -/
  @[simp] def evalStmt (env : Env) : Stmt → Env
    | .bin dst op lhs rhs =>
        let a := evalOperand env lhs
        let b := evalOperand env rhs
        (dst, evalBinOp op a b) :: env
    | .un dst op arg =>
        let a := evalOperand env arg
        (dst, evalUnOp op a) :: env
    | .ite dst condOp thenStmts thenYield elseStmts elseYield =>
        let c  := evalOperand env condOp
        let tv := evalOperand (evalStmts env thenStmts) thenYield
        let ev := evalOperand (evalStmts env elseStmts) elseYield
        (dst, cond (c != 0#64) tv ev) :: env

  /-- Evaluate a list of `noble-ssa/0` statements sequentially. -/
  @[simp] def evalStmts (env : Env) : List Stmt → Env
    | [] => env
    | s :: rest => evalStmts (evalStmt env s) rest
end

/-- Evaluate a `noble-ssa/0` `Program` on positional `BitVec 64` arguments. -/
@[simp] def evalProgram (prog : Program) (args : List (BitVec 64)) : BitVec 64 :=
  evalOperand (evalStmts (initEnv args) prog.stmts) prog.ret

/-- Alias for `evalProgram` matching the top-level specification entrypoint. -/
@[simp] def evalNobleSsa (prog : Program) (args : List (BitVec 64)) : BitVec 64 :=
  evalProgram prog args

/-- Evaluate a `noble-ssa/0` expression tree on positional `BitVec 64` arguments. -/
@[simp] def evalExpr (args : List (BitVec 64)) : Expr → BitVec 64
  | .param idx => args.getD idx 0#64
  | .imm v     => v
  | .add a b   => evalBinOp .add (evalExpr args a) (evalExpr args b)
  | .sub a b   => evalBinOp .sub (evalExpr args a) (evalExpr args b)
  | .mul a b   => evalBinOp .mul (evalExpr args a) (evalExpr args b)
  | .neg a     => evalUnOp  .neg (evalExpr args a)
  | .xor a b   => evalBinOp .xor (evalExpr args a) (evalExpr args b)
  | .and a b   => evalBinOp .and (evalExpr args a) (evalExpr args b)
  | .or  a b   => evalBinOp .or  (evalExpr args a) (evalExpr args b)
  | .shl a b   => evalBinOp .shl (evalExpr args a) (evalExpr args b)
  | .shr a b   => evalBinOp .shr (evalExpr args a) (evalExpr args b)
  | .lt  a b   => evalBinOp .lt  (evalExpr args a) (evalExpr args b)
  | .eq  a b   => evalBinOp .eq  (evalExpr args a) (evalExpr args b)
  | .ite c t e =>
      cond (evalExpr args c != 0#64) (evalExpr args t) (evalExpr args e)

/-! ## Soundness & Algebraic Properties (0 `sorryAx`, standard axioms only) -/

theorem evalBinOp_add_comm (a b : BitVec 64) :
    evalBinOp .add a b = evalBinOp .add b a := by
  simp [BitVec.add_comm]

theorem evalBinOp_mul_comm (a b : BitVec 64) :
    evalBinOp .mul a b = evalBinOp .mul b a := by
  simp [BitVec.mul_comm]

theorem evalBinOp_xor_self (a : BitVec 64) :
    evalBinOp .xor a a = 0#64 := by
  simp

theorem evalBinOp_shl_mask_idempotent (a b : BitVec 64) :
    evalBinOp .shl a (b &&& 63#64) = evalBinOp .shl a b := by
  simp [BitVec.and_assoc]

theorem evalBinOp_shr_mask_idempotent (a b : BitVec 64) :
    evalBinOp .shr a (b &&& 63#64) = evalBinOp .shr a b := by
  simp [BitVec.and_assoc]

theorem evalUnOp_neg_involutive (a : BitVec 64) :
    evalUnOp .neg (evalUnOp .neg a) = a := by
  simp

theorem evalBinOp_lt_irrefl (a : BitVec 64) :
    evalBinOp .lt a a = 0#64 := by
  simp [BitVec.slt]

theorem evalBinOp_eq_refl (a : BitVec 64) :
    evalBinOp .eq a a = 1#64 := by
  simp

/-- Program-level algebraic soundness: `(a + b) - b = a` for all 64-bit inputs. -/
theorem evalProgram_add_sub_cancel (a b : BitVec 64) :
    let prog : Program := {
      stmts := [
        .bin 2 .add (.var 0) (.var 1),
        .bin 3 .sub (.var 2) (.var 1)
      ],
      ret := .var 3
    }
    evalProgram prog [a, b] = a := by
  change (a + b) - b = a
  bv_decide

/-- `if` semantics equivalence: branching on `i64.lt a b` selects `min(a, b)` consistently
between `Program` and `Expr` evaluators. -/
theorem evalProgram_min_eq_evalExpr (a b : BitVec 64) :
    let prog : Program := {
      stmts := [
        .bin 2 .lt (.var 0) (.var 1),
        .ite 3 (.var 2) [] (.var 0) [] (.var 1)
      ],
      ret := .var 3
    }
    let expr : Expr := .ite (.lt (.param 0) (.param 1)) (.param 0) (.param 1)
    evalProgram prog [a, b] = evalExpr [a, b] expr := by
  rfl

end NobleSsaSem
