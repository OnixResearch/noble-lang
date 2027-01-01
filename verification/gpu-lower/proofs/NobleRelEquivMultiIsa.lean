import NobleCanonicalIsaBase

/-!
# NobleRelEquivMultiIsa — Verified Relational Equivalence & 3-ISA Behavioral Auto-Prover (`v1.5.0` Track P1)

Pure Lean 4.35 (`0 sorry`, `0 axiom`, `0 partial`, `0 unsafe`, `0 native_decide`, `0 bv_decide`,
`#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`) module importing ONLY
`NobleCanonicalIsaBase` (zero re-declared core types) providing:

1. **Verified Relational Equivalence Engine (`RelExpr`, `RelProg`, `normRelExpr`, `checkRelProgEquiv`):**
   - Represents 4-argument scalar & bounded-loop `.nssa` programs (`arg0..arg3`, `const64`,
     `add`, `sub`, `mul`, `band`, `bor`, `bxor`, `shl`, `shr`, `letBind`, `boundedLoop`).
   - Sound algebraic normalizer covering `BitVec 64` constant folding, AC commutativity +
     associativity (`add`, `mul`, `band`, `bor`, `bxor`), identities & annihilators,
     idempotence, self/double-XOR cancellation (`x^x = 0`, `(x^k)^k = x`), shift/multiply
     strength reduction (`x * 2^k = x <<< k` for `k < 64`), dead-let elimination & closed-let
     inlining, and bounded-loop invariant-step closed-form equivalence
     (`for i in 0..n { acc = acc + c } == init + n * c` and `acc - c == init - n * c`).
   - Proves `checkRelProgEquiv_sound` and `rel_equiv_lifts_isa_refinement` over arbitrary
     `CanonicalIsaBase` (with arbitrary non-default `stackMem0 : Mem` and `scratch0..2`).
2. **Unified 3-ISA (`x86_64`, `aarch64`, `riscv64`) Behavioral Machine-Byte Validator:**
   - `x86_64`: directly over `NobleCanonicalIsaBase.canonicalX86Base` / `X86_64MemSem.decodeProgram`.
   - `aarch64`: real 32-bit little-endian ARMv8-A decoder & step semantics (`ADD`, `SUB`, `EOR`,
     `AND`, `ORR`/`MOV`, `LSLV`, `LSRV`, `UBFM` `LSL`/`LSR` imm, `MUL`, `MOVZ`, `MOVK`, `NOP`,
     `RET` = `0xD65F03C0`), instantiated as `canonicalAarch64Base : CanonicalIsaBase`.
   - `riscv64`: real 32-bit little-endian RV64IM decoder & step semantics (`ADD`, `SUB`, `XOR`,
     `AND`, `OR`, `SLL`, `SRL`, `MUL`, `ADDI`, `SLLI`, `SRLI`, `ANDI`, `ORI`, `XORI`, `LUI`,
     `JALR x0, x1, 0` = `0x00008067`), instantiated as `canonicalRiscv64Base : CanonicalIsaBase`.
3. **Consumer-Owned Pure-`App` Certificate Predicates (`codeBytes` at arg 0, zero `ForallE` root):**
   - `RelEquivIsaCert (codeBytes : List UInt8) (candProg : RelProg) (frozenProg : RelProg) : Prop`
   - `MultiIsaBehavioralCert (codeBytes : List UInt8) (arch : IsaArch) (prog : RelProg) : Prop`
   - Proves `relEquivIsaCert_of_validate`, `relEquivIsaCert_sound`,
     `multiIsaBehavioralCert_of_validate`, `multiIsaBehavioralCert_sound`, and
     `multi_isa_fat_refinement_bit_identical`.
4. **Positive Witnesses & 6 Fail-Closed Negative Controls.**
-/

set_option autoImplicit false

namespace NobleRelEquivMultiIsa

open NobleMemSem (Mem MemRange memFramePreserved memFramePreserved_refl)
open X86_64MemSem (
  Reg OpSize AluOp ShiftSize ShiftOp ShiftCount MemAddr X86MemInstr DecodedMemInstr
  MemAbiInitState MemAbiPostState MemState Flags
  decodeProgram findInstr getReg64 setReg64 setReg32 evalMemAddr aluEval execShift64
  execMemInstr initMemStateFromAbiWithStack)
open NobleCanonicalX86Sem (
  execUnifiedInstr execUnifiedLoopWithPeak execUnifiedMemAbiWithPeak
  progPreservesCalleeSaved)
open NobleCanonicalIsaBase (
  IsaArch IsaAbiInit IsaAbiPost IsaPostValid IsaStepOutcome
  CanonicalIsaBase canonicalMaxStackBytes
  canonicalX86Base execCanonicalX86WithPeak isaInitToX86Abi x86PostToIsaPost)
open NobleByteArrayReflect (flipBitAt)

/-! ============================================================================
    SECTION 1: Relational Expression IR (`RelBinOp`, `RelExpr`, `RelProg`)
    ============================================================================ -/

/-- Binary 64-bit modular / bitwise / masked-shift operators shared across all 3 ISAs. -/
inductive RelBinOp where
  | add | sub | mul | band | bor | bxor | shl | shr
  deriving Repr, DecidableEq

/-- Scalar & bounded-loop relational IR over 4 64-bit register arguments plus De Bruijn locals. -/
inductive RelExpr where
  | arg         (idx : Nat)
  | localVar    (idx : Nat)
  | const64     (v : BitVec 64)
  | bin         (op : RelBinOp) (lhs rhs : RelExpr)
  | letBind     (val : RelExpr) (body : RelExpr)
  | boundedLoop (n : Nat) (init : RelExpr) (stepExpr : RelExpr)
  deriving Repr, DecidableEq

/-- Top-level 4-argument pure relational program representation. -/
structure RelProg where
  arity : Nat
  body  : RelExpr
  deriving Repr, DecidableEq

/-- Exact 64-bit hardware binary operator semantics (shift count masked mod 64). -/
@[simp] def evalRelBinOp : RelBinOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add,  x, y => x + y
  | .sub,  x, y => x - y
  | .mul,  x, y => x * y
  | .band, x, y => x &&& y
  | .bor,  x, y => x ||| y
  | .bxor, x, y => x ^^^ y
  | .shl,  x, y => x <<< (y.toNat % 64)
  | .shr,  x, y => x >>> (y.toNat % 64)

/-- Select one of the 4 ABI arguments (`>= 4` yields `0#64`). -/
@[simp] def getRelArg (a0 a1 a2 a3 : BitVec 64) : Nat → BitVec 64
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | _ => 0#64

/-- Evaluate `n` iterations of `stepEval` starting from `acc`. -/
def evalRelLoop (stepEval : BitVec 64 → BitVec 64) : Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | n + 1, acc => evalRelLoop stepEval n (stepEval acc)

/-- Concrete semantics of `RelExpr` under 4 ABI inputs and De Bruijn local stack `env`. -/
def evalRelExpr (a0 a1 a2 a3 : BitVec 64) : List (BitVec 64) → RelExpr → BitVec 64
  | _, .arg i => getRelArg a0 a1 a2 a3 i
  | env, .localVar k => env.getD k 0#64
  | _, .const64 v => v
  | env, .bin op l r => evalRelBinOp op (evalRelExpr a0 a1 a2 a3 env l) (evalRelExpr a0 a1 a2 a3 env r)
  | env, .letBind v b => evalRelExpr a0 a1 a2 a3 (evalRelExpr a0 a1 a2 a3 env v :: env) b
  | env, .boundedLoop n init step =>
      evalRelLoop (fun acc => evalRelExpr a0 a1 a2 a3 (acc :: env) step) n
        (evalRelExpr a0 a1 a2 a3 env init)

/-- Top-level semantics of `RelProg` on arbitrary 64-bit inputs. -/
def evalRelProg (p : RelProg) (a0 a1 a2 a3 : BitVec 64) : BitVec 64 :=
  evalRelExpr a0 a1 a2 a3 [] p.body

/-! ============================================================================
    SECTION 2: Sound Algebraic Normalizer & Relational Equivalence Checker
    ============================================================================ -/

/-- Check whether De Bruijn `localVar depth` occurs free in `e`. -/
def usesLocal (depth : Nat) : RelExpr → Bool
  | .arg _ => false
  | .localVar k => k == depth
  | .const64 _ => false
  | .bin _ l r => usesLocal depth l || usesLocal depth r
  | .letBind v b => usesLocal depth v || usesLocal (depth + 1) b
  | .boundedLoop _ init step => usesLocal depth init || usesLocal (depth + 1) step

/-- Shift all `localVar k` with `k > depth` down by 1 (sound when `!usesLocal depth e`). -/
def shiftDownLocal (depth : Nat) : RelExpr → RelExpr
  | .arg i => .arg i
  | .localVar k => if k > depth then .localVar (k - 1) else .localVar k
  | .const64 v => .const64 v
  | .bin op l r => .bin op (shiftDownLocal depth l) (shiftDownLocal depth r)
  | .letBind v b => .letBind (shiftDownLocal depth v) (shiftDownLocal (depth + 1) b)
  | .boundedLoop n init step =>
      .boundedLoop n (shiftDownLocal depth init) (shiftDownLocal (depth + 1) step)

/-- Check whether `e` contains zero `localVar` references (closed under locals). -/
def isClosedLocal : RelExpr → Bool
  | .arg _ => true
  | .localVar _ => false
  | .const64 _ => true
  | .bin _ l r => isClosedLocal l && isClosedLocal r
  | .letBind _ _ => false
  | .boundedLoop _ _ _ => false

/-- Substitute a closed `RelExpr` `repl` for `localVar depth`, shifting indices `> depth` down. -/
def substClosedLocal (depth : Nat) (repl : RelExpr) : RelExpr → RelExpr
  | .arg i => .arg i
  | .localVar k =>
      if k == depth then repl
      else if k > depth then .localVar (k - 1)
      else .localVar k
  | .const64 v => .const64 v
  | .bin op l r => .bin op (substClosedLocal depth repl l) (substClosedLocal depth repl r)
  | .letBind v b => .letBind (substClosedLocal depth repl v) (substClosedLocal (depth + 1) repl b)
  | .boundedLoop n init step =>
      .boundedLoop n (substClosedLocal depth repl init) (substClosedLocal (depth + 1) repl step)

/-- Operator tag for deterministic syntactic ordering. -/
def relBinOpTag : RelBinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .band => 3
  | .bor => 4 | .bxor => 5 | .shl => 6 | .shr => 7

/-- Syntactic total preorder `relExprCmp` for canonical AC operand sorting. -/
def relExprCmp : RelExpr → RelExpr → Ordering
  | .arg i, .arg j => compare i j
  | .arg _, _ => .lt
  | _, .arg _ => .gt
  | .localVar i, .localVar j => compare i j
  | .localVar _, _ => .lt
  | _, .localVar _ => .gt
  | .const64 u, .const64 v => compare u.toNat v.toNat
  | .const64 _, _ => .lt
  | _, .const64 _ => .gt
  | .bin op1 l1 r1, .bin op2 l2 r2 =>
      match compare (relBinOpTag op1) (relBinOpTag op2) with
      | .eq =>
          match relExprCmp l1 l2 with
          | .eq => relExprCmp r1 r2
          | ord => ord
      | ord => ord
  | .bin _ _ _, _ => .lt
  | _, .bin _ _ _ => .gt
  | .letBind v1 b1, .letBind v2 b2 =>
      match relExprCmp v1 v2 with
      | .eq => relExprCmp b1 b2
      | ord => ord
  | .letBind _ _, _ => .lt
  | _, .letBind _ _ => .gt
  | .boundedLoop n1 i1 s1, .boundedLoop n2 i2 s2 =>
      match compare n1 n2 with
      | .eq =>
          match relExprCmp i1 i2 with
          | .eq => relExprCmp s1 s2
          | ord => ord
      | ord => ord

/-- Associative-commutative operator subset (`add`, `mul`, `band`, `bor`, `bxor`). -/
inductive AcOp where
  | add | mul | band | bor | bxor
  deriving Repr, DecidableEq

def AcOp.toRel : AcOp → RelBinOp
  | .add => .add | .mul => .mul | .band => .band | .bor => .bor | .bxor => .bxor

def AcOp.eval : AcOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add,  x, y => x + y
  | .mul,  x, y => x * y
  | .band, x, y => x &&& y
  | .bor,  x, y => x ||| y
  | .bxor, x, y => x ^^^ y

def AcOp.ident : AcOp → BitVec 64
  | .add  => 0#64
  | .mul  => 1#64
  | .band => BitVec.allOnes 64
  | .bor  => 0#64
  | .bxor => 0#64

/-- Flatten nested occurrences of `op.toRel` into a flat list of operands. -/
def flattenAc (op : AcOp) : RelExpr → List RelExpr
  | .bin op' l r =>
      if op' == op.toRel then flattenAc op l ++ flattenAc op r
      else [.bin op' l r]
  | e => [e]

/-- Partition a flattened operand list into non-constant terms and folded constant accumulator. -/
def splitAcConsts (op : AcOp) : List RelExpr → List RelExpr × BitVec 64
  | [] => ([], op.ident)
  | .const64 c :: rest =>
      let (terms, acc) := splitAcConsts op rest
      (terms, op.eval c acc)
  | t :: rest =>
      let (terms, acc) := splitAcConsts op rest
      (t :: terms, acc)

/-- Deterministic insertion sort using `relExprCmp`. -/
def insertSorted (x : RelExpr) : List RelExpr → List RelExpr
  | [] => [x]
  | y :: ys =>
      match relExprCmp x y with
      | .gt => y :: insertSorted x ys
      | _ => x :: y :: ys

def sortRelExprs : List RelExpr → List RelExpr
  | [] => []
  | x :: xs => insertSorted x (sortRelExprs xs)

/-- Fuel-bounded structural cancellation of adjacent identical AC terms. -/
def simplifyAdjacentAcLoop : Nat → AcOp → List RelExpr → List RelExpr
  | 0, _, xs => xs
  | _ + 1, _, [] => []
  | _ + 1, _, [x] => [x]
  | fuel + 1, op, x :: y :: rest =>
      if x == y then
        match op with
        | .bxor => simplifyAdjacentAcLoop fuel op rest
        | .band | .bor => simplifyAdjacentAcLoop fuel op (x :: rest)
        | .add | .mul => x :: simplifyAdjacentAcLoop fuel op (y :: rest)
      else
        x :: simplifyAdjacentAcLoop fuel op (y :: rest)

/-- Cancel adjacent identical terms (`x ^ x = 0`) or collapse idempotent terms (`x & x = x`, `x | x = x`). -/
def simplifyAdjacentAc (op : AcOp) (xs : List RelExpr) : List RelExpr :=
  simplifyAdjacentAcLoop xs.length op xs

/-- Rebuild a canonical right-associated `RelExpr` from non-empty terms. -/
def rebuildAcTerms (op : AcOp) : List RelExpr → RelExpr
  | [] => .const64 op.ident
  | [x] => x
  | x :: xs => .bin op.toRel x (rebuildAcTerms op xs)

/-- Canonical AC normalization for `op` over already-normalized operands `l`, `r`. -/
def normAc (op : AcOp) (l r : RelExpr) : RelExpr :=
  let flat := flattenAc op l ++ flattenAc op r
  let (terms, c) := splitAcConsts op flat
  let sorted := simplifyAdjacentAc op (sortRelExprs terms)
  match op with
  | .mul =>
      if c == 0#64 then .const64 0#64
      else if sorted.isEmpty then .const64 c
      else if c == 1#64 then rebuildAcTerms .mul sorted
      else .bin .mul (rebuildAcTerms .mul sorted) (.const64 c)
  | .band =>
      if c == 0#64 then .const64 0#64
      else if sorted.isEmpty then .const64 c
      else if c == BitVec.allOnes 64 then rebuildAcTerms .band sorted
      else .bin .band (rebuildAcTerms .band sorted) (.const64 c)
  | .bor =>
      if c == BitVec.allOnes 64 then .const64 (BitVec.allOnes 64)
      else if sorted.isEmpty then .const64 c
      else if c == 0#64 then rebuildAcTerms .bor sorted
      else .bin .bor (rebuildAcTerms .bor sorted) (.const64 c)
  | .add =>
      if sorted.isEmpty then .const64 c
      else if c == 0#64 then rebuildAcTerms .add sorted
      else .bin .add (rebuildAcTerms .add sorted) (.const64 c)
  | .bxor =>
      if sorted.isEmpty then .const64 c
      else if c == 0#64 then rebuildAcTerms .bxor sorted
      else .bin .bxor (rebuildAcTerms .bxor sorted) (.const64 c)

/-- Normalize a binary expression whose children `l`, `r` are already normalized. -/
def normBin (op : RelBinOp) (l r : RelExpr) : RelExpr :=
  match op with
  | .add  => normAc .add l r
  | .mul  => normAc .mul l r
  | .band => normAc .band l r
  | .bor  => normAc .bor l r
  | .bxor => normAc .bxor l r
  | .sub  =>
      match r with
      | .const64 c => normAc .add l (.const64 (0#64 - c))
      | _ => if l == r then .const64 0#64 else .bin .sub l r
  | .shl  =>
      match r with
      | .const64 k => normAc .mul l (.const64 (1#64 <<< (k.toNat % 64)))
      | _ => .bin .shl l r
  | .shr  =>
      match l, r with
      | .const64 a, .const64 b => .const64 (a >>> (b.toNat % 64))
      | _, .const64 k =>
          if k.toNat % 64 == 0 then l
          else .bin .shr l (.const64 (BitVec.ofNat 64 (k.toNat % 64)))
      | _, _ => .bin .shr l r

/-- Extract an additive or subtractive loop-invariant delta `(isSub, delta)` from `step`. -/
def matchAffineLoopStep : RelExpr → Option (Bool × RelExpr)
  | .bin .add l r =>
      if l == .localVar 0 && !usesLocal 0 r then some (false, r)
      else if r == .localVar 0 && !usesLocal 0 l then some (false, l)
      else none
  | .bin .sub l r =>
      if l == .localVar 0 && !usesLocal 0 r then some (true, r)
      else none
  | _ => none

/-- Normalize a bounded loop `boundedLoop n init step` (with normalized `init`, `step`). -/
def normBoundedLoop (n : Nat) (init step : RelExpr) : RelExpr :=
  if n == 0 then
    init
  else if !usesLocal 0 step then
    shiftDownLocal 0 step
  else
    match matchAffineLoopStep step with
    | some (false, delta) =>
        normBin .add init (normBin .mul (.const64 (BitVec.ofNat 64 n)) (shiftDownLocal 0 delta))
    | some (true, delta) =>
        normBin .sub init (normBin .mul (.const64 (BitVec.ofNat 64 n)) (shiftDownLocal 0 delta))
    | none => .boundedLoop n init step

/-- Bottom-up algebraic normalizer on `RelExpr`. -/
def normRelExprFuel : Nat → RelExpr → RelExpr
  | 0, e => e
  | fuel + 1, e =>
      match e with
      | .arg i => .arg i
      | .localVar k => .localVar k
      | .const64 v => .const64 v
      | .bin op l r => normBin op (normRelExprFuel fuel l) (normRelExprFuel fuel r)
      | .letBind v b =>
          let v' := normRelExprFuel fuel v
          let b' := normRelExprFuel fuel b
          if !usesLocal 0 b' then
            shiftDownLocal 0 b'
          else if isClosedLocal v' then
            normRelExprFuel fuel (substClosedLocal 0 v' b')
          else
            .letBind v' b'
      | .boundedLoop n init step =>
          normBoundedLoop n (normRelExprFuel fuel init) (normRelExprFuel fuel step)

/-- Sufficient recursion fuel bound for `normRelExpr`. -/
def relExprFuel : RelExpr → Nat
  | .arg _ => 1
  | .localVar _ => 1
  | .const64 _ => 1
  | .bin _ l r => relExprFuel l + relExprFuel r + 1
  | .letBind v b => relExprFuel v + relExprFuel b + 2
  | .boundedLoop _ i s => relExprFuel i + relExprFuel s + 2

/-- Top-level sound algebraic normalizer for `RelExpr`. -/
def normRelExpr (e : RelExpr) : RelExpr :=
  normRelExprFuel (relExprFuel e + 4) e

/-- Decidable sound relational equivalence checker between two `RelProg`s (matching arity + body). -/
def checkRelProgEquiv (p1 p2 : RelProg) : Bool :=
  (p1.arity == p2.arity) && (normRelExpr p1.body == normRelExpr p2.body)

/-! ### Section 2.1: Factored `BitVec 64` & Normalizer Soundness Proofs -/

private theorem acOp_comm (op : AcOp) (x y : BitVec 64) :
    op.eval x y = op.eval y x := by
  cases op <;> unfold AcOp.eval
  · exact BitVec.add_comm x y
  · exact BitVec.mul_comm x y
  · exact BitVec.and_comm x y
  · exact BitVec.or_comm x y
  · exact BitVec.xor_comm x y

private theorem acOp_assoc (op : AcOp) (x y z : BitVec 64) :
    op.eval (op.eval x y) z = op.eval x (op.eval y z) := by
  cases op <;> unfold AcOp.eval
  · exact BitVec.add_assoc x y z
  · exact BitVec.mul_assoc x y z
  · exact BitVec.and_assoc x y z
  · exact BitVec.or_assoc x y z
  · exact BitVec.xor_assoc x y z

private theorem acOp_ident_left (op : AcOp) (x : BitVec 64) :
    op.eval op.ident x = x := by
  cases op <;> unfold AcOp.eval AcOp.ident
  · exact BitVec.zero_add x
  · exact BitVec.one_mul x
  · exact BitVec.allOnes_and
  · exact BitVec.zero_or
  · exact BitVec.zero_xor

private theorem acOp_ident_right (op : AcOp) (x : BitVec 64) :
    op.eval x op.ident = x := by
  rw [acOp_comm, acOp_ident_left]

private theorem acOp_toRel_eq (op : AcOp) (x y : BitVec 64) :
    evalRelBinOp op.toRel x y = op.eval x y := by
  cases op <;> rfl

private theorem bv64_shl_eq_mul_pow2 (x : BitVec 64) (s : Nat) :
    x <<< s = x * (1#64 <<< s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have h1 : 1 % 2 ^ 64 = 1 := by decide
  rw [h1, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_mod,
      Nat.mod_eq_of_lt x.isLt]

private theorem bv64_sub_eq_add_neg (x c : BitVec 64) :
    x - c = x + (0#64 - c) := by
  have hEq : x - c = x + (-c) := BitVec.sub_eq_add_neg x c
  have hNeg : (0#64 : BitVec 64) - c = -c := by simp
  rw [hNeg, hEq]

private theorem bv64_sub_self_zero (x : BitVec 64) : x - x = 0#64 :=
  BitVec.sub_self x

private theorem bv64_shr_zero (x : BitVec 64) : x >>> (0 : Nat) = x := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem bv64_ofNat_mod64_toNat (k : BitVec 64) :
    (BitVec.ofNat 64 (k.toNat % 64)).toNat % 64 = k.toNat % 64 := by
  have hLt : k.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hSmall : k.toNat % 64 < 2 ^ 64 := Nat.lt_trans hLt (by decide)
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSmall, Nat.mod_eq_of_lt hLt]

private theorem list_getD_insert_gt (env1 env2 : List (BitVec 64)) (v : BitVec 64) (k : Nat)
    (hGt : k > env1.length) :
    (env1 ++ v :: env2).getD k 0#64 = (env1 ++ env2).getD (k - 1) 0#64 := by
  induction env1 generalizing k with
  | nil =>
      cases k with
      | zero => omega
      | succ k' => simp [List.getD]
  | cons h t ih =>
      cases k with
      | zero => omega
      | succ k' =>
          simp only [List.cons_append, List.getD, List.getElem?_cons_succ]
          have hGt' : k' > t.length := by simp at hGt; omega
          have hSub : k' + 1 - 1 = k' := by omega
          rw [hSub]
          cases hK' : k' with
          | zero => omega
          | succ m =>
              simp only [List.getElem?_cons_succ]
              have hRec := ih (m + 1) (by omega)
              simpa [List.getD, hK'] using hRec

private theorem list_getD_insert_lt (env1 env2 : List (BitVec 64)) (v : BitVec 64) (k : Nat)
    (hLt : k < env1.length) :
    (env1 ++ v :: env2).getD k 0#64 = (env1 ++ env2).getD k 0#64 := by
  induction env1 generalizing k with
  | nil => simp at hLt
  | cons h t ih =>
      cases k with
      | zero => simp [List.getD]
      | succ k' =>
          have hLt' : k' < t.length := by simp at hLt; omega
          simpa [List.getD] using ih k' hLt'

private theorem list_getD_insert_eq (env1 env2 : List (BitVec 64)) (v : BitVec 64) :
    (env1 ++ v :: env2).getD env1.length 0#64 = v := by
  induction env1 with
  | nil => simp [List.getD]
  | cons h t ih => simp [List.getD]

private theorem evalRelLoop_congr (f g : BitVec 64 → BitVec 64) (hEq : ∀ x, f x = g x) :
    ∀ (n : Nat) (acc : BitVec 64), evalRelLoop f n acc = evalRelLoop g n acc := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro acc
      unfold evalRelLoop
      rw [hEq acc]
      exact ih (g acc)

private theorem shiftDownLocal_sound (a0 a1 a2 a3 : BitVec 64) (e : RelExpr) :
    ∀ (env1 env2 : List (BitVec 64)) (v : BitVec 64),
      usesLocal env1.length e = false →
      evalRelExpr a0 a1 a2 a3 (env1 ++ env2) (shiftDownLocal env1.length e) =
      evalRelExpr a0 a1 a2 a3 (env1 ++ v :: env2) e := by
  induction e with
  | arg _ => intros; rfl
  | const64 _ => intros; rfl
  | localVar k =>
      intro env1 env2 v hUnused
      unfold usesLocal at hUnused
      have hNe : k ≠ env1.length := by
        intro hEq; rw [hEq, beq_self_eq_true] at hUnused; cases hUnused
      unfold shiftDownLocal evalRelExpr
      by_cases hGt : k > env1.length
      · simp only [hGt, ↓reduceIte]
        exact (list_getD_insert_gt env1 env2 v k hGt).symm
      · simp only [hGt, ↓reduceIte]
        have hLt : k < env1.length := by omega
        exact (list_getD_insert_lt env1 env2 v k hLt).symm
  | bin op l r ihl ihr =>
      intro env1 env2 v hUnused
      unfold usesLocal at hUnused
      simp only [Bool.or_eq_false_iff] at hUnused
      unfold shiftDownLocal evalRelExpr
      rw [ihl env1 env2 v hUnused.1, ihr env1 env2 v hUnused.2]
  | letBind val body ihv ihb =>
      intro env1 env2 v hUnused
      unfold usesLocal at hUnused
      simp only [Bool.or_eq_false_iff] at hUnused
      unfold shiftDownLocal evalRelExpr
      rw [ihv env1 env2 v hUnused.1]
      let w := evalRelExpr a0 a1 a2 a3 (env1 ++ v :: env2) val
      have hLen : (w :: env1).length = env1.length + 1 := rfl
      have hB := ihb (w :: env1) env2 v (by simpa [hLen] using hUnused.2)
      simpa [hLen] using hB
  | boundedLoop n init step ihi ihs =>
      intro env1 env2 v hUnused
      unfold usesLocal at hUnused
      simp only [Bool.or_eq_false_iff] at hUnused
      unfold shiftDownLocal evalRelExpr
      rw [ihi env1 env2 v hUnused.1]
      apply evalRelLoop_congr
      intro acc
      have hLen : (acc :: env1).length = env1.length + 1 := rfl
      have hS := ihs (acc :: env1) env2 v (by simpa [hLen] using hUnused.2)
      simpa [hLen] using hS

private theorem isClosedLocal_eval_indep (a0 a1 a2 a3 : BitVec 64) (e : RelExpr)
    (hClosed : isClosedLocal e = true) :
    ∀ (env1 env2 : List (BitVec 64)),
      evalRelExpr a0 a1 a2 a3 env1 e = evalRelExpr a0 a1 a2 a3 env2 e := by
  induction e with
  | arg _ => intros; rfl
  | const64 _ => intros; rfl
  | localVar _ => simp [isClosedLocal] at hClosed
  | letBind _ _ => simp [isClosedLocal] at hClosed
  | boundedLoop _ _ _ => simp [isClosedLocal] at hClosed
  | bin op l r ihl ihr =>
      intro env1 env2
      unfold isClosedLocal at hClosed
      simp only [Bool.and_eq_true] at hClosed
      unfold evalRelExpr
      rw [ihl hClosed.1 env1 env2, ihr hClosed.2 env1 env2]

private theorem substClosedLocal_sound (a0 a1 a2 a3 : BitVec 64) (repl : RelExpr)
    (hClosed : isClosedLocal repl = true) (e : RelExpr) :
    ∀ (env1 env2 : List (BitVec 64)),
      evalRelExpr a0 a1 a2 a3 (env1 ++ env2) (substClosedLocal env1.length repl e) =
      evalRelExpr a0 a1 a2 a3 (env1 ++ evalRelExpr a0 a1 a2 a3 env2 repl :: env2) e := by
  induction e with
  | arg _ => intros; rfl
  | const64 _ => intros; rfl
  | localVar k =>
      intro env1 env2
      unfold substClosedLocal
      by_cases hEq : k = env1.length
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte]
        change evalRelExpr a0 a1 a2 a3 (env1 ++ env2) repl =
          (env1 ++ evalRelExpr a0 a1 a2 a3 env2 repl :: env2).getD env1.length 0#64
        rw [list_getD_insert_eq]
        exact isClosedLocal_eval_indep a0 a1 a2 a3 repl hClosed (env1 ++ env2) env2
      · have hBeq : (k == env1.length) = false := beq_false_of_ne hEq
        simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
        by_cases hGt : k > env1.length
        · simp only [hGt, ↓reduceIte]
          change (env1 ++ env2).getD (k - 1) 0#64 =
            (env1 ++ evalRelExpr a0 a1 a2 a3 env2 repl :: env2).getD k 0#64
          exact (list_getD_insert_gt env1 env2 _ k hGt).symm
        · simp only [hGt, ↓reduceIte]
          have hLt : k < env1.length := by omega
          change (env1 ++ env2).getD k 0#64 =
            (env1 ++ evalRelExpr a0 a1 a2 a3 env2 repl :: env2).getD k 0#64
          exact (list_getD_insert_lt env1 env2 _ k hLt).symm
  | bin op l r ihl ihr =>
      intro env1 env2
      unfold substClosedLocal evalRelExpr
      rw [ihl env1 env2, ihr env1 env2]
  | letBind val body ihv ihb =>
      intro env1 env2
      unfold substClosedLocal evalRelExpr
      rw [ihv env1 env2]
      let w := evalRelExpr a0 a1 a2 a3 (env1 ++ evalRelExpr a0 a1 a2 a3 env2 repl :: env2) val
      have hLen : (w :: env1).length = env1.length + 1 := rfl
      have hB := ihb (w :: env1) env2
      simpa [hLen] using hB
  | boundedLoop n init step ihi ihs =>
      intro env1 env2
      unfold substClosedLocal evalRelExpr
      rw [ihi env1 env2]
      apply evalRelLoop_congr
      intro acc
      have hLen : (acc :: env1).length = env1.length + 1 := rfl
      have hS := ihs (acc :: env1) env2
      simpa [hLen] using hS

private def evalAcList (a0 a1 a2 a3 : BitVec 64) (env : List (BitVec 64)) (op : AcOp) :
    List RelExpr → BitVec 64
  | [] => op.ident
  | x :: xs => op.eval (evalRelExpr a0 a1 a2 a3 env x) (evalAcList a0 a1 a2 a3 env op xs)

private theorem evalAcList_append (a0 a1 a2 a3 : BitVec 64) (env : List (BitVec 64))
    (op : AcOp) (xs ys : List RelExpr) :
    evalAcList a0 a1 a2 a3 env op (xs ++ ys) =
    op.eval (evalAcList a0 a1 a2 a3 env op xs) (evalAcList a0 a1 a2 a3 env op ys) := by
  induction xs with
  | nil =>
      change evalAcList a0 a1 a2 a3 env op ys = op.eval op.ident (evalAcList a0 a1 a2 a3 env op ys)
      exact (acOp_ident_left op _).symm
  | cons x rest ih =>
      simp only [List.cons_append, evalAcList, ih]
      exact (acOp_assoc op _ _ _).symm

private theorem flattenAc_sound (a0 a1 a2 a3 : BitVec 64) (env : List (BitVec 64))
    (op : AcOp) (e : RelExpr) :
    evalAcList a0 a1 a2 a3 env op (flattenAc op e) = evalRelExpr a0 a1 a2 a3 env e := by
  induction e with
  | bin op' l r ihl ihr =>
      unfold flattenAc
      by_cases hEq : op' = op.toRel
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [evalAcList_append, ihl, ihr]
        change op.eval (evalRelExpr a0 a1 a2 a3 env l) (evalRelExpr a0 a1 a2 a3 env r) =
          evalRelBinOp op.toRel (evalRelExpr a0 a1 a2 a3 env l) (evalRelExpr a0 a1 a2 a3 env r)
        exact (acOp_toRel_eq op _ _).symm
      · have hBeq : (op' == op.toRel) = false := beq_false_of_ne hEq
        simp only [hBeq, Bool.false_eq_true, ↓reduceIte, evalAcList]
        exact acOp_ident_right op _
  | arg _ | localVar _ | const64 _ | letBind _ _ | boundedLoop _ _ _ =>
      simp only [flattenAc, evalAcList]
      exact acOp_ident_right op _

private theorem splitAcConsts_sound (a0 a1 a2 a3 : BitVec 64) (env : List (BitVec 64))
    (op : AcOp) (xs : List RelExpr) :
    op.eval (evalAcList a0 a1 a2 a3 env op (splitAcConsts op xs).1) (splitAcConsts op xs).2 =
    evalAcList a0 a1 a2 a3 env op xs := by
  induction xs with
  | nil =>
      change op.eval op.ident op.ident = op.ident
      exact acOp_ident_left op _
  | cons x rest ih =>
      cases x with
      | const64 c =>
          change op.eval (evalAcList a0 a1 a2 a3 env op (splitAcConsts op rest).1)
            (op.eval c (splitAcConsts op rest).2) =
            op.eval c (evalAcList a0 a1 a2 a3 env op rest)
          rw [← ih, ← acOp_assoc, acOp_comm op (evalAcList a0 a1 a2 a3 env op (splitAcConsts op rest).1) c,
              acOp_assoc]
      | arg _ | localVar _ | bin _ _ _ | letBind _ _ | boundedLoop _ _ _ =>
          change op.eval (op.eval (evalRelExpr a0 a1 a2 a3 env _)
            (evalAcList a0 a1 a2 a3 env op (splitAcConsts op rest).1)) (splitAcConsts op rest).2 =
            op.eval (evalRelExpr a0 a1 a2 a3 env _) (evalAcList a0 a1 a2 a3 env op rest)
          rw [acOp_assoc, ih]

private theorem insertSorted_sound (a0 a1 a2 a3 : BitVec 64) (env : List (BitVec 64))
    (op : AcOp) (x : RelExpr) (xs : List RelExpr) :
    evalAcList a0 a1 a2 a3 env op (insertSorted x xs) =
    op.eval (evalRelExpr a0 a1 a2 a3 env x) (evalAcList a0 a1 a2 a3 env op xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      unfold insertSorted
      cases relExprCmp x y with
      | gt =>
          simp only [evalAcList, ih]
          rw [← acOp_assoc, acOp_comm op (evalRelExpr a0 a1 a2 a3 env y) (evalRelExpr a0 a1 a2 a3 env x),
              acOp_assoc]
      | lt => rfl
      | eq => rfl

private theorem sortRelExprs_sound (a0 a1 a2 a3 : BitVec 64) (env : List (BitVec 64))
    (op : AcOp) (xs : List RelExpr) :
    evalAcList a0 a1 a2 a3 env op (sortRelExprs xs) = evalAcList a0 a1 a2 a3 env op xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [sortRelExprs, insertSorted_sound, evalAcList, ih]

private theorem simplifyAdjacentAcLoop_sound (a0 a1 a2 a3 : BitVec 64) (env : List (BitVec 64))
    (op : AcOp) :
    ∀ (fuel : Nat) (xs : List RelExpr),
      evalAcList a0 a1 a2 a3 env op (simplifyAdjacentAcLoop fuel op xs) = evalAcList a0 a1 a2 a3 env op xs := by
  intro fuel
  induction fuel with
  | zero => intro _; rfl
  | succ f ih =>
      intro xs
      cases xs with
      | nil => rfl
      | cons x tail =>
          cases tail with
          | nil => rfl
          | cons y rest =>
              unfold simplifyAdjacentAcLoop
              by_cases hEq : x = y
              · subst hEq
                simp only [beq_self_eq_true, ↓reduceIte]
                cases op with
                | bxor =>
                    rw [ih rest]
                    change evalAcList a0 a1 a2 a3 env .bxor rest =
                      evalRelExpr a0 a1 a2 a3 env x ^^^ (evalRelExpr a0 a1 a2 a3 env x ^^^ evalAcList a0 a1 a2 a3 env .bxor rest)
                    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
                | band =>
                    rw [ih (x :: rest)]
                    change evalRelExpr a0 a1 a2 a3 env x &&& evalAcList a0 a1 a2 a3 env .band rest =
                      evalRelExpr a0 a1 a2 a3 env x &&& (evalRelExpr a0 a1 a2 a3 env x &&& evalAcList a0 a1 a2 a3 env .band rest)
                    rw [← BitVec.and_assoc, BitVec.and_self]
                | bor =>
                    rw [ih (x :: rest)]
                    change evalRelExpr a0 a1 a2 a3 env x ||| evalAcList a0 a1 a2 a3 env .bor rest =
                      evalRelExpr a0 a1 a2 a3 env x ||| (evalRelExpr a0 a1 a2 a3 env x ||| evalAcList a0 a1 a2 a3 env .bor rest)
                    rw [← BitVec.or_assoc, BitVec.or_self]
                | add =>
                    simp only [evalAcList]
                    rw [ih (x :: rest)]; rfl
                | mul =>
                    simp only [evalAcList]
                    rw [ih (x :: rest)]; rfl
              · have hBeq : (x == y) = false := beq_false_of_ne hEq
                simp only [hBeq, Bool.false_eq_true, ↓reduceIte, evalAcList]
                rw [ih (y :: rest)]; rfl

private theorem simplifyAdjacentAc_sound (a0 a1 a2 a3 : BitVec 64) (env : List (BitVec 64))
    (op : AcOp) (xs : List RelExpr) :
    evalAcList a0 a1 a2 a3 env op (simplifyAdjacentAc op xs) = evalAcList a0 a1 a2 a3 env op xs :=
  simplifyAdjacentAcLoop_sound a0 a1 a2 a3 env op xs.length xs

private theorem rebuildAcTerms_sound (a0 a1 a2 a3 : BitVec 64) (env : List (BitVec 64))
    (op : AcOp) (xs : List RelExpr) :
    evalRelExpr a0 a1 a2 a3 env (rebuildAcTerms op xs) = evalAcList a0 a1 a2 a3 env op xs := by
  match xs with
  | [] => rfl
  | [x] =>
      change evalRelExpr a0 a1 a2 a3 env x = op.eval (evalRelExpr a0 a1 a2 a3 env x) op.ident
      exact (acOp_ident_right op _).symm
  | x :: y :: rest =>
      change evalRelBinOp op.toRel (evalRelExpr a0 a1 a2 a3 env x)
          (evalRelExpr a0 a1 a2 a3 env (rebuildAcTerms op (y :: rest))) =
        op.eval (evalRelExpr a0 a1 a2 a3 env x) (evalAcList a0 a1 a2 a3 env op (y :: rest))
      rw [acOp_toRel_eq, rebuildAcTerms_sound a0 a1 a2 a3 env op (y :: rest)]

private theorem normAc_sound (a0 a1 a2 a3 : BitVec 64) (env : List (BitVec 64))
    (op : AcOp) (l r : RelExpr) :
    evalRelExpr a0 a1 a2 a3 env (normAc op l r) =
    op.eval (evalRelExpr a0 a1 a2 a3 env l) (evalRelExpr a0 a1 a2 a3 env r) := by
  have hBase :
      op.eval (evalAcList a0 a1 a2 a3 env op
        (simplifyAdjacentAc op (sortRelExprs (splitAcConsts op (flattenAc op l ++ flattenAc op r)).1)))
        (splitAcConsts op (flattenAc op l ++ flattenAc op r)).2 =
      op.eval (evalRelExpr a0 a1 a2 a3 env l) (evalRelExpr a0 a1 a2 a3 env r) := by
    rw [simplifyAdjacentAc_sound, sortRelExprs_sound, splitAcConsts_sound,
        evalAcList_append, flattenAc_sound, flattenAc_sound]
  unfold normAc
  dsimp only
  cases hP : splitAcConsts op (flattenAc op l ++ flattenAc op r) with
  | mk terms c =>
      rw [hP] at hBase
      dsimp only at hBase ⊢
      cases hS : simplifyAdjacentAc op (sortRelExprs terms) with
      | nil =>
          rw [hS] at hBase
          cases op with
          | mul =>
              by_cases hZ : c = 0#64
              · subst hZ; simp only [beq_self_eq_true, ↓reduceIte]
                rw [← hBase]; simp only [evalRelExpr, AcOp.eval]; exact BitVec.mul_zero.symm
              · have hZb : (c == 0#64) = false := beq_false_of_ne hZ
                simp only [hZb, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
                rw [← hBase]; simp only [evalRelExpr, evalAcList, AcOp.ident, AcOp.eval]
                exact (BitVec.one_mul c).symm
          | band =>
              by_cases hZ : c = 0#64
              · subst hZ; simp only [beq_self_eq_true, ↓reduceIte]
                rw [← hBase]; simp only [evalRelExpr, AcOp.eval]; exact BitVec.and_zero.symm
              · have hZb : (c == 0#64) = false := beq_false_of_ne hZ
                simp only [hZb, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
                rw [← hBase]; simp only [evalRelExpr, evalAcList, AcOp.ident, AcOp.eval]
                exact BitVec.allOnes_and.symm
          | bor =>
              by_cases hAll : c = BitVec.allOnes 64
              · subst hAll; simp only [beq_self_eq_true, ↓reduceIte]
                rw [← hBase]; simp only [evalRelExpr, AcOp.eval]; exact BitVec.or_allOnes.symm
              · have hAb : (c == BitVec.allOnes 64) = false := beq_false_of_ne hAll
                simp only [hAb, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
                rw [← hBase]; simp only [evalRelExpr, evalAcList, AcOp.ident, AcOp.eval]
                exact BitVec.zero_or.symm
          | add =>
              simp only [List.isEmpty_nil, ↓reduceIte]
              rw [← hBase]; simp only [evalRelExpr, evalAcList, AcOp.ident, AcOp.eval]
              exact (BitVec.zero_add c).symm
          | bxor =>
              simp only [List.isEmpty_nil, ↓reduceIte]
              rw [← hBase]; simp only [evalRelExpr, evalAcList, AcOp.ident, AcOp.eval]
              exact BitVec.zero_xor.symm
      | cons s ss =>
          rw [hS] at hBase
          cases op with
          | mul =>
              by_cases hZ : c = 0#64
              · subst hZ; simp only [beq_self_eq_true, ↓reduceIte]
                rw [← hBase]; simp only [evalRelExpr, AcOp.eval]; exact BitVec.mul_zero.symm
              · have hZb : (c == 0#64) = false := beq_false_of_ne hZ
                simp only [hZb, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
                by_cases hOne : c = 1#64
                · subst hOne; simp only [beq_self_eq_true, ↓reduceIte, rebuildAcTerms_sound]
                  rw [← hBase]; simp only [AcOp.eval]; exact (BitVec.mul_one _).symm
                · have hOb : (c == 1#64) = false := beq_false_of_ne hOne
                  simp only [hOb, Bool.false_eq_true, ↓reduceIte]
                  change evalRelExpr a0 a1 a2 a3 env (rebuildAcTerms .mul (s :: ss)) * c = _
                  rw [rebuildAcTerms_sound]; exact hBase
          | band =>
              by_cases hZ : c = 0#64
              · subst hZ; simp only [beq_self_eq_true, ↓reduceIte]
                rw [← hBase]; simp only [evalRelExpr, AcOp.eval]; exact BitVec.and_zero.symm
              · have hZb : (c == 0#64) = false := beq_false_of_ne hZ
                simp only [hZb, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
                by_cases hAll : c = BitVec.allOnes 64
                · subst hAll; simp only [beq_self_eq_true, ↓reduceIte, rebuildAcTerms_sound]
                  rw [← hBase]; simp only [AcOp.eval]; exact BitVec.and_allOnes.symm
                · have hAb : (c == BitVec.allOnes 64) = false := beq_false_of_ne hAll
                  simp only [hAb, Bool.false_eq_true, ↓reduceIte]
                  change evalRelExpr a0 a1 a2 a3 env (rebuildAcTerms .band (s :: ss)) &&& c = _
                  rw [rebuildAcTerms_sound]; exact hBase
          | bor =>
              by_cases hAll : c = BitVec.allOnes 64
              · subst hAll; simp only [beq_self_eq_true, ↓reduceIte]
                rw [← hBase]; simp only [evalRelExpr, AcOp.eval]; exact BitVec.or_allOnes.symm
              · have hAb : (c == BitVec.allOnes 64) = false := beq_false_of_ne hAll
                simp only [hAb, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
                by_cases hZ : c = 0#64
                · subst hZ; simp only [beq_self_eq_true, ↓reduceIte, rebuildAcTerms_sound]
                  rw [← hBase]; simp only [AcOp.eval]; exact BitVec.or_zero.symm
                · have hZb : (c == 0#64) = false := beq_false_of_ne hZ
                  simp only [hZb, Bool.false_eq_true, ↓reduceIte]
                  change evalRelExpr a0 a1 a2 a3 env (rebuildAcTerms .bor (s :: ss)) ||| c = _
                  rw [rebuildAcTerms_sound]; exact hBase
          | add =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              by_cases hZ : c = 0#64
              · subst hZ; simp only [beq_self_eq_true, ↓reduceIte, rebuildAcTerms_sound]
                rw [← hBase]; simp only [AcOp.eval]; exact (BitVec.add_zero _).symm
              · have hZb : (c == 0#64) = false := beq_false_of_ne hZ
                simp only [hZb, Bool.false_eq_true, ↓reduceIte]
                change evalRelExpr a0 a1 a2 a3 env (rebuildAcTerms .add (s :: ss)) + c = _
                rw [rebuildAcTerms_sound]; exact hBase
          | bxor =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              by_cases hZ : c = 0#64
              · subst hZ; simp only [beq_self_eq_true, ↓reduceIte, rebuildAcTerms_sound]
                rw [← hBase]; simp only [AcOp.eval]; exact BitVec.xor_zero.symm
              · have hZb : (c == 0#64) = false := beq_false_of_ne hZ
                simp only [hZb, Bool.false_eq_true, ↓reduceIte]
                change evalRelExpr a0 a1 a2 a3 env (rebuildAcTerms .bxor (s :: ss)) ^^^ c = _
                rw [rebuildAcTerms_sound]; exact hBase

private theorem normBin_sound (a0 a1 a2 a3 : BitVec 64) (env : List (BitVec 64))
    (op : RelBinOp) (l r : RelExpr) :
    evalRelExpr a0 a1 a2 a3 env (normBin op l r) =
    evalRelBinOp op (evalRelExpr a0 a1 a2 a3 env l) (evalRelExpr a0 a1 a2 a3 env r) := by
  cases op with
  | add  => exact normAc_sound a0 a1 a2 a3 env .add l r
  | mul  => exact normAc_sound a0 a1 a2 a3 env .mul l r
  | band => exact normAc_sound a0 a1 a2 a3 env .band l r
  | bor  => exact normAc_sound a0 a1 a2 a3 env .bor l r
  | bxor => exact normAc_sound a0 a1 a2 a3 env .bxor l r
  | sub  =>
      unfold normBin
      dsimp only
      split
      · rename_i c
        rw [normAc_sound]
        exact (bv64_sub_eq_add_neg _ c).symm
      · by_cases hEq : l = r
        · subst hEq; simp [evalRelExpr]
        · have hBeq : (l == r) = false := beq_false_of_ne hEq
          simp [hBeq, evalRelExpr]
  | shl  =>
      unfold normBin
      cases r with
      | const64 k =>
          rw [normAc_sound]
          exact (bv64_shl_eq_mul_pow2 _ (k.toNat % 64)).symm
      | arg _ | localVar _ | bin _ _ _ | letBind _ _ | boundedLoop _ _ _ => rfl
  | shr  =>
      unfold normBin
      cases r with
      | const64 k =>
          cases l with
          | const64 a => rfl
          | arg _ | localVar _ | bin _ _ _ | letBind _ _ | boundedLoop _ _ _ =>
              by_cases hZ : k.toNat % 64 = 0
              · simp [hZ, evalRelExpr]
              · have hZb : (k.toNat % 64 == 0) = false := beq_false_of_ne hZ
                simp [hZb, evalRelExpr]
      | arg _ | localVar _ | bin _ _ _ | letBind _ _ | boundedLoop _ _ _ =>
          cases l <;> rfl

private theorem evalRelLoop_add_const (d : BitVec 64) :
    ∀ (n : Nat) (acc : BitVec 64),
      evalRelLoop (fun x => x + d) n acc = acc + BitVec.ofNat 64 n * d := by
  intro n
  induction n with
  | zero => intro acc; simp [evalRelLoop]
  | succ n ih =>
      intro acc
      unfold evalRelLoop
      rw [ih (acc + d)]
      have hSucc : BitVec.ofNat 64 (n + 1) = 1#64 + BitVec.ofNat 64 n := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm]
      rw [hSucc, BitVec.add_mul, BitVec.one_mul, BitVec.add_assoc]

private theorem evalRelLoop_sub_const (d : BitVec 64) :
    ∀ (n : Nat) (acc : BitVec 64),
      evalRelLoop (fun x => x - d) n acc = acc - BitVec.ofNat 64 n * d := by
  intro n
  induction n with
  | zero => intro acc; simp [evalRelLoop]
  | succ n ih =>
      intro acc
      unfold evalRelLoop
      rw [ih (acc - d)]
      have hSucc : BitVec.ofNat 64 (n + 1) = 1#64 + BitVec.ofNat 64 n := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm]
      rw [hSucc, BitVec.add_mul, BitVec.one_mul]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.neg_add]

private theorem evalRelLoop_const (c : BitVec 64) :
    ∀ (n : Nat) (acc : BitVec 64), n ≠ 0 → evalRelLoop (fun _ => c) n acc = c := by
  intro n
  induction n with
  | zero => intro _ h; exact absurd rfl h
  | succ n ih =>
      intro acc _
      cases n with
      | zero => rfl
      | succ m => exact ih c (Nat.succ_ne_zero m)

private theorem matchAffineLoopStep_sound (a0 a1 a2 a3 : BitVec 64) (env : List (BitVec 64))
    (step delta : RelExpr) (isSub : Bool)
    (hMatch : matchAffineLoopStep step = some (isSub, delta)) :
    usesLocal 0 delta = false ∧
    ∀ acc, evalRelExpr a0 a1 a2 a3 (acc :: env) step =
      if isSub then acc - evalRelExpr a0 a1 a2 a3 env (shiftDownLocal 0 delta)
      else acc + evalRelExpr a0 a1 a2 a3 env (shiftDownLocal 0 delta) := by
  cases step with
  | bin op l r =>
      cases op with
      | add =>
          unfold matchAffineLoopStep at hMatch
          dsimp only at hMatch
          split at hMatch
          · rename_i hCond
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCond
            cases hMatch
            rcases hCond with ⟨rfl, hU⟩
            refine ⟨hU, fun acc => ?_⟩
            have hSh := shiftDownLocal_sound a0 a1 a2 a3 delta [] env acc hU
            simp only [List.nil_append, List.length_nil] at hSh
            change acc + evalRelExpr a0 a1 a2 a3 (acc :: env) delta =
              acc + evalRelExpr a0 a1 a2 a3 env (shiftDownLocal 0 delta)
            rw [← hSh]
          · split at hMatch
            · rename_i hCond
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCond
              cases hMatch
              rcases hCond with ⟨rfl, hU⟩
              refine ⟨hU, fun acc => ?_⟩
              have hSh := shiftDownLocal_sound a0 a1 a2 a3 delta [] env acc hU
              simp only [List.nil_append, List.length_nil] at hSh
              change evalRelExpr a0 a1 a2 a3 (acc :: env) delta + acc =
                acc + evalRelExpr a0 a1 a2 a3 env (shiftDownLocal 0 delta)
              rw [BitVec.add_comm, ← hSh]
            · cases hMatch
      | sub =>
          unfold matchAffineLoopStep at hMatch
          dsimp only at hMatch
          split at hMatch
          · rename_i hCond
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCond
            cases hMatch
            rcases hCond with ⟨rfl, hU⟩
            refine ⟨hU, fun acc => ?_⟩
            have hSh := shiftDownLocal_sound a0 a1 a2 a3 delta [] env acc hU
            simp only [List.nil_append, List.length_nil] at hSh
            change acc - evalRelExpr a0 a1 a2 a3 (acc :: env) delta =
              acc - evalRelExpr a0 a1 a2 a3 env (shiftDownLocal 0 delta)
            rw [← hSh]
          · cases hMatch
      | _ => unfold matchAffineLoopStep at hMatch; cases hMatch
  | _ => unfold matchAffineLoopStep at hMatch; cases hMatch

private theorem normBoundedLoop_sound (a0 a1 a2 a3 : BitVec 64) (env : List (BitVec 64))
    (n : Nat) (init step : RelExpr) :
    evalRelExpr a0 a1 a2 a3 env (normBoundedLoop n init step) =
    evalRelExpr a0 a1 a2 a3 env (.boundedLoop n init step) := by
  unfold normBoundedLoop
  by_cases hZero : n = 0
  · subst hZero; simp [evalRelExpr, evalRelLoop]
  · have hNz : (n == 0) = false := beq_false_of_ne hZero
    simp only [hNz, Bool.false_eq_true, ↓reduceIte]
    cases hUse : usesLocal 0 step with
    | false =>
        simp only [Bool.not_false, ↓reduceIte]
        have hShift : ∀ acc, evalRelExpr a0 a1 a2 a3 (acc :: env) step =
            evalRelExpr a0 a1 a2 a3 env (shiftDownLocal 0 step) := fun acc =>
          (shiftDownLocal_sound a0 a1 a2 a3 step [] env acc hUse).symm
        change evalRelExpr a0 a1 a2 a3 env (shiftDownLocal 0 step) =
          evalRelLoop (fun acc => evalRelExpr a0 a1 a2 a3 (acc :: env) step) n
            (evalRelExpr a0 a1 a2 a3 env init)
        rw [evalRelLoop_congr _ (fun _ => evalRelExpr a0 a1 a2 a3 env (shiftDownLocal 0 step)) hShift]
        exact (evalRelLoop_const _ n _ hZero).symm
    | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hM : matchAffineLoopStep step with
        | none => rfl
        | some pair =>
            rcases pair with ⟨isSub, delta⟩
            have ⟨_, hStep⟩ := matchAffineLoopStep_sound a0 a1 a2 a3 env step delta isSub hM
            cases isSub with
            | false =>
                dsimp only
                simp only [Bool.false_eq_true, ↓reduceIte] at hStep
                rw [normBin_sound, normBin_sound]
                change evalRelExpr a0 a1 a2 a3 env init +
                    BitVec.ofNat 64 n * evalRelExpr a0 a1 a2 a3 env (shiftDownLocal 0 delta) =
                  evalRelLoop (fun acc => evalRelExpr a0 a1 a2 a3 (acc :: env) step) n
                    (evalRelExpr a0 a1 a2 a3 env init)
                rw [evalRelLoop_congr _ _ hStep, evalRelLoop_add_const]
            | true =>
                dsimp only
                simp only [↓reduceIte] at hStep
                rw [normBin_sound, normBin_sound]
                change evalRelExpr a0 a1 a2 a3 env init -
                    BitVec.ofNat 64 n * evalRelExpr a0 a1 a2 a3 env (shiftDownLocal 0 delta) =
                  evalRelLoop (fun acc => evalRelExpr a0 a1 a2 a3 (acc :: env) step) n
                    (evalRelExpr a0 a1 a2 a3 env init)
                rw [evalRelLoop_congr _ _ hStep, evalRelLoop_sub_const]

private theorem normRelExprFuel_sound (a0 a1 a2 a3 : BitVec 64) :
    ∀ (fuel : Nat) (env : List (BitVec 64)) (e : RelExpr),
      evalRelExpr a0 a1 a2 a3 env (normRelExprFuel fuel e) = evalRelExpr a0 a1 a2 a3 env e := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ f ih =>
      intro env e
      cases e with
      | arg _ => rfl
      | localVar _ => rfl
      | const64 _ => rfl
      | bin op l r =>
          unfold normRelExprFuel
          rw [normBin_sound, ih env l, ih env r]
          rfl
      | letBind v b =>
          unfold normRelExprFuel
          dsimp only
          cases hU : usesLocal 0 (normRelExprFuel f b) with
          | false =>
              simp only [Bool.not_false, ↓reduceIte]
              have hS := shiftDownLocal_sound a0 a1 a2 a3 (normRelExprFuel f b) [] env
                (evalRelExpr a0 a1 a2 a3 env v) hU
              simpa [evalRelExpr, ih] using hS
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hCl : isClosedLocal (normRelExprFuel f v) with
              | true =>
                  simp only [↓reduceIte]
                  rw [ih env (substClosedLocal 0 (normRelExprFuel f v) (normRelExprFuel f b))]
                  have hSub := substClosedLocal_sound a0 a1 a2 a3 (normRelExprFuel f v) hCl
                    (normRelExprFuel f b) [] env
                  simpa [evalRelExpr, ih] using hSub
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, evalRelExpr, ih]
      | boundedLoop n init step =>
          unfold normRelExprFuel
          rw [normBoundedLoop_sound]
          unfold evalRelExpr
          rw [ih env init]
          apply evalRelLoop_congr
          intro acc
          exact ih (acc :: env) step

/-- Soundness of `normRelExpr`: normalization preserves exact 64-bit semantics universally. -/
theorem normRelExpr_sound (e : RelExpr) (a0 a1 a2 a3 : BitVec 64) (env : List (BitVec 64)) :
    evalRelExpr a0 a1 a2 a3 env (normRelExpr e) = evalRelExpr a0 a1 a2 a3 env e :=
  normRelExprFuel_sound a0 a1 a2 a3 (relExprFuel e + 4) env e

/-- **Core Relational Equivalence Soundness (`checkRelProgEquiv_sound`):**
    If `checkRelProgEquiv p1 p2 = true`, then `p1` and `p2` produce bit-identical `BitVec 64`
    results for ALL 64-bit inputs `(a0, a1, a2, a3)`. -/
theorem checkRelProgEquiv_sound (p1 p2 : RelProg)
    (h : checkRelProgEquiv p1 p2 = true) :
    ∀ a0 a1 a2 a3 : BitVec 64, evalRelProg p1 a0 a1 a2 a3 = evalRelProg p2 a0 a1 a2 a3 := by
  intro a0 a1 a2 a3
  unfold checkRelProgEquiv at h
  have hBody : (normRelExpr p1.body == normRelExpr p2.body) = true := (Bool.and_eq_true _ _).mp h |>.2
  have hEq : normRelExpr p1.body = normRelExpr p2.body := eq_of_beq hBody
  unfold evalRelProg
  rw [← normRelExpr_sound p1.body a0 a1 a2 a3 [],
      ← normRelExpr_sound p2.body a0 a1 a2 a3 [], hEq]

/-- Universal 4-argument `CanonicalIsaBase` refinement predicate against a `RelProg`,
    explicitly carrying `IsaPostValid` (caller-memory frame preservation, callee-saved
    preservation, balanced `sp`, exact `retPc`, and concrete `peak ≤ base.maxStackBytes ≤ 4096`). -/
def IsaRefinesRelProg (base : CanonicalIsaBase) (bs : List UInt8) (fuel : Nat)
    (prog : RelProg) (init : IsaAbiInit) : Prop :=
  ∃ post peak,
    base.execWithPeak bs fuel init = some (post, peak) ∧
    post.retVal = evalRelProg prog init.arg0 init.arg1 init.arg2 init.arg3 ∧
    IsaPostValid init base.maxStackBytes (base.expectedRetSp init) post peak

/-- **Relational Equivalence Lifting Theorem (`rel_equiv_lifts_isa_refinement`):**
    If `checkRelProgEquiv cand frozen = true` AND `bs` refines `cand` under ANY
    `CanonicalIsaBase` (with arbitrary non-default `stackMem0 : Mem` and `scratch0..2`), then
    `bs` refines `frozen` with identical `memFramePreserved`, preserved `calleeSaved`, and
    concrete `peak ≤ base.maxStackBytes`. -/
theorem rel_equiv_lifts_isa_refinement
    (base : CanonicalIsaBase) (bs : List UInt8) (fuel : Nat)
    (cand frozen : RelProg)
    (hEquiv : checkRelProgEquiv cand frozen = true)
    (init : IsaAbiInit)
    (hRef : IsaRefinesRelProg base bs fuel cand init) :
    IsaRefinesRelProg base bs fuel frozen init := by
  rcases hRef with ⟨post, peak, hExec, hVal, hValid⟩
  have hSem := checkRelProgEquiv_sound cand frozen hEquiv init.arg0 init.arg1 init.arg2 init.arg3
  exact ⟨post, peak, hExec, hVal.trans hSem, hValid⟩

/-! ============================================================================
    SECTION 3: AArch64 Real 32-Bit Little-Endian Decoder, Semantics & Validator
    ============================================================================ -/

/-- Decoded leaf ARMv8-A (AArch64) 64-bit instructions. -/
inductive A64Instr where
  | binReg   (op : RelBinOp) (rd rn rm : Nat)
  | addImm   (rd rn imm12 : Nat)
  | subImm   (rd rn imm12 : Nat)
  | lslImm   (rd rn shift : Nat)
  | lsrImm   (rd rn shift : Nat)
  | movz     (rd imm16 hw : Nat)
  | movk     (rd imm16 hw : Nat)
  | nop
  | ret
  deriving Repr, DecidableEq

/-- Decode 4 little-endian bytes into a 32-bit unsigned word (`Nat`). -/
@[simp] def readLe32Word (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216

/-- Decode a single 32-bit ARMv8-A instruction word (fail-closed `none` on unknown encodings). -/
def decodeA64Word (w : Nat) : Option A64Instr :=
  let rd := w % 32
  let rn := (w / 32) % 32
  let rm := (w / 65536) % 32
  let imm12 := (w / 1024) % 4096
  if w == 0xD65F03C0 then some .ret
  else if w == 0xD503201F then some .nop
  else if (w &&& 0xFFE0FC00) == 0x8B000000 then some (.binReg .add rd rn rm)
  else if (w &&& 0xFFC00000) == 0x91000000 then
    if rd == 31 || rn == 31 then none else some (.addImm rd rn imm12)
  else if (w &&& 0xFFE0FC00) == 0xCB000000 then some (.binReg .sub rd rn rm)
  else if (w &&& 0xFFC00000) == 0xD1000000 then
    if rd == 31 || rn == 31 then none else some (.subImm rd rn imm12)
  else if (w &&& 0xFFE0FC00) == 0x8A000000 then some (.binReg .band rd rn rm)
  else if (w &&& 0xFFE0FC00) == 0xAA000000 then some (.binReg .bor rd rn rm)
  else if (w &&& 0xFFE0FC00) == 0xCA000000 then some (.binReg .bxor rd rn rm)
  else if (w &&& 0xFFE0FC00) == 0x9B007C00 then some (.binReg .mul rd rn rm)
  else if (w &&& 0xFFE0FC00) == 0x9AC02000 then some (.binReg .shl rd rn rm)
  else if (w &&& 0xFFE0FC00) == 0x9AC02400 then some (.binReg .shr rd rn rm)
  else if (w &&& 0xFFC00000) == 0xD3400000 then
    let immr := (w / 65536) % 64
    let imms := (w / 1024) % 64
    if imms == 63 then some (.lsrImm rd rn immr)
    else if imms < 63 && immr == imms + 1 then some (.lslImm rd rn (63 - imms))
    else none
  else if (w &&& 0xFF800000) == 0xD2800000 then
    let hw := (w / 2097152) % 4
    let imm16 := (w / 32) % 65536
    some (.movz rd imm16 hw)
  else if (w &&& 0xFF800000) == 0xF2800000 then
    let hw := (w / 2097152) % 4
    let imm16 := (w / 32) % 65536
    some (.movk rd imm16 hw)
  else none

/-- Decode one 32-bit LE AArch64 instruction from the head of a byte stream. -/
def decodeA64One : List UInt8 → Option (A64Instr × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      (decodeA64Word (readLe32Word b0 b1 b2 b3)).map fun ins => (ins, rest)
  | _ => none

/-- Fuel-bounded structural decoder for 32-bit LE AArch64 instruction streams. -/
def decodeA64ProgramLoop : Nat → List UInt8 → Option (List A64Instr)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, b :: rest =>
      match decodeA64One (b :: rest) with
      | none => none
      | some (ins, tailBytes) =>
          match decodeA64ProgramLoop fuel tailBytes with
          | none => none
          | some tail => some (ins :: tail)

/-- Decode a byte slice into a sequence of 32-bit AArch64 instructions (must be 4-byte aligned). -/
def decodeA64Program (bs : List UInt8) : Option (List A64Instr) :=
  decodeA64ProgramLoop bs.length bs

/-- AAPCS64 caller-saved writable registers (`x0..x17` or `xzr=31`; `x18` reserved, `x19..x30` forbidden). -/
def a64WritableReg (r : Nat) : Bool :=
  r < 18 || r == 31

/-- AArch64 architectural execution state carrying required non-default `stackMem : Mem`,
    arbitrary `scratch0..2` (`x9..x11`), and `Option`-typed registers (uninitialized regs fault). -/
structure A64State where
  prog         : List A64Instr
  pc           : Nat
  regs         : Nat → Option (BitVec 64)
  sp           : BitVec 64
  retAddr      : BitVec 64
  calleeSaved0 : List (BitVec 64)
  mem          : Mem
  writable     : List MemRange
  stackMem     : Mem

@[simp] def a64GetReg (regs : Nat → Option (BitVec 64)) (r : Nat) : Option (BitVec 64) :=
  if r == 31 then some 0#64 else regs r

@[simp] def a64SetReg (regs : Nat → Option (BitVec 64)) (r : Nat) (v : BitVec 64) :
    Nat → Option (BitVec 64) :=
  if r == 31 then regs else fun q => if q == r then some v else regs q

@[simp] def a64MovkVal (cur : BitVec 64) (imm16 hw : Nat) : BitVec 64 :=
  let shift := (hw % 4) * 16
  let mask : BitVec 64 := ~~~((0xFFFF#64 : BitVec 64) <<< shift)
  (cur &&& mask) ||| ((BitVec.ofNat 64 imm16) <<< shift)

def a64InitRegs (init : IsaAbiInit) : Nat → Option (BitVec 64)
  | 0  => some init.arg0
  | 1  => some init.arg1
  | 2  => some init.arg2
  | 3  => some init.arg3
  | 4  => some init.arg4
  | 5  => some init.arg5
  | 9  => some init.scratch0
  | 10 => some init.scratch1
  | 11 => some init.scratch2
  | 30 => some init.retAddr
  | _  => none

def a64InitState (bs : List UInt8) (init : IsaAbiInit) : Option A64State :=
  match decodeA64Program bs with
  | none => none
  | some prog =>
      some { prog := prog, pc := 0, regs := a64InitRegs init, sp := init.sp0,
             retAddr := init.retAddr, calleeSaved0 := init.calleeSaved0,
             mem := init.mem0, writable := init.writable, stackMem := init.stackMem0 }

def a64StepInstr (st : A64State) (ins : A64Instr) : IsaStepOutcome A64State :=
  let contWith (rd : Nat) (v : BitVec 64) : IsaStepOutcome A64State :=
    if a64WritableReg rd then
      .cont { st with pc := st.pc + 1, regs := a64SetReg st.regs rd v } 0
    else
      .fault
  match ins with
  | .ret =>
      match a64GetReg st.regs 0 with
      | some rv =>
          .halt { retVal := rv, sp := st.sp, retPc := st.retAddr,
                  calleeSaved := st.calleeSaved0, mem := st.mem }
      | none => .fault
  | .nop => .cont { st with pc := st.pc + 1 } 0
  | .binReg op rd rn rm =>
      match a64GetReg st.regs rn, a64GetReg st.regs rm with
      | some a, some b => contWith rd (evalRelBinOp op a b)
      | _, _ => .fault
  | .addImm rd rn imm12 =>
      match a64GetReg st.regs rn with
      | some a => contWith rd (a + BitVec.ofNat 64 imm12)
      | none => .fault
  | .subImm rd rn imm12 =>
      match a64GetReg st.regs rn with
      | some a => contWith rd (a - BitVec.ofNat 64 imm12)
      | none => .fault
  | .lslImm rd rn sh =>
      match a64GetReg st.regs rn with
      | some a => contWith rd (a <<< (sh % 64))
      | none => .fault
  | .lsrImm rd rn sh =>
      match a64GetReg st.regs rn with
      | some a => contWith rd (a >>> (sh % 64))
      | none => .fault
  | .movz rd imm16 hw => contWith rd ((BitVec.ofNat 64 imm16) <<< ((hw % 4) * 16))
  | .movk rd imm16 hw =>
      match a64GetReg st.regs rd with
      | some cur => contWith rd (a64MovkVal cur imm16 hw)
      | none => .fault

def a64StepFn (st : A64State) : IsaStepOutcome A64State :=
  match st.prog[st.pc]? with
  | none => .fault
  | some ins => a64StepInstr st ins

def execA64Loop : Nat → A64State → Option (IsaAbiPost × Nat)
  | 0, _ => none
  | fuel + 1, st =>
      match a64StepFn st with
      | .fault => none
      | .halt post => some (post, 0)
      | .cont st' _ => execA64Loop fuel st'

def execCanonicalAarch64WithPeak (bs : List UInt8) (fuel : Nat) (init : IsaAbiInit) :
    Option (IsaAbiPost × Nat) :=
  match a64InitState bs init with
  | none => none
  | some st0 => execA64Loop fuel st0

private theorem a64StepInstr_preserves (st st' : A64State) (sa : Nat) (ins : A64Instr)
    (h : a64StepInstr st ins = .cont st' sa) :
    st'.mem = st.mem ∧ st'.writable = st.writable ∧
    st'.calleeSaved0 = st.calleeSaved0 ∧ st'.retAddr = st.retAddr ∧ st'.sp = st.sp := by
  cases ins <;> unfold a64StepInstr at h <;> dsimp only at h
  · split at h
    · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · split at h
    · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · split at h
    · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · split at h
    · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · split at h
    · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split at h
    · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split at h <;> cases h

private theorem a64StepInstr_halt (st : A64State) (post : IsaAbiPost) (ins : A64Instr)
    (h : a64StepInstr st ins = .halt post) :
    post.mem = st.mem ∧ post.calleeSaved = st.calleeSaved0 ∧
    post.sp = st.sp ∧ post.retPc = st.retAddr := by
  cases ins <;> unfold a64StepInstr at h <;> dsimp only at h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h <;> cases h
  · split at h
    · split at h <;> cases h
    · cases h
  · cases h
  · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem execA64Loop_fuel_mono :
    ∀ (f1 f2 : Nat), f1 ≤ f2 → ∀ (st : A64State) (res : IsaAbiPost × Nat),
      execA64Loop f1 st = some res → execA64Loop f2 st = some res := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ h; cases h
  | succ f1 ih =>
      intro f2 hle st res h
      cases f2 with
      | zero => omega
      | succ f2 =>
          unfold execA64Loop at h ⊢
          cases hs : a64StepFn st with
          | fault => rw [hs] at h; cases h
          | halt post => rw [hs] at h; exact h
          | cont st' sa => rw [hs] at h; exact ih f2 (Nat.le_of_succ_le_succ hle) st' res h

private theorem execA64Loop_valid :
    ∀ (fuel : Nat) (st : A64State) (post : IsaAbiPost) (peak : Nat),
      execA64Loop fuel st = some (post, peak) →
      post.mem = st.mem ∧ post.calleeSaved = st.calleeSaved0 ∧
      post.sp = st.sp ∧ post.retPc = st.retAddr ∧ peak = 0 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ f ih =>
      intro st post peak h
      unfold execA64Loop at h
      cases hs : a64StepFn st with
      | fault => rw [hs] at h; cases h
      | halt p =>
          rw [hs] at h; cases h
          unfold a64StepFn at hs
          cases hg : st.prog[st.pc]? with
          | none => rw [hg] at hs; cases hs
          | some ins =>
              rw [hg] at hs
              have ⟨hM, hCS, hSp, hR⟩ := a64StepInstr_halt st post ins hs
              exact ⟨hM, hCS, hSp, hR, rfl⟩
      | cont st' sa =>
          rw [hs] at h
          unfold a64StepFn at hs
          cases hg : st.prog[st.pc]? with
          | none => rw [hg] at hs; cases hs
          | some ins =>
              rw [hg] at hs
              have ⟨hM1, _, hCS1, hR1, hSp1⟩ := a64StepInstr_preserves st st' sa ins hs
              have ⟨hM2, hCS2, hSp2, hR2, hPk⟩ := ih st' post peak h
              exact ⟨hM2.trans hM1, hCS2.trans hCS1, hSp2.trans hSp1, hR2.trans hR1, hPk⟩

/-- Canonical AArch64 `CanonicalIsaBase` instance (explicit `stackMem0 : Mem`, `peakStack = 0`). -/
def canonicalAarch64Base : CanonicalIsaBase where
  arch := .aarch64
  maxStackBytes := 0
  maxStackBound := Nat.zero_le _
  expectedRetSp := fun init => init.sp0
  peakStackFn := fun _ _ => 0
  execWithPeak := execCanonicalAarch64WithPeak
  exec_fuel_mono := fun bs f1 f2 init res hle h => by
    unfold execCanonicalAarch64WithPeak at h ⊢
    cases hi : a64InitState bs init with
    | none => rw [hi] at h; cases h
    | some st0 => rw [hi] at h; exact execA64Loop_fuel_mono f1 f2 hle st0 res h
  exec_peak_eq := fun bs fuel init post peak h => by
    unfold execCanonicalAarch64WithPeak at h
    cases hi : a64InitState bs init with
    | none => rw [hi] at h; cases h
    | some st0 =>
        rw [hi] at h
        have hV := execA64Loop_valid fuel st0 post peak h
        rw [hV.2.2.2.2]; exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  exec_valid := fun bs fuel init post peak h => by
    unfold execCanonicalAarch64WithPeak at h
    cases hi : a64InitState bs init with
    | none => rw [hi] at h; cases h
    | some st0 =>
        rw [hi] at h
        unfold a64InitState at hi
        cases hdec : decodeA64Program bs with
        | none => rw [hdec] at hi; cases hi
        | some prog =>
            rw [hdec] at hi; cases hi
            have ⟨hM, hCS, hSp, hR, hPk⟩ := execA64Loop_valid fuel _ post peak h
            unfold IsaPostValid
            rw [hM, hPk]
            exact ⟨memFramePreserved_refl _ _, hCS, hSp, hR, Nat.le_refl 0, Nat.zero_le _⟩

/-! ### Section 3.1: Symbolic Validator & Soundness for AArch64 -/

abbrev SymRegMap := Nat → Option RelExpr

def symA64Init : SymRegMap
  | 0 => some (.arg 0)
  | 1 => some (.arg 1)
  | 2 => some (.arg 2)
  | 3 => some (.arg 3)
  | 31 => some (.const64 0#64)
  | _ => none

@[simp] def symA64Get (m : SymRegMap) (r : Nat) : Option RelExpr :=
  if r == 31 then some (.const64 0#64) else m r

@[simp] def symA64Set (m : SymRegMap) (r : Nat) (e : RelExpr) : SymRegMap :=
  if r == 31 then m else fun q => if q == r then some e else m q

def symA64Step (m : SymRegMap) (ins : A64Instr) : Option (SymRegMap × Bool) :=
  let upd (rd : Nat) (oe : Option RelExpr) : Option (SymRegMap × Bool) :=
    if a64WritableReg rd then oe.map fun e => (symA64Set m rd e, false) else none
  match ins with
  | .ret => some (m, true)
  | .nop => some (m, false)
  | .binReg op rd rn rm =>
      upd rd (match symA64Get m rn, symA64Get m rm with
        | some a, some b => some (.bin op a b) | _, _ => none)
  | .addImm rd rn imm12 =>
      upd rd ((symA64Get m rn).map fun a => .bin .add a (.const64 (BitVec.ofNat 64 imm12)))
  | .subImm rd rn imm12 =>
      upd rd ((symA64Get m rn).map fun a => .bin .sub a (.const64 (BitVec.ofNat 64 imm12)))
  | .lslImm rd rn sh =>
      upd rd ((symA64Get m rn).map fun a => .bin .shl a (.const64 (BitVec.ofNat 64 (sh % 64))))
  | .lsrImm rd rn sh =>
      upd rd ((symA64Get m rn).map fun a => .bin .shr a (.const64 (BitVec.ofNat 64 (sh % 64))))
  | .movz rd imm16 hw =>
      upd rd (some (.const64 ((BitVec.ofNat 64 imm16) <<< ((hw % 4) * 16))))
  | .movk rd imm16 hw =>
      upd rd (match symA64Get m rd with
        | some (.const64 cur) => some (.const64 (a64MovkVal cur imm16 hw))
        | _ => none)

def runSymA64 (m : SymRegMap) : List A64Instr → Option RelExpr
  | [] => none
  | ins :: rest =>
      match symA64Step m ins with
      | none => none
      | some (m', true) =>
          if rest.isEmpty then symA64Get m' 0 else none
      | some (m', false) => runSymA64 m' rest

/-- Fail-closed symbolic validator for AArch64 machine bytes against `prog : RelProg`. -/
def validateAarch64RelProg (bs : List UInt8) (prog : RelProg) : Bool :=
  match decodeA64Program bs with
  | none => false
  | some insns =>
      match runSymA64 symA64Init insns with
      | none => false
      | some retExpr => normRelExpr retExpr == normRelExpr prog.body

private def a64SymAgrees (init : IsaAbiInit) (m : SymRegMap) (regs : Nat → Option (BitVec 64)) : Prop :=
  ∀ r e, m r = some e →
    a64GetReg regs r = some (evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] e)

private theorem a64SymAgrees_get (init : IsaAbiInit) (m : SymRegMap)
    (regs : Nat → Option (BitVec 64))
    (hA : a64SymAgrees init m regs) (r : Nat) (e : RelExpr) (hG : symA64Get m r = some e) :
    a64GetReg regs r = some (evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] e) := by
  unfold symA64Get at hG
  by_cases h31 : r = 31
  · subst h31; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hG
    rw [← hG]; simp [a64GetReg, evalRelExpr]
  · have hNe : (r == 31) = false := beq_false_of_ne h31
    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hG
    exact hA r e hG

private theorem a64SymAgrees_set (init : IsaAbiInit) (m : SymRegMap)
    (regs : Nat → Option (BitVec 64))
    (hA : a64SymAgrees init m regs) (rd : Nat) (e : RelExpr) (v : BitVec 64)
    (hVal : v = evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] e) :
    a64SymAgrees init (symA64Set m rd e) (a64SetReg regs rd v) := by
  intro r e' hR
  unfold symA64Set at hR
  by_cases h31 : rd = 31
  · subst h31
    simp only [beq_self_eq_true, ↓reduceIte] at hR ⊢
    simpa [a64SetReg] using hA r e' hR
  · have hNe31 : (rd == 31) = false := beq_false_of_ne h31
    simp only [hNe31, Bool.false_eq_true, ↓reduceIte] at hR
    by_cases hEq : r = rd
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hR
      subst hR
      simp only [a64GetReg, a64SetReg, hNe31, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact congrArg some hVal
    · have hNe : (r == rd) = false := beq_false_of_ne hEq
      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hR
      have hOld := hA r e' hR
      by_cases hr31 : r = 31
      · subst hr31; simpa [a64GetReg] using hOld
      · have hNr31 : (r == 31) = false := beq_false_of_ne hr31
        simp only [a64GetReg, a64SetReg, hNe31, hNr31, hNe, Bool.false_eq_true, ↓reduceIte] at hOld ⊢
        exact hOld

private theorem a64SymAgrees_init (init : IsaAbiInit) :
    a64SymAgrees init symA64Init (a64InitRegs init) := by
  intro r e h
  unfold symA64Init at h
  split at h <;> first | (cases h; rfl) | cases h

private theorem bv64_shl_ofNat_mod64 (x : BitVec 64) (sh : Nat) :
    x <<< ((BitVec.ofNat 64 (sh % 64)).toNat % 64) = x <<< (sh % 64) := by
  have hLt : sh % 64 < 64 := Nat.mod_lt _ (by decide)
  have hSmall : sh % 64 < 2 ^ 64 := Nat.lt_trans hLt (by decide)
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSmall, Nat.mod_eq_of_lt hLt]

private theorem bv64_shr_ofNat_mod64 (x : BitVec 64) (sh : Nat) :
    x >>> ((BitVec.ofNat 64 (sh % 64)).toNat % 64) = x >>> (sh % 64) := by
  have hLt : sh % 64 < 64 := Nat.mod_lt _ (by decide)
  have hSmall : sh % 64 < 2 ^ 64 := Nat.lt_trans hLt (by decide)
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSmall, Nat.mod_eq_of_lt hLt]

private theorem symA64Step_sound (init : IsaAbiInit) (st : A64State) (m m' : SymRegMap)
    (ins : A64Instr) (halted : Bool)
    (hA : a64SymAgrees init m st.regs)
    (hSym : symA64Step m ins = some (m', halted)) :
    (halted = true →
      m' = m ∧ ∀ v0, a64GetReg st.regs 0 = some v0 →
        ∃ post, a64StepInstr st ins = .halt post ∧
          a64SymAgrees init m' st.regs ∧ post.retVal = v0) ∧
    (halted = false →
      ∃ st', a64StepInstr st ins = .cont st' 0 ∧
        st'.prog = st.prog ∧ st'.pc = st.pc + 1 ∧
        a64SymAgrees init m' st'.regs) := by
  cases ins with
  | ret =>
      unfold symA64Step at hSym; cases hSym
      refine ⟨fun _ => ⟨rfl, fun v0 h0 =>
        ⟨{ retVal := v0, sp := st.sp, retPc := st.retAddr,
           calleeSaved := st.calleeSaved0, mem := st.mem }, ?_, hA, rfl⟩⟩,
        (fun h => nomatch h)⟩
      unfold a64StepInstr; rw [h0]
  | nop =>
      unfold symA64Step at hSym; cases hSym
      exact ⟨(fun h => nomatch h), fun _ => ⟨_, rfl, rfl, rfl, hA⟩⟩
  | binReg op rd rn rm =>
      unfold symA64Step at hSym; dsimp only at hSym
      split at hSym
      · rename_i hWr
        cases ha : symA64Get m rn with
        | none => rw [ha] at hSym; cases hSym
        | some ea =>
            cases hb : symA64Get m rm with
            | none => rw [ha, hb] at hSym; cases hSym
            | some eb =>
                rw [ha, hb] at hSym; cases hSym
                have hga := a64SymAgrees_get init m st.regs hA rn ea ha
                have hgb := a64SymAgrees_get init m st.regs hA rm eb hb
                let va := evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] ea
                let vb := evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] eb
                refine ⟨(fun h => nomatch h), fun _ => ?_⟩
                refine ⟨{ st with pc := st.pc + 1, regs := a64SetReg st.regs rd (evalRelBinOp op va vb) },
                  ?_, rfl, rfl, a64SymAgrees_set init m st.regs hA rd (.bin op ea eb) _ rfl⟩
                unfold a64StepInstr; dsimp only; rw [hga, hgb]; simp [hWr, va, vb]
      · cases hSym
  | addImm rd rn imm12 =>
      unfold symA64Step at hSym; dsimp only at hSym
      split at hSym
      · rename_i hWr
        cases ha : symA64Get m rn with
        | none => rw [ha] at hSym; cases hSym
        | some ea =>
            rw [ha] at hSym; cases hSym
            have hga := a64SymAgrees_get init m st.regs hA rn ea ha
            let va := evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] ea
            refine ⟨(fun h => nomatch h), fun _ => ?_⟩
            refine ⟨{ st with pc := st.pc + 1, regs := a64SetReg st.regs rd (va + BitVec.ofNat 64 imm12) },
              ?_, rfl, rfl, a64SymAgrees_set init m st.regs hA rd _ _ rfl⟩
            unfold a64StepInstr; dsimp only; rw [hga]; simp [hWr, va]
      · cases hSym
  | subImm rd rn imm12 =>
      unfold symA64Step at hSym; dsimp only at hSym
      split at hSym
      · rename_i hWr
        cases ha : symA64Get m rn with
        | none => rw [ha] at hSym; cases hSym
        | some ea =>
            rw [ha] at hSym; cases hSym
            have hga := a64SymAgrees_get init m st.regs hA rn ea ha
            let va := evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] ea
            refine ⟨(fun h => nomatch h), fun _ => ?_⟩
            refine ⟨{ st with pc := st.pc + 1, regs := a64SetReg st.regs rd (va - BitVec.ofNat 64 imm12) },
              ?_, rfl, rfl, a64SymAgrees_set init m st.regs hA rd _ _ rfl⟩
            unfold a64StepInstr; dsimp only; rw [hga]; simp [hWr, va]
      · cases hSym
  | lslImm rd rn sh =>
      unfold symA64Step at hSym; dsimp only at hSym
      split at hSym
      · rename_i hWr
        cases ha : symA64Get m rn with
        | none => rw [ha] at hSym; cases hSym
        | some ea =>
            rw [ha] at hSym; cases hSym
            have hga := a64SymAgrees_get init m st.regs hA rn ea ha
            let va := evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] ea
            refine ⟨(fun h => nomatch h), fun _ => ?_⟩
            refine ⟨{ st with pc := st.pc + 1, regs := a64SetReg st.regs rd (va <<< (sh % 64)) },
              ?_, rfl, rfl, a64SymAgrees_set init m st.regs hA rd _ _
                (by simp only [evalRelExpr, evalRelBinOp, bv64_shl_ofNat_mod64, va])⟩
            unfold a64StepInstr; dsimp only; rw [hga]; simp [hWr, va]
      · cases hSym
  | lsrImm rd rn sh =>
      unfold symA64Step at hSym; dsimp only at hSym
      split at hSym
      · rename_i hWr
        cases ha : symA64Get m rn with
        | none => rw [ha] at hSym; cases hSym
        | some ea =>
            rw [ha] at hSym; cases hSym
            have hga := a64SymAgrees_get init m st.regs hA rn ea ha
            let va := evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] ea
            refine ⟨(fun h => nomatch h), fun _ => ?_⟩
            refine ⟨{ st with pc := st.pc + 1, regs := a64SetReg st.regs rd (va >>> (sh % 64)) },
              ?_, rfl, rfl, a64SymAgrees_set init m st.regs hA rd _ _
                (by simp only [evalRelExpr, evalRelBinOp, bv64_shr_ofNat_mod64, va])⟩
            unfold a64StepInstr; dsimp only; rw [hga]; simp [hWr, va]
      · cases hSym
  | movz rd imm16 hw =>
      unfold symA64Step at hSym; dsimp only at hSym
      split at hSym
      · rename_i hWr
        cases hSym
        let v := (BitVec.ofNat 64 imm16) <<< ((hw % 4) * 16)
        refine ⟨(fun h => nomatch h), fun _ => ?_⟩
        refine ⟨{ st with pc := st.pc + 1, regs := a64SetReg st.regs rd v },
          ?_, rfl, rfl, a64SymAgrees_set init m st.regs hA rd _ _ rfl⟩
        unfold a64StepInstr; dsimp only; simp [hWr, v]
      · cases hSym
  | movk rd imm16 hw =>
      unfold symA64Step at hSym; dsimp only at hSym
      split at hSym
      · rename_i hWr
        cases hd : symA64Get m rd with
        | none => rw [hd] at hSym; cases hSym
        | some ed =>
            cases ed with
            | const64 cur =>
                rw [hd] at hSym; cases hSym
                have hCur := a64SymAgrees_get init m st.regs hA rd (.const64 cur) hd
                refine ⟨(fun h => nomatch h), fun _ => ?_⟩
                refine ⟨{ st with pc := st.pc + 1, regs := a64SetReg st.regs rd (a64MovkVal cur imm16 hw) },
                  ?_, rfl, rfl, a64SymAgrees_set init m st.regs hA rd _ _ rfl⟩
                unfold a64StepInstr; dsimp only; rw [hCur]; simp [evalRelExpr, hWr]
            | _ => rw [hd] at hSym; cases hSym
      · cases hSym

private theorem decodeA64ProgramLoop_len_le :
    ∀ (fuel : Nat) (bs : List UInt8) (insns : List A64Instr),
      decodeA64ProgramLoop fuel bs = some insns → insns.length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro bs insns h
      cases bs with
      | nil => cases h; exact Nat.le_refl 0
      | cons _ _ => cases h
  | succ f ih =>
      intro bs insns h
      cases bs with
      | nil => cases h; exact Nat.zero_le _
      | cons b rest =>
          unfold decodeA64ProgramLoop at h
          cases hd : decodeA64One (b :: rest) with
          | none => rw [hd] at h; cases h
          | some pair =>
              rw [hd] at h; dsimp only at h
              cases ht : decodeA64ProgramLoop f pair.2 with
              | none => rw [ht] at h; cases h
              | some tail =>
                  rw [ht] at h; cases h
                  have hSub := ih pair.2 tail ht
                  simp only [List.length_cons]; omega

private theorem decodeA64Program_len_le (bs : List UInt8) (insns : List A64Instr)
    (h : decodeA64Program bs = some insns) : insns.length ≤ bs.length :=
  decodeA64ProgramLoop_len_le bs.length bs insns h

private theorem runSymA64_sound (init : IsaAbiInit) (fullProg : List A64Instr) :
    ∀ (prefixInsns suffix : List A64Instr) (st : A64State) (m : SymRegMap) (retExpr : RelExpr)
      (fuel : Nat),
      fullProg = prefixInsns ++ suffix →
      st.prog = fullProg →
      st.pc = prefixInsns.length →
      suffix.length ≤ fuel →
      a64SymAgrees init m st.regs →
      runSymA64 m suffix = some retExpr →
      ∃ post, execA64Loop fuel st = some (post, 0) ∧
        post.retVal = evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] retExpr := by
  intro prefixInsns suffix
  induction suffix generalizing prefixInsns with
  | nil => intro _ _ _ _ _ _ _ _ _ hRun; cases hRun
  | cons ins rest ih =>
      intro st m retExpr fuel hFull hProg hPc hFuel hA hRun
      cases fuel with
      | zero => simp at hFuel
      | succ f =>
          have hAt : st.prog[st.pc]? = some ins := by rw [hProg, hFull, hPc]; simp
          unfold runSymA64 at hRun
          cases hStep : symA64Step m ins with
          | none => rw [hStep] at hRun; cases hRun
          | some pair =>
              rw [hStep] at hRun
              rcases pair with ⟨m', halted⟩
              have ⟨hHalt, hCont⟩ := symA64Step_sound init st m m' ins halted hA hStep
              cases halted with
              | true =>
                  dsimp only at hRun
                  cases rest with
                  | cons _ _ => simp at hRun
                  | nil =>
                      simp only [List.isEmpty_nil, ↓reduceIte] at hRun
                      rcases hHalt rfl with ⟨rfl, hRet⟩
                      have hEval := a64SymAgrees_get init m' st.regs hA 0 retExpr hRun
                      have ⟨post, hInsH, _, hRv⟩ := hRet _ hEval
                      refine ⟨post, ?_, hRv⟩
                      unfold execA64Loop a64StepFn
                      rw [hAt]; dsimp only; rw [hInsH]
              | false =>
                  have ⟨st', hInsC, hP', hPc', hA'⟩ := hCont rfl
                  have hFull' : fullProg = (prefixInsns ++ [ins]) ++ rest := by
                    rw [hFull, List.append_assoc]; rfl
                  have hPc'' : st'.pc = (prefixInsns ++ [ins]).length := by rw [hPc', hPc]; simp
                  have hFuel' : rest.length ≤ f := by simp at hFuel; omega
                  have ⟨post, hLoop, hRv⟩ := ih (prefixInsns ++ [ins]) st' m' retExpr f
                    hFull' (hP'.trans hProg) hPc'' hFuel' hA' hRun
                  refine ⟨post, ?_, hRv⟩
                  unfold execA64Loop a64StepFn
                  rw [hAt]; dsimp only; rw [hInsC]
                  exact hLoop

/-- Soundness of AArch64 symbolic byte validator directly over `canonicalAarch64Base`. -/
theorem validateAarch64RelProg_sound (bs : List UInt8) (prog : RelProg)
    (hOk : validateAarch64RelProg bs prog = true) (init : IsaAbiInit) :
    IsaRefinesRelProg canonicalAarch64Base bs (bs.length + 2) prog init := by
  unfold validateAarch64RelProg at hOk
  cases hDec : decodeA64Program bs with
  | none => rw [hDec] at hOk; cases hOk
  | some insns =>
      rw [hDec] at hOk; dsimp only at hOk
      cases hSym : runSymA64 symA64Init insns with
      | none => rw [hSym] at hOk; cases hOk
      | some retExpr =>
          rw [hSym] at hOk; dsimp only at hOk
          have hNormEq : normRelExpr retExpr = normRelExpr prog.body := eq_of_beq hOk
          have hLenLe : insns.length ≤ bs.length + 2 :=
            Nat.le_trans (decodeA64Program_len_le bs insns hDec) (Nat.le_add_right _ 2)
          let st0 : A64State :=
            { prog := insns, pc := 0, regs := a64InitRegs init, sp := init.sp0,
              retAddr := init.retAddr, calleeSaved0 := init.calleeSaved0,
              mem := init.mem0, writable := init.writable, stackMem := init.stackMem0 }
          have ⟨post, hLoop, hRv⟩ :=
            runSymA64_sound init insns [] insns st0 symA64Init retExpr (bs.length + 2)
              rfl rfl rfl hLenLe (a64SymAgrees_init init) hSym
          have hExec : canonicalAarch64Base.execWithPeak bs (bs.length + 2) init = some (post, 0) := by
            change execCanonicalAarch64WithPeak bs (bs.length + 2) init = some (post, 0)
            unfold execCanonicalAarch64WithPeak a64InitState
            rw [hDec]; exact hLoop
          have hVal : post.retVal = evalRelProg prog init.arg0 init.arg1 init.arg2 init.arg3 := by
            unfold evalRelProg
            rw [hRv, ← normRelExpr_sound retExpr _ _ _ _ [],
                ← normRelExpr_sound prog.body _ _ _ _ [], hNormEq]
          exact ⟨post, 0, hExec, hVal, canonicalAarch64Base.exec_valid bs (bs.length + 2) init post 0 hExec⟩

/-! ============================================================================
    SECTION 4: RV64IM Real 32-Bit Little-Endian Decoder, Semantics & Validator
    ============================================================================ -/

/-- Decoded leaf RV64IM 64-bit instructions. -/
inductive Rv64Instr where
  | binReg (op : RelBinOp) (rd rs1 rs2 : Nat)
  | binImm (op : RelBinOp) (rd rs1 : Nat) (imm : BitVec 64)
  | slli   (rd rs1 shamt : Nat)
  | srli   (rd rs1 shamt : Nat)
  | lui    (rd : Nat) (imm : BitVec 64)
  | ret
  deriving Repr, DecidableEq

/-- Decode a single 32-bit RV64IM instruction word (fail-closed `none` on unknown encodings). -/
def decodeRv64Word (w : Nat) : Option Rv64Instr :=
  if w == 0x00008067 then some .ret
  else
    let opcode := w % 128
    let rd := (w / 128) % 32
    let funct3 := (w / 4096) % 8
    let rs1 := (w / 32768) % 32
    let rs2 := (w / 1048576) % 32
    let funct7 := (w / 33554432) % 128
    if opcode == 0x33 then
      if funct3 == 0 && funct7 == 0x00 then some (.binReg .add rd rs1 rs2)
      else if funct3 == 0 && funct7 == 0x20 then some (.binReg .sub rd rs1 rs2)
      else if funct3 == 0 && funct7 == 0x01 then some (.binReg .mul rd rs1 rs2)
      else if funct3 == 1 && funct7 == 0x00 then some (.binReg .shl rd rs1 rs2)
      else if funct3 == 4 && funct7 == 0x00 then some (.binReg .bxor rd rs1 rs2)
      else if funct3 == 5 && funct7 == 0x00 then some (.binReg .shr rd rs1 rs2)
      else if funct3 == 6 && funct7 == 0x00 then some (.binReg .bor rd rs1 rs2)
      else if funct3 == 7 && funct7 == 0x00 then some (.binReg .band rd rs1 rs2)
      else none
    else if opcode == 0x13 then
      let imm12 : BitVec 12 := BitVec.ofNat 12 ((w / 1048576) % 4096)
      let imm64 : BitVec 64 := imm12.signExtend 64
      let shamt := (w / 1048576) % 64
      let top6 := (w / 67108864) % 64
      if funct3 == 0 then some (.binImm .add rd rs1 imm64)
      else if funct3 == 4 then some (.binImm .bxor rd rs1 imm64)
      else if funct3 == 6 then some (.binImm .bor rd rs1 imm64)
      else if funct3 == 7 then some (.binImm .band rd rs1 imm64)
      else if funct3 == 1 && top6 == 0 then some (.slli rd rs1 shamt)
      else if funct3 == 5 && top6 == 0 then some (.srli rd rs1 shamt)
      else none
    else if opcode == 0x37 then
      let imm32 : BitVec 32 := BitVec.ofNat 32 (w &&& 0xFFFFF000)
      some (.lui rd (imm32.signExtend 64))
    else none

/-- Decode one 32-bit LE RV64IM instruction from the head of a byte stream. -/
def decodeRv64One : List UInt8 → Option (Rv64Instr × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      (decodeRv64Word (readLe32Word b0 b1 b2 b3)).map fun ins => (ins, rest)
  | _ => none

/-- Fuel-bounded structural decoder for 32-bit LE RV64IM instruction streams. -/
def decodeRv64ProgramLoop : Nat → List UInt8 → Option (List Rv64Instr)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, b :: rest =>
      match decodeRv64One (b :: rest) with
      | none => none
      | some (ins, tailBytes) =>
          match decodeRv64ProgramLoop fuel tailBytes with
          | none => none
          | some tail => some (ins :: tail)

/-- Decode a byte slice into a sequence of 32-bit RV64IM instructions (must be 4-byte aligned). -/
def decodeRv64Program (bs : List UInt8) : Option (List Rv64Instr) :=
  decodeRv64ProgramLoop bs.length bs

/-- RV64 LP64 caller-saved writable registers (`x0`, `t0..t2`=5..7, `a0..a7`=10..17, `t3..t6`=28..31). -/
def rv64WritableReg (r : Nat) : Bool :=
  r == 0 || (5 ≤ r && r ≤ 7) || (10 ≤ r && r ≤ 17) || (28 ≤ r && r ≤ 31)

/-- RV64IM architectural execution state carrying required non-default `stackMem : Mem`,
    arbitrary `scratch0..2` (`t0=x5..t2=x7`), and `Option`-typed registers (uninitialized regs fault). -/
structure Rv64State where
  prog         : List Rv64Instr
  pc           : Nat
  regs         : Nat → Option (BitVec 64)
  sp           : BitVec 64
  retAddr      : BitVec 64
  calleeSaved0 : List (BitVec 64)
  mem          : Mem
  writable     : List MemRange
  stackMem     : Mem

@[simp] def rv64GetReg (regs : Nat → Option (BitVec 64)) (r : Nat) : Option (BitVec 64) :=
  if r == 0 then some 0#64 else regs r

@[simp] def rv64SetReg (regs : Nat → Option (BitVec 64)) (r : Nat) (v : BitVec 64) :
    Nat → Option (BitVec 64) :=
  if r == 0 then regs else fun q => if q == r then some v else regs q

def rv64InitRegs (init : IsaAbiInit) : Nat → Option (BitVec 64)
  | 1  => some init.retAddr
  | 2  => some init.sp0
  | 5  => some init.scratch0
  | 6  => some init.scratch1
  | 7  => some init.scratch2
  | 10 => some init.arg0
  | 11 => some init.arg1
  | 12 => some init.arg2
  | 13 => some init.arg3
  | 14 => some init.arg4
  | 15 => some init.arg5
  | _  => none

def rv64InitState (bs : List UInt8) (init : IsaAbiInit) : Option Rv64State :=
  match decodeRv64Program bs with
  | none => none
  | some prog =>
      some { prog := prog, pc := 0, regs := rv64InitRegs init, sp := init.sp0,
             retAddr := init.retAddr, calleeSaved0 := init.calleeSaved0,
             mem := init.mem0, writable := init.writable, stackMem := init.stackMem0 }

def rv64StepInstr (st : Rv64State) (ins : Rv64Instr) : IsaStepOutcome Rv64State :=
  let contWith (rd : Nat) (v : BitVec 64) : IsaStepOutcome Rv64State :=
    if rv64WritableReg rd then
      .cont { st with pc := st.pc + 1, regs := rv64SetReg st.regs rd v } 0
    else
      .fault
  match ins with
  | .ret =>
      match rv64GetReg st.regs 10 with
      | some rv =>
          .halt { retVal := rv, sp := st.sp, retPc := st.retAddr,
                  calleeSaved := st.calleeSaved0, mem := st.mem }
      | none => .fault
  | .binReg op rd rs1 rs2 =>
      match rv64GetReg st.regs rs1, rv64GetReg st.regs rs2 with
      | some a, some b => contWith rd (evalRelBinOp op a b)
      | _, _ => .fault
  | .binImm op rd rs1 imm =>
      match rv64GetReg st.regs rs1 with
      | some a => contWith rd (evalRelBinOp op a imm)
      | none => .fault
  | .slli rd rs1 sh =>
      match rv64GetReg st.regs rs1 with
      | some a => contWith rd (a <<< (sh % 64))
      | none => .fault
  | .srli rd rs1 sh =>
      match rv64GetReg st.regs rs1 with
      | some a => contWith rd (a >>> (sh % 64))
      | none => .fault
  | .lui rd imm => contWith rd imm

def rv64StepFn (st : Rv64State) : IsaStepOutcome Rv64State :=
  match st.prog[st.pc]? with
  | none => .fault
  | some ins => rv64StepInstr st ins

def execRv64Loop : Nat → Rv64State → Option (IsaAbiPost × Nat)
  | 0, _ => none
  | fuel + 1, st =>
      match rv64StepFn st with
      | .fault => none
      | .halt post => some (post, 0)
      | .cont st' _ => execRv64Loop fuel st'

def execCanonicalRiscv64WithPeak (bs : List UInt8) (fuel : Nat) (init : IsaAbiInit) :
    Option (IsaAbiPost × Nat) :=
  match rv64InitState bs init with
  | none => none
  | some st0 => execRv64Loop fuel st0

private theorem rv64StepInstr_preserves (st st' : Rv64State) (sa : Nat) (ins : Rv64Instr)
    (h : rv64StepInstr st ins = .cont st' sa) :
    st'.mem = st.mem ∧ st'.writable = st.writable ∧
    st'.calleeSaved0 = st.calleeSaved0 ∧ st'.retAddr = st.retAddr ∧ st'.sp = st.sp := by
  cases ins <;> unfold rv64StepInstr at h <;> dsimp only at h
  · split at h
    · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · split at h
    · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · split at h
    · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · split at h
    · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split at h <;> cases h

private theorem rv64StepInstr_halt (st : Rv64State) (post : IsaAbiPost) (ins : Rv64Instr)
    (h : rv64StepInstr st ins = .halt post) :
    post.mem = st.mem ∧ post.calleeSaved = st.calleeSaved0 ∧
    post.sp = st.sp ∧ post.retPc = st.retAddr := by
  cases ins <;> unfold rv64StepInstr at h <;> dsimp only at h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h <;> cases h
  · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem execRv64Loop_fuel_mono :
    ∀ (f1 f2 : Nat), f1 ≤ f2 → ∀ (st : Rv64State) (res : IsaAbiPost × Nat),
      execRv64Loop f1 st = some res → execRv64Loop f2 st = some res := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ h; cases h
  | succ f1 ih =>
      intro f2 hle st res h
      cases f2 with
      | zero => omega
      | succ f2 =>
          unfold execRv64Loop at h ⊢
          cases hs : rv64StepFn st with
          | fault => rw [hs] at h; cases h
          | halt post => rw [hs] at h; exact h
          | cont st' sa => rw [hs] at h; exact ih f2 (Nat.le_of_succ_le_succ hle) st' res h

private theorem execRv64Loop_valid :
    ∀ (fuel : Nat) (st : Rv64State) (post : IsaAbiPost) (peak : Nat),
      execRv64Loop fuel st = some (post, peak) →
      post.mem = st.mem ∧ post.calleeSaved = st.calleeSaved0 ∧
      post.sp = st.sp ∧ post.retPc = st.retAddr ∧ peak = 0 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ f ih =>
      intro st post peak h
      unfold execRv64Loop at h
      cases hs : rv64StepFn st with
      | fault => rw [hs] at h; cases h
      | halt p =>
          rw [hs] at h; cases h
          unfold rv64StepFn at hs
          cases hg : st.prog[st.pc]? with
          | none => rw [hg] at hs; cases hs
          | some ins =>
              rw [hg] at hs
              have ⟨hM, hCS, hSp, hR⟩ := rv64StepInstr_halt st post ins hs
              exact ⟨hM, hCS, hSp, hR, rfl⟩
      | cont st' sa =>
          rw [hs] at h
          unfold rv64StepFn at hs
          cases hg : st.prog[st.pc]? with
          | none => rw [hg] at hs; cases hs
          | some ins =>
              rw [hg] at hs
              have ⟨hM1, _, hCS1, hR1, hSp1⟩ := rv64StepInstr_preserves st st' sa ins hs
              have ⟨hM2, hCS2, hSp2, hR2, hPk⟩ := ih st' post peak h
              exact ⟨hM2.trans hM1, hCS2.trans hCS1, hSp2.trans hSp1, hR2.trans hR1, hPk⟩

/-- Canonical RV64IM `CanonicalIsaBase` instance (explicit `stackMem0 : Mem`, `peakStack = 0`). -/
def canonicalRiscv64Base : CanonicalIsaBase where
  arch := .riscv64
  maxStackBytes := 0
  maxStackBound := Nat.zero_le _
  expectedRetSp := fun init => init.sp0
  peakStackFn := fun _ _ => 0
  execWithPeak := execCanonicalRiscv64WithPeak
  exec_fuel_mono := fun bs f1 f2 init res hle h => by
    unfold execCanonicalRiscv64WithPeak at h ⊢
    cases hi : rv64InitState bs init with
    | none => rw [hi] at h; cases h
    | some st0 => rw [hi] at h; exact execRv64Loop_fuel_mono f1 f2 hle st0 res h
  exec_peak_eq := fun bs fuel init post peak h => by
    unfold execCanonicalRiscv64WithPeak at h
    cases hi : rv64InitState bs init with
    | none => rw [hi] at h; cases h
    | some st0 =>
        rw [hi] at h
        have hV := execRv64Loop_valid fuel st0 post peak h
        rw [hV.2.2.2.2]; exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  exec_valid := fun bs fuel init post peak h => by
    unfold execCanonicalRiscv64WithPeak at h
    cases hi : rv64InitState bs init with
    | none => rw [hi] at h; cases h
    | some st0 =>
        rw [hi] at h
        unfold rv64InitState at hi
        cases hdec : decodeRv64Program bs with
        | none => rw [hdec] at hi; cases hi
        | some prog =>
            rw [hdec] at hi; cases hi
            have ⟨hM, hCS, hSp, hR, hPk⟩ := execRv64Loop_valid fuel _ post peak h
            unfold IsaPostValid
            rw [hM, hPk]
            exact ⟨memFramePreserved_refl _ _, hCS, hSp, hR, Nat.le_refl 0, Nat.zero_le _⟩

/-! ### Section 4.1: Symbolic Validator & Soundness for RV64IM -/

def symRv64Init : SymRegMap
  | 0  => some (.const64 0#64)
  | 10 => some (.arg 0)
  | 11 => some (.arg 1)
  | 12 => some (.arg 2)
  | 13 => some (.arg 3)
  | _  => none

@[simp] def symRv64Get (m : SymRegMap) (r : Nat) : Option RelExpr :=
  if r == 0 then some (.const64 0#64) else m r

@[simp] def symRv64Set (m : SymRegMap) (r : Nat) (e : RelExpr) : SymRegMap :=
  if r == 0 then m else fun q => if q == r then some e else m q

def symRv64Step (m : SymRegMap) (ins : Rv64Instr) : Option (SymRegMap × Bool) :=
  let upd (rd : Nat) (oe : Option RelExpr) : Option (SymRegMap × Bool) :=
    if rv64WritableReg rd then oe.map fun e => (symRv64Set m rd e, false) else none
  match ins with
  | .ret => some (m, true)
  | .binReg op rd rs1 rs2 =>
      upd rd (match symRv64Get m rs1, symRv64Get m rs2 with
        | some a, some b => some (.bin op a b) | _, _ => none)
  | .binImm op rd rs1 imm =>
      upd rd ((symRv64Get m rs1).map fun a => .bin op a (.const64 imm))
  | .slli rd rs1 sh =>
      upd rd ((symRv64Get m rs1).map fun a => .bin .shl a (.const64 (BitVec.ofNat 64 (sh % 64))))
  | .srli rd rs1 sh =>
      upd rd ((symRv64Get m rs1).map fun a => .bin .shr a (.const64 (BitVec.ofNat 64 (sh % 64))))
  | .lui rd imm =>
      upd rd (some (.const64 imm))

def runSymRv64 (m : SymRegMap) : List Rv64Instr → Option RelExpr
  | [] => none
  | ins :: rest =>
      match symRv64Step m ins with
      | none => none
      | some (m', true) =>
          if rest.isEmpty then symRv64Get m' 10 else none
      | some (m', false) => runSymRv64 m' rest

/-- Fail-closed symbolic validator for RV64IM machine bytes against `prog : RelProg`. -/
def validateRiscv64RelProg (bs : List UInt8) (prog : RelProg) : Bool :=
  match decodeRv64Program bs with
  | none => false
  | some insns =>
      match runSymRv64 symRv64Init insns with
      | none => false
      | some retExpr => normRelExpr retExpr == normRelExpr prog.body

private def rv64SymAgrees (init : IsaAbiInit) (m : SymRegMap) (regs : Nat → Option (BitVec 64)) : Prop :=
  ∀ r e, m r = some e →
    rv64GetReg regs r = some (evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] e)

private theorem rv64SymAgrees_get (init : IsaAbiInit) (m : SymRegMap)
    (regs : Nat → Option (BitVec 64))
    (hA : rv64SymAgrees init m regs) (r : Nat) (e : RelExpr) (hG : symRv64Get m r = some e) :
    rv64GetReg regs r = some (evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] e) := by
  unfold symRv64Get at hG
  by_cases h0 : r = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hG
    rw [← hG]; simp [rv64GetReg, evalRelExpr]
  · have hNe : (r == 0) = false := beq_false_of_ne h0
    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hG
    exact hA r e hG

private theorem rv64SymAgrees_set (init : IsaAbiInit) (m : SymRegMap)
    (regs : Nat → Option (BitVec 64))
    (hA : rv64SymAgrees init m regs) (rd : Nat) (e : RelExpr) (v : BitVec 64)
    (hVal : v = evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] e) :
    rv64SymAgrees init (symRv64Set m rd e) (rv64SetReg regs rd v) := by
  intro r e' hR
  unfold symRv64Set at hR
  by_cases h0 : rd = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte] at hR ⊢
    simpa [rv64SetReg] using hA r e' hR
  · have hNe0 : (rd == 0) = false := beq_false_of_ne h0
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte] at hR
    by_cases hEq : r = rd
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hR
      subst hR
      simp only [rv64GetReg, rv64SetReg, hNe0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact congrArg some hVal
    · have hNe : (r == rd) = false := beq_false_of_ne hEq
      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hR
      have hOld := hA r e' hR
      by_cases hr0 : r = 0
      · subst hr0; simpa [rv64GetReg] using hOld
      · have hNr0 : (r == 0) = false := beq_false_of_ne hr0
        simp only [rv64GetReg, rv64SetReg, hNe0, hNr0, hNe, Bool.false_eq_true, ↓reduceIte] at hOld ⊢
        exact hOld

private theorem rv64SymAgrees_init (init : IsaAbiInit) :
    rv64SymAgrees init symRv64Init (rv64InitRegs init) := by
  intro r e h
  unfold symRv64Init at h
  split at h <;> first | (cases h; rfl) | cases h

private theorem symRv64Step_sound (init : IsaAbiInit) (st : Rv64State) (m m' : SymRegMap)
    (ins : Rv64Instr) (halted : Bool)
    (hA : rv64SymAgrees init m st.regs)
    (hSym : symRv64Step m ins = some (m', halted)) :
    (halted = true →
      m' = m ∧ ∀ v10, rv64GetReg st.regs 10 = some v10 →
        ∃ post, rv64StepInstr st ins = .halt post ∧
          rv64SymAgrees init m' st.regs ∧ post.retVal = v10) ∧
    (halted = false →
      ∃ st', rv64StepInstr st ins = .cont st' 0 ∧
        st'.prog = st.prog ∧ st'.pc = st.pc + 1 ∧
        rv64SymAgrees init m' st'.regs) := by
  cases ins with
  | ret =>
      unfold symRv64Step at hSym; cases hSym
      refine ⟨fun _ => ⟨rfl, fun v10 h10 =>
        ⟨{ retVal := v10, sp := st.sp, retPc := st.retAddr,
           calleeSaved := st.calleeSaved0, mem := st.mem }, ?_, hA, rfl⟩⟩,
        (fun h => nomatch h)⟩
      unfold rv64StepInstr; rw [h10]
  | binReg op rd rs1 rs2 =>
      unfold symRv64Step at hSym; dsimp only at hSym
      split at hSym
      · rename_i hWr
        cases ha : symRv64Get m rs1 with
        | none => rw [ha] at hSym; cases hSym
        | some ea =>
            cases hb : symRv64Get m rs2 with
            | none => rw [ha, hb] at hSym; cases hSym
            | some eb =>
                rw [ha, hb] at hSym; cases hSym
                have hga := rv64SymAgrees_get init m st.regs hA rs1 ea ha
                have hgb := rv64SymAgrees_get init m st.regs hA rs2 eb hb
                let va := evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] ea
                let vb := evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] eb
                refine ⟨(fun h => nomatch h), fun _ => ?_⟩
                refine ⟨{ st with pc := st.pc + 1, regs := rv64SetReg st.regs rd (evalRelBinOp op va vb) },
                  ?_, rfl, rfl, rv64SymAgrees_set init m st.regs hA rd (.bin op ea eb) _ rfl⟩
                unfold rv64StepInstr; dsimp only; rw [hga, hgb]; simp [hWr, va, vb]
      · cases hSym
  | binImm op rd rs1 imm =>
      unfold symRv64Step at hSym; dsimp only at hSym
      split at hSym
      · rename_i hWr
        cases ha : symRv64Get m rs1 with
        | none => rw [ha] at hSym; cases hSym
        | some ea =>
            rw [ha] at hSym; cases hSym
            have hga := rv64SymAgrees_get init m st.regs hA rs1 ea ha
            let va := evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] ea
            refine ⟨(fun h => nomatch h), fun _ => ?_⟩
            refine ⟨{ st with pc := st.pc + 1, regs := rv64SetReg st.regs rd (evalRelBinOp op va imm) },
              ?_, rfl, rfl, rv64SymAgrees_set init m st.regs hA rd (.bin op ea (.const64 imm)) _ rfl⟩
            unfold rv64StepInstr; dsimp only; rw [hga]; simp [hWr, va]
      · cases hSym
  | slli rd rs1 sh =>
      unfold symRv64Step at hSym; dsimp only at hSym
      split at hSym
      · rename_i hWr
        cases ha : symRv64Get m rs1 with
        | none => rw [ha] at hSym; cases hSym
        | some ea =>
            rw [ha] at hSym; cases hSym
            have hga := rv64SymAgrees_get init m st.regs hA rs1 ea ha
            let va := evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] ea
            refine ⟨(fun h => nomatch h), fun _ => ?_⟩
            refine ⟨{ st with pc := st.pc + 1, regs := rv64SetReg st.regs rd (va <<< (sh % 64)) },
              ?_, rfl, rfl, rv64SymAgrees_set init m st.regs hA rd _ _
                (by simp only [evalRelExpr, evalRelBinOp, bv64_shl_ofNat_mod64, va])⟩
            unfold rv64StepInstr; dsimp only; rw [hga]; simp [hWr, va]
      · cases hSym
  | srli rd rs1 sh =>
      unfold symRv64Step at hSym; dsimp only at hSym
      split at hSym
      · rename_i hWr
        cases ha : symRv64Get m rs1 with
        | none => rw [ha] at hSym; cases hSym
        | some ea =>
            rw [ha] at hSym; cases hSym
            have hga := rv64SymAgrees_get init m st.regs hA rs1 ea ha
            let va := evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] ea
            refine ⟨(fun h => nomatch h), fun _ => ?_⟩
            refine ⟨{ st with pc := st.pc + 1, regs := rv64SetReg st.regs rd (va >>> (sh % 64)) },
              ?_, rfl, rfl, rv64SymAgrees_set init m st.regs hA rd _ _
                (by simp only [evalRelExpr, evalRelBinOp, bv64_shr_ofNat_mod64, va])⟩
            unfold rv64StepInstr; dsimp only; rw [hga]; simp [hWr, va]
      · cases hSym
  | lui rd imm =>
      unfold symRv64Step at hSym; dsimp only at hSym
      split at hSym
      · rename_i hWr
        cases hSym
        refine ⟨(fun h => nomatch h), fun _ => ?_⟩
        refine ⟨{ st with pc := st.pc + 1, regs := rv64SetReg st.regs rd imm },
          ?_, rfl, rfl, rv64SymAgrees_set init m st.regs hA rd _ _ rfl⟩
        unfold rv64StepInstr; dsimp only; simp [hWr]
      · cases hSym

private theorem decodeRv64ProgramLoop_len_le :
    ∀ (fuel : Nat) (bs : List UInt8) (insns : List Rv64Instr),
      decodeRv64ProgramLoop fuel bs = some insns → insns.length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro bs insns h
      cases bs with
      | nil => cases h; exact Nat.le_refl 0
      | cons _ _ => cases h
  | succ f ih =>
      intro bs insns h
      cases bs with
      | nil => cases h; exact Nat.zero_le _
      | cons b rest =>
          unfold decodeRv64ProgramLoop at h
          cases hd : decodeRv64One (b :: rest) with
          | none => rw [hd] at h; cases h
          | some pair =>
              rw [hd] at h; dsimp only at h
              cases ht : decodeRv64ProgramLoop f pair.2 with
              | none => rw [ht] at h; cases h
              | some tail =>
                  rw [ht] at h; cases h
                  have hSub := ih pair.2 tail ht
                  simp only [List.length_cons]; omega

private theorem decodeRv64Program_len_le (bs : List UInt8) (insns : List Rv64Instr)
    (h : decodeRv64Program bs = some insns) : insns.length ≤ bs.length :=
  decodeRv64ProgramLoop_len_le bs.length bs insns h

private theorem runSymRv64_sound (init : IsaAbiInit) (fullProg : List Rv64Instr) :
    ∀ (prefixInsns suffix : List Rv64Instr) (st : Rv64State) (m : SymRegMap) (retExpr : RelExpr)
      (fuel : Nat),
      fullProg = prefixInsns ++ suffix →
      st.prog = fullProg →
      st.pc = prefixInsns.length →
      suffix.length ≤ fuel →
      rv64SymAgrees init m st.regs →
      runSymRv64 m suffix = some retExpr →
      ∃ post, execRv64Loop fuel st = some (post, 0) ∧
        post.retVal = evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] retExpr := by
  intro prefixInsns suffix
  induction suffix generalizing prefixInsns with
  | nil => intro _ _ _ _ _ _ _ _ _ hRun; cases hRun
  | cons ins rest ih =>
      intro st m retExpr fuel hFull hProg hPc hFuel hA hRun
      cases fuel with
      | zero => simp at hFuel
      | succ f =>
          have hAt : st.prog[st.pc]? = some ins := by rw [hProg, hFull, hPc]; simp
          unfold runSymRv64 at hRun
          cases hStep : symRv64Step m ins with
          | none => rw [hStep] at hRun; cases hRun
          | some pair =>
              rw [hStep] at hRun
              rcases pair with ⟨m', halted⟩
              have ⟨hHalt, hCont⟩ := symRv64Step_sound init st m m' ins halted hA hStep
              cases halted with
              | true =>
                  dsimp only at hRun
                  cases rest with
                  | cons _ _ => simp at hRun
                  | nil =>
                      simp only [List.isEmpty_nil, ↓reduceIte] at hRun
                      rcases hHalt rfl with ⟨rfl, hRet⟩
                      have hEval := rv64SymAgrees_get init m' st.regs hA 10 retExpr hRun
                      have ⟨post, hInsH, _, hRv⟩ := hRet _ hEval
                      refine ⟨post, ?_, hRv⟩
                      unfold execRv64Loop rv64StepFn
                      rw [hAt]; dsimp only; rw [hInsH]
              | false =>
                  have ⟨st', hInsC, hP', hPc', hA'⟩ := hCont rfl
                  have hFull' : fullProg = (prefixInsns ++ [ins]) ++ rest := by
                    rw [hFull, List.append_assoc]; rfl
                  have hPc'' : st'.pc = (prefixInsns ++ [ins]).length := by rw [hPc', hPc]; simp
                  have hFuel' : rest.length ≤ f := by simp at hFuel; omega
                  have ⟨post, hLoop, hRv⟩ := ih (prefixInsns ++ [ins]) st' m' retExpr f
                    hFull' (hP'.trans hProg) hPc'' hFuel' hA' hRun
                  refine ⟨post, ?_, hRv⟩
                  unfold execRv64Loop rv64StepFn
                  rw [hAt]; dsimp only; rw [hInsC]
                  exact hLoop

/-- Soundness of RV64IM symbolic byte validator directly over `canonicalRiscv64Base`. -/
theorem validateRiscv64RelProg_sound (bs : List UInt8) (prog : RelProg)
    (hOk : validateRiscv64RelProg bs prog = true) (init : IsaAbiInit) :
    IsaRefinesRelProg canonicalRiscv64Base bs (bs.length + 2) prog init := by
  unfold validateRiscv64RelProg at hOk
  cases hDec : decodeRv64Program bs with
  | none => rw [hDec] at hOk; cases hOk
  | some insns =>
      rw [hDec] at hOk; dsimp only at hOk
      cases hSym : runSymRv64 symRv64Init insns with
      | none => rw [hSym] at hOk; cases hOk
      | some retExpr =>
          rw [hSym] at hOk; dsimp only at hOk
          have hNormEq : normRelExpr retExpr = normRelExpr prog.body := eq_of_beq hOk
          have hLenLe : insns.length ≤ bs.length + 2 :=
            Nat.le_trans (decodeRv64Program_len_le bs insns hDec) (Nat.le_add_right _ 2)
          let st0 : Rv64State :=
            { prog := insns, pc := 0, regs := rv64InitRegs init, sp := init.sp0,
              retAddr := init.retAddr, calleeSaved0 := init.calleeSaved0,
              mem := init.mem0, writable := init.writable, stackMem := init.stackMem0 }
          have ⟨post, hLoop, hRv⟩ :=
            runSymRv64_sound init insns [] insns st0 symRv64Init retExpr (bs.length + 2)
              rfl rfl rfl hLenLe (rv64SymAgrees_init init) hSym
          have hExec : canonicalRiscv64Base.execWithPeak bs (bs.length + 2) init = some (post, 0) := by
            change execCanonicalRiscv64WithPeak bs (bs.length + 2) init = some (post, 0)
            unfold execCanonicalRiscv64WithPeak rv64InitState
            rw [hDec]; exact hLoop
          have hVal : post.retVal = evalRelProg prog init.arg0 init.arg1 init.arg2 init.arg3 := by
            unfold evalRelProg
            rw [hRv, ← normRelExpr_sound retExpr _ _ _ _ [],
                ← normRelExpr_sound prog.body _ _ _ _ [], hNormEq]
          exact ⟨post, 0, hExec, hVal, canonicalRiscv64Base.exec_valid bs (bs.length + 2) init post 0 hExec⟩

/-! ============================================================================
    SECTION 5: x86-64 Symbolic Validator Directly Over `NobleCanonicalIsaBase`
    ============================================================================ -/

abbrev SymX86Map := Reg → Option RelExpr

/-- Caller-saved non-RSP x86-64 registers writable in leaf mode (`rax, rcx, rdx, rsi, rdi, r8..r11`). -/
@[simp] def x86LeafWritableReg : Reg → Bool
  | .rax | .rcx | .rdx | .rsi | .rdi | .r8 | .r9 | .r10 | .r11 => true
  | _ => false

def symX86Init : SymX86Map
  | .rdi => some (.arg 0)
  | .rsi => some (.arg 1)
  | .rdx => some (.arg 2)
  | .rcx => some (.arg 3)
  | _    => none

@[simp] def symX86Set (m : SymX86Map) (r : Reg) (e : RelExpr) : SymX86Map :=
  fun q => if q == r then some e else m q

def symX86AluOp : AluOp → Option RelBinOp
  | .add => some .add
  | .sub => some .sub
  | .and => some .band
  | .or  => some .bor
  | .xor => some .bxor
  | .cmp => none

def symX86EvalMemAddr (m : SymX86Map) (ea : MemAddr) : Option RelExpr :=
  let addDisp (e : RelExpr) : RelExpr :=
    match ea.disp with
    | none => e
    | some d => .bin .add e (.const64 d)
  match ea.base, ea.index with
  | some rb, some (ri, sh) =>
      match m rb, m ri with
      | some eb, some ei =>
          let idx := if sh == 0 then ei else .bin .shl ei (.const64 (BitVec.ofNat 64 sh))
          if sh < 64 then some (addDisp (.bin .add eb idx)) else none
      | _, _ => none
  | some rb, none =>
      (m rb).map fun eb => addDisp eb
  | none, some (ri, sh) =>
      match m ri with
      | some ei =>
          let idx := if sh == 0 then ei else .bin .shl ei (.const64 (BitVec.ofNat 64 sh))
          if sh < 64 then some (addDisp idx) else none
      | none => none
  | none, none =>
      some (addDisp (.const64 0#64))

/-- Non-returning single-instruction x86-64 symbolic step (separate from `.ret` for crisp proofs). -/
def symX86StepNonRet (m : SymX86Map) (ins : X86MemInstr) : Option SymX86Map :=
  let upd (dst : Reg) (oe : Option RelExpr) : Option SymX86Map :=
    if x86LeafWritableReg dst then oe.map fun e => symX86Set m dst e else none
  match ins with
  | .nop => some m
  | .movRR .w64 dst src => upd dst (m src)
  | .movImm .w64 dst imm => upd dst (some (.const64 imm))
  | .movImm .w32 dst imm =>
      upd dst (some (.const64 (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 imm))))
  | .lea .w64 dst ea => upd dst (symX86EvalMemAddr m ea)
  | .aluRR .w64 .xor dst src =>
      if dst == src then upd dst (some (.const64 0#64))
      else upd dst (match m dst, m src with | some a, some b => some (.bin .bxor a b) | _, _ => none)
  | .aluRR .w64 .sub dst src =>
      if dst == src then upd dst (some (.const64 0#64))
      else upd dst (match m dst, m src with | some a, some b => some (.bin .sub a b) | _, _ => none)
  | .aluRR .w32 .xor dst src =>
      if dst == src then upd dst (some (.const64 0#64)) else none
  | .aluRR .w32 .sub dst src =>
      if dst == src then upd dst (some (.const64 0#64)) else none
  | .aluRR .w64 op dst src =>
      match symX86AluOp op with
      | none => none
      | some rop =>
          upd dst (match m dst, m src with | some a, some b => some (.bin rop a b) | _, _ => none)
  | .aluRI .w64 op dst imm =>
      match symX86AluOp op with
      | none => none
      | some rop => upd dst ((m dst).map fun a => .bin rop a (.const64 imm))
  | .imul2 .w64 dst src =>
      upd dst (match m dst, m src with | some a, some b => some (.bin .mul a b) | _, _ => none)
  | .imul3 .w64 dst src imm =>
      upd dst ((m src).map fun a => .bin .mul a (.const64 imm))
  | .shift .w64 .shl dst (.imm k) =>
      upd dst ((m dst).map fun a => .bin .shl a (.const64 (BitVec.ofNat 64 (k % 64))))
  | .shift .w64 .shr dst (.imm k) =>
      upd dst ((m dst).map fun a => .bin .shr a (.const64 (BitVec.ofNat 64 (k % 64))))
  | .shift .w64 .shl dst .cl =>
      upd dst (match m dst, m .rcx with | some a, some c => some (.bin .shl a c) | _, _ => none)
  | .shift .w64 .shr dst .cl =>
      upd dst (match m dst, m .rcx with | some a, some c => some (.bin .shr a c) | _, _ => none)
  | .inc .w64 dst =>
      upd dst ((m dst).map fun a => .bin .add a (.const64 1#64))
  | .dec .w64 dst =>
      upd dst ((m dst).map fun a => .bin .sub a (.const64 1#64))
  | _ => none

/-- Check that decoded x86-64 instructions have strictly contiguous PCs starting at `pc`. -/
def checkContigPcs (pc : Nat) : List DecodedMemInstr → Bool
  | [] => true
  | di :: rest => (di.offset == pc) && (pc < di.nextPc) && checkContigPcs di.nextPc rest

def runSymX86 (m : SymX86Map) : List DecodedMemInstr → Option RelExpr
  | [] => none
  | di :: rest =>
      match di.instr with
      | .ret => if rest.isEmpty then m .rax else none
      | _ =>
          match symX86StepNonRet m di.instr with
          | none => none
          | some m' => runSymX86 m' rest

/-- Fail-closed symbolic validator for x86-64 machine bytes directly over `X86_64MemSem.decodeProgram`
    and `NobleCanonicalX86Sem.progPreservesCalleeSaved`. -/
def validateX86RelProg (bs : List UInt8) (prog : RelProg) : Bool :=
  match decodeProgram bs with
  | none => false
  | some insns =>
      if progPreservesCalleeSaved insns && checkContigPcs 0 insns then
        match runSymX86 symX86Init insns with
        | none => false
        | some retExpr => normRelExpr retExpr == normRelExpr prog.body
      else
        false

private def x86SymAgrees (init : IsaAbiInit) (m : SymX86Map) (st : MemState) : Prop :=
  (∀ r e, m r = some e → getReg64 st r = evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] e) ∧
  st.rspDirty = false ∧ st.stack = [] ∧ st.stackAlloc = 0 ∧ st.fault = false

private theorem x86_getReg64_setReg64_eq (st : MemState) (r : Reg) (v : BitVec 64) :
    getReg64 (setReg64 st r v) r = v := by
  cases r <;> rfl

private theorem x86_getReg64_setReg64_ne (st : MemState) (r q : Reg) (v : BitVec 64) (h : q ≠ r) :
    getReg64 (setReg64 st r v) q = getReg64 st q := by
  cases r <;> cases q <;> first | exact absurd rfl h | rfl

private theorem x86_setReg64_leaf_invariants (st : MemState) (dst : Reg) (v : BitVec 64)
    (hW : x86LeafWritableReg dst = true) :
    (setReg64 st dst v).rspDirty = st.rspDirty ∧
    (setReg64 st dst v).stack = st.stack ∧
    (setReg64 st dst v).stackAlloc = st.stackAlloc ∧
    (setReg64 st dst v).fault = st.fault := by
  cases dst <;> simp [x86LeafWritableReg] at hW <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem x86_setReg32_eq_setReg64_zext (st : MemState) (dst : Reg) (v : BitVec 32)
    (hW : x86LeafWritableReg dst = true) :
    setReg32 st dst v = setReg64 st dst (BitVec.zeroExtend 64 v) := by
  cases dst <;> simp [x86LeafWritableReg] at hW <;> rfl

private theorem x86SymAgrees_set (init : IsaAbiInit) (m : SymX86Map) (st : MemState)
    (hA : x86SymAgrees init m st) (dst : Reg) (hW : x86LeafWritableReg dst = true)
    (e : RelExpr) (v : BitVec 64)
    (hVal : v = evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] e) :
    x86SymAgrees init (symX86Set m dst e) (setReg64 st dst v) := by
  have ⟨hRd, hSt, hSa, hFl⟩ := x86_setReg64_leaf_invariants st dst v hW
  refine ⟨?_, hRd.trans hA.2.1, hSt.trans hA.2.2.1, hSa.trans hA.2.2.2.1, hFl.trans hA.2.2.2.2⟩
  intro q eq hQ
  unfold symX86Set at hQ
  by_cases hEq : q = dst
  · subst hEq
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hQ
    subst hQ
    rw [x86_getReg64_setReg64_eq]
    exact hVal
  · have hNe : (q == dst) = false := beq_false_of_ne hEq
    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hQ
    rw [x86_getReg64_setReg64_ne st dst q v hEq]
    exact hA.1 q eq hQ

private theorem x86SymAgrees_withFlags (init : IsaAbiInit) (m : SymX86Map) (st : MemState)
    (fl : Flags) (hA : x86SymAgrees init m st) :
    x86SymAgrees init m { st with flags := fl } := by
  refine ⟨?_, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩
  intro r e hR
  have hReg : getReg64 { st with flags := fl } r = getReg64 st r := by cases r <;> rfl
  rw [hReg]; exact hA.1 r e hR

private theorem bv64_shiftLeft_bv_eq_nat (x : BitVec 64) (sh : Nat) (hLt : sh < 64) :
    x <<< BitVec.ofNat 64 sh = x <<< sh := by
  have hSmall : sh < 2 ^ 64 := Nat.lt_trans hLt (by decide)
  change x <<< (BitVec.ofNat 64 sh).toNat = x <<< sh
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSmall]

private theorem bv64_shiftRight_bv_eq_nat (x : BitVec 64) (sh : Nat) (hLt : sh < 64) :
    x >>> BitVec.ofNat 64 sh = x >>> sh := by
  have hSmall : sh < 2 ^ 64 := Nat.lt_trans hLt (by decide)
  change x >>> (BitVec.ofNat 64 sh).toNat = x >>> sh
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSmall]

private theorem bv64_and63_toNat (c : BitVec 64) :
    (c &&& 63#64).toNat = c.toNat % 64 := by
  have h : (63#64 : BitVec 64).toNat = 63 := rfl
  have hMod := BitVec.toNat_and c 63#64
  rw [hMod, h]
  exact Nat.and_two_pow_sub_one_eq_mod c.toNat 6

private theorem bv64_shl_and63 (x c : BitVec 64) :
    x <<< (c &&& 63#64) = x <<< (c.toNat % 64) := by
  change x <<< (c &&& 63#64).toNat = x <<< (c.toNat % 64)
  rw [bv64_and63_toNat]

private theorem bv64_shr_and63 (x c : BitVec 64) :
    x >>> (c &&& 63#64) = x >>> (c.toNat % 64) := by
  change x >>> (c &&& 63#64).toNat = x >>> (c.toNat % 64)
  rw [bv64_and63_toNat]

private theorem execShift64_shl_imm_val (v : BitVec 64) (k : Nat) (st : MemState) :
    (execShift64 .shl v (.imm k) st).1 = v <<< (k % 64) := by
  unfold execShift64; dsimp only
  have hModEq : Nat.mod k 64 = k % 64 := rfl
  have hLt : k % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [hModEq]
  cases hm : k % 64 with
  | zero => simp
  | succ m =>
      cases m with
      | zero => rfl
      | succ m' => exact bv64_shiftLeft_bv_eq_nat v (m' + 2) (by omega)

private theorem execShift64_shr_imm_val (v : BitVec 64) (k : Nat) (st : MemState) :
    (execShift64 .shr v (.imm k) st).1 = v >>> (k % 64) := by
  unfold execShift64; dsimp only
  have hModEq : Nat.mod k 64 = k % 64 := rfl
  have hLt : k % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [hModEq]
  cases hm : k % 64 with
  | zero => simp
  | succ m =>
      cases m with
      | zero => rfl
      | succ m' => exact bv64_shiftRight_bv_eq_nat v (m' + 2) (by omega)

private theorem execMemInstr_aluRI_leaf (st : MemState) (op : AluOp) (rop : RelBinOp)
    (dst : Reg) (imm : BitVec 64) (hOp : symX86AluOp op = some rop)
    (hW : x86LeafWritableReg dst = true) :
    ∃ fl, execUnifiedInstr st (.aluRI .w64 op dst imm) =
      some { setReg64 st dst (evalRelBinOp rop (getReg64 st dst) imm) with flags := fl } := by
  cases op <;> simp [symX86AluOp] at hOp <;> subst hOp
  all_goals
    cases dst <;> simp [x86LeafWritableReg] at hW <;>
      exact ⟨_, rfl⟩

private theorem symX86EvalMemAddr_sound (init : IsaAbiInit) (m : SymX86Map) (st : MemState)
    (hA : x86SymAgrees init m st) (ea : MemAddr) (e : RelExpr)
    (hE : symX86EvalMemAddr m ea = some e) :
    evalMemAddr st ea = evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] e := by
  unfold symX86EvalMemAddr at hE
  unfold evalMemAddr
  cases hb : ea.base with
  | none =>
      cases hi : ea.index with
      | none =>
          rw [hb, hi] at hE; cases hE
          cases ea.disp <;> simp [evalRelExpr, evalRelBinOp]
      | some p =>
          rcases p with ⟨ri, sh⟩
          rw [hb, hi] at hE; dsimp only at hE
          cases hri : m ri with
          | none => rw [hri] at hE; cases hE
          | some ei =>
              rw [hri] at hE; dsimp only at hE
              split at hE
              · rename_i hSh
                cases hE
                have hValI := hA.1 ri ei hri
                cases sh with
                | zero =>
                    cases ea.disp with
                    | none => simpa [evalRelExpr, evalRelBinOp] using hValI
                    | some d =>
                        dsimp only [evalRelExpr, evalRelBinOp]
                        rw [hValI]; rfl
                | succ s =>
                    have hMod : (s + 1) % 64 = s + 1 := Nat.mod_eq_of_lt hSh
                    have hShift : getReg64 st ri <<< BitVec.ofNat 64 (s + 1) =
                        evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 []
                          (.bin .shl ei (.const64 (BitVec.ofNat 64 (s + 1)))) := by
                      rw [hValI, bv64_shiftLeft_bv_eq_nat _ _ hSh]
                      simp only [evalRelExpr, evalRelBinOp]
                      have hSmall : s + 1 < 2 ^ 64 := Nat.lt_trans hSh (by decide)
                      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSmall, hMod]
                    cases ea.disp with
                    | none =>
                        change getReg64 st ri <<< BitVec.ofNat 64 (s + 1) = _
                        exact hShift
                    | some d =>
                        change getReg64 st ri <<< BitVec.ofNat 64 (s + 1) + d =
                          evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 []
                            (.bin .shl ei (.const64 (BitVec.ofNat 64 (s + 1)))) + d
                        rw [hShift]
              · cases hE
  | some rb =>
      cases hi : ea.index with
      | none =>
          rw [hb, hi] at hE; dsimp only at hE
          cases hrb : m rb with
          | none => rw [hrb] at hE; cases hE
          | some eb =>
              rw [hrb] at hE; cases hE
              have hValB := hA.1 rb eb hrb
              cases ea.disp with
              | none => exact hValB
              | some d =>
                  dsimp only [evalRelExpr, evalRelBinOp]
                  rw [hValB]
      | some p =>
          rcases p with ⟨ri, sh⟩
          rw [hb, hi] at hE; dsimp only at hE
          cases hrb : m rb with
          | none => rw [hrb] at hE; cases hE
          | some eb =>
              cases hri : m ri with
              | none => rw [hrb, hri] at hE; cases hE
              | some ei =>
                  rw [hrb, hri] at hE; dsimp only at hE
                  split at hE
                  · rename_i hSh
                    cases hE
                    have hValB := hA.1 rb eb hrb
                    have hValI := hA.1 ri ei hri
                    cases sh with
                    | zero =>
                        cases ea.disp with
                        | none =>
                            dsimp only [evalRelExpr, evalRelBinOp]
                            rw [hValB, hValI]; rfl
                        | some d =>
                            dsimp only [evalRelExpr, evalRelBinOp]
                            rw [hValB, hValI]; rfl
                    | succ s =>
                        have hMod : (s + 1) % 64 = s + 1 := Nat.mod_eq_of_lt hSh
                        have hShift : getReg64 st ri <<< BitVec.ofNat 64 (s + 1) =
                            evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 []
                              (.bin .shl ei (.const64 (BitVec.ofNat 64 (s + 1)))) := by
                          rw [hValI, bv64_shiftLeft_bv_eq_nat _ _ hSh]
                          simp only [evalRelExpr, evalRelBinOp]
                          have hSmall : s + 1 < 2 ^ 64 := Nat.lt_trans hSh (by decide)
                          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSmall, hMod]
                        cases ea.disp with
                        | none =>
                            change getReg64 st rb + getReg64 st ri <<< BitVec.ofNat 64 (s + 1) = _
                            dsimp only [evalRelExpr, evalRelBinOp]
                            rw [hValB, hShift]; rfl
                        | some d =>
                            change getReg64 st rb + getReg64 st ri <<< BitVec.ofNat 64 (s + 1) + d = _
                            dsimp only [evalRelExpr, evalRelBinOp]
                            rw [hValB, hShift]; rfl
                  · cases hE

private def x86IsNonCtrl : X86MemInstr → Prop
  | .ret | .jmp _ | .jcc _ _ => False
  | _ => True

private theorem symX86StepNonRet_sound (init : IsaAbiInit) (st : MemState) (m m' : SymX86Map)
    (ins : X86MemInstr)
    (hA : x86SymAgrees init m st)
    (hSym : symX86StepNonRet m ins = some m') :
    x86IsNonCtrl ins ∧
    ∃ st', execUnifiedInstr st ins = some st' ∧ x86SymAgrees init m' st' := by
  cases ins with
  | ret => unfold symX86StepNonRet at hSym; cases hSym
  | jmp _ => unfold symX86StepNonRet at hSym; cases hSym
  | jcc _ _ => unfold symX86StepNonRet at hSym; cases hSym
  | nop =>
      unfold symX86StepNonRet at hSym; cases hSym
      exact ⟨trivial, st, rfl, hA⟩
  | movRR sz dst src =>
      cases sz with
      | w32 => unfold symX86StepNonRet at hSym; cases hSym
      | w64 =>
          unfold symX86StepNonRet at hSym; dsimp only at hSym
          split at hSym
          · rename_i hW
            cases hs : m src with
            | none => rw [hs] at hSym; cases hSym
            | some es =>
                rw [hs] at hSym; cases hSym
                exact ⟨trivial, setReg64 st dst (getReg64 st src), rfl,
                  x86SymAgrees_set init m st hA dst hW es _ (hA.1 src es hs)⟩
          · cases hSym
  | movImm sz dst imm =>
      cases sz with
      | w64 =>
          unfold symX86StepNonRet at hSym; dsimp only at hSym
          split at hSym
          · rename_i hW
            cases hSym
            exact ⟨trivial, setReg64 st dst imm, rfl,
              x86SymAgrees_set init m st hA dst hW (.const64 imm) imm rfl⟩
          · cases hSym
      | w32 =>
          unfold symX86StepNonRet at hSym; dsimp only at hSym
          split at hSym
          · rename_i hW
            cases hSym
            refine ⟨trivial, setReg32 st dst (BitVec.extractLsb' 0 32 imm), rfl, ?_⟩
            rw [x86_setReg32_eq_setReg64_zext st dst _ hW]
            exact x86SymAgrees_set init m st hA dst hW _ _ rfl
          · cases hSym
  | lea sz dst ea =>
      cases sz with
      | w32 => unfold symX86StepNonRet at hSym; cases hSym
      | w64 =>
          unfold symX86StepNonRet at hSym; dsimp only at hSym
          split at hSym
          · rename_i hW
            cases hea : symX86EvalMemAddr m ea with
            | none => rw [hea] at hSym; cases hSym
            | some e =>
                rw [hea] at hSym; cases hSym
                exact ⟨trivial, setReg64 st dst (evalMemAddr st ea), rfl,
                  x86SymAgrees_set init m st hA dst hW e _ (symX86EvalMemAddr_sound init m st hA ea e hea)⟩
          · cases hSym
  | aluRR sz op dst src =>
      cases sz with
      | w32 =>
          cases op with
          | xor | sub =>
              unfold symX86StepNonRet at hSym; dsimp only at hSym
              by_cases hEq : dst = src
              · subst hEq
                simp only [beq_self_eq_true, ↓reduceIte] at hSym
                split at hSym
                · rename_i hW
                  cases hSym
                  have hRegEq : X86_64MemSem.regEqb dst dst = true := by cases dst <;> rfl
                  refine ⟨trivial,
                    { setReg64 st dst 0#64 with
                      flags := { zf := some true, sf := some false,
                                 of := some false, cf := some false } },
                    by simp only [execUnifiedInstr, execMemInstr, hRegEq], ?_⟩
                  exact x86SymAgrees_withFlags init _ _ _
                    (x86SymAgrees_set init m st hA dst hW (.const64 0#64) 0#64 rfl)
                · cases hSym
              · have hNe : (dst == src) = false := beq_false_of_ne hEq
                simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hSym; cases hSym
          | _ => unfold symX86StepNonRet at hSym; cases hSym
      | w64 =>
          cases op with
          | cmp => unfold symX86StepNonRet at hSym; cases hSym
          | xor =>
              unfold symX86StepNonRet at hSym; dsimp only at hSym
              by_cases hEq : dst = src
              · subst hEq
                simp only [beq_self_eq_true, ↓reduceIte] at hSym
                split at hSym
                · rename_i hW
                  cases hSym
                  have hRegEq : X86_64MemSem.regEqb dst dst = true := by cases dst <;> rfl
                  refine ⟨trivial,
                    { setReg64 st dst 0#64 with
                      flags := { zf := some true, sf := some false,
                                 of := some false, cf := some false } },
                    by simp only [execUnifiedInstr, execMemInstr, hRegEq], ?_⟩
                  exact x86SymAgrees_withFlags init _ _ _
                    (x86SymAgrees_set init m st hA dst hW (.const64 0#64) 0#64 rfl)
                · cases hSym
              · have hNe : (dst == src) = false := beq_false_of_ne hEq
                have hRegNe : X86_64MemSem.regEqb dst src = false := by
                  cases dst <;> cases src <;> first | exact absurd rfl hEq | rfl
                simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hSym
                split at hSym
                · rename_i hW
                  cases hd : m dst with
                  | none => rw [hd] at hSym; cases hSym
                  | some ed =>
                      cases hs : m src with
                      | none => rw [hd, hs] at hSym; cases hSym
                      | some es =>
                          rw [hd, hs] at hSym; cases hSym
                          refine ⟨trivial, { setReg64 st dst _ with flags := _ },
                            by simp only [execUnifiedInstr, execMemInstr, hRegNe,
                                          X86_64MemSem.aluEval]; rfl, ?_⟩
                          exact x86SymAgrees_withFlags init _ _ _
                            (x86SymAgrees_set init m st hA dst hW (.bin .bxor ed es) _
                              (by rw [hA.1 dst ed hd, hA.1 src es hs]; rfl))
                · cases hSym
          | sub =>
              unfold symX86StepNonRet at hSym; dsimp only at hSym
              by_cases hEq : dst = src
              · subst hEq
                simp only [beq_self_eq_true, ↓reduceIte] at hSym
                split at hSym
                · rename_i hW
                  cases hSym
                  have hRegEq : X86_64MemSem.regEqb dst dst = true := by cases dst <;> rfl
                  refine ⟨trivial,
                    { setReg64 st dst 0#64 with
                      flags := { zf := some true, sf := some false,
                                 of := some false, cf := some false } },
                    by simp only [execUnifiedInstr, execMemInstr, hRegEq], ?_⟩
                  exact x86SymAgrees_withFlags init _ _ _
                    (x86SymAgrees_set init m st hA dst hW (.const64 0#64) 0#64 rfl)
                · cases hSym
              · have hNe : (dst == src) = false := beq_false_of_ne hEq
                have hRegNe : X86_64MemSem.regEqb dst src = false := by
                  cases dst <;> cases src <;> first | exact absurd rfl hEq | rfl
                simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hSym
                split at hSym
                · rename_i hW
                  cases hd : m dst with
                  | none => rw [hd] at hSym; cases hSym
                  | some ed =>
                      cases hs : m src with
                      | none => rw [hd, hs] at hSym; cases hSym
                      | some es =>
                          rw [hd, hs] at hSym; cases hSym
                          refine ⟨trivial, { setReg64 st dst _ with flags := _ },
                            by simp only [execUnifiedInstr, execMemInstr, hRegNe,
                                          X86_64MemSem.aluEval]; rfl, ?_⟩
                          exact x86SymAgrees_withFlags init _ _ _
                            (x86SymAgrees_set init m st hA dst hW (.bin .sub ed es) _
                              (by rw [hA.1 dst ed hd, hA.1 src es hs]; rfl))
                · cases hSym
          | add | and | or =>
              unfold symX86StepNonRet at hSym; dsimp only [symX86AluOp] at hSym
              split at hSym
              · rename_i hW
                cases hd : m dst with
                | none => rw [hd] at hSym; cases hSym
                | some ed =>
                    cases hs : m src with
                    | none => rw [hd, hs] at hSym; cases hSym
                    | some es =>
                        rw [hd, hs] at hSym; cases hSym
                        refine ⟨trivial, { setReg64 st dst _ with flags := _ }, rfl, ?_⟩
                        exact x86SymAgrees_withFlags init _ _ _
                          (x86SymAgrees_set init m st hA dst hW _ _
                            (by rw [hA.1 dst ed hd, hA.1 src es hs]; rfl))
              · cases hSym
  | aluRI sz op dst imm =>
      cases sz with
      | w32 => unfold symX86StepNonRet at hSym; cases hSym
      | w64 =>
          unfold symX86StepNonRet at hSym; dsimp only at hSym
          cases hOp : symX86AluOp op with
          | none => rw [hOp] at hSym; cases hSym
          | some rop =>
              rw [hOp] at hSym; dsimp only at hSym
              split at hSym
              · rename_i hW
                cases hd : m dst with
                | none => rw [hd] at hSym; cases hSym
                | some ed =>
                    rw [hd] at hSym; cases hSym
                    have ⟨fl, hEx⟩ := execMemInstr_aluRI_leaf st op rop dst imm hOp hW
                    refine ⟨trivial, _, hEx, ?_⟩
                    exact x86SymAgrees_withFlags init _ _ fl
                      (x86SymAgrees_set init m st hA dst hW (.bin rop ed (.const64 imm)) _
                        (by rw [hA.1 dst ed hd]; rfl))
              · cases hSym
  | imul2 sz dst src =>
      cases sz with
      | w32 => unfold symX86StepNonRet at hSym; cases hSym
      | w64 =>
          unfold symX86StepNonRet at hSym; dsimp only at hSym
          split at hSym
          · rename_i hW
            cases hd : m dst with
            | none => rw [hd] at hSym; cases hSym
            | some ed =>
                cases hs : m src with
                | none => rw [hd, hs] at hSym; cases hSym
                | some es =>
                    rw [hd, hs] at hSym; cases hSym
                    refine ⟨trivial, { setReg64 st dst _ with flags := _ }, rfl, ?_⟩
                    exact x86SymAgrees_withFlags init _ _ _
                      (x86SymAgrees_set init m st hA dst hW (.bin .mul ed es) _
                        (by rw [hA.1 dst ed hd, hA.1 src es hs]; rfl))
          · cases hSym
  | imul3 sz dst src imm =>
      cases sz with
      | w32 => unfold symX86StepNonRet at hSym; cases hSym
      | w64 =>
          unfold symX86StepNonRet at hSym; dsimp only at hSym
          split at hSym
          · rename_i hW
            cases hs : m src with
            | none => rw [hs] at hSym; cases hSym
            | some es =>
                rw [hs] at hSym; cases hSym
                refine ⟨trivial, { setReg64 st dst _ with flags := _ }, rfl, ?_⟩
                exact x86SymAgrees_withFlags init _ _ _
                  (x86SymAgrees_set init m st hA dst hW (.bin .mul es (.const64 imm)) _
                    (by rw [hA.1 src es hs]; rfl))
          · cases hSym
  | shift sz op dst cnt =>
      cases sz with
      | w16 | w32 => unfold symX86StepNonRet at hSym; cases hSym
      | w64 =>
          cases op with
          | rol | ror | sar => unfold symX86StepNonRet at hSym; cases hSym
          | shl =>
              cases cnt with
              | imm k =>
                  unfold symX86StepNonRet at hSym; dsimp only at hSym
                  split at hSym
                  · rename_i hW
                    cases hd : m dst with
                    | none => rw [hd] at hSym; cases hSym
                    | some ed =>
                        rw [hd] at hSym; cases hSym
                        refine ⟨trivial, { setReg64 st dst _ with flags := _ }, rfl, ?_⟩
                        exact x86SymAgrees_withFlags init _ _ _
                          (x86SymAgrees_set init m st hA dst hW _ _
                            (by exact (execShift64_shl_imm_val (getReg64 st dst) k st).trans
                                  (by rw [hA.1 dst ed hd]; simp only [evalRelExpr, evalRelBinOp, bv64_shl_ofNat_mod64])))
                  · cases hSym
              | cl =>
                  unfold symX86StepNonRet at hSym; dsimp only at hSym
                  split at hSym
                  · rename_i hW
                    cases hd : m dst with
                    | none => rw [hd] at hSym; cases hSym
                    | some ed =>
                        cases hc : m .rcx with
                        | none => rw [hd, hc] at hSym; cases hSym
                        | some ec =>
                            rw [hd, hc] at hSym; cases hSym
                            refine ⟨trivial, { setReg64 st dst _ with flags := _ }, rfl, ?_⟩
                            exact x86SymAgrees_withFlags init _ _ _
                              (x86SymAgrees_set init m st hA dst hW (.bin .shl ed ec) _
                                (by simp only [evalRelExpr, evalRelBinOp,
                                      hA.1 dst ed hd, hA.1 .rcx ec hc, bv64_shl_and63]))
                  · cases hSym
          | shr =>
              cases cnt with
              | imm k =>
                  unfold symX86StepNonRet at hSym; dsimp only at hSym
                  split at hSym
                  · rename_i hW
                    cases hd : m dst with
                    | none => rw [hd] at hSym; cases hSym
                    | some ed =>
                        rw [hd] at hSym; cases hSym
                        refine ⟨trivial, { setReg64 st dst _ with flags := _ }, rfl, ?_⟩
                        exact x86SymAgrees_withFlags init _ _ _
                          (x86SymAgrees_set init m st hA dst hW _ _
                            (by exact (execShift64_shr_imm_val (getReg64 st dst) k st).trans
                                  (by rw [hA.1 dst ed hd]; simp only [evalRelExpr, evalRelBinOp, bv64_shr_ofNat_mod64])))
                  · cases hSym
              | cl =>
                  unfold symX86StepNonRet at hSym; dsimp only at hSym
                  split at hSym
                  · rename_i hW
                    cases hd : m dst with
                    | none => rw [hd] at hSym; cases hSym
                    | some ed =>
                        cases hc : m .rcx with
                        | none => rw [hd, hc] at hSym; cases hSym
                        | some ec =>
                            rw [hd, hc] at hSym; cases hSym
                            refine ⟨trivial, { setReg64 st dst _ with flags := _ }, rfl, ?_⟩
                            exact x86SymAgrees_withFlags init _ _ _
                              (x86SymAgrees_set init m st hA dst hW (.bin .shr ed ec) _
                                (by simp only [evalRelExpr, evalRelBinOp,
                                      hA.1 dst ed hd, hA.1 .rcx ec hc, bv64_shr_and63]))
                  · cases hSym
  | inc sz dst =>
      cases sz with
      | w32 => unfold symX86StepNonRet at hSym; cases hSym
      | w64 =>
          unfold symX86StepNonRet at hSym; dsimp only at hSym
          split at hSym
          · rename_i hW
            cases hd : m dst with
            | none => rw [hd] at hSym; cases hSym
            | some ed =>
                rw [hd] at hSym; cases hSym
                refine ⟨trivial, { setReg64 st dst _ with flags := _ }, rfl, ?_⟩
                exact x86SymAgrees_withFlags init _ _ _
                  (x86SymAgrees_set init m st hA dst hW (.bin .add ed (.const64 1#64)) _
                    (by rw [hA.1 dst ed hd]; rfl))
          · cases hSym
  | dec sz dst =>
      cases sz with
      | w32 => unfold symX86StepNonRet at hSym; cases hSym
      | w64 =>
          unfold symX86StepNonRet at hSym; dsimp only at hSym
          split at hSym
          · rename_i hW
            cases hd : m dst with
            | none => rw [hd] at hSym; cases hSym
            | some ed =>
                rw [hd] at hSym; cases hSym
                refine ⟨trivial, { setReg64 st dst _ with flags := _ }, rfl, ?_⟩
                exact x86SymAgrees_withFlags init _ _ _
                  (x86SymAgrees_set init m st hA dst hW (.bin .sub ed (.const64 1#64)) _
                    (by rw [hA.1 dst ed hd]; rfl))
          · cases hSym
  | _ => unfold symX86StepNonRet at hSym; cases hSym

private theorem findInstr_append_head (pfx : List DecodedMemInstr) (di : DecodedMemInstr)
    (rest : List DecodedMemInstr) (hLt : ∀ d ∈ pfx, d.offset < di.offset) :
    findInstr (pfx ++ di :: rest) di.offset = some di := by
  induction pfx with
  | nil => simp [findInstr]
  | cons x xs ih =>
      have hXlt : x.offset < di.offset := hLt x (List.mem_cons_self ..)
      have hNe : Nat.beq x.offset di.offset = false := by
        cases hB : Nat.beq x.offset di.offset with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hB) (Nat.ne_of_lt hXlt)
      change (match Nat.beq x.offset di.offset with | true => some x | false => findInstr (xs ++ di :: rest) di.offset) = some di
      rw [hNe]
      exact ih (fun d hd => hLt d (List.mem_cons_of_mem _ hd))

private theorem decodeLoop_len_le :
    ∀ (fuel pc total : Nat) (bs : List UInt8) (prog : List DecodedMemInstr),
      X86_64MemSem.decodeLoop fuel pc total bs = some prog → prog.length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro pc total bs prog h
      cases bs with
      | nil => cases h; exact Nat.le_refl 0
      | cons _ _ => cases h
  | succ f ih =>
      intro pc total bs prog h
      cases bs with
      | nil => cases h; exact Nat.zero_le _
      | cons b rest =>
          unfold X86_64MemSem.decodeLoop at h
          cases hd : X86_64MemSem.decodeOne pc total (b :: rest) with
          | none => rw [hd] at h; cases h
          | some pair =>
              rw [hd] at h; dsimp only at h
              cases hl : X86_64MemSem.decodeLoop f pair.1.nextPc total pair.2 with
              | none => rw [hl] at h; cases h
              | some tail =>
                  rw [hl] at h; cases h
                  have hSub := ih pair.1.nextPc total pair.2 tail hl
                  simp only [List.length_cons]; omega

private theorem x86SymAgrees_init (init : IsaAbiInit) :
    x86SymAgrees init symX86Init
      (initMemStateFromAbiWithStack init.writable init.stackMem0 (isaInitToX86Abi init)) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro r e h
  cases r <;> first | (cases h; rfl) | cases h

private theorem execUnifiedLoopWithPeak_nonCtrl
    (f : Nat) (fullProg : List DecodedMemInstr) (pc : Nat) (retAddr : BitVec 64)
    (st st' : MemState) (peak : Nat) (di : DecodedMemInstr)
    (hFind : findInstr fullProg pc = some di)
    (hNonCtrl : x86IsNonCtrl di.instr)
    (hExec : execUnifiedInstr st di.instr = some st') :
    execUnifiedLoopWithPeak (f + 1) fullProg pc retAddr st peak =
    execUnifiedLoopWithPeak f fullProg di.nextPc retAddr st' (Nat.max peak st'.stackAlloc) := by
  conv => lhs; unfold execUnifiedLoopWithPeak
  rw [hFind]; dsimp only
  cases hI : di.instr <;> rw [hI] at hNonCtrl hExec
  all_goals first | exact False.elim hNonCtrl | (dsimp only; rw [hExec])

private theorem runSymX86_sound (init : IsaAbiInit) (fullProg : List DecodedMemInstr) :
    ∀ (pfx suffix : List DecodedMemInstr) (pc : Nat) (st : MemState) (m : SymX86Map)
      (retExpr : RelExpr) (fuel : Nat),
      fullProg = pfx ++ suffix →
      checkContigPcs pc suffix = true →
      (∀ d ∈ pfx, d.offset < pc) →
      suffix.length ≤ fuel →
      x86SymAgrees init m st →
      runSymX86 m suffix = some retExpr →
      ∃ post, execUnifiedLoopWithPeak fuel fullProg pc init.retAddr st 0 = some (post, 0) ∧
        post.rax = evalRelExpr init.arg0 init.arg1 init.arg2 init.arg3 [] retExpr := by
  intro pfx suffix
  induction suffix generalizing pfx with
  | nil => intro _ _ _ _ _ _ _ _ _ _ hRun; cases hRun
  | cons di rest ih =>
      intro pc st m retExpr fuel hFull hContig hPfxLt hFuel hA hRun
      cases fuel with
      | zero => simp at hFuel
      | succ f =>
          unfold checkContigPcs at hContig
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hContig
          have hOff : di.offset = pc := hContig.1.1
          have hFind : findInstr fullProg pc = some di := by
            rw [hFull, ← hOff]
            exact findInstr_append_head pfx di rest (fun d hd => by rw [hOff]; exact hPfxLt d hd)
          unfold runSymX86 at hRun
          by_cases hRet : di.instr = .ret
          · rw [hRet] at hRun
            cases rest with
            | cons _ _ => simp at hRun
            | nil =>
                simp only [List.isEmpty_nil, ↓reduceIte] at hRun
                have hRax := hA.1 .rax retExpr hRun
                unfold execUnifiedLoopWithPeak
                rw [hFind]; dsimp only; rw [hRet]
                simp only [hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, Bool.not_false,
                  List.isEmpty_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte]
                exact ⟨_, rfl, hRax⟩
          · have hRunNonRet :
                (match symX86StepNonRet m di.instr with
                 | none => none
                 | some m' => runSymX86 m' rest) = some retExpr := by
              cases hI : di.instr <;> rw [hI] at hRet hRun
              all_goals first | exact absurd rfl hRet | exact hRun
            cases hStep : symX86StepNonRet m di.instr with
            | none => rw [hStep] at hRunNonRet; cases hRunNonRet
            | some m' =>
                rw [hStep] at hRunNonRet
                have ⟨hNonCtrl, st', hExecI, hA'⟩ := symX86StepNonRet_sound init st m m' di.instr hA hStep
                have hFull' : fullProg = (pfx ++ [di]) ++ rest := by
                  rw [hFull, List.append_assoc]; rfl
                have hPfxLt' : ∀ d ∈ pfx ++ [di], d.offset < di.nextPc := by
                  intro d hMem
                  simp only [List.mem_append, List.mem_singleton] at hMem
                  cases hMem with
                  | inl hIn => exact Nat.lt_trans (hPfxLt d hIn) hContig.1.2
                  | inr hEq => rw [hEq, hOff]; exact hContig.1.2
                have hFuel' : rest.length ≤ f := by simp at hFuel; omega
                have ⟨post, hLoop, hRax⟩ :=
                  ih (pfx ++ [di]) di.nextPc st' m' retExpr f
                    hFull' hContig.2 hPfxLt' hFuel' hA' hRunNonRet
                refine ⟨post, ?_, hRax⟩
                rw [execUnifiedLoopWithPeak_nonCtrl f fullProg pc init.retAddr st st' 0 di hFind hNonCtrl hExecI]
                have hSa0 : st'.stackAlloc = 0 := hA'.2.2.2.1
                rw [hSa0]
                exact hLoop

/-- Soundness of x86-64 symbolic byte validator directly over `NobleCanonicalIsaBase.canonicalX86Base`. -/
theorem validateX86RelProg_sound (bs : List UInt8) (prog : RelProg)
    (hOk : validateX86RelProg bs prog = true) (init : IsaAbiInit)
    (hLen6 : init.calleeSaved0.length = 6) :
    IsaRefinesRelProg (canonicalX86Base 0 (Nat.zero_le _)) bs (bs.length + 2) prog init := by
  unfold validateX86RelProg at hOk
  cases hDec : decodeProgram bs with
  | none => rw [hDec] at hOk; cases hOk
  | some insns =>
      rw [hDec] at hOk; dsimp only at hOk
      cases hGuard : (progPreservesCalleeSaved insns && checkContigPcs 0 insns) with
      | false => rw [hGuard] at hOk; cases hOk
      | true =>
          rw [hGuard] at hOk
          simp only [↓reduceIte] at hOk
          have hGuardParts : progPreservesCalleeSaved insns = true ∧ checkContigPcs 0 insns = true := by
            simpa [Bool.and_eq_true] using hGuard
          cases hSym : runSymX86 symX86Init insns with
          | none => rw [hSym] at hOk; cases hOk
          | some retExpr =>
              rw [hSym] at hOk
              have hNormEq : normRelExpr retExpr = normRelExpr prog.body := eq_of_beq hOk
              have hLenLe : insns.length ≤ bs.length + 2 :=
                Nat.le_trans (decodeLoop_len_le bs.length 0 bs.length bs insns hDec)
                  (Nat.le_add_right _ 2)
              have ⟨post, hLoop, hRax⟩ :=
                runSymX86_sound init insns [] insns 0
                  (initMemStateFromAbiWithStack init.writable init.stackMem0 (isaInitToX86Abi init))
                  symX86Init retExpr (bs.length + 2)
                  rfl hGuardParts.2 (fun _ h => by cases h) hLenLe (x86SymAgrees_init init) hSym
              have hNe6 : (init.calleeSaved0.length != 6) = false := by simp [hLen6]
              have hExec : (canonicalX86Base 0 (Nat.zero_le _)).execWithPeak bs (bs.length + 2) init =
                  some (x86PostToIsaPost post, 0) := by
                change execCanonicalX86WithPeak 0 bs (bs.length + 2) init = some (x86PostToIsaPost post, 0)
                unfold execCanonicalX86WithPeak execUnifiedMemAbiWithPeak
                simp only [hNe6, Bool.false_eq_true, ↓reduceIte, hDec, hGuardParts.1]
                change (match execUnifiedLoopWithPeak (bs.length + 2) insns 0 init.retAddr
                    (initMemStateFromAbiWithStack init.writable init.stackMem0 (isaInitToX86Abi init)) 0 with
                  | none => none
                  | some (p, pk) => if pk ≤ 0 then some (x86PostToIsaPost p, pk) else none) =
                  some (x86PostToIsaPost post, 0)
                rw [hLoop]
                simp only [Nat.le_refl, ↓reduceIte]
              have hVal : (x86PostToIsaPost post).retVal =
                  evalRelProg prog init.arg0 init.arg1 init.arg2 init.arg3 := by
                change post.rax = evalRelProg prog init.arg0 init.arg1 init.arg2 init.arg3
                unfold evalRelProg
                rw [hRax, ← normRelExpr_sound retExpr _ _ _ _ [],
                    ← normRelExpr_sound prog.body _ _ _ _ [], hNormEq]
              exact ⟨x86PostToIsaPost post, 0, hExec, hVal,
                (canonicalX86Base 0 (Nat.zero_le _)).exec_valid bs (bs.length + 2) init _ 0 hExec⟩

/-! ============================================================================
    SECTION 6: Consumer-Owned Certificate Predicates & Multi-ISA Fat Soundness
    ============================================================================ -/

/-- Map any closed 3-ISA `IsaArch` to its canonical `CanonicalIsaBase` anchor. -/
def canonicalBaseForArch : IsaArch → CanonicalIsaBase
  | .x86_64  => canonicalX86Base 0 (Nat.zero_le _)
  | .aarch64 => canonicalAarch64Base
  | .riscv64 => canonicalRiscv64Base

/-- ABI callee-saved witness arity precondition (`6` GPRs on System V AMD64). -/
def archCalleeSavedLenOk : IsaArch → IsaAbiInit → Prop
  | .x86_64,  init => init.calleeSaved0.length = 6
  | .aarch64, _    => True
  | .riscv64, _    => True

/-- **Consumer-Owned Relational-Equivalence Certificate (`RelEquivIsaCert`):**
    Pure `App` spine with `codeBytes : List UInt8` at arg 0 (ZERO `ForallE` at root!).
    Certifies BOTH `checkRelProgEquiv candProg frozenProg = true` AND that `codeBytes`
    (x86-64 machine bytes) universally refines `frozenProg` over all 64-bit inputs,
    arbitrary non-default `stackMem0 : Mem`, and arbitrary `scratch0..2`. -/
def RelEquivIsaCert (codeBytes : List UInt8) (candProg : RelProg) (frozenProg : RelProg) : Prop :=
  checkRelProgEquiv candProg frozenProg = true ∧
  ∀ (init : IsaAbiInit), init.calleeSaved0.length = 6 →
    IsaRefinesRelProg (canonicalX86Base 0 (Nat.zero_le _)) codeBytes (codeBytes.length + 2) frozenProg init

/-- Executable fail-closed validator for `RelEquivIsaCert`. -/
def validateRelEquivX86 (codeBytes : List UInt8) (candProg frozenProg : RelProg) : Bool :=
  checkRelProgEquiv candProg frozenProg && validateX86RelProg codeBytes candProg

/-- Reflective constructor for `RelEquivIsaCert` (discharged by `by decide` in NLD1 deltas). -/
theorem relEquivIsaCert_of_validate
    (codeBytes : List UInt8) (candProg frozenProg : RelProg)
    (hOk : validateRelEquivX86 codeBytes candProg frozenProg = true) :
    RelEquivIsaCert codeBytes candProg frozenProg := by
  unfold validateRelEquivX86 at hOk
  simp only [Bool.and_eq_true] at hOk
  refine ⟨hOk.1, ?_⟩
  intro init hLen6
  have hRefCand := validateX86RelProg_sound codeBytes candProg hOk.2 init hLen6
  exact rel_equiv_lifts_isa_refinement (canonicalX86Base 0 (Nat.zero_le _)) codeBytes
    (codeBytes.length + 2) candProg frozenProg hOk.1 init hRefCand

/-- Unpacked semantic soundness of `RelEquivIsaCert`. -/
theorem relEquivIsaCert_sound
    (codeBytes : List UInt8) (candProg frozenProg : RelProg)
    (hCert : RelEquivIsaCert codeBytes candProg frozenProg)
    (init : IsaAbiInit) (hLen6 : init.calleeSaved0.length = 6) :
    ∃ post peak,
      (canonicalX86Base 0 (Nat.zero_le _)).execWithPeak codeBytes (codeBytes.length + 2) init = some (post, peak) ∧
      post.retVal = evalRelProg frozenProg init.arg0 init.arg1 init.arg2 init.arg3 ∧
      post.retVal = evalRelProg candProg init.arg0 init.arg1 init.arg2 init.arg3 ∧
      memFramePreserved init.mem0 post.mem init.writable ∧
      post.calleeSaved = init.calleeSaved0 ∧
      peak ≤ (canonicalX86Base 0 (Nat.zero_le _)).maxStackBytes := by
  rcases hCert with ⟨hEquiv, hAll⟩
  rcases hAll init hLen6 with ⟨post, peak, hExec, hFrozen, hValid⟩
  have hSem := checkRelProgEquiv_sound candProg frozenProg hEquiv init.arg0 init.arg1 init.arg2 init.arg3
  exact ⟨post, peak, hExec, hFrozen, hFrozen.trans hSem.symm, hValid.1, hValid.2.1, hValid.2.2.2.2.1⟩

/-- **Consumer-Owned Unified 3-ISA Behavioral Certificate (`MultiIsaBehavioralCert`):**
    Pure `App` spine with `codeBytes : List UInt8` at arg 0 (ZERO `ForallE` at root!).
    Certifies that `codeBytes` for `arch ∈ {x86_64, aarch64, riscv64}` refines `prog`
    universally over all 64-bit inputs, arbitrary `stackMem0 : Mem`, and arbitrary `scratch0..2`. -/
def MultiIsaBehavioralCert (codeBytes : List UInt8) (arch : IsaArch) (prog : RelProg) : Prop :=
  ∀ (init : IsaAbiInit), archCalleeSavedLenOk arch init →
    IsaRefinesRelProg (canonicalBaseForArch arch) codeBytes (codeBytes.length + 2) prog init

/-- Executable fail-closed 3-ISA validator dispatching directly to each ISA's machine-byte decoder. -/
def validateMultiIsaRelProg (codeBytes : List UInt8) (arch : IsaArch) (prog : RelProg) : Bool :=
  match arch with
  | .x86_64  => validateX86RelProg codeBytes prog
  | .aarch64 => validateAarch64RelProg codeBytes prog
  | .riscv64 => validateRiscv64RelProg codeBytes prog

/-- Reflective constructor for `MultiIsaBehavioralCert` (discharged by `by decide` in NLD1 deltas). -/
theorem multiIsaBehavioralCert_of_validate
    (codeBytes : List UInt8) (arch : IsaArch) (prog : RelProg)
    (hOk : validateMultiIsaRelProg codeBytes arch prog = true) :
    MultiIsaBehavioralCert codeBytes arch prog := by
  cases arch with
  | x86_64  => exact fun init hLen => validateX86RelProg_sound codeBytes prog hOk init hLen
  | aarch64 => exact fun init _ => validateAarch64RelProg_sound codeBytes prog hOk init
  | riscv64 => exact fun init _ => validateRiscv64RelProg_sound codeBytes prog hOk init

/-- Unpacked semantic soundness of `MultiIsaBehavioralCert`. -/
theorem multiIsaBehavioralCert_sound
    (codeBytes : List UInt8) (arch : IsaArch) (prog : RelProg)
    (hCert : MultiIsaBehavioralCert codeBytes arch prog)
    (init : IsaAbiInit) (hCs : archCalleeSavedLenOk arch init) :
    ∃ post peak,
      (canonicalBaseForArch arch).execWithPeak codeBytes (codeBytes.length + 2) init = some (post, peak) ∧
      post.retVal = evalRelProg prog init.arg0 init.arg1 init.arg2 init.arg3 ∧
      IsaPostValid init (canonicalBaseForArch arch).maxStackBytes
        ((canonicalBaseForArch arch).expectedRetSp init) post peak :=
  hCert init hCs

/-- **3-ISA Fat Container Bit-Identical Refinement Theorem (`multi_isa_fat_refinement_bit_identical`):**
    Any 3 admitted `x86_64`, `aarch64`, and `riscv64` byte slices satisfying `MultiIsaBehavioralCert`
    on `pX86`, `pArm`, `pRv` that are relationally equivalent to `frozenProg` execute deterministically
    to bit-identical `BitVec 64` return values AND preserve caller memory and callee-saved registers
    for ALL 64-bit inputs, ALL arbitrary `stackMem0 : Mem`, and ALL `scratch0..2`. -/
theorem multi_isa_fat_refinement_bit_identical
    (x86Bytes armBytes rvBytes : List UInt8)
    (pX86 pArm pRv frozenProg : RelProg)
    (hEqX86 : checkRelProgEquiv pX86 frozenProg = true)
    (hEqArm : checkRelProgEquiv pArm frozenProg = true)
    (hEqRv  : checkRelProgEquiv pRv frozenProg = true)
    (hX86 : MultiIsaBehavioralCert x86Bytes .x86_64 pX86)
    (hArm : MultiIsaBehavioralCert armBytes .aarch64 pArm)
    (hRv  : MultiIsaBehavioralCert rvBytes .riscv64 pRv)
    (init : IsaAbiInit) (hLen6 : init.calleeSaved0.length = 6) :
    ∃ postX peakX postA peakA postR peakR,
      (canonicalBaseForArch .x86_64).execWithPeak x86Bytes (x86Bytes.length + 2) init = some (postX, peakX) ∧
      (canonicalBaseForArch .aarch64).execWithPeak armBytes (armBytes.length + 2) init = some (postA, peakA) ∧
      (canonicalBaseForArch .riscv64).execWithPeak rvBytes (rvBytes.length + 2) init = some (postR, peakR) ∧
      postX.retVal = postA.retVal ∧
      postA.retVal = postR.retVal ∧
      postX.retVal = evalRelProg frozenProg init.arg0 init.arg1 init.arg2 init.arg3 ∧
      memFramePreserved init.mem0 postX.mem init.writable ∧
      memFramePreserved init.mem0 postA.mem init.writable ∧
      memFramePreserved init.mem0 postR.mem init.writable := by
  rcases hX86 init hLen6 with ⟨postX, peakX, hEX, hVX, hValidX⟩
  rcases hArm init trivial with ⟨postA, peakA, hEA, hVA, hValidA⟩
  rcases hRv init trivial with ⟨postR, peakR, hER, hVR, hValidR⟩
  have hSX := checkRelProgEquiv_sound pX86 frozenProg hEqX86 init.arg0 init.arg1 init.arg2 init.arg3
  have hSA := checkRelProgEquiv_sound pArm frozenProg hEqArm init.arg0 init.arg1 init.arg2 init.arg3
  have hSR := checkRelProgEquiv_sound pRv frozenProg hEqRv init.arg0 init.arg1 init.arg2 init.arg3
  have hFX : postX.retVal = evalRelProg frozenProg init.arg0 init.arg1 init.arg2 init.arg3 := hVX.trans hSX
  have hFA : postA.retVal = evalRelProg frozenProg init.arg0 init.arg1 init.arg2 init.arg3 := hVA.trans hSA
  have hFR : postR.retVal = evalRelProg frozenProg init.arg0 init.arg1 init.arg2 init.arg3 := hVR.trans hSR
  exact ⟨postX, peakX, postA, peakA, postR, peakR, hEX, hEA, hER,
    hFX.trans hFA.symm, hFA.trans hFR.symm, hFX, hValidX.1, hValidA.1, hValidR.1⟩

/-! ============================================================================
    SECTION 7: Positive Witnesses & 6+ Fail-Closed Negative Controls
    ============================================================================ -/

/-- Frozen spec 1: `((arg0 * 8) + 0) ^ (arg1 ^ arg1)` (algebraically equivalent to `arg0 <<< 3`). -/
def witnessFrozenStrengthProg : RelProg :=
  { arity := 4
    body := .bin .bxor (.bin .add (.bin .mul (.arg 0) (.const64 8#64)) (.const64 0#64))
                       (.bin .bxor (.arg 1) (.arg 1)) }

/-- Optimized candidate 1: strength-reduced `arg0 <<< 3`. -/
def witnessOptStrengthProg : RelProg :=
  { arity := 4, body := .bin .shl (.arg 0) (.const64 3#64) }

/-- Frozen spec 2: `for i in 0..8 { acc = acc + 3 }` starting at `acc = arg0`. -/
def witnessFrozenLoopProg : RelProg :=
  { arity := 4
    body := .boundedLoop 8 (.arg 0) (.bin .add (.localVar 0) (.const64 3#64)) }

/-- Optimized candidate 2: closed-form `arg0 + 24`. -/
def witnessOptLoopProg : RelProg :=
  { arity := 4, body := .bin .add (.arg 0) (.const64 24#64) }

/-- Real x86-64 bytes for `mov rax, rdi; shl rax, 3; ret` (`48 89 F8 48 C1 E0 03 C3`). -/
def witnessX86Shl3Bytes : List UInt8 := [0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE0, 0x03, 0xC3]

/-- Real AArch64 bytes for `LSL X0, X0, #3` (`UBFM X0, X0, #61, #60` = `0xD37DF000`) + `RET` (`0xD65F03C0`). -/
def witnessAarch64Shl3Bytes : List UInt8 := [0x00, 0xF0, 0x7D, 0xD3, 0xC0, 0x03, 0x5F, 0xD6]

/-- Real RV64IM bytes for `SLLI a0, a0, 3` (`0x00351513`) + `RET` (`0x00008067`). -/
def witnessRiscv64Shl3Bytes : List UInt8 := [0x13, 0x15, 0x35, 0x00, 0x67, 0x80, 0x00, 0x00]

/-- Real x86-64 bytes for `lea rax, [rdi + 24]; ret` (`48 8D 47 18 C3`). -/
def witnessX86Add24Bytes : List UInt8 := [0x48, 0x8D, 0x47, 0x18, 0xC3]

/-- Positive Witness 1: strength-reduction + XOR-cancellation relational certificate on real x86-64 bytes. -/
theorem pos_rel_equiv_strength_reduce_and_xor_cancel :
    RelEquivIsaCert witnessX86Shl3Bytes witnessOptStrengthProg witnessFrozenStrengthProg :=
  relEquivIsaCert_of_validate witnessX86Shl3Bytes witnessOptStrengthProg witnessFrozenStrengthProg (by decide)

/-- Positive Witness 2: bounded-loop closed-form relational certificate on real x86-64 bytes. -/
theorem pos_rel_equiv_bounded_loop_closed_form :
    RelEquivIsaCert witnessX86Add24Bytes witnessOptLoopProg witnessFrozenLoopProg :=
  relEquivIsaCert_of_validate witnessX86Add24Bytes witnessOptLoopProg witnessFrozenLoopProg (by decide)

/-- Positive Witness 3: all 3 ISAs (`x86_64`, `aarch64`, `riscv64`) simultaneously verified
    against `witnessFrozenStrengthProg` and proved bit-identical for all inputs & `stackMem0`. -/
theorem pos_fat_three_isa_bit_identical_witness :
    MultiIsaBehavioralCert witnessX86Shl3Bytes .x86_64 witnessFrozenStrengthProg ∧
    MultiIsaBehavioralCert witnessAarch64Shl3Bytes .aarch64 witnessFrozenStrengthProg ∧
    MultiIsaBehavioralCert witnessRiscv64Shl3Bytes .riscv64 witnessFrozenStrengthProg :=
  ⟨multiIsaBehavioralCert_of_validate witnessX86Shl3Bytes .x86_64 witnessFrozenStrengthProg (by decide),
   multiIsaBehavioralCert_of_validate witnessAarch64Shl3Bytes .aarch64 witnessFrozenStrengthProg (by decide),
   multiIsaBehavioralCert_of_validate witnessRiscv64Shl3Bytes .riscv64 witnessFrozenStrengthProg (by decide)⟩

/-- **Negative Control 1 (`neg_rel_equiv_ret66_vs_dynamic_rejected`):**
    Constant `ret 66` is rejected against both `arg0 + 1` AND `witnessFrozenLoopProg`. -/
theorem neg_rel_equiv_ret66_vs_dynamic_rejected :
    checkRelProgEquiv { arity := 4, body := .const64 66#64 }
                      { arity := 4, body := .bin .add (.arg 0) (.const64 1#64) } = false ∧
    checkRelProgEquiv { arity := 4, body := .const64 66#64 }
                      witnessFrozenLoopProg = false :=
  ⟨rfl, rfl⟩

/-- **Negative Control 2 (`neg_rel_equiv_mul3_vs_shl1_rejected`):**
    Unsound strength reduction `arg0 * 3` vs `arg0 <<< 1` is rejected fail-closed (`= false`). -/
theorem neg_rel_equiv_mul3_vs_shl1_rejected :
    checkRelProgEquiv { arity := 4, body := .bin .mul (.arg 0) (.const64 3#64) }
                      { arity := 4, body := .bin .shl (.arg 0) (.const64 1#64) } = false :=
  rfl

/-- **Negative Control 3 (`neg_rel_equiv_wrong_loop_bound_rejected`):**
    Off-by-one loop bound (`n = 8` vs `n = 9`) is rejected fail-closed (`= false`). -/
theorem neg_rel_equiv_wrong_loop_bound_rejected :
    checkRelProgEquiv
      { arity := 4, body := .boundedLoop 8 (.arg 0) (.bin .add (.localVar 0) (.const64 3#64)) }
      { arity := 4, body := .boundedLoop 9 (.arg 0) (.bin .add (.localVar 0) (.const64 3#64)) } = false :=
  rfl

/-- **Negative Control 4 (`neg_x86_1bit_tamper_rejected`):**
    Flipping 1 bit in the x86-64 shift immediate (`shl rax, 3` -> `shl rax, 2`) is rejected. -/
theorem neg_x86_1bit_tamper_rejected :
    validateMultiIsaRelProg (flipBitAt witnessX86Shl3Bytes 6 0) .x86_64 witnessFrozenStrengthProg = false :=
  rfl

/-- **Negative Control 5 (`neg_aarch64_1bit_tamper_rejected`):**
    Flipping 1 bit in the AArch64 `UBFM` encoding is rejected fail-closed. -/
theorem neg_aarch64_1bit_tamper_rejected :
    validateMultiIsaRelProg (flipBitAt witnessAarch64Shl3Bytes 2 0) .aarch64 witnessFrozenStrengthProg = false :=
  rfl

/-- **Negative Control 6 (`neg_riscv64_1bit_tamper_rejected`):**
    Flipping 1 bit in the RV64IM `SLLI` shift immediate (`3 -> 2`) is rejected fail-closed. -/
theorem neg_riscv64_1bit_tamper_rejected :
    validateMultiIsaRelProg (flipBitAt witnessRiscv64Shl3Bytes 2 4) .riscv64 witnessFrozenStrengthProg = false :=
  rfl

/-- **Negative Control 7 (`neg_a64_sp_imm_clobber_and_leak_rejected`):**
    ARMv8-A immediate `ADD`/`SUB` encoding reg `31` refers to `SP` (NOT `XZR`).
    `ADD SP, X0, #0` (`0x9100001F`), `SUB SP, SP, #16` (`0xD10043FF`), and
    `ADD X0, SP, #0` (`0x910003E0`) MUST fail closed at decode and validation. -/
theorem neg_a64_sp_imm_clobber_and_leak_rejected :
    decodeA64Word 0x9100001F = none ∧
    decodeA64Word 0xD10043FF = none ∧
    decodeA64Word 0x910003E0 = none ∧
    validateMultiIsaRelProg
      [0x1F, 0x00, 0x00, 0x91, 0xC0, 0x03, 0x5F, 0xD6] .aarch64 { arity := 4, body := .arg 0 } = false ∧
    validateMultiIsaRelProg
      [0xFF, 0x43, 0x00, 0xD1, 0xC0, 0x03, 0x5F, 0xD6] .aarch64 { arity := 4, body := .arg 0 } = false ∧
    validateMultiIsaRelProg
      [0xE0, 0x03, 0x00, 0x91, 0xC0, 0x03, 0x5F, 0xD6] .aarch64 { arity := 4, body := .const64 0#64 } = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Negative Control 8 (`neg_uninit_reg_read_and_x18_rejected`):**
    Reading uninitialized registers (`MOV X0, X12; RET` on AArch64, `ADDI a0, t3, 0; RET` on RV64)
    faults in the concrete semantics (unprovable `MultiIsaBehavioralCert` for `0`), and writing
    AAPCS64 platform-reserved `x18` (`MOVZ X18, #0; MOVZ X0, #0; RET`) is rejected fail-closed. -/
theorem neg_uninit_reg_read_and_x18_rejected :
    ¬ MultiIsaBehavioralCert
        [0xE0, 0x03, 0x0C, 0xAA, 0xC0, 0x03, 0x5F, 0xD6] .aarch64 { arity := 4, body := .const64 0#64 } ∧
    ¬ MultiIsaBehavioralCert
        [0x13, 0x05, 0x0E, 0x00, 0x67, 0x80, 0x00, 0x00] .riscv64 { arity := 4, body := .const64 0#64 } ∧
    validateMultiIsaRelProg
      [0x12, 0x00, 0x80, 0xD2, 0x00, 0x00, 0x80, 0xD2, 0xC0, 0x03, 0x5F, 0xD6]
      .aarch64 { arity := 4, body := .const64 0#64 } = false := by
  let init0 : IsaAbiInit := {
    arg0 := 0#64, arg1 := 0#64, arg2 := 0#64, arg3 := 0#64, arg4 := 0#64, arg5 := 0#64,
    scratch0 := 0#64, scratch1 := 0#64, scratch2 := 0#64,
    sp0 := 0#64, retAddr := 0#64, calleeSaved0 := [],
    mem0 := fun _ => 0, readable := [], writable := [], stackMem0 := fun _ => 0
  }
  refine ⟨?_, ?_, rfl⟩
  · intro hCert
    rcases hCert init0 trivial with ⟨post, peak, hExec, _, _⟩
    have hNone :
        (canonicalBaseForArch .aarch64).execWithPeak
          [0xE0, 0x03, 0x0C, 0xAA, 0xC0, 0x03, 0x5F, 0xD6] 10 init0 = none := rfl
    have hBad : none = some (post, peak) := hNone.symm.trans hExec
    cases hBad
  · intro hCert
    rcases hCert init0 trivial with ⟨post, peak, hExec, _, _⟩
    have hNone :
        (canonicalBaseForArch .riscv64).execWithPeak
          [0x13, 0x05, 0x0E, 0x00, 0x67, 0x80, 0x00, 0x00] 10 init0 = none := rfl
    have hBad : none = some (post, peak) := hNone.symm.trans hExec
    cases hBad

/-- **Negative Control 9 (`neg_rel_equiv_arity_mismatch_rejected`):**
    Programs with mismatched arities (`arity := 2` vs `arity := 4`) are rejected fail-closed. -/
theorem neg_rel_equiv_arity_mismatch_rejected :
    checkRelProgEquiv { arity := 2, body := .arg 0 } { arity := 4, body := .arg 0 } = false :=
  rfl

end NobleRelEquivMultiIsa

#print axioms NobleRelEquivMultiIsa.normRelExpr_sound
#print axioms NobleRelEquivMultiIsa.checkRelProgEquiv_sound
#print axioms NobleRelEquivMultiIsa.rel_equiv_lifts_isa_refinement
#print axioms NobleRelEquivMultiIsa.validateAarch64RelProg_sound
#print axioms NobleRelEquivMultiIsa.validateRiscv64RelProg_sound
#print axioms NobleRelEquivMultiIsa.validateX86RelProg_sound
#print axioms NobleRelEquivMultiIsa.relEquivIsaCert_of_validate
#print axioms NobleRelEquivMultiIsa.relEquivIsaCert_sound
#print axioms NobleRelEquivMultiIsa.multiIsaBehavioralCert_of_validate
#print axioms NobleRelEquivMultiIsa.multiIsaBehavioralCert_sound
#print axioms NobleRelEquivMultiIsa.multi_isa_fat_refinement_bit_identical
#print axioms NobleRelEquivMultiIsa.pos_rel_equiv_strength_reduce_and_xor_cancel
#print axioms NobleRelEquivMultiIsa.pos_rel_equiv_bounded_loop_closed_form
#print axioms NobleRelEquivMultiIsa.pos_fat_three_isa_bit_identical_witness
#print axioms NobleRelEquivMultiIsa.neg_rel_equiv_ret66_vs_dynamic_rejected
#print axioms NobleRelEquivMultiIsa.neg_rel_equiv_mul3_vs_shl1_rejected
#print axioms NobleRelEquivMultiIsa.neg_rel_equiv_wrong_loop_bound_rejected
#print axioms NobleRelEquivMultiIsa.neg_x86_1bit_tamper_rejected
#print axioms NobleRelEquivMultiIsa.neg_aarch64_1bit_tamper_rejected
#print axioms NobleRelEquivMultiIsa.neg_riscv64_1bit_tamper_rejected
#print axioms NobleRelEquivMultiIsa.neg_a64_sp_imm_clobber_and_leak_rejected
#print axioms NobleRelEquivMultiIsa.neg_uninit_reg_read_and_x18_rejected
#print axioms NobleRelEquivMultiIsa.neg_rel_equiv_arity_mismatch_rejected
