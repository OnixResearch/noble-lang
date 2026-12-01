import NobleMemSem
import X86_64MemSem
import X86_64LoopInv
import X86_64Avx2Sem

/-!
# Formal Pure-Kernel Proof of Load-Bearing AVX-512BW 64-Byte/Iter Byte-Slice Equality (`GPU-HW-55C`)

Pure Lean 4.35 kernel semantics, byte-level x86_64/VEX/EVEX AVX-512BW decoder, real Noble `.nssa`
AST recognizer (`extractBytesEqProg`), and unbounded `∀ n < 2^62` formal binary translation
validation (BTV) proof for `noble_bytes_eq_avx512` (134-byte standalone PIC AVX-512BW byte-slice
equality kernel for KV key lookup):

```c
int64_t noble_bytes_eq_avx512(
    const uint8_t *a,   // %rdi : readable span [a, a + n)
    const uint8_t *b,   // %rsi : readable span [b, b + n)
    int64_t n           // %rdx : 0 <= n < 2^62
);
// Returns %rax = 1 iff ∀ i < n, a[i] == b[i], else 0. Pure read-only (zero memory writes).
```

Real Noble `.nssa` source (parsed verbatim by `tools/noble-gpu-lower/src/pcc_mem.rs::parse_pcc_mem_ssa_function`):
```noble
fn noble_bytes_eq_avx512(buf.u8 %a, buf.u8 %b, %n: i64) -> i64 {
  %eq = iterate %n (%i, %acc = 1) {
    %ba = buf.load.u8 %a, %i
    %bb = buf.load.u8 %b, %i
    %same = i64.eq %ba, %bb
    %next = i64.and %acc, %same
    yield %next
  }
  ret %eq
}
```

Properties proved with **ZERO `sorryAx`**, **ZERO native axioms** (`["propext", "Classical.choice",
"Quot.sound"]` strictly), and independently re-checked by `nanoda_bin` (on default 8 MB stack) and
`leanchecker-paranoid --fresh`:
1. Direct refinement against real Noble `.nssa` AST `bytesEqNobleProg` (and any alpha-renamed
   instance accepted by `extractBytesEqProg`), proved via `extractBytesEqProg_sound`.
2. Linear-fuel termination (`bytesEqLinearFuel n = 128 + 12 * (n / 64)`) with zero traps/OOB reads,
   including early exit on mismatching 64-byte chunks and fault-suppressing masked EVEX
   `vmovdqu8 zmm{k2}{z}, [base + r8]` tails that NEVER touch bytes at `>= n` (safe against dual
   `PROT_NONE` guard pages flush at BOTH `a + n` AND `b + n`).
3. Exact return value: `post.rax = 1#64` iff `∀ i < n, init.base.mem0 (a + i) = init.base.mem0 (b + i)`,
   else `0#64` (no disjointness between `a` and `b` required — aliased `a == b` works!).
4. Pure read-only guarantee: `post.mem = init.base.mem0` universally (zero store instructions).
5. Strict System V AMD64 ABI callee-saved preservation (`rbx, rbp, r12..r15`, `rsp = rsp0 + 8`, `retPc`).
6. Fail-closed tamper rejection theorems (mutated EVEX opcode, inverted `jne -> je` branch,
   and truncated-buffer OOB read fault).
-/

namespace X86_64MemEqSem

open NobleMemSem X86_64MemSem X86_64LoopInv X86_64Avx2Sem

/-! ## 1. Pure Functional Specification & Real Noble `.nssa` Program Semantics -/

/-- Exact byte-slice equality over `[start, start + len)`: `true` iff every byte at
`a + i` equals the byte at `b + i` for all `i ∈ [start, start + len)`. -/
def specBytesEqAux (mem : Mem) (a b : BitVec 64) (start : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
      (readU8Bv mem (a + BitVec.ofNat 64 start) == readU8Bv mem (b + BitVec.ofNat 64 start)) &&
      specBytesEqAux mem a b (start + 1) k

/-- Pure functional specification: `true` iff `∀ i < n, mem[a + i] = mem[b + i]`. -/
def specBytesEq (mem : Mem) (a b : BitVec 64) (n : Nat) : Bool :=
  specBytesEqAux mem a b 0 n

theorem specBytesEqAux_zero (mem : Mem) (a b : BitVec 64) (s : Nat) :
    specBytesEqAux mem a b s 0 = true := rfl

theorem specBytesEqAux_add (mem : Mem) (a b : BitVec 64) (s p q : Nat) :
    specBytesEqAux mem a b s (p + q) =
      (specBytesEqAux mem a b s p && specBytesEqAux mem a b (s + p) q) := by
  induction p generalizing s with
  | zero => simp [specBytesEqAux]
  | succ k ih =>
      have hadd : k + 1 + q = (k + q) + 1 := by omega
      rw [hadd]
      simp only [specBytesEqAux]
      rw [ih (s + 1), Bool.and_assoc]
      have h1 : s + 1 + k = s + (k + 1) := by omega
      rw [h1]

theorem specBytesEqAux_eq_true_iff (mem : Mem) (a b : BitVec 64) (s len : Nat) :
    specBytesEqAux mem a b s len = true ↔
      ∀ i, s ≤ i → i < s + len → mem (a + BitVec.ofNat 64 i) = mem (b + BitVec.ofNat 64 i) := by
  induction len generalizing s with
  | zero =>
      simp only [specBytesEqAux, true_iff]
      intro i h1 h2; omega
  | succ k ih =>
      simp only [specBytesEqAux, Bool.and_eq_true, beq_iff_eq, readU8Bv, ih (s + 1)]
      constructor
      · intro ⟨hs, hrest⟩ i h1 h2
        by_cases heq : i = s
        · subst heq
          exact UInt8.toBitVec_inj.mp hs
        · exact hrest i (by omega) (by omega)
      · intro hall
        refine ⟨?_, fun i h1 h2 => hall i (by omega) (by omega)⟩
        exact congrArg UInt8.toBitVec (hall s (Nat.le_refl _) (by omega))

theorem specBytesEq_eq_true_iff (mem : Mem) (a b : BitVec 64) (n : Nat) :
    specBytesEq mem a b n = true ↔
      ∀ i < n, mem (a + BitVec.ofNat 64 i) = mem (b + BitVec.ofNat 64 i) := by
  unfold specBytesEq
  rw [specBytesEqAux_eq_true_iff]
  constructor
  · intro h i hi; exact h i (Nat.zero_le _) (by omega)
  · intro h i _ hi; exact h i (by omega)

theorem specBytesEq_succ (mem : Mem) (a b : BitVec 64) (n : Nat) :
    specBytesEq mem a b (n + 1) =
      (specBytesEq mem a b n &&
       (readU8Bv mem (a + BitVec.ofNat 64 n) == readU8Bv mem (b + BitVec.ofNat 64 n))) := by
  unfold specBytesEq
  have h := specBytesEqAux_add mem a b 0 n 1
  simpa [specBytesEqAux] using h

/-- Exact parsed `NobleMemSem.MemProgram` of the real Noble `.nssa` source:
```noble
fn noble_bytes_eq_avx512(buf.u8 %a, buf.u8 %b, %n: i64) -> i64 {
  %eq = iterate %n (%i, %acc = 1) {
    %ba = buf.load.u8 %a, %i
    %bb = buf.load.u8 %b, %i
    %same = i64.eq %ba, %bb
    %next = i64.and %acc, %same
    yield %next
  }
  ret %eq
}
```
Parameter IDs match `pcc_mem.rs::parse_pcc_mem_ssa_function` verbatim:
`%a = 0`, `%b = 1`, `%n = 2`, `%eq = 3`, `%i = 4`, `%acc = 5`,
`%ba = 6`, `%bb = 7`, `%same = 8`, `%next = 9`. -/
def bytesEqNobleProg (maxUnroll : Nat := 0) : MemProgram :=
  { stmts := [
      .forLoop 4 (.var 2) [(5, .imm 1#64)] [
        .bufLoadU8 6 (.var 0) (.var 4),
        .bufLoadU8 7 (.var 1) (.var 4),
        .bin 8 .eq (.var 6) (.var 7),
        .bin 9 .and (.var 5) (.var 8)
      ] [.var 9] [3] maxUnroll
    ]
    ret := .var 3 }

/-- Unbounded `NobleMemSem` evaluator for a single counted-loop `MemProgram`, iterating the
loop body `n` times via `NobleMemSem.evalIterN` (without any static `maxUnroll` cap). -/
def evalUnboundedLoopProg (prog : MemProgram) (args : List (BitVec 64)) (n : Nat) (mem0 : Mem) :
    Option MemEvalResult :=
  match prog.stmts with
  | [.forLoop iterVar _ accInits body accYields finalDsts _] =>
      let outerEnv := initMemEnv args
      let accIds := accInits.map Prod.fst
      let initVals := accInits.map (fun p => evalMemOperand outerEnv p.2)
      let (finalVals, finalMem) :=
        evalIterN (evalLoopBodyStep outerEnv iterVar accIds body accYields) n (initVals, mem0)
      let finalEnv := bindMany outerEnv finalDsts finalVals
      some { retVal := evalMemOperand finalEnv prog.ret, mem := finalMem }
  | _ => none

/-- Pure in-kernel structural recognizer for real Noble `.nssa` byte-slice equality programs
(supports arbitrary SSA variable-ID alpha-renaming, either load order of `%a`/`%b`, and
either operand order of `i64.eq` and `i64.and`, while enforcing strict non-shadowing). -/
def extractBytesEqProg (prog : MemProgram) : Bool :=
  match prog.stmts, prog.ret with
  | [.forLoop iterVar (.var 2) [(accId, .imm 1#64)]
      [ .bufLoadU8 baId (.var b1) (.var i1),
        .bufLoadU8 bbId (.var b2) (.var i2),
        .bin sameId .eq (.var eqL) (.var eqR),
        .bin nextId .and (.var andL) (.var andR) ]
      [.var yId] [eqId] _], .var retId =>
      let bufsOk := (b1 == 0 && b2 == 1) || (b1 == 1 && b2 == 0)
      let itersOk := i1 == iterVar && i2 == iterVar
      let eqOk := (eqL == baId && eqR == bbId) || (eqL == bbId && eqR == baId)
      let andOk := (andL == accId && andR == sameId) || (andL == sameId && andR == accId)
      let retOk := yId == nextId && retId == eqId
      let freshParams :=
        iterVar > 2 && accId > 2 && baId > 2 && bbId > 2 && sameId > 2 && nextId > 2
      let distinct :=
        iterVar != accId &&
        baId != iterVar && baId != accId &&
        bbId != iterVar && bbId != accId && bbId != baId &&
        sameId != iterVar && sameId != accId && sameId != baId && sameId != bbId &&
        nextId != iterVar && nextId != accId && nextId != baId && nextId != bbId && nextId != sameId
      bufsOk && itersOk && eqOk && andOk && retOk && freshParams && distinct
  | _, _ => false

theorem extractBytesEqProg_bytesEqNobleProg (maxUnroll : Nat := 0) :
    extractBytesEqProg (bytesEqNobleProg maxUnroll) = true := rfl

private theorem lookupMemEnv_cons_eq (k : Nat) (v : BitVec 64) (rest : MemEnv) :
    lookupMemEnv ((k, v) :: rest) k = v := by
  simp [lookupMemEnv]

private theorem lookupMemEnv_cons_ne {k id : Nat} (hne : k ≠ id) (v : BitVec 64) (rest : MemEnv) :
    lookupMemEnv ((k, v) :: rest) id = lookupMemEnv rest id := by
  have hb : Nat.beq k id = false := by
    cases h : Nat.beq k id
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) hne
  simp [lookupMemEnv, hb]

private theorem zext64_u8_beq_iff (x y : BitVec 8) :
    (BitVec.zeroExtend 64 x == BitVec.zeroExtend 64 y) = (x == y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : BitVec.zeroExtend 64 x ≠ BitVec.zeroExtend 64 y := by
      intro heq
      apply hxy
      apply BitVec.eq_of_toNat_eq
      have hnat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_setWidth] at hnat
      have hx := x.isLt; have hy := y.isLt
      omega
    rw [beq_false_of_ne hne, beq_false_of_ne hxy]

private theorem bv8_beq_comm (x y : BitVec 8) : (x == y) = (y == x) := by
  by_cases h : x = y
  · subst h; rfl
  · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private theorem bool_to_bv_and (c1 c2 : Bool) :
    (if c1 then 1#64 else 0#64) &&& (if c2 then 1#64 else 0#64) =
      if (c1 && c2) then 1#64 else 0#64 := by
  cases c1 <;> cases c2 <;> decide

private theorem bool_to_bv_and_comm (c1 c2 : Bool) :
    (if c1 then 1#64 else 0#64) &&& (if c2 then 1#64 else 0#64) =
      if (c2 && c1) then 1#64 else 0#64 := by
  cases c1 <;> cases c2 <;> decide

private theorem bytesEq_loop_step_eval
    (a b : BitVec 64) (n : Nat) (mem0 : Mem)
    (iterVar accId baId bbId sameId nextId b1 b2 eqL eqR andL andR : Nat)
    (hbufs : (b1 == 0 && b2 == 1) || (b1 == 1 && b2 == 0) = true)
    (heq : (eqL == baId && eqR == bbId) || (eqL == bbId && eqR == baId) = true)
    (hand : (andL == accId && andR == sameId) || (andL == sameId && andR == accId) = true)
    (hfresh : iterVar > 2 ∧ accId > 2 ∧ baId > 2 ∧ bbId > 2 ∧ sameId > 2 ∧ nextId > 2)
    (hdist : iterVar ≠ accId ∧ baId ≠ iterVar ∧ baId ≠ accId ∧
             bbId ≠ iterVar ∧ bbId ≠ accId ∧ bbId ≠ baId ∧
             sameId ≠ iterVar ∧ sameId ≠ accId ∧ sameId ≠ baId ∧ sameId ≠ bbId)
    (iBv : BitVec 64) (accBool : Bool) :
    let outerEnv := initMemEnv [a, b, BitVec.ofNat 64 n]
    let body := [
      MemStmt.bufLoadU8 baId (.var b1) (.var iterVar),
      MemStmt.bufLoadU8 bbId (.var b2) (.var iterVar),
      MemStmt.bin sameId .eq (.var eqL) (.var eqR),
      MemStmt.bin nextId .and (.var andL) (.var andR)
    ]
    evalLoopBodyStep outerEnv iterVar [accId] body [.var nextId] iBv
      ([if accBool then 1#64 else 0#64], mem0) =
      ([if (accBool && (readU8Bv mem0 (a + iBv) == readU8Bv mem0 (b + iBv))) then 1#64 else 0#64],
       mem0) := by
  rcases hfresh with ⟨hi2, ha2, hba2, hbb2, hs2, _⟩
  rcases hdist with ⟨hia, hbai, hbaa, hbbi, hbba, hbbba, hsi, hsa, hsba, hsbb⟩
  have hbufs' : (b1 = 0 ∧ b2 = 1) ∨ (b1 = 1 ∧ b2 = 0) := by
    simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using hbufs
  have heq' : (eqL = baId ∧ eqR = bbId) ∨ (eqL = bbId ∧ eqR = baId) := by
    simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using heq
  have hand' : (andL = accId ∧ andR = sameId) ∨ (andL = sameId ∧ andR = accId) := by
    simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using hand
  simp only [evalLoopBodyStep, bindMany, evalMemStmts, evalMemStmt, evalMemOperand,
    evalOperands, initMemEnv, initMemEnvAux, evalMemBinOp, readU8Zext64]
  have hL0 : lookupMemEnv [(0, a), (1, b), (2, BitVec.ofNat 64 n)] 0 = a := rfl
  have hL1 : lookupMemEnv [(0, a), (1, b), (2, BitVec.ofNat 64 n)] 1 = b := rfl
  have h_b1_ne_i : iterVar ≠ b1 := by rcases hbufs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h_b1_ne_a : accId ≠ b1 := by rcases hbufs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h_b2_ne_ba : baId ≠ b2 := by rcases hbufs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h_b2_ne_i : iterVar ≠ b2 := by rcases hbufs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h_b2_ne_a : accId ≠ b2 := by rcases hbufs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  rw [lookupMemEnv_cons_ne h_b1_ne_i, lookupMemEnv_cons_ne h_b1_ne_a, lookupMemEnv_cons_eq,
      lookupMemEnv_cons_ne h_b2_ne_ba, lookupMemEnv_cons_ne h_b2_ne_i, lookupMemEnv_cons_ne h_b2_ne_a,
      lookupMemEnv_cons_ne hbai, lookupMemEnv_cons_eq]
  have h_eqL_val :
      lookupMemEnv ((bbId, BitVec.zeroExtend 64 (mem0 (lookupMemEnv [(0, a), (1, b), (2, BitVec.ofNat 64 n)] b2 + iBv)).toBitVec) ::
        (baId, BitVec.zeroExtend 64 (mem0 (lookupMemEnv [(0, a), (1, b), (2, BitVec.ofNat 64 n)] b1 + iBv)).toBitVec) ::
        (iterVar, iBv) :: (accId, if accBool then 1#64 else 0#64) ::
        [(0, a), (1, b), (2, BitVec.ofNat 64 n)]) eqL =
      if eqL == baId then BitVec.zeroExtend 64 (mem0 (lookupMemEnv [(0, a), (1, b), (2, BitVec.ofNat 64 n)] b1 + iBv)).toBitVec
      else BitVec.zeroExtend 64 (mem0 (lookupMemEnv [(0, a), (1, b), (2, BitVec.ofNat 64 n)] b2 + iBv)).toBitVec := by
    rcases heq' with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rw [lookupMemEnv_cons_ne hbbba, lookupMemEnv_cons_eq]; simp
    · rw [lookupMemEnv_cons_eq]; simp [beq_false_of_ne hbbba]
  have h_eqR_val :
      lookupMemEnv ((bbId, BitVec.zeroExtend 64 (mem0 (lookupMemEnv [(0, a), (1, b), (2, BitVec.ofNat 64 n)] b2 + iBv)).toBitVec) ::
        (baId, BitVec.zeroExtend 64 (mem0 (lookupMemEnv [(0, a), (1, b), (2, BitVec.ofNat 64 n)] b1 + iBv)).toBitVec) ::
        (iterVar, iBv) :: (accId, if accBool then 1#64 else 0#64) ::
        [(0, a), (1, b), (2, BitVec.ofNat 64 n)]) eqR =
      if eqR == baId then BitVec.zeroExtend 64 (mem0 (lookupMemEnv [(0, a), (1, b), (2, BitVec.ofNat 64 n)] b1 + iBv)).toBitVec
      else BitVec.zeroExtend 64 (mem0 (lookupMemEnv [(0, a), (1, b), (2, BitVec.ofNat 64 n)] b2 + iBv)).toBitVec := by
    rcases heq' with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [lookupMemEnv_cons_eq]; simp [beq_false_of_ne hbbba]
    · rw [lookupMemEnv_cons_ne hbbba, lookupMemEnv_cons_eq]; simp
  rw [h_eqL_val, h_eqR_val]
  have hcmp :
      ((if eqL == baId then BitVec.zeroExtend 64 (mem0 (lookupMemEnv [(0, a), (1, b), (2, BitVec.ofNat 64 n)] b1 + iBv)).toBitVec
        else BitVec.zeroExtend 64 (mem0 (lookupMemEnv [(0, a), (1, b), (2, BitVec.ofNat 64 n)] b2 + iBv)).toBitVec) ==
       (if eqR == baId then BitVec.zeroExtend 64 (mem0 (lookupMemEnv [(0, a), (1, b), (2, BitVec.ofNat 64 n)] b1 + iBv)).toBitVec
        else BitVec.zeroExtend 64 (mem0 (lookupMemEnv [(0, a), (1, b), (2, BitVec.ofNat 64 n)] b2 + iBv)).toBitVec)) =
      (readU8Bv mem0 (a + iBv) == readU8Bv mem0 (b + iBv)) := by
    rcases hbufs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hbbba, Bool.false_eq_true,
        hL0, hL1, zext64_u8_beq_iff, readU8Bv]
    · simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hbbba, Bool.false_eq_true,
        hL0, hL1, zext64_u8_beq_iff, readU8Bv]
      exact bv8_beq_comm _ _
    · simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hbbba, Bool.false_eq_true,
        hL0, hL1, zext64_u8_beq_iff, readU8Bv]
      exact bv8_beq_comm _ _
    · simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hbbba, Bool.false_eq_true,
        hL0, hL1, zext64_u8_beq_iff, readU8Bv]
  rw [hcmp]
  have hcond : ∀ c : Bool, cond c 1#64 0#64 = if c then 1#64 else 0#64 := fun c => by cases c <;> rfl
  rw [hcond]
  rcases hand' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [lookupMemEnv_cons_ne hsa, lookupMemEnv_cons_ne hbba, lookupMemEnv_cons_ne hbaa,
        lookupMemEnv_cons_ne hia, lookupMemEnv_cons_eq, lookupMemEnv_cons_eq, bool_to_bv_and]
  · rw [lookupMemEnv_cons_eq, lookupMemEnv_cons_ne hsa, lookupMemEnv_cons_ne hbba,
        lookupMemEnv_cons_ne hbaa, lookupMemEnv_cons_ne hia, lookupMemEnv_cons_eq,
        bool_to_bv_and_comm]

/-- Soundness of the in-kernel Noble `.nssa` byte-slice equality recognizer (`extractBytesEqProg`):
for ANY `prog` accepted by `extractBytesEqProg` and ANY unbounded length `n : Nat`,
`evalUnboundedLoopProg prog [a, b, n] n mem0` returns `1#64` iff `specBytesEq mem0 a b n = true`
(else `0#64`) and preserves `mem0` bit-for-bit! -/
theorem extractBytesEqProg_sound {prog : MemProgram} (h : extractBytesEqProg prog = true)
    (a b : BitVec 64) (n : Nat) (mem0 : Mem) :
    evalUnboundedLoopProg prog [a, b, BitVec.ofNat 64 n] n mem0 =
      some { retVal := if specBytesEq mem0 a b n then 1#64 else 0#64, mem := mem0 } := by
  unfold extractBytesEqProg at h
  rcases prog with ⟨stmts, ret⟩
  dsimp only at h
  split at h
  · rename_i iterVar accId baId b1 i1 bbId b2 i2 sameId eqL eqR nextId andL andR yId eqId maxUnroll retId
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hbufs, ⟨hi1, hi2⟩⟩, heq⟩, hand⟩, ⟨hy, hret⟩⟩,
      ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩, d10⟩, _⟩, _⟩, _⟩, _⟩, _⟩⟩
    simp only [beq_iff_eq, decide_eq_true_eq] at hi1 hi2 hy hret h1 h2 h3 h4 h5 h6
    simp only [bne_iff_ne] at d1 d2 d3 d4 d5 d6 d7 d8 d9 d10
    cases hi1; cases hi2; cases hy; cases hret
    unfold evalUnboundedLoopProg
    simp only [List.map, evalMemOperand]
    have hiter : ∀ m : Nat,
        evalIterN
          (evalLoopBodyStep (initMemEnv [a, b, BitVec.ofNat 64 n]) iterVar [accId]
            [ .bufLoadU8 baId (.var b1) (.var iterVar),
              .bufLoadU8 bbId (.var b2) (.var iterVar),
              .bin sameId .eq (.var eqL) (.var eqR),
              .bin nextId .and (.var andL) (.var andR) ]
            [.var nextId])
          m ([1#64], mem0) =
        ([if specBytesEq mem0 a b m then 1#64 else 0#64], mem0) := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
          rw [evalIterN_succ, ih, specBytesEq_succ]
          exact bytesEq_loop_step_eval a b n mem0
            iterVar accId baId bbId sameId nextId b1 b2 eqL eqR andL andR
            hbufs heq hand ⟨h1, h2, h3, h4, h5, h6⟩
            ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩
            (BitVec.ofNat 64 k) (specBytesEq mem0 a b k)
    rw [hiter n]
    simp [bindMany, lookupMemEnv]
  · cases h

/-- Bounded-unroll equivalence: for any `n < 2^63` with `n ≤ maxUnroll`, `NobleMemSem.evalMemProgram`
on `bytesEqNobleProg maxUnroll` evaluates to the exact same `specBytesEq` result and untouched `mem0`. -/
theorem evalMemProgram_bytesEqNobleProg (maxUnroll : Nat) (a b : BitVec 64) (n : Nat) (mem0 : Mem)
    (hn : n < 2 ^ 63) (hcap : n ≤ maxUnroll) :
    evalMemProgram (bytesEqNobleProg maxUnroll) [a, b, BitVec.ofNat 64 n] mem0 =
      { retVal := if specBytesEq mem0 a b n then 1#64 else 0#64, mem := mem0 } := by
  have hunb := extractBytesEqProg_sound (extractBytesEqProg_bytesEqNobleProg maxUnroll) a b n mem0
  unfold evalUnboundedLoopProg bytesEqNobleProg at hunb
  simp only [List.map, evalMemOperand, Option.some.injEq] at hunb
  have hloop := evalMemForLoop_eq_evalIterN
    (initMemEnv [a, b, BitVec.ofNat 64 n]) 4 [5]
    [ .bufLoadU8 6 (.var 0) (.var 4),
      .bufLoadU8 7 (.var 1) (.var 4),
      .bin 8 .eq (.var 6) (.var 7),
      .bin 9 .and (.var 5) (.var 8) ]
    [.var 9] n maxUnroll [1#64] mem0 hn hcap
  have hprog_eq :
      evalMemProgram (bytesEqNobleProg maxUnroll) [a, b, BitVec.ofNat 64 n] mem0 =
      let p := evalMemForLoop (initMemEnv [a, b, BitVec.ofNat 64 n]) 4 (BitVec.ofNat 64 n) [5]
        [ .bufLoadU8 6 (.var 0) (.var 4),
          .bufLoadU8 7 (.var 1) (.var 4),
          .bin 8 .eq (.var 6) (.var 7),
          .bin 9 .and (.var 5) (.var 8) ]
        [.var 9] 0 [1#64] mem0 maxUnroll
      { retVal := evalMemOperand (bindMany (initMemEnv [a, b, BitVec.ofNat 64 n]) [3] p.1) (.var 3)
        mem := p.2 } := rfl
  rw [hprog_eq, hloop]
  exact hunb

/-! ## 2. Pure-Kernel AVX-512BW 64-Byte Equality & Fault-Suppressing Tail Algebra -/

private theorem nat_testBit_eq_mod2 (n k : Nat) :
    Nat.testBit n k = decide ((n / 2 ^ k) % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : (n / 2 ^ k) % 2 with
  | zero => rfl
  | succ m =>
      have hm : m = 0 := by omega
      subst hm; rfl

/-- Exact bit semantics of `shr r9, cl` with `r9 = -1#64` and `cl = 64 - rem` (`1 ≤ rem < 64`):
bit `j` is `true` iff `j < rem`! -/
theorem getLsbD_tailMask (rem : Nat) (h1 : 1 ≤ rem) (h64 : rem < 64) (j : Nat) (_hj : j < 64) :
    ((-1#64 : BitVec 64) >>> (BitVec.ofNat 64 (64 - rem) &&& 63#64).toNat).getLsbD j =
      decide (j < rem) := by
  have hcnt : (BitVec.ofNat 64 (64 - rem) &&& 63#64).toNat = 64 - rem := by
    have heq : BitVec.ofNat 64 (64 - rem) &&& 63#64 = BitVec.ofNat 64 (64 - rem) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and]
      by_cases hi6 : i < 6
      · have hbit : (63#64 : BitVec 64).getLsbD i = true := by
          have : ∀ k : Fin 6, (63#64 : BitVec 64).getLsbD k.val = true := by decide
          exact this ⟨i, hi6⟩
        rw [hbit, Bool.and_true]
      · have hzero : (BitVec.ofNat 64 (64 - rem)).getLsbD i = false := by
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, nat_testBit_eq_mod2]
          have hpow : 64 ≤ 2 ^ i := by
            calc 64 = 2 ^ 6 := by decide
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          have hmod : (64 - rem) % 2 ^ 64 = 64 - rem := Nat.mod_eq_of_lt (by omega)
          rw [hmod, Nat.div_eq_of_lt (by omega)]; rfl
        rw [hzero, Bool.false_and]
    rw [heq]
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hcnt, BitVec.getLsbD_ushiftRight]
  by_cases hjr : j < rem
  · have hlt : (64 - rem) + j < 64 := by omega
    have hff : (-1#64 : BitVec 64).getLsbD ((64 - rem) + j) = true := by
      have : ∀ k : Fin 64, (-1#64 : BitVec 64).getLsbD k.val = true := by decide
      exact this ⟨(64 - rem) + j, hlt⟩
    simp only [hjr, decide_true, hff]
  · have hge : 64 ≤ (64 - rem) + j := by omega
    have h0 : (-1#64 : BitVec 64).getLsbD ((64 - rem) + j) = false :=
      BitVec.getLsbD_of_ge _ _ hge
    simp only [hjr, decide_false, h0]

private theorem neg1_getLsbD (j : Nat) (hj : j < 64) : (-1#64 : BitVec 64).getLsbD j = true := by
  have : ∀ k : Fin 64, (-1#64 : BitVec 64).getLsbD k.val = true := by decide
  exact this ⟨j, hj⟩

private theorem bv64_eq_neg1_iff (x : BitVec 64) :
    x = -1#64 ↔ ∀ j < 64, x.getLsbD j = true := by
  constructor
  · intro hx j hj; subst hx; exact neg1_getLsbD j hj
  · intro hall
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [hall j hj, neg1_getLsbD j hj]

private theorem addr_add_add_ofNat (base : BitVec 64) (off j : Nat) :
    base + BitVec.ofNat 64 off + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (off + j) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

/-- Full 64-byte AVX-512BW `vpcmpeqb k1, zmm0, zmm1` equivalence:
`k1 == -1#64` iff all 64 bytes at `[a + off, a + off + 64)` equal `[b + off, b + off + 64)`! -/
theorem avx512PcmpeqbK_full_eq_neg1 (mem : Mem) (a b : BitVec 64) (off : Nat) :
    (avx512PcmpeqbK (readU512 mem (a + BitVec.ofNat 64 off))
                    (readU512 mem (b + BitVec.ofNat 64 off)) none == -1#64) =
      specBytesEqAux mem a b off 64 := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, bv64_eq_neg1_iff, specBytesEqAux_eq_true_iff]
  constructor
  · intro hall i hi1 hi2
    have hlt : i - off < 64 := by omega
    have hbit := hall (i - off) hlt
    rw [avx512PcmpeqbK, getLsbD_avx512MaskOfPred _ (i - off) hlt] at hbit
    simp only [Bool.true_and, beq_iff_eq] at hbit
    rw [getLane8Z_readU512 _ _ (i - off) hlt, getLane8Z_readU512 _ _ (i - off) hlt,
      addr_add_add_ofNat, addr_add_add_ofNat, show off + (i - off) = i by omega] at hbit
    exact UInt8.toBitVec_inj.mp hbit
  · intro hall j hj
    rw [avx512PcmpeqbK, getLsbD_avx512MaskOfPred _ j hj]
    simp only [Bool.true_and, beq_iff_eq]
    rw [getLane8Z_readU512 _ _ j hj, getLane8Z_readU512 _ _ j hj,
      addr_add_add_ofNat, addr_add_add_ofNat]
    exact congrArg UInt8.toBitVec (hall (off + j) (by omega) (by omega))

/-- Fault-suppressing masked tail AVX-512BW equivalence (`1 ≤ rem < 64`):
after `vmovdqu8 zmm0{k2}{z}, [a + off]` and `vmovdqu8 zmm1{k2}{z}, [b + off]` with
`k2 = (-1#64) >>> (64 - rem)`, unmasked `vpcmpeqb k1, zmm0, zmm1` satisfies
`k1 == -1#64` iff all `rem` active bytes match (`lanes >= rem` are both zeroed, so `0 == 0`)! -/
theorem avx512PcmpeqbK_tail_eq_neg1 (mem : Mem) (a b : BitVec 64) (off rem : Nat)
    (h1 : 1 ≤ rem) (h64 : rem < 64) (z0Old z1Old : Zmm) :
    let k2 := (-1#64 : BitVec 64) >>> (BitVec.ofNat 64 (64 - rem) &&& 63#64).toNat
    (avx512PcmpeqbK
      (readU512Masked mem (a + BitVec.ofNat 64 off) k2 true z0Old)
      (readU512Masked mem (b + BitVec.ofNat 64 off) k2 true z1Old) none == -1#64) =
      specBytesEqAux mem a b off rem := by
  intro k2
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, bv64_eq_neg1_iff, specBytesEqAux_eq_true_iff]
  constructor
  · intro hall i hi1 hi2
    have hltR : i - off < rem := by omega
    have hlt64 : i - off < 64 := by omega
    have hbit := hall (i - off) hlt64
    rw [avx512PcmpeqbK, getLsbD_avx512MaskOfPred _ (i - off) hlt64] at hbit
    simp only [Bool.true_and, beq_iff_eq] at hbit
    have hk2 : k2.getLsbD (i - off) = true := by
      rw [getLsbD_tailMask rem h1 h64 (i - off) hlt64]; simp [hltR]
    simp only [getLane8Z_readU512Masked _ _ _ _ _ (i - off) hlt64,
      hk2, ↓reduceIte, addr_add_add_ofNat, show off + (i - off) = i by omega] at hbit
    exact UInt8.toBitVec_inj.mp hbit
  · intro hall j hj
    rw [avx512PcmpeqbK, getLsbD_avx512MaskOfPred _ j hj]
    simp only [Bool.true_and, beq_iff_eq]
    rw [getLane8Z_readU512Masked _ _ _ _ _ j hj, getLane8Z_readU512Masked _ _ _ _ _ j hj]
    by_cases hjr : j < rem
    · have hk2 : k2.getLsbD j = true := by
        rw [getLsbD_tailMask rem h1 h64 j hj]; simp [hjr]
      simp only [hk2, ↓reduceIte, addr_add_add_ofNat]
      exact congrArg UInt8.toBitVec (hall (off + j) (by omega) (by omega))
    · have hk2 : k2.getLsbD j = false := by
        rw [getLsbD_tailMask rem h1 h64 j hj]; simp [hjr]
      simp only [hk2, Bool.false_eq_true, ↓reduceIte]

/-- Span readability helper: any `w`-byte chunk at `base + off` with `off + w ≤ n < 2^62`
is strictly inside `(base, n)`. -/
theorem inRangeSpanB_of_chunk (base : BitVec 64) (off w n : Nat)
    (hn : n < 2 ^ 62) (hle : off + w ≤ n) :
    inRangeSpanB (base + BitVec.ofNat 64 off) w (base, BitVec.ofNat 64 n) = true := by
  simp only [inRangeSpanB, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq]
  have hsub : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem inAnyRangeSpanB_of_mem {addr : BitVec 64} {w : Nat} {r : MemRange} {ranges : List MemRange}
    (hmem : r ∈ ranges) (hok : inRangeSpanB addr w r = true) :
    inAnyRangeSpanB addr w ranges = true := by
  induction ranges with
  | nil => cases hmem
  | cons r0 rs ih =>
      simp only [inAnyRangeSpanB, Bool.or_eq_true]
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact Or.inl hok
      · exact Or.inr (ih htail)

/-- Fault-suppressing masked tail readability: when `k2` has only bits `0..rem-1` set and
`off + rem ≤ n < 2^62`, EVERY active lane `j` of `vmovdqu8 zmm{k2}{z}, [base + off]` is
authorized inside `(base, n)` — never touching byte `base + n` or any `PROT_NONE` guard page! -/
theorem allMaskedLanesReadable_tail (base : BitVec 64) (off rem n : Nat)
    (ranges : List MemRange)
    (hn : n < 2 ^ 62) (h1 : 1 ≤ rem) (h64 : rem < 64) (hle : off + rem ≤ n)
    (hmem : (base, BitVec.ofNat 64 n) ∈ ranges) :
    let k2 := (-1#64 : BitVec 64) >>> (BitVec.ofNat 64 (64 - rem) &&& 63#64).toNat
    allMaskedLanesReadable (base + BitVec.ofNat 64 off) k2 ranges = true := by
  intro k2
  unfold allMaskedLanesReadable
  have haux : ∀ m, m ≤ 64 →
      allMaskedLanesReadableAux (base + BitVec.ofNat 64 off) k2 ranges m = true := by
    intro m hm
    induction m with
    | zero => rfl
    | succ j ih =>
        simp only [allMaskedLanesReadableAux, ih (by omega), Bool.true_and, Bool.or_eq_true]
        by_cases hjr : j < rem
        · right
          rw [addr_add_add_ofNat]
          exact inAnyRangeSpanB_of_mem hmem
            (inRangeSpanB_of_chunk base (off + j) 1 n hn (by omega))
        · left
          have hk2 : k2.getLsbD j = false := by
            rw [getLsbD_tailMask rem h1 h64 j (by omega)]; simp [hjr]
          simp [hk2]
  exact haux 64 (Nat.le_refl _)

/-! ## 3. Exact Byte-Level Instruction Set, Factored Decoder & Read-Only Execution Semantics -/

/-- Decoded x86_64 + AVX-512BW instruction set for `noble_bytes_eq_avx512`
(pure read-only: zero memory-store instructions!). -/
inductive MemEqInstr where
  | xor32RR  (dst src : Reg)
  | test64RR (lhs rhs : Reg)
  | cmp64RR  (lhs rhs : Reg)
  | cmp64RI  (lhs : Reg) (imm : BitVec 64)
  | mov32RI  (dst : Reg) (imm : BitVec 32)
  | mov64RI  (dst : Reg) (imm : BitVec 64)
  | mov64RR  (dst src : Reg)
  | and64RI  (dst : Reg) (imm : BitVec 64)
  | add64RI  (dst : Reg) (imm : BitVec 64)
  | sub64RR  (dst src : Reg)
  | shr64CL  (dst : Reg)
  | kmovqToR64   (dst : Reg) (src : KReg)
  | kmovqFromR64 (dst : KReg) (src : Reg)
  | evexVmovdqu8Load (dst : YmmReg) (ea : Avx2MemAddr) (kMask : Option KReg) (zeroing : Bool)
  | evexVpcmpeqbK    (dst : KReg) (src1 src2 : YmmReg) (kMask : Option KReg)
  | jcc      (cc : CondCode) (targetPc : Nat)
  | vzeroupper
  | ret
  deriving DecidableEq, Repr

structure DecodedMemEqInstr where
  offset : Nat
  nextPc : Nat
  instr  : MemEqInstr
  deriving DecidableEq, Repr

private def regOfNat4 (n : Nat) : Reg :=
  match n % 16 with
  | 0  => .rax | 1  => .rcx | 2  => .rdx | 3  => .rbx
  | 4  => .rsp | 5  => .rbp | 6  => .rsi | 7  => .rdi
  | 8  => .r8  | 9  => .r9  | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _  => .r15

private def ccOfNibble (n : Nat) : Option CondCode :=
  match n with
  | 0x0 => some .o  | 0x1 => some .no | 0x2 => some .b  | 0x3 => some .ae
  | 0x4 => some .e  | 0x5 => some .ne | 0x6 => some .be | 0x7 => some .a
  | 0x8 => some .s  | 0x9 => some .ns | 0xC => some .l  | 0xD => some .ge
  | 0xE => some .le | 0xF => some .g  | _   => none

/-- Low-depth 8-byte-strided byte lookup on `List UInt8` (recursion depth `≤ pos / 8 + 8` —
stays under depth 25 for 134-byte programs without ever raising `maxRecDepth`!). -/
private def getByteAt : List UInt8 → Nat → Option UInt8
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, p =>
      if p < 8 then
        match p with
        | 0 => some b0 | 1 => some b1 | 2 => some b2 | 3 => some b3
        | 4 => some b4 | 5 => some b5 | 6 => some b6 | _ => some b7
      else getByteAt rest (p - 8)
  | b :: _, 0 => some b
  | _ :: rest, p + 1 => getByteAt rest p
  | [], _ => none

/-- Low-depth 8-byte-strided list length (depth `≤ len / 8 + 8`). -/
private def listLen8 : List UInt8 → Nat
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => 8 + listLen8 rest
  | _ :: rest => 1 + listLen8 rest
  | [] => 0

private def readS8At (bs : List UInt8) (pos : Nat) : Option (BitVec 64 × Nat) :=
  match getByteAt bs pos with
  | some b => some (BitVec.signExtend 64 b.toBitVec, pos + 1)
  | none => none

private def readU32At (bs : List UInt8) (pos : Nat) : Option (BitVec 32 × Nat) := do
  let b0 ← getByteAt bs pos
  let b1 ← getByteAt bs (pos + 1)
  let b2 ← getByteAt bs (pos + 2)
  let b3 ← getByteAt bs (pos + 3)
  let v : BitVec 32 :=
    BitVec.ofNat 32 (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)
  pure (v, pos + 4)

private def resolveTargetPc (nextPc : Nat) (rel : BitVec 64) : Option Nat :=
  let t : BitVec 64 := BitVec.ofNat 64 nextPc + rel
  if t.toNat < 2 ^ 31 then some t.toNat else none

/-- Decode ModRM + optional SIB + disp8/disp32 memory addressing mode (non-RIP-relative). -/
private def decodeMemOperand (bs : List UInt8) (pos : Nat) (rexX rexB : Bool)
    (mod rm : Nat) : Option (Avx2MemAddr × Nat) := do
  let bx := if rexB then 8 else 0
  let xx := if rexX then 8 else 0
  let (baseOpt, idxOpt, scale, p1) ←
    if rm == 4 then do
      let sib ← getByteAt bs pos
      let sc := 1 <<< (sib.toNat / 64)
      let idxCode := (sib.toNat / 8) % 8
      let baseCode := sib.toNat % 8
      let idxO := if idxCode == 4 && !rexX then none else some (regOfNat4 (xx + idxCode))
      if mod == 0 && baseCode == 5 then none
      else pure (some (regOfNat4 (bx + baseCode)), idxO, sc, pos + 1)
    else if mod == 0 && rm == 5 then none
    else pure (some (regOfNat4 (bx + rm)), none, 1, pos)
  match mod with
  | 0 => pure ({ base := baseOpt, index := idxOpt, scale := scale, disp := 0#64 }, p1)
  | 1 => do
      let (d8, p2) ← readS8At bs p1
      pure ({ base := baseOpt, index := idxOpt, scale := scale, disp := d8 }, p2)
  | 2 => do
      let (d32, p2) ← readU32At bs p1
      pure ({ base := baseOpt, index := idxOpt, scale := scale, disp := BitVec.signExtend 64 d32 }, p2)
  | _ => none

/-- Decode 3-byte VEX (`0xC4`) opmask transfer instructions (`kmovq r64, k` / `kmovq k, r64`). -/
private def decodeVex3At (bs : List UInt8) (pc : Nat) : Option DecodedMemEqInstr := do
  let b1 ← getByteAt bs (pc + 1)
  let b2 ← getByteAt bs (pc + 2)
  let op ← getByteAt bs (pc + 3)
  let modrm ← getByteAt bs (pc + 4)
  let vexR := (b1.toNat / 128) % 2 == 0
  let vexX := (b1.toNat / 64) % 2 == 0
  let vexB := (b1.toNat / 32) % 2 == 0
  let mmmmm := b1.toNat % 32
  let vexW := (b2.toNat / 128) % 2 == 1
  let vvvv := 15 - ((b2.toNat / 8) % 16)
  let vexL := (b2.toNat / 4) % 2 == 1
  let pp := b2.toNat % 4
  let mod := modrm.toNat / 64
  let regF := (modrm.toNat / 8) % 8
  let rmF := modrm.toNat % 8
  if mod != 3 || vexL || vexX || !vexW then none
  else if mmmmm == 1 && pp == 3 && vvvv == 0 && op == 0x93 then
    pure ⟨pc, pc + 5, .kmovqToR64 (regOfNat4 ((if vexR then 8 else 0) + regF)) (KReg.fromNat rmF)⟩
  else if mmmmm == 1 && pp == 3 && vvvv == 0 && op == 0x92 then
    if vexR then none
    else pure ⟨pc, pc + 5, .kmovqFromR64 (KReg.fromNat regF) (regOfNat4 ((if vexB then 8 else 0) + rmF))⟩
  else none

/-- Decode 4-byte EVEX (`0x62`) AVX-512BW 512-bit instructions (`vmovdqu8` load & `vpcmpeqb`). -/
private def decodeEvexAt (bs : List UInt8) (pc : Nat) : Option DecodedMemEqInstr := do
  let p0 ← getByteAt bs (pc + 1)
  let p1 ← getByteAt bs (pc + 2)
  let p2 ← getByteAt bs (pc + 3)
  let op ← getByteAt bs (pc + 4)
  let modrm ← getByteAt bs (pc + 5)
  let evR  := (p0.toNat / 128) % 2 == 0
  let evX  := (p0.toNat / 64) % 2 == 0
  let evB  := (p0.toNat / 32) % 2 == 0
  let evRp := (p0.toNat / 16) % 2 == 0
  let rsv0 := (p0.toNat / 4) % 4
  let mm   := p0.toNat % 4
  let evW  := (p1.toNat / 128) % 2 == 1
  let vvvv := 15 - ((p1.toNat / 8) % 16)
  let fixed1 := (p1.toNat / 4) % 2 == 1
  let pp   := p1.toNat % 4
  let evZ  := (p2.toNat / 128) % 2 == 1
  let ll   := (p2.toNat / 32) % 4
  let evb  := (p2.toNat / 16) % 2 == 1
  let evVp := (p2.toNat / 8) % 2 == 0
  let aaa  := p2.toNat % 8
  let mod  := modrm.toNat / 64
  let regF := (modrm.toNat / 8) % 8
  let rmF  := modrm.toNat % 8
  if !fixed1 || rsv0 != 0 || ll != 2 || evb || evRp || evVp then none
  else if mm == 1 && pp == 3 && !evW && op == 0x6F && mod != 3 && vvvv == 0 then
    if aaa == 0 && evZ then none
    else do
      let (ea, nextPc) ← decodeMemOperand bs (pc + 6) evX evB mod rmF
      let km := if aaa == 0 then none else some (KReg.fromNat aaa)
      pure ⟨pc, nextPc,
        .evexVmovdqu8Load (YmmReg.fromNat ((if evR then 8 else 0) + regF)) ea km evZ⟩
  else if mm == 1 && pp == 1 && !evW && op == 0x74 && mod == 3 && !evZ && !evR && !evX then
    let km := if aaa == 0 then none else some (KReg.fromNat aaa)
    pure ⟨pc, pc + 6,
      .evexVpcmpeqbK (KReg.fromNat regF)
                     (YmmReg.fromNat vvvv)
                     (YmmReg.fromNat ((if evB then 8 else 0) + rmF))
                     km⟩
  else none

/-- Decode scalar legacy / REX x86_64 instructions (strictly fail-closed). -/
private def decodeLegacyAt (bs : List UInt8) (pc : Nat) (b0 : UInt8) :
    Option DecodedMemEqInstr := do
  let hasRex := b0.toNat / 16 == 4
  let rexW := hasRex && (b0.toNat / 8) % 2 == 1
  let rexR := hasRex && (b0.toNat / 4) % 2 == 1
  let rexX := hasRex && (b0.toNat / 2) % 2 == 1
  let rexB := hasRex && b0.toNat % 2 == 1
  let opPos := if hasRex then pc + 1 else pc
  let op ← getByteAt bs opPos
  if op.toNat / 8 == 23 && !rexW && !rexR && !rexX then do
    let (imm32, nextPc) ← readU32At bs (opPos + 1)
    let dst := regOfNat4 ((if rexB then 8 else 0) + (op.toNat % 8))
    pure ⟨pc, nextPc, .mov32RI dst imm32⟩
  else if op == 0x31 && !rexW && !rexX then do
    let modrm ← getByteAt bs (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 then none
    else pure ⟨pc, opPos + 2,
      .xor32RR (regOfNat4 ((if rexB then 8 else 0) + rmF))
               (regOfNat4 ((if rexR then 8 else 0) + regF))⟩
  else if op == 0x85 && rexW && !rexX then do
    let modrm ← getByteAt bs (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 then none
    else pure ⟨pc, opPos + 2,
      .test64RR (regOfNat4 ((if rexB then 8 else 0) + rmF))
                (regOfNat4 ((if rexR then 8 else 0) + regF))⟩
  else if op == 0x89 && rexW && !rexX then do
    let modrm ← getByteAt bs (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 then none
    else pure ⟨pc, opPos + 2,
      .mov64RR (regOfNat4 ((if rexB then 8 else 0) + rmF))
               (regOfNat4 ((if rexR then 8 else 0) + regF))⟩
  else if op == 0x29 && rexW && !rexX then do
    let modrm ← getByteAt bs (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 then none
    else pure ⟨pc, opPos + 2,
      .sub64RR (regOfNat4 ((if rexB then 8 else 0) + rmF))
               (regOfNat4 ((if rexR then 8 else 0) + regF))⟩
  else if op == 0x39 && rexW && !rexX then do
    let modrm ← getByteAt bs (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 then none
    else pure ⟨pc, opPos + 2,
      .cmp64RR (regOfNat4 ((if rexB then 8 else 0) + rmF))
               (regOfNat4 ((if rexR then 8 else 0) + regF))⟩
  else if op == 0x83 && rexW && !rexR && !rexX then do
    let modrm ← getByteAt bs (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 then none
    else do
      let (imm8, nextPc) ← readS8At bs (opPos + 2)
      let dst := regOfNat4 ((if rexB then 8 else 0) + rmF)
      if regF == 0 then pure ⟨pc, nextPc, .add64RI dst imm8⟩
      else if regF == 4 then pure ⟨pc, nextPc, .and64RI dst imm8⟩
      else if regF == 7 then pure ⟨pc, nextPc, .cmp64RI dst imm8⟩
      else none
  else if op == 0xC7 && rexW && !rexR && !rexX then do
    let modrm ← getByteAt bs (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 || regF != 0 then none
    else do
      let (imm32, nextPc) ← readU32At bs (opPos + 2)
      let dst := regOfNat4 ((if rexB then 8 else 0) + rmF)
      pure ⟨pc, nextPc, .mov64RI dst (BitVec.signExtend 64 imm32)⟩
  else if op == 0xD3 && rexW && !rexR && !rexX then do
    let modrm ← getByteAt bs (opPos + 1)
    let mod := modrm.toNat / 64
    let regF := (modrm.toNat / 8) % 8
    let rmF := modrm.toNat % 8
    if mod != 3 || regF != 5 then none
    else pure ⟨pc, opPos + 2, .shr64CL (regOfNat4 ((if rexB then 8 else 0) + rmF))⟩
  else none

/-- Decode a single x86_64 / VEX / EVEX instruction starting at `pc` in `bs` (fail-closed). -/
def decodeMemEqInstrAt (bs : List UInt8) (pc : Nat) : Option DecodedMemEqInstr := do
  let b0 ← getByteAt bs pc
  if b0 == 0xC3 then
    pure ⟨pc, pc + 1, .ret⟩
  else if b0 == 0xC5 then do
    let b1 ← getByteAt bs (pc + 1)
    let b2 ← getByteAt bs (pc + 2)
    if b1 == 0xF8 && b2 == 0x77 then pure ⟨pc, pc + 3, .vzeroupper⟩ else none
  else if b0 == 0xC4 then decodeVex3At bs pc
  else if b0 == 0x62 then decodeEvexAt bs pc
  else if b0.toNat / 16 == 7 then do
    let cc ← ccOfNibble (b0.toNat % 16)
    let (rel8, nextPc) ← readS8At bs (pc + 1)
    let tgt ← resolveTargetPc nextPc rel8
    pure ⟨pc, nextPc, .jcc cc tgt⟩
  else if b0 == 0x0F then do
    let b1 ← getByteAt bs (pc + 1)
    if b1.toNat / 16 == 8 then do
      let cc ← ccOfNibble (b1.toNat % 16)
      let (rel32, nextPc) ← readU32At bs (pc + 2)
      let tgt ← resolveTargetPc nextPc (BitVec.signExtend 64 rel32)
      pure ⟨pc, nextPc, .jcc cc tgt⟩
    else none
  else decodeLegacyAt bs pc b0

/-- Fuel-based total program decoder over `List UInt8` (low depth via `listLen8`). -/
def decodeMemEqProgLoop (bs : List UInt8) (len : Nat) : Nat → Nat → Option (List DecodedMemEqInstr)
  | 0, pc => if pc == len then some [] else none
  | fuel + 1, pc =>
      if pc == len then some []
      else
        match decodeMemEqInstrAt bs pc with
        | none => none
        | some d =>
            if pc < d.nextPc then
              match decodeMemEqProgLoop bs len fuel d.nextPc with
              | none => none
              | some rest => some (d :: rest)
            else none

/-- Decode an entire x86_64 machine-byte stream into decoded instructions (fail-closed). -/
def decodeMemEqProgram (bs : List UInt8) : Option (List DecodedMemEqInstr) :=
  let len := listLen8 bs
  decodeMemEqProgLoop bs len len 0

/-- Look up the decoded instruction at `pc`. -/
@[simp] def findMemEqInstr : List DecodedMemEqInstr → Nat → Option DecodedMemEqInstr
  | [], _ => none
  | d :: rest, pc => if d.offset == pc then some d else findMemEqInstr rest pc

/-- Execute one non-branch, non-ret instruction on `Avx2State` with strict read-span checks
(pure read-only: NEVER mutates `st.mem`!). -/
@[simp] def execMemEqInstr (st : Avx2State) : MemEqInstr → Option Avx2State
  | .xor32RR dst src =>
      let res := getGpr32 st dst ^^^ getGpr32 st src
      some { setGpr32 st dst res with flags := logicFlags32 res }
  | .test64RR lhs rhs =>
      let res := getGpr64 st lhs &&& getGpr64 st rhs
      some { st with flags := logicFlags64 res }
  | .cmp64RR lhs rhs =>
      some { st with flags := subFlags64 (getGpr64 st lhs) (getGpr64 st rhs) }
  | .cmp64RI lhs imm =>
      some { st with flags := subFlags64 (getGpr64 st lhs) imm }
  | .mov32RI dst imm =>
      some (setGpr32 st dst imm)
  | .mov64RI dst imm =>
      some (setGpr64 st dst imm)
  | .mov64RR dst src =>
      some (setGpr64 st dst (getGpr64 st src))
  | .and64RI dst imm =>
      let res := getGpr64 st dst &&& imm
      some { setGpr64 st dst res with flags := logicFlags64 res }
  | .add64RI dst imm =>
      let a := getGpr64 st dst
      some { setGpr64 st dst (a + imm) with flags := addFlags64 a imm }
  | .sub64RR dst src =>
      let a := getGpr64 st dst
      let b := getGpr64 st src
      some { setGpr64 st dst (a - b) with flags := subFlags64 a b }
  | .shr64CL dst =>
      let cnt := (getGpr64 st .rcx &&& 63#64).toNat
      let res := getGpr64 st dst >>> cnt
      some { setGpr64 st dst res with flags := { zf := none, sf := none, of := none, cf := none } }
  | .kmovqToR64 dst src =>
      some (setGpr64 st dst (getKreg st src))
  | .kmovqFromR64 dst src =>
      some (setKreg st dst (getGpr64 st src))
  | .evexVmovdqu8Load dst ea kMask zeroing =>
      let addr := evalAvx2Addr st ea
      let allowed := st.readable ++ st.writable
      match kMask with
      | none =>
          let ok := inAnyRangeSpanB addr 64 allowed
          if ok then some (setZmm st dst (readU512 st.mem addr))
          else some { st with fault := true }
      | some kr =>
          let mask := getKreg st kr
          let ok := allMaskedLanesReadable addr mask allowed
          if ok then
            some (setZmm st dst (readU512Masked st.mem addr mask zeroing (getZmm st dst)))
          else some { st with fault := true }
  | .evexVpcmpeqbK dst src1 src2 kMask =>
      let km := kMask.map (getKreg st)
      let res := avx512PcmpeqbK (getZmm st src1) (getZmm st src2) km
      some (setKreg st dst res)
  | .vzeroupper =>
      some { st with
        ymms := fun r => clearUpper128 (st.ymms r)
        zmmHi := fun _ => 0#256 }
  | .jcc _ _ => none
  | .ret => none

/-- Fuel-bounded execution loop over decoded instructions. -/
def execMemEqLoop : Nat → List DecodedMemEqInstr → Nat → BitVec 64 → Avx2State →
    Option Avx2AbiPostState
  | 0, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, st =>
      match findMemEqInstr prog pc with
      | none => none
      | some d =>
          match d.instr with
          | .ret =>
              if st.fault then none
              else some {
                rax := st.rax, mem := st.mem,
                rbx := st.rbx, rbp := st.rbp,
                r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                rsp := st.rsp + 8#64, retPc := retAddr,
                ymms := st.ymms, zmmHi := st.zmmHi, kregs := st.kregs }
          | .jcc cc targetPc =>
              match evalCond cc st.flags with
              | none => none
              | some taken =>
                  execMemEqLoop fuel prog (if taken then targetPc else d.nextPc) retAddr st
          | ins =>
              match execMemEqInstr st ins with
              | none => none
              | some st' => execMemEqLoop fuel prog d.nextPc retAddr st'

/-- Top-level fail-closed System V AMD64 ABI entry point for `noble_bytes_eq_avx512`. -/
def execMemEqAbi (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : Avx2AbiInitState) : Option Avx2AbiPostState :=
  match decodeMemEqProgram bytes with
  | none => none
  | some prog => execMemEqLoop fuel prog 0 init.base.retAddr (initAvx2StateFromAbi writable init)

private theorem setGpr64_mem (st : Avx2State) (r : Reg) (v : BitVec 64) :
    (setGpr64 st r v).mem = st.mem := by
  cases r <;> rfl

theorem execMemEqInstr_readonly {st st' : Avx2State} {ins : MemEqInstr}
    (h : execMemEqInstr st ins = some st') : st'.mem = st.mem := by
  cases ins with
  | xor32RR dst _ | mov32RI dst _ =>
      simp only [execMemEqInstr, Option.some.injEq] at h; subst h
      exact setGpr64_mem st dst _
  | mov64RI dst _ | mov64RR dst _ | and64RI dst _ | add64RI dst _
  | sub64RR dst _ | shr64CL dst | kmovqToR64 dst _ =>
      simp only [execMemEqInstr, Option.some.injEq] at h; subst h
      exact setGpr64_mem st dst _
  | test64RR _ _ | cmp64RR _ _ | cmp64RI _ _ | kmovqFromR64 _ _
  | evexVpcmpeqbK _ _ _ _ | vzeroupper =>
      simp only [execMemEqInstr, Option.some.injEq] at h; subst h; rfl
  | evexVmovdqu8Load _ _ km _ =>
      simp only [execMemEqInstr] at h
      cases km with
      | none =>
          simp only at h
          split at h <;> (injection h with h'; subst h'; rfl)
      | some _ =>
          simp only at h
          split at h <;> (injection h with h'; subst h'; rfl)
  | jcc _ _ | ret => simp [execMemEqInstr] at h

theorem execMemEqLoop_readonly {fuel : Nat} {prog : List DecodedMemEqInstr}
    {pc : Nat} {retAddr : BitVec 64} {st : Avx2State} {post : Avx2AbiPostState}
    (h : execMemEqLoop fuel prog pc retAddr st = some post) : post.mem = st.mem := by
  induction fuel generalizing pc st with
  | zero => simp [execMemEqLoop] at h
  | succ f ih =>
      simp only [execMemEqLoop] at h
      cases hfind : findMemEqInstr prog pc with
      | none => rw [hfind] at h; cases h
      | some d =>
          rw [hfind] at h; dsimp only at h
          cases hins : d.instr with
          | ret =>
              rw [hins] at h; dsimp only at h
              split at h
              · cases h
              · injection h with h'; subst h'; rfl
          | jcc cc tgt =>
              rw [hins] at h; dsimp only at h
              cases hcc : evalCond cc st.flags with
              | none => rw [hcc] at h; cases h
              | some _ => rw [hcc] at h; dsimp only at h; exact ih h
          | _ =>
              rw [hins] at h; dsimp only at h
              cases hstep : execMemEqInstr st d.instr with
              | none => rw [hins] at hstep; rw [hstep] at h; cases h
              | some st' =>
                  rw [hins] at hstep; rw [hstep] at h; dsimp only at h
                  rw [ih h, execMemEqInstr_readonly hstep]

theorem execMemEqAbi_readonly {bytes : List UInt8} {writable : List MemRange}
    {fuel : Nat} {init : Avx2AbiInitState} {post : Avx2AbiPostState}
    (h : execMemEqAbi bytes writable fuel init = some post) :
    post.mem = init.base.mem0 := by
  unfold execMemEqAbi at h
  cases hdec : decodeMemEqProgram bytes with
  | none => rw [hdec] at h; cases h
  | some prog => rw [hdec] at h; dsimp only at h; exact execMemEqLoop_readonly h

theorem execMemEqLoop_fuel_mono {f1 f2 : Nat} {prog : List DecodedMemEqInstr}
    {pc : Nat} {retAddr : BitVec 64} {st : Avx2State} {post : Avx2AbiPostState}
    (hle : f1 ≤ f2) (h : execMemEqLoop f1 prog pc retAddr st = some post) :
    execMemEqLoop f2 prog pc retAddr st = some post := by
  induction f1 generalizing f2 pc st with
  | zero => simp [execMemEqLoop] at h
  | succ k ih =>
      cases f2 with
      | zero => omega
      | succ k2 =>
          unfold execMemEqLoop at h ⊢
          cases hfind : findMemEqInstr prog pc with
          | none => rw [hfind] at h; cases h
          | some d =>
              rw [hfind] at h; dsimp only at h ⊢
              cases hins : d.instr with
              | ret => rw [hins] at h; exact h
              | jcc cc tgt =>
                  rw [hins] at h; dsimp only at h ⊢
                  cases hcc : evalCond cc st.flags with
                  | none => rw [hcc] at h; cases h
                  | some _ =>
                      rw [hcc] at h; dsimp only at h ⊢
                      exact ih (by omega) h
              | _ =>
                  rw [hins] at h; dsimp only at h ⊢
                  cases hstep : execMemEqInstr st _ with
                  | none => rw [hstep] at h; cases h
                  | some st' =>
                      rw [hstep] at h; dsimp only at h ⊢
                      exact ih (by omega) h

/-! ## 4. Exact 134-Byte Standalone PIC AVX-512BW Binary & Factored Decode Soundness -/

/-- Exact 134-byte standalone PIC AVX-512BW `noble_bytes_eq_avx512` machine code
(verified bit-for-bit against LLVM 21 `llvm-mc` / `llvm-objdump` and live AMD Zen 5 silicon). -/
def bytesEqAvx512Bytes : List UInt8 := [
  0x48, 0x85, 0xD2,                               -- 0x00: test rdx, rdx
  0x7E, 0x75,                                     -- 0x03: jle 0x7A (.Lret_one_no_vzu)
  0x45, 0x31, 0xC0,                               -- 0x05: xor r8d, r8d
  0x49, 0x89, 0xD2,                               -- 0x08: mov r10, rdx
  0x49, 0x83, 0xE2, 0xC0,                         -- 0x0B: and r10, -64
  0x74, 0x28,                                     -- 0x0F: je 0x39 (.Ltail)
  0x62, 0xB1, 0x7F, 0x48, 0x6F, 0x04, 0x07,       -- 0x11: vmovdqu8 zmm0, [rdi + r8]
  0x62, 0xB1, 0x7F, 0x48, 0x6F, 0x0C, 0x06,       -- 0x18: vmovdqu8 zmm1, [rsi + r8]
  0x62, 0xF1, 0x7D, 0x48, 0x74, 0xC9,             -- 0x1F: vpcmpeqb k1, zmm0, zmm1
  0xC4, 0x61, 0xFB, 0x93, 0xC9,                   -- 0x25: kmovq r9, k1
  0x49, 0x83, 0xF9, 0xFF,                         -- 0x2A: cmp r9, -1
  0x75, 0x50,                                     -- 0x2E: jne 0x80 (.Lret_zero_vzu)
  0x49, 0x83, 0xC0, 0x40,                         -- 0x30: add r8, 64
  0x4D, 0x39, 0xD0,                               -- 0x34: cmp r8, r10
  0x72, 0xD8,                                     -- 0x37: jb 0x11 (.Lloop)
  0x49, 0x89, 0xD2,                               -- 0x39: mov r10, rdx
  0x4D, 0x29, 0xC2,                               -- 0x3C: sub r10, r8
  0x74, 0x36,                                     -- 0x3F: je 0x77 (.Lret_one_vzu)
  0x49, 0xC7, 0xC1, 0xFF, 0xFF, 0xFF, 0xFF,       -- 0x41: mov r9, -1
  0xB9, 0x40, 0x00, 0x00, 0x00,                   -- 0x48: mov ecx, 64
  0x4C, 0x29, 0xD1,                               -- 0x4D: sub rcx, r10
  0x49, 0xD3, 0xE9,                               -- 0x50: shr r9, cl
  0xC4, 0xC1, 0xFB, 0x92, 0xD1,                   -- 0x53: kmovq k2, r9
  0x62, 0xB1, 0x7F, 0xCA, 0x6F, 0x04, 0x07,       -- 0x58: vmovdqu8 zmm0{k2}{z}, [rdi + r8]
  0x62, 0xB1, 0x7F, 0xCA, 0x6F, 0x0C, 0x06,       -- 0x5F: vmovdqu8 zmm1{k2}{z}, [rsi + r8]
  0x62, 0xF1, 0x7D, 0x48, 0x74, 0xC9,             -- 0x66: vpcmpeqb k1, zmm0, zmm1
  0xC4, 0x61, 0xFB, 0x93, 0xC9,                   -- 0x6C: kmovq r9, k1
  0x49, 0x83, 0xF9, 0xFF,                         -- 0x71: cmp r9, -1
  0x75, 0x09,                                     -- 0x75: jne 0x80 (.Lret_zero_vzu)
  0xC5, 0xF8, 0x77,                               -- 0x77: vzeroupper
  0xB8, 0x01, 0x00, 0x00, 0x00,                   -- 0x7A: mov eax, 1
  0xC3,                                           -- 0x7F: ret
  0xC5, 0xF8, 0x77,                               -- 0x80: vzeroupper
  0x31, 0xC0,                                     -- 0x83: xor eax, eax
  0xC3                                            -- 0x85: ret
]

/-- Exact 35-instruction decoded program of `bytesEqAvx512Bytes`. -/
def bytesEqProgDecoded : List DecodedMemEqInstr := [
  ⟨0x00, 0x03, .test64RR .rdx .rdx⟩,
  ⟨0x03, 0x05, .jcc .le 0x7A⟩,
  ⟨0x05, 0x08, .xor32RR .r8 .r8⟩,
  ⟨0x08, 0x0B, .mov64RR .r10 .rdx⟩,
  ⟨0x0B, 0x0F, .and64RI .r10 (-64#64)⟩,
  ⟨0x0F, 0x11, .jcc .e 0x39⟩,
  ⟨0x11, 0x18, .evexVmovdqu8Load .ymm0 ⟨some .rdi, some .r8, 1, 0#64⟩ none false⟩,
  ⟨0x18, 0x1F, .evexVmovdqu8Load .ymm1 ⟨some .rsi, some .r8, 1, 0#64⟩ none false⟩,
  ⟨0x1F, 0x25, .evexVpcmpeqbK .k1 .ymm0 .ymm1 none⟩,
  ⟨0x25, 0x2A, .kmovqToR64 .r9 .k1⟩,
  ⟨0x2A, 0x2E, .cmp64RI .r9 (-1#64)⟩,
  ⟨0x2E, 0x30, .jcc .ne 0x80⟩,
  ⟨0x30, 0x34, .add64RI .r8 64#64⟩,
  ⟨0x34, 0x37, .cmp64RR .r8 .r10⟩,
  ⟨0x37, 0x39, .jcc .b 0x11⟩,
  ⟨0x39, 0x3C, .mov64RR .r10 .rdx⟩,
  ⟨0x3C, 0x3F, .sub64RR .r10 .r8⟩,
  ⟨0x3F, 0x41, .jcc .e 0x77⟩,
  ⟨0x41, 0x48, .mov64RI .r9 (-1#64)⟩,
  ⟨0x48, 0x4D, .mov32RI .rcx 64#32⟩,
  ⟨0x4D, 0x50, .sub64RR .rcx .r10⟩,
  ⟨0x50, 0x53, .shr64CL .r9⟩,
  ⟨0x53, 0x58, .kmovqFromR64 .k2 .r9⟩,
  ⟨0x58, 0x5F, .evexVmovdqu8Load .ymm0 ⟨some .rdi, some .r8, 1, 0#64⟩ (some .k2) true⟩,
  ⟨0x5F, 0x66, .evexVmovdqu8Load .ymm1 ⟨some .rsi, some .r8, 1, 0#64⟩ (some .k2) true⟩,
  ⟨0x66, 0x6C, .evexVpcmpeqbK .k1 .ymm0 .ymm1 none⟩,
  ⟨0x6C, 0x71, .kmovqToR64 .r9 .k1⟩,
  ⟨0x71, 0x75, .cmp64RI .r9 (-1#64)⟩,
  ⟨0x75, 0x77, .jcc .ne 0x80⟩,
  ⟨0x77, 0x7A, .vzeroupper⟩,
  ⟨0x7A, 0x7F, .mov32RI .rax 1#32⟩,
  ⟨0x7F, 0x80, .ret⟩,
  ⟨0x80, 0x83, .vzeroupper⟩,
  ⟨0x83, 0x85, .xor32RR .rax .rax⟩,
  ⟨0x85, 0x86, .ret⟩
]

/-! ### Factored Per-Instruction Decode Soundness (Low Stack Depth for `nanoda_bin` 8 MB Stack) -/

private theorem bytesEqLen : listLen8 bytesEqAvx512Bytes = 134 := rfl

private theorem decode_me_00 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x00 = some ⟨0x00, 0x03, .test64RR .rdx .rdx⟩ := rfl
private theorem decode_me_03 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x03 = some ⟨0x03, 0x05, .jcc .le 0x7A⟩ := rfl
private theorem decode_me_05 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x05 = some ⟨0x05, 0x08, .xor32RR .r8 .r8⟩ := rfl
private theorem decode_me_08 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x08 = some ⟨0x08, 0x0B, .mov64RR .r10 .rdx⟩ := rfl
private theorem decode_me_0b :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x0B = some ⟨0x0B, 0x0F, .and64RI .r10 (-64#64)⟩ := rfl
private theorem decode_me_0f :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x0F = some ⟨0x0F, 0x11, .jcc .e 0x39⟩ := rfl
private theorem decode_me_11 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x11 =
      some ⟨0x11, 0x18, .evexVmovdqu8Load .ymm0 ⟨some .rdi, some .r8, 1, 0#64⟩ none false⟩ := rfl
private theorem decode_me_18 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x18 =
      some ⟨0x18, 0x1F, .evexVmovdqu8Load .ymm1 ⟨some .rsi, some .r8, 1, 0#64⟩ none false⟩ := rfl
private theorem decode_me_1f :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x1F =
      some ⟨0x1F, 0x25, .evexVpcmpeqbK .k1 .ymm0 .ymm1 none⟩ := rfl
private theorem decode_me_25 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x25 = some ⟨0x25, 0x2A, .kmovqToR64 .r9 .k1⟩ := rfl
private theorem decode_me_2a :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x2A = some ⟨0x2A, 0x2E, .cmp64RI .r9 (-1#64)⟩ := rfl
private theorem decode_me_2e :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x2E = some ⟨0x2E, 0x30, .jcc .ne 0x80⟩ := rfl
private theorem decode_me_30 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x30 = some ⟨0x30, 0x34, .add64RI .r8 64#64⟩ := rfl
private theorem decode_me_34 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x34 = some ⟨0x34, 0x37, .cmp64RR .r8 .r10⟩ := rfl
private theorem decode_me_37 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x37 = some ⟨0x37, 0x39, .jcc .b 0x11⟩ := rfl
private theorem decode_me_39 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x39 = some ⟨0x39, 0x3C, .mov64RR .r10 .rdx⟩ := rfl
private theorem decode_me_3c :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x3C = some ⟨0x3C, 0x3F, .sub64RR .r10 .r8⟩ := rfl
private theorem decode_me_3f :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x3F = some ⟨0x3F, 0x41, .jcc .e 0x77⟩ := rfl
private theorem decode_me_41 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x41 = some ⟨0x41, 0x48, .mov64RI .r9 (-1#64)⟩ := rfl
private theorem decode_me_48 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x48 = some ⟨0x48, 0x4D, .mov32RI .rcx 64#32⟩ := rfl
private theorem decode_me_4d :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x4D = some ⟨0x4D, 0x50, .sub64RR .rcx .r10⟩ := rfl
private theorem decode_me_50 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x50 = some ⟨0x50, 0x53, .shr64CL .r9⟩ := rfl
private theorem decode_me_53 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x53 = some ⟨0x53, 0x58, .kmovqFromR64 .k2 .r9⟩ := rfl
private theorem decode_me_58 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x58 =
      some ⟨0x58, 0x5F, .evexVmovdqu8Load .ymm0 ⟨some .rdi, some .r8, 1, 0#64⟩ (some .k2) true⟩ := rfl
private theorem decode_me_5f :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x5F =
      some ⟨0x5F, 0x66, .evexVmovdqu8Load .ymm1 ⟨some .rsi, some .r8, 1, 0#64⟩ (some .k2) true⟩ := rfl
private theorem decode_me_66 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x66 =
      some ⟨0x66, 0x6C, .evexVpcmpeqbK .k1 .ymm0 .ymm1 none⟩ := rfl
private theorem decode_me_6c :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x6C = some ⟨0x6C, 0x71, .kmovqToR64 .r9 .k1⟩ := rfl
private theorem decode_me_71 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x71 = some ⟨0x71, 0x75, .cmp64RI .r9 (-1#64)⟩ := rfl
private theorem decode_me_75 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x75 = some ⟨0x75, 0x77, .jcc .ne 0x80⟩ := rfl
private theorem decode_me_77 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x77 = some ⟨0x77, 0x7A, .vzeroupper⟩ := rfl
private theorem decode_me_7a :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x7A = some ⟨0x7A, 0x7F, .mov32RI .rax 1#32⟩ := rfl
private theorem decode_me_7f :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x7F = some ⟨0x7F, 0x80, .ret⟩ := rfl
private theorem decode_me_80 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x80 = some ⟨0x80, 0x83, .vzeroupper⟩ := rfl
private theorem decode_me_83 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x83 = some ⟨0x83, 0x85, .xor32RR .rax .rax⟩ := rfl
private theorem decode_me_85 :
    decodeMemEqInstrAt bytesEqAvx512Bytes 0x85 = some ⟨0x85, 0x86, .ret⟩ := rfl

private theorem decode_me_step {fuel pc nextPc : Nat} {ins : MemEqInstr}
    {rest : List DecodedMemEqInstr}
    (hne : pc ≠ 134) (hlt : pc < nextPc)
    (hdec : decodeMemEqInstrAt bytesEqAvx512Bytes pc = some ⟨pc, nextPc, ins⟩)
    (hrest : decodeMemEqProgLoop bytesEqAvx512Bytes 134 fuel nextPc = some rest) :
    decodeMemEqProgLoop bytesEqAvx512Bytes 134 (fuel + 1) pc = some (⟨pc, nextPc, ins⟩ :: rest) := by
  unfold decodeMemEqProgLoop
  rw [beq_false_of_ne hne]
  simp only [Bool.false_eq_true, ↓reduceIte, hdec, hlt, hrest]

private theorem decode_me_chunk2 :
    decodeMemEqProgLoop bytesEqAvx512Bytes 134 110 0x58 = some [
      ⟨0x58, 0x5F, .evexVmovdqu8Load .ymm0 ⟨some .rdi, some .r8, 1, 0#64⟩ (some .k2) true⟩,
      ⟨0x5F, 0x66, .evexVmovdqu8Load .ymm1 ⟨some .rsi, some .r8, 1, 0#64⟩ (some .k2) true⟩,
      ⟨0x66, 0x6C, .evexVpcmpeqbK .k1 .ymm0 .ymm1 none⟩,
      ⟨0x6C, 0x71, .kmovqToR64 .r9 .k1⟩,
      ⟨0x71, 0x75, .cmp64RI .r9 (-1#64)⟩,
      ⟨0x75, 0x77, .jcc .ne 0x80⟩,
      ⟨0x77, 0x7A, .vzeroupper⟩,
      ⟨0x7A, 0x7F, .mov32RI .rax 1#32⟩,
      ⟨0x7F, 0x80, .ret⟩,
      ⟨0x80, 0x83, .vzeroupper⟩,
      ⟨0x83, 0x85, .xor32RR .rax .rax⟩,
      ⟨0x85, 0x86, .ret⟩
    ] := by
  refine decode_me_step (by decide) (by decide) decode_me_58 ?_
  refine decode_me_step (by decide) (by decide) decode_me_5f ?_
  refine decode_me_step (by decide) (by decide) decode_me_66 ?_
  refine decode_me_step (by decide) (by decide) decode_me_6c ?_
  refine decode_me_step (by decide) (by decide) decode_me_71 ?_
  refine decode_me_step (by decide) (by decide) decode_me_75 ?_
  refine decode_me_step (by decide) (by decide) decode_me_77 ?_
  refine decode_me_step (by decide) (by decide) decode_me_7a ?_
  refine decode_me_step (by decide) (by decide) decode_me_7f ?_
  refine decode_me_step (by decide) (by decide) decode_me_80 ?_
  refine decode_me_step (by decide) (by decide) decode_me_83 ?_
  refine decode_me_step (by decide) (by decide) decode_me_85 ?_
  rfl

private theorem decode_me_chunk1 :
    decodeMemEqProgLoop bytesEqAvx512Bytes 134 122 0x2E = some (
      [ ⟨0x2E, 0x30, .jcc .ne 0x80⟩,
        ⟨0x30, 0x34, .add64RI .r8 64#64⟩,
        ⟨0x34, 0x37, .cmp64RR .r8 .r10⟩,
        ⟨0x37, 0x39, .jcc .b 0x11⟩,
        ⟨0x39, 0x3C, .mov64RR .r10 .rdx⟩,
        ⟨0x3C, 0x3F, .sub64RR .r10 .r8⟩,
        ⟨0x3F, 0x41, .jcc .e 0x77⟩,
        ⟨0x41, 0x48, .mov64RI .r9 (-1#64)⟩,
        ⟨0x48, 0x4D, .mov32RI .rcx 64#32⟩,
        ⟨0x4D, 0x50, .sub64RR .rcx .r10⟩,
        ⟨0x50, 0x53, .shr64CL .r9⟩,
        ⟨0x53, 0x58, .kmovqFromR64 .k2 .r9⟩ ] ++
      [ ⟨0x58, 0x5F, .evexVmovdqu8Load .ymm0 ⟨some .rdi, some .r8, 1, 0#64⟩ (some .k2) true⟩,
        ⟨0x5F, 0x66, .evexVmovdqu8Load .ymm1 ⟨some .rsi, some .r8, 1, 0#64⟩ (some .k2) true⟩,
        ⟨0x66, 0x6C, .evexVpcmpeqbK .k1 .ymm0 .ymm1 none⟩,
        ⟨0x6C, 0x71, .kmovqToR64 .r9 .k1⟩,
        ⟨0x71, 0x75, .cmp64RI .r9 (-1#64)⟩,
        ⟨0x75, 0x77, .jcc .ne 0x80⟩,
        ⟨0x77, 0x7A, .vzeroupper⟩,
        ⟨0x7A, 0x7F, .mov32RI .rax 1#32⟩,
        ⟨0x7F, 0x80, .ret⟩,
        ⟨0x80, 0x83, .vzeroupper⟩,
        ⟨0x83, 0x85, .xor32RR .rax .rax⟩,
        ⟨0x85, 0x86, .ret⟩ ]
    ) := by
  refine decode_me_step (by decide) (by decide) decode_me_2e ?_
  refine decode_me_step (by decide) (by decide) decode_me_30 ?_
  refine decode_me_step (by decide) (by decide) decode_me_34 ?_
  refine decode_me_step (by decide) (by decide) decode_me_37 ?_
  refine decode_me_step (by decide) (by decide) decode_me_39 ?_
  refine decode_me_step (by decide) (by decide) decode_me_3c ?_
  refine decode_me_step (by decide) (by decide) decode_me_3f ?_
  refine decode_me_step (by decide) (by decide) decode_me_41 ?_
  refine decode_me_step (by decide) (by decide) decode_me_48 ?_
  refine decode_me_step (by decide) (by decide) decode_me_4d ?_
  refine decode_me_step (by decide) (by decide) decode_me_50 ?_
  refine decode_me_step (by decide) (by decide) decode_me_53 ?_
  exact decode_me_chunk2

/-- Exact byte-level decode soundness for `bytesEqAvx512Bytes`. -/
theorem decodeMemEqProgram_bytesEqAvx512Bytes :
    decodeMemEqProgram bytesEqAvx512Bytes = some bytesEqProgDecoded := by
  unfold decodeMemEqProgram
  rw [bytesEqLen]
  unfold bytesEqProgDecoded
  refine decode_me_step (by decide) (by decide) decode_me_00 ?_
  refine decode_me_step (by decide) (by decide) decode_me_03 ?_
  refine decode_me_step (by decide) (by decide) decode_me_05 ?_
  refine decode_me_step (by decide) (by decide) decode_me_08 ?_
  refine decode_me_step (by decide) (by decide) decode_me_0b ?_
  refine decode_me_step (by decide) (by decide) decode_me_0f ?_
  refine decode_me_step (by decide) (by decide) decode_me_11 ?_
  refine decode_me_step (by decide) (by decide) decode_me_18 ?_
  refine decode_me_step (by decide) (by decide) decode_me_1f ?_
  refine decode_me_step (by decide) (by decide) decode_me_25 ?_
  refine decode_me_step (by decide) (by decide) decode_me_2a ?_
  exact decode_me_chunk1

/-! ## 5. Unbounded Symbolic Execution & Inductive Loop-Invariant Proof (`∀ n < 2^62`) -/

/-- Linear fuel sufficient for `noble_bytes_eq_avx512` on any length `n`:
`128 + 12 * (n / 64)` steps (9 instructions per 64-byte iteration + entry + tail + epilogue). -/
def bytesEqLinearFuel (n : Nat) : Nat := 128 + 12 * (n / 64)

private theorem find_me_00 : findMemEqInstr bytesEqProgDecoded 0x00 = some ⟨0x00, 0x03, .test64RR .rdx .rdx⟩ := rfl
private theorem find_me_03 : findMemEqInstr bytesEqProgDecoded 0x03 = some ⟨0x03, 0x05, .jcc .le 0x7A⟩ := rfl
private theorem find_me_05 : findMemEqInstr bytesEqProgDecoded 0x05 = some ⟨0x05, 0x08, .xor32RR .r8 .r8⟩ := rfl
private theorem find_me_08 : findMemEqInstr bytesEqProgDecoded 0x08 = some ⟨0x08, 0x0B, .mov64RR .r10 .rdx⟩ := rfl
private theorem find_me_0b : findMemEqInstr bytesEqProgDecoded 0x0B = some ⟨0x0B, 0x0F, .and64RI .r10 (-64#64)⟩ := rfl
private theorem find_me_0f : findMemEqInstr bytesEqProgDecoded 0x0F = some ⟨0x0F, 0x11, .jcc .e 0x39⟩ := rfl
private theorem find_me_11 : findMemEqInstr bytesEqProgDecoded 0x11 = some ⟨0x11, 0x18, .evexVmovdqu8Load .ymm0 ⟨some .rdi, some .r8, 1, 0#64⟩ none false⟩ := rfl
private theorem find_me_18 : findMemEqInstr bytesEqProgDecoded 0x18 = some ⟨0x18, 0x1F, .evexVmovdqu8Load .ymm1 ⟨some .rsi, some .r8, 1, 0#64⟩ none false⟩ := rfl
private theorem find_me_1f : findMemEqInstr bytesEqProgDecoded 0x1F = some ⟨0x1F, 0x25, .evexVpcmpeqbK .k1 .ymm0 .ymm1 none⟩ := rfl
private theorem find_me_25 : findMemEqInstr bytesEqProgDecoded 0x25 = some ⟨0x25, 0x2A, .kmovqToR64 .r9 .k1⟩ := rfl
private theorem find_me_2a : findMemEqInstr bytesEqProgDecoded 0x2A = some ⟨0x2A, 0x2E, .cmp64RI .r9 (-1#64)⟩ := rfl
private theorem find_me_2e : findMemEqInstr bytesEqProgDecoded 0x2E = some ⟨0x2E, 0x30, .jcc .ne 0x80⟩ := rfl
private theorem find_me_30 : findMemEqInstr bytesEqProgDecoded 0x30 = some ⟨0x30, 0x34, .add64RI .r8 64#64⟩ := rfl
private theorem find_me_34 : findMemEqInstr bytesEqProgDecoded 0x34 = some ⟨0x34, 0x37, .cmp64RR .r8 .r10⟩ := rfl
private theorem find_me_37 : findMemEqInstr bytesEqProgDecoded 0x37 = some ⟨0x37, 0x39, .jcc .b 0x11⟩ := rfl
private theorem find_me_39 : findMemEqInstr bytesEqProgDecoded 0x39 = some ⟨0x39, 0x3C, .mov64RR .r10 .rdx⟩ := rfl
private theorem find_me_3c : findMemEqInstr bytesEqProgDecoded 0x3C = some ⟨0x3C, 0x3F, .sub64RR .r10 .r8⟩ := rfl
private theorem find_me_3f : findMemEqInstr bytesEqProgDecoded 0x3F = some ⟨0x3F, 0x41, .jcc .e 0x77⟩ := rfl
private theorem find_me_41 : findMemEqInstr bytesEqProgDecoded 0x41 = some ⟨0x41, 0x48, .mov64RI .r9 (-1#64)⟩ := rfl
private theorem find_me_48 : findMemEqInstr bytesEqProgDecoded 0x48 = some ⟨0x48, 0x4D, .mov32RI .rcx 64#32⟩ := rfl
private theorem find_me_4d : findMemEqInstr bytesEqProgDecoded 0x4D = some ⟨0x4D, 0x50, .sub64RR .rcx .r10⟩ := rfl
private theorem find_me_50 : findMemEqInstr bytesEqProgDecoded 0x50 = some ⟨0x50, 0x53, .shr64CL .r9⟩ := rfl
private theorem find_me_53 : findMemEqInstr bytesEqProgDecoded 0x53 = some ⟨0x53, 0x58, .kmovqFromR64 .k2 .r9⟩ := rfl
private theorem find_me_58 : findMemEqInstr bytesEqProgDecoded 0x58 = some ⟨0x58, 0x5F, .evexVmovdqu8Load .ymm0 ⟨some .rdi, some .r8, 1, 0#64⟩ (some .k2) true⟩ := rfl
private theorem find_me_5f : findMemEqInstr bytesEqProgDecoded 0x5F = some ⟨0x5F, 0x66, .evexVmovdqu8Load .ymm1 ⟨some .rsi, some .r8, 1, 0#64⟩ (some .k2) true⟩ := rfl
private theorem find_me_66 : findMemEqInstr bytesEqProgDecoded 0x66 = some ⟨0x66, 0x6C, .evexVpcmpeqbK .k1 .ymm0 .ymm1 none⟩ := rfl
private theorem find_me_6c : findMemEqInstr bytesEqProgDecoded 0x6C = some ⟨0x6C, 0x71, .kmovqToR64 .r9 .k1⟩ := rfl
private theorem find_me_71 : findMemEqInstr bytesEqProgDecoded 0x71 = some ⟨0x71, 0x75, .cmp64RI .r9 (-1#64)⟩ := rfl
private theorem find_me_75 : findMemEqInstr bytesEqProgDecoded 0x75 = some ⟨0x75, 0x77, .jcc .ne 0x80⟩ := rfl
private theorem find_me_77 : findMemEqInstr bytesEqProgDecoded 0x77 = some ⟨0x77, 0x7A, .vzeroupper⟩ := rfl
private theorem find_me_7a : findMemEqInstr bytesEqProgDecoded 0x7A = some ⟨0x7A, 0x7F, .mov32RI .rax 1#32⟩ := rfl
private theorem find_me_7f : findMemEqInstr bytesEqProgDecoded 0x7F = some ⟨0x7F, 0x80, .ret⟩ := rfl
private theorem find_me_80 : findMemEqInstr bytesEqProgDecoded 0x80 = some ⟨0x80, 0x83, .vzeroupper⟩ := rfl
private theorem find_me_83 : findMemEqInstr bytesEqProgDecoded 0x83 = some ⟨0x83, 0x85, .xor32RR .rax .rax⟩ := rfl
private theorem find_me_85 : findMemEqInstr bytesEqProgDecoded 0x85 = some ⟨0x85, 0x86, .ret⟩ := rfl

/-- Callee-saved + `mem` + `rsp` + `retPc` ABI postcondition predicate. -/
private def abiPostMatches (st : Avx2State) (retAddr : BitVec 64) (expectedRax : BitVec 64)
    (post : Avx2AbiPostState) : Prop :=
  post.rax = expectedRax ∧
  post.mem = st.mem ∧
  post.rbx = st.rbx ∧
  post.rbp = st.rbp ∧
  post.r12 = st.r12 ∧
  post.r13 = st.r13 ∧
  post.r14 = st.r14 ∧
  post.r15 = st.r15 ∧
  post.rsp = st.rsp + 8#64 ∧
  post.retPc = retAddr

private theorem exec_step_instr {f pc nextPc : Nat} {ins : MemEqInstr}
    {retAddr : BitVec 64} {st st' : Avx2State}
    (hfind : findMemEqInstr bytesEqProgDecoded pc = some ⟨pc, nextPc, ins⟩)
    (hstep : execMemEqInstr st ins = some st') :
    execMemEqLoop (f + 1) bytesEqProgDecoded pc retAddr st =
      execMemEqLoop f bytesEqProgDecoded nextPc retAddr st' := by
  conv => lhs; unfold execMemEqLoop
  rw [hfind]
  cases ins with
  | ret => simp [execMemEqInstr] at hstep
  | jcc _ _ => simp [execMemEqInstr] at hstep
  | _ => dsimp only; rw [hstep]

private theorem exec_step_jcc {f pc nextPc tgt : Nat} {cc : CondCode}
    {retAddr : BitVec 64} {st : Avx2State} {taken : Bool}
    (hfind : findMemEqInstr bytesEqProgDecoded pc = some ⟨pc, nextPc, .jcc cc tgt⟩)
    (hcond : evalCond cc st.flags = some taken) :
    execMemEqLoop (f + 1) bytesEqProgDecoded pc retAddr st =
      execMemEqLoop f bytesEqProgDecoded (if taken then tgt else nextPc) retAddr st := by
  conv => lhs; unfold execMemEqLoop
  rw [hfind]; dsimp only; rw [hcond]

private theorem exec_step_ret {f pc nextPc : Nat} {retAddr : BitVec 64} {st : Avx2State}
    (hfind : findMemEqInstr bytesEqProgDecoded pc = some ⟨pc, nextPc, .ret⟩)
    (hnf : st.fault = false) :
    execMemEqLoop (f + 1) bytesEqProgDecoded pc retAddr st =
      some { rax := st.rax, mem := st.mem, rbx := st.rbx, rbp := st.rbp,
             r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
             rsp := st.rsp + 8#64, retPc := retAddr,
             ymms := st.ymms, zmmHi := st.zmmHi, kregs := st.kregs } := by
  unfold execMemEqLoop
  rw [hfind]; simp [hnf]

private theorem exec_ret_one_no_vzu (fuel : Nat) (hf : 2 ≤ fuel) (retAddr : BitVec 64)
    (st : Avx2State) (hnf : st.fault = false) :
    ∃ post, execMemEqLoop fuel bytesEqProgDecoded 0x7A retAddr st = some post ∧
      abiPostMatches st retAddr 1#64 post := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
  rw [exec_step_instr find_me_7a rfl]
  simp only [setGpr32, setGpr64]
  rw [exec_step_ret find_me_7f (st := { st with rax := BitVec.zeroExtend 64 1#32 }) hnf]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem exec_ret_one_vzu (fuel : Nat) (hf : 3 ≤ fuel) (retAddr : BitVec 64)
    (st : Avx2State) (hnf : st.fault = false) :
    ∃ post, execMemEqLoop fuel bytesEqProgDecoded 0x77 retAddr st = some post ∧
      abiPostMatches st retAddr 1#64 post := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  rw [exec_step_instr find_me_77 rfl]
  exact exec_ret_one_no_vzu f' (by omega) retAddr _ hnf

private theorem exec_ret_zero_vzu (fuel : Nat) (hf : 3 ≤ fuel) (retAddr : BitVec 64)
    (st : Avx2State) (hnf : st.fault = false) :
    ∃ post, execMemEqLoop fuel bytesEqProgDecoded 0x80 retAddr st = some post ∧
      abiPostMatches st retAddr 0#64 post := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 3 := ⟨fuel - 3, by omega⟩
  rw [exec_step_instr find_me_80 rfl]
  rw [exec_step_instr find_me_83 rfl]
  simp only [setGpr32, setGpr64, getGpr32, getGpr64, BitVec.xor_self]
  rw [exec_step_ret find_me_85
    (st := { st with rax := BitVec.zeroExtend 64 0#32,
                     ymms := fun r => clearUpper128 (st.ymms r),
                     zmmHi := fun _ => 0#256,
                     flags := logicFlags32 0#32 }) hnf]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem and_neg64_eq_mul_div64 (n : Nat) (hn : n < 2 ^ 62) :
    BitVec.ofNat 64 n &&& (-64#64 : BitVec 64) = BitVec.ofNat 64 (64 * (n / 64)) := by
  have hneg64 : ∀ j : Fin 64, (-64#64 : BitVec 64).getLsbD j.val = decide (6 ≤ j.val) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, hneg64 ⟨j, hj⟩]
  simp only [BitVec.getLsbD, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 64 * (n / 64) < 2 ^ 64 by omega),
    nat_testBit_eq_mod2]
  by_cases hj6 : 6 ≤ j
  · simp only [hj6, decide_true, Bool.and_true]
    have hdvd : 64 ∣ 2 ^ j := by
      have : 2 ^ 6 ∣ 2 ^ j := Nat.pow_dvd_pow 2 hj6
      simpa using this
    rcases hdvd with ⟨c, hc⟩
    have hcpos : 0 < c := by
      have h2j := Nat.two_pow_pos j; omega
    have hdiv1 : n / (64 * c) = (n / 64) / c := (Nat.div_div_eq_div_mul n 64 c).symm
    have hdiv2 : (64 * (n / 64)) / (64 * c) = (n / 64) / c :=
      Nat.mul_div_mul_left (n / 64) c (by omega)
    rw [hc, hdiv1, hdiv2]
  · simp only [hj6, decide_false, Bool.and_false]
    have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hdvd : 2 ^ (j + 1) ∣ 64 := by
      have : 2 ^ (j + 1) ∣ 2 ^ 6 := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    rcases hdvd with ⟨c, hc⟩
    have h64_div : (64 * (n / 64)) / 2 ^ j = 2 * (c * (n / 64)) := by
      have hmul : 64 * (n / 64) = 2 ^ j * (2 * (c * (n / 64))) := by
        calc 64 * (n / 64)
            = (2 ^ (j + 1) * c) * (n / 64) := by rw [hc]
          _ = ((2 ^ j * 2) * c) * (n / 64) := by rw [Nat.pow_succ]
          _ = 2 ^ j * (2 * (c * (n / 64))) := by rw [Nat.mul_assoc, Nat.mul_assoc]
      rw [hmul, Nat.mul_div_cancel_left _ h2j_pos]
    rw [h64_div, Nat.mul_mod_right]; rfl

private theorem bv64_sub_eq_zero_iff (x y : BitVec 64) : (x - y == 0#64) = (x == y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : x - y ≠ 0#64 := by
      intro h
      apply hxy
      apply BitVec.eq_of_toNat_eq
      have hnat := congrArg BitVec.toNat h
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hnat
      have hx := x.isLt; have hy := y.isLt
      omega
    rw [beq_false_of_ne hne, beq_false_of_ne hxy]

private theorem evalCond_ne_subFlags64 (x y : BitVec 64) :
    evalCond .ne (subFlags64 x y) = some (!(x == y)) := by
  simp only [evalCond, subFlags64, bv64_sub_eq_zero_iff]

private theorem evalCond_e_subFlags64 (x y : BitVec 64) :
    evalCond .e (subFlags64 x y) = some (x == y) := by
  simp only [evalCond, subFlags64, bv64_sub_eq_zero_iff]

private theorem evalCond_b_subFlags64 (x y : BitVec 64) :
    evalCond .b (subFlags64 x y) = some (BitVec.ult x y) := rfl

private theorem evalCond_le_test_ofNat (n : Nat) (hn : n < 2 ^ 62) :
    evalCond .le (logicFlags64 (BitVec.ofNat 64 n &&& BitVec.ofNat 64 n)) =
      some (n == 0) := by
  rw [BitVec.and_self]
  simp only [evalCond, logicFlags64]
  have hbit63 : (BitVec.ofNat 64 n).getLsbD 63 = false := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, nat_testBit_eq_mod2]
    rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    rw [Nat.div_eq_of_lt (show n < 2 ^ 63 by omega)]
    rfl
  have h0 : (BitVec.ofNat 64 n == 0#64) = (n == 0) := by
    by_cases hz : n = 0
    · subst hz; simp
    · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] at this
        omega
      rw [beq_false_of_ne hne, beq_false_of_ne hz]
  rw [hbit63, h0]
  simp

private theorem evalAvx2Addr_base_idx (st : Avx2State) (b idx : Reg) :
    evalAvx2Addr st ⟨some b, some idx, 1, 0#64⟩ = getGpr64 st b + getGpr64 st idx := by
  simp [evalAvx2Addr]

private theorem sub_ofNat_lt64 (x y : Nat) (hxy : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem add_ofNat_lt64 (x y : Nat) (_h : x + y < 2 ^ 64) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem abiPostMatches_of_fields {st1 st2 : Avx2State} {retAddr r : BitVec 64}
    {post : Avx2AbiPostState}
    (h : abiPostMatches st2 retAddr r post)
    (hm : st2.mem = st1.mem) (hrbx : st2.rbx = st1.rbx) (hrbp : st2.rbp = st1.rbp)
    (hr12 : st2.r12 = st1.r12) (hr13 : st2.r13 = st1.r13) (hr14 : st2.r14 = st1.r14)
    (hr15 : st2.r15 = st1.r15) (hrsp : st2.rsp = st1.rsp) :
    abiPostMatches st1 retAddr r post := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨h1, h2.trans hm, h3.trans hrbx, h4.trans hrbp, h5.trans hr12, h6.trans hr13,
         h7.trans hr14, h8.trans hr15, by rw [h9, hrsp], h10⟩

/-- Core ABI + read-only loop invariant fields preserved by all vector load/compare/loop-control steps.
Bundling these into opaque 1-step existential lemmas ensures record-update depth is strictly `≤ 1`
everywhere (zero exponential record copying in the Lean kernel or `nanoda_bin` on 8 MB stack). -/
private def samePreserved (s1 s2 : Avx2State) : Prop :=
  s2.mem = s1.mem ∧ s2.readable = s1.readable ∧ s2.writable = s1.writable ∧
  s2.fault = s1.fault ∧ s2.rdi = s1.rdi ∧ s2.rsi = s1.rsi ∧ s2.rdx = s1.rdx ∧
  s2.r10 = s1.r10 ∧ s2.rbx = s1.rbx ∧ s2.rbp = s1.rbp ∧ s2.r12 = s1.r12 ∧
  s2.r13 = s1.r13 ∧ s2.r14 = s1.r14 ∧ s2.r15 = s1.r15 ∧ s2.rsp = s1.rsp

private theorem samePreserved_trans {s1 s2 s3 : Avx2State}
    (h12 : samePreserved s1 s2) (h23 : samePreserved s2 s3) : samePreserved s1 s3 := by
  rcases h12 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
  rcases h23 with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
         b6.trans a6, b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10,
         b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14, b15.trans a15⟩

private theorem abiPostMatches_of_preserved {s1 s2 : Avx2State} {retAddr res : BitVec 64}
    {post : Avx2AbiPostState} (hp : samePreserved s1 s2)
    (h : abiPostMatches s2 retAddr res post) : abiPostMatches s1 retAddr res post := by
  rcases hp with ⟨hm, _, _, _, _, _, _, _, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩
  exact abiPostMatches_of_fields h hm hrbx hrbp hr12 hr13 hr14 hr15 hrsp

private theorem step_vmovdqu8_zmm0_masked (st : Avx2State) (a : BitVec 64) (off : Nat) (k2Val : BitVec 64)
    (hrdi : st.rdi = a) (hr8 : st.r8 = BitVec.ofNat 64 off) (hk2 : st.kregs .k2 = k2Val)
    (ha_ok : allMaskedLanesReadable (a + BitVec.ofNat 64 off) k2Val (st.readable ++ st.writable) = true) :
    ∃ st1,
      execMemEqInstr st (.evexVmovdqu8Load .ymm0 ⟨some .rdi, some .r8, 1, 0#64⟩ (some .k2) true) = some st1 ∧
      samePreserved st st1 ∧
      st1.r8 = st.r8 ∧
      st1.kregs .k2 = st.kregs .k2 ∧
      getZmm st1 .ymm0 = readU512Masked st.mem (a + BitVec.ofNat 64 off) k2Val true (getZmm st .ymm0) ∧
      getZmm st1 .ymm1 = getZmm st .ymm1 := by
  refine ⟨setZmm st .ymm0 (readU512Masked st.mem (a + BitVec.ofNat 64 off) k2Val true (getZmm st .ymm0)),
    ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, getZmm_setZmm_eq _ _ _, getZmm_setZmm_ne _ .ymm0 .ymm1 _ (by decide)⟩
  simp only [execMemEqInstr, evalAvx2Addr_base_idx, getGpr64, getKreg, hrdi, hr8, hk2, ha_ok, ↓reduceIte]

private theorem step_vmovdqu8_zmm1_masked (st : Avx2State) (b : BitVec 64) (off : Nat) (k2Val : BitVec 64)
    (hrsi : st.rsi = b) (hr8 : st.r8 = BitVec.ofNat 64 off) (hk2 : st.kregs .k2 = k2Val)
    (hb_ok : allMaskedLanesReadable (b + BitVec.ofNat 64 off) k2Val (st.readable ++ st.writable) = true) :
    ∃ st2,
      execMemEqInstr st (.evexVmovdqu8Load .ymm1 ⟨some .rsi, some .r8, 1, 0#64⟩ (some .k2) true) = some st2 ∧
      samePreserved st st2 ∧
      st2.r8 = st.r8 ∧
      getZmm st2 .ymm0 = getZmm st .ymm0 ∧
      getZmm st2 .ymm1 = readU512Masked st.mem (b + BitVec.ofNat 64 off) k2Val true (getZmm st .ymm1) := by
  refine ⟨setZmm st .ymm1 (readU512Masked st.mem (b + BitVec.ofNat 64 off) k2Val true (getZmm st .ymm1)),
    ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, getZmm_setZmm_ne _ .ymm1 .ymm0 _ (by decide), getZmm_setZmm_eq _ _ _⟩
  simp only [execMemEqInstr, evalAvx2Addr_base_idx, getGpr64, getKreg, hrsi, hr8, hk2, hb_ok, ↓reduceIte]

private theorem step_vmovdqu8_zmm0_unmasked (st : Avx2State) (a : BitVec 64) (off : Nat)
    (hrdi : st.rdi = a) (hr8 : st.r8 = BitVec.ofNat 64 off)
    (ha_ok : inAnyRangeSpanB (a + BitVec.ofNat 64 off) 64 (st.readable ++ st.writable) = true) :
    ∃ st1,
      execMemEqInstr st (.evexVmovdqu8Load .ymm0 ⟨some .rdi, some .r8, 1, 0#64⟩ none false) = some st1 ∧
      samePreserved st st1 ∧
      st1.r8 = st.r8 ∧
      getZmm st1 .ymm0 = readU512 st.mem (a + BitVec.ofNat 64 off) := by
  refine ⟨setZmm st .ymm0 (readU512 st.mem (a + BitVec.ofNat 64 off)),
    ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, getZmm_setZmm_eq _ _ _⟩
  simp only [execMemEqInstr, evalAvx2Addr_base_idx, getGpr64, hrdi, hr8, ha_ok, ↓reduceIte]

private theorem step_vmovdqu8_zmm1_unmasked (st : Avx2State) (b : BitVec 64) (off : Nat)
    (hrsi : st.rsi = b) (hr8 : st.r8 = BitVec.ofNat 64 off)
    (hb_ok : inAnyRangeSpanB (b + BitVec.ofNat 64 off) 64 (st.readable ++ st.writable) = true) :
    ∃ st2,
      execMemEqInstr st (.evexVmovdqu8Load .ymm1 ⟨some .rsi, some .r8, 1, 0#64⟩ none false) = some st2 ∧
      samePreserved st st2 ∧
      st2.r8 = st.r8 ∧
      getZmm st2 .ymm0 = getZmm st .ymm0 ∧
      getZmm st2 .ymm1 = readU512 st.mem (b + BitVec.ofNat 64 off) := by
  refine ⟨setZmm st .ymm1 (readU512 st.mem (b + BitVec.ofNat 64 off)),
    ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, getZmm_setZmm_ne _ .ymm1 .ymm0 _ (by decide), getZmm_setZmm_eq _ _ _⟩
  simp only [execMemEqInstr, evalAvx2Addr_base_idx, getGpr64, hrsi, hr8, hb_ok, ↓reduceIte]

private theorem step_vpcmpeqb_k1 (st : Avx2State) (z0 z1 : Zmm)
    (hz0 : getZmm st .ymm0 = z0) (hz1 : getZmm st .ymm1 = z1) :
    ∃ st3,
      execMemEqInstr st (.evexVpcmpeqbK .k1 .ymm0 .ymm1 none) = some st3 ∧
      samePreserved st st3 ∧
      st3.r8 = st.r8 ∧
      st3.kregs .k1 = avx512PcmpeqbK z0 z1 none := by
  refine ⟨setKreg st .k1 (avx512PcmpeqbK z0 z1 none),
    ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, by simp [setKreg]⟩
  simp only [execMemEqInstr, Option.map, hz0, hz1]

private theorem step_kmovq_r9_k1 (st : Avx2State) (k1Val : BitVec 64) (hk1 : st.kregs .k1 = k1Val) :
    ∃ st4,
      execMemEqInstr st (.kmovqToR64 .r9 .k1) = some st4 ∧
      samePreserved st st4 ∧
      st4.r8 = st.r8 ∧
      st4.r9 = k1Val := by
  refine ⟨setGpr64 st .r9 k1Val,
    ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl⟩
  simp only [execMemEqInstr, getKreg, hk1]

private theorem step_cmp64_r9_neg1 (st : Avx2State) (k1Val : BitVec 64) (hr9 : st.r9 = k1Val) :
    ∃ st5,
      execMemEqInstr st (.cmp64RI .r9 (-1#64)) = some st5 ∧
      samePreserved st st5 ∧
      st5.r8 = st.r8 ∧
      st5.flags = subFlags64 k1Val (-1#64) := by
  refine ⟨{ st with flags := subFlags64 k1Val (-1#64) },
    ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl⟩
  simp only [execMemEqInstr, getGpr64, hr9]

private theorem step_add64_r8_64 (st : Avx2State) (cur next : BitVec 64)
    (hr8 : st.r8 = cur) (hadd : cur + 64#64 = next) :
    ∃ st6,
      execMemEqInstr st (.add64RI .r8 64#64) = some st6 ∧
      samePreserved st st6 ∧
      st6.r8 = next := by
  refine ⟨{ setGpr64 st .r8 next with flags := addFlags64 cur 64#64 },
    ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  simp only [execMemEqInstr, getGpr64, hr8, hadd]

private theorem step_cmp64_r8_r10 (st : Avx2State) (v8 v10 : BitVec 64)
    (hr8 : st.r8 = v8) (hr10 : st.r10 = v10) :
    ∃ st7,
      execMemEqInstr st (.cmp64RR .r8 .r10) = some st7 ∧
      samePreserved st st7 ∧
      st7.r8 = v8 ∧
      st7.flags = subFlags64 v8 v10 := by
  refine ⟨{ st with flags := subFlags64 v8 v10 },
    ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hr8, rfl⟩
  simp only [execMemEqInstr, getGpr64, hr8, hr10]

private theorem exec_tail_from_58 (f2 : Nat) (hf2 : 3 ≤ f2) (retAddr a b : BitVec 64)
    (off rem : Nat) (st : Avx2State)
    (h1 : 1 ≤ rem) (h64 : rem < 64)
    (hrdi : st.rdi = a) (hrsi : st.rsi = b) (hr8 : st.r8 = BitVec.ofNat 64 off)
    (hnf : st.fault = false)
    (hk2 : st.kregs .k2 = (-1#64 : BitVec 64) >>> (BitVec.ofNat 64 (64 - rem) &&& 63#64).toNat)
    (ha_ok : allMaskedLanesReadable (a + BitVec.ofNat 64 off)
      ((-1#64 : BitVec 64) >>> (BitVec.ofNat 64 (64 - rem) &&& 63#64).toNat)
      (st.readable ++ st.writable) = true)
    (hb_ok : allMaskedLanesReadable (b + BitVec.ofNat 64 off)
      ((-1#64 : BitVec 64) >>> (BitVec.ofNat 64 (64 - rem) &&& 63#64).toNat)
      (st.readable ++ st.writable) = true) :
    ∃ post, execMemEqLoop (f2 + 6) bytesEqProgDecoded 0x58 retAddr st = some post ∧
      abiPostMatches st retAddr
        (if specBytesEqAux st.mem a b off rem then 1#64 else 0#64) post := by
  generalize hk2Def : ((-1#64 : BitVec 64) >>> (BitVec.ofNat 64 (64 - rem) &&& 63#64).toNat) = k2Val at hk2 ha_ok hb_ok
  rcases step_vmovdqu8_zmm0_masked st a off k2Val hrdi hr8 hk2 ha_ok with
    ⟨st1, hstep58, hp01, hr8_1, hk2_1, hz0_1, hz1_1⟩
  rw [exec_step_instr find_me_58 hstep58]
  have hb_ok1 : allMaskedLanesReadable (b + BitVec.ofNat 64 off) k2Val (st1.readable ++ st1.writable) = true := by
    rw [hp01.2.1, hp01.2.2.1]; exact hb_ok
  rcases step_vmovdqu8_zmm1_masked st1 b off k2Val (hp01.2.2.2.2.2.1.trans hrsi)
    (hr8_1.trans hr8) (hk2_1.trans hk2) hb_ok1 with
    ⟨st2, hstep5f, hp12, _hr8_2, hz0_2, hz1_2⟩
  rw [exec_step_instr find_me_5f hstep5f]
  have hp02 := samePreserved_trans hp01 hp12
  have hz0_eq : getZmm st2 .ymm0 = readU512Masked st.mem (a + BitVec.ofNat 64 off) k2Val true (getZmm st .ymm0) :=
    hz0_2.trans hz0_1
  have hz1_eq : getZmm st2 .ymm1 = readU512Masked st.mem (b + BitVec.ofNat 64 off) k2Val true (getZmm st .ymm1) := by
    rw [hz1_2, hp01.1, hz1_1]
  rcases step_vpcmpeqb_k1 st2 _ _ hz0_eq hz1_eq with ⟨st3, hstep66, hp23, _hr8_3, hk1_3⟩
  rw [exec_step_instr find_me_66 hstep66]
  have hp03 := samePreserved_trans hp02 hp23
  rcases step_kmovq_r9_k1 st3 _ hk1_3 with ⟨st4, hstep6c, hp34, _hr8_4, hr9_4⟩
  rw [exec_step_instr find_me_6c hstep6c]
  have hp04 := samePreserved_trans hp03 hp34
  rcases step_cmp64_r9_neg1 st4 _ hr9_4 with ⟨st5, hstep71, hp45, _hr8_5, hfl_5⟩
  rw [exec_step_instr find_me_71 hstep71]
  have hp05 := samePreserved_trans hp04 hp45
  have hcond : evalCond .ne st5.flags =
      some (!(avx512PcmpeqbK
        (readU512Masked st.mem (a + BitVec.ofNat 64 off) k2Val true (getZmm st .ymm0))
        (readU512Masked st.mem (b + BitVec.ofNat 64 off) k2Val true (getZmm st .ymm1))
        none == -1#64)) := by
    rw [hfl_5]; exact evalCond_ne_subFlags64 _ _
  rw [exec_step_jcc find_me_75 hcond]
  have hk1_spec : (avx512PcmpeqbK
      (readU512Masked st.mem (a + BitVec.ofNat 64 off) k2Val true (getZmm st .ymm0))
      (readU512Masked st.mem (b + BitVec.ofNat 64 off) k2Val true (getZmm st .ymm1))
      none == -1#64) = specBytesEqAux st.mem a b off rem := by
    rw [← hk2Def]
    exact avx512PcmpeqbK_tail_eq_neg1 st.mem a b off rem h1 h64 (getZmm st .ymm0) (getZmm st .ymm1)
  rw [hk1_spec]
  have hnf5 : st5.fault = false := hp05.2.2.2.1.trans hnf
  cases hspec : specBytesEqAux st.mem a b off rem
  · simp only [Bool.not_false, ↓reduceIte]
    rcases exec_ret_zero_vzu f2 hf2 retAddr st5 hnf5 with ⟨post, hloop, habi⟩
    exact ⟨post, hloop, abiPostMatches_of_preserved hp05 habi⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases exec_ret_one_vzu f2 hf2 retAddr st5 hnf5 with ⟨post, hloop, habi⟩
    exact ⟨post, hloop, abiPostMatches_of_preserved hp05 habi⟩

/-- Symbolic execution of the fault-suppressing opmask tail block starting at `pc = 0x39`. -/
private theorem exec_tail (fuel : Nat) (hf : 20 ≤ fuel) (retAddr a b : BitVec 64)
    (off n : Nat) (st : Avx2State)
    (hn : n < 2 ^ 62) (hoff : off ≤ n) (hrem : n - off < 64)
    (hrdi : st.rdi = a) (hrsi : st.rsi = b) (hrdx : st.rdx = BitVec.ofNat 64 n)
    (hr8 : st.r8 = BitVec.ofNat 64 off) (hnf : st.fault = false)
    (ha_r : (a, BitVec.ofNat 64 n) ∈ st.readable)
    (hb_r : (b, BitVec.ofNat 64 n) ∈ st.readable) :
    ∃ post, execMemEqLoop fuel bytesEqProgDecoded 0x39 retAddr st = some post ∧
      abiPostMatches st retAddr
        (if specBytesEqAux st.mem a b off (n - off) then 1#64 else 0#64) post := by
  obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 3 := ⟨fuel - 3, by omega⟩
  rw [exec_step_instr find_me_39 rfl]
  rw [exec_step_instr find_me_3c rfl]
  simp only [getGpr64, setGpr64, hrdx, hr8]
  rw [exec_step_jcc find_me_3f (evalCond_e_subFlags64 _ _)]
  by_cases hzero : n - off = 0
  · have heq : BitVec.ofNat 64 n = BitVec.ofNat 64 off := by
      have : n = off := by omega
      rw [this]
    simp only [heq, beq_self_eq_true, ↓reduceIte]
    have hspec : specBytesEqAux st.mem a b off (n - off) = true := by rw [hzero]; rfl
    rw [hspec]; simp only [↓reduceIte]
    exact exec_ret_one_vzu f1 (by omega) retAddr _ hnf
  · have hpos : 1 ≤ n - off := by omega
    have hne : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 off := by
      intro heq
      have hnat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega)] at hnat
      omega
    rw [beq_false_of_ne hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 11 := ⟨f1 - 11, by omega⟩
    have hsub_rem : BitVec.ofNat 64 n - BitVec.ofNat 64 off = BitVec.ofNat 64 (n - off) :=
      sub_ofNat_lt64 n off hoff (by omega)
    have hsub_64 : (BitVec.zeroExtend 64 64#32) - BitVec.ofNat 64 (n - off) =
        BitVec.ofNat 64 (64 - (n - off)) := by
      have h64z : BitVec.zeroExtend 64 64#32 = BitVec.ofNat 64 64 := rfl
      rw [h64z]
      exact sub_ofNat_lt64 64 (n - off) (by omega) (by omega)
    have ha_ok : allMaskedLanesReadable (a + BitVec.ofNat 64 off)
        ((-1#64 : BitVec 64) >>> (BitVec.ofNat 64 (64 - (n - off)) &&& 63#64).toNat)
        (st.readable ++ st.writable) = true :=
      allMaskedLanesReadable_tail a off (n - off) n (st.readable ++ st.writable)
        hn hpos hrem (by omega) (List.mem_append_left _ ha_r)
    have hb_ok : allMaskedLanesReadable (b + BitVec.ofNat 64 off)
        ((-1#64 : BitVec 64) >>> (BitVec.ofNat 64 (64 - (n - off)) &&& 63#64).toNat)
        (st.readable ++ st.writable) = true :=
      allMaskedLanesReadable_tail b off (n - off) n (st.readable ++ st.writable)
        hn hpos hrem (by omega) (List.mem_append_left _ hb_r)
    rw [exec_step_instr find_me_41 rfl]
    rw [exec_step_instr find_me_48 rfl]
    rw [exec_step_instr find_me_4d rfl]
    rw [exec_step_instr find_me_50 rfl]
    rw [exec_step_instr find_me_53 rfl]
    simp only [setGpr32, setGpr64, getGpr64, hsub_rem, hsub_64]
    exact exec_tail_from_58 f2 (by omega) retAddr a b off (n - off) _
      hpos hrem hrdi hrsi rfl hnf (by simp [setKreg]) ha_ok hb_ok

/-- Inductive symbolic execution of the 64-byte/iter AVX-512BW main loop starting at `pc = 0x11`
(handles BOTH full match continuation and immediate early-exit on any mismatching 64B chunk!). -/
private theorem exec_main_loop (remChunks : Nat) (hremPos : 1 ≤ remChunks) :
    ∀ (doneChunks n fuel : Nat) (retAddr a b : BitVec 64) (st : Avx2State),
      n < 2 ^ 62 →
      doneChunks + remChunks = n / 64 →
      24 + 12 * remChunks ≤ fuel →
      st.rdi = a →
      st.rsi = b →
      st.rdx = BitVec.ofNat 64 n →
      st.r8 = BitVec.ofNat 64 (64 * doneChunks) →
      st.r10 = BitVec.ofNat 64 (64 * (n / 64)) →
      st.fault = false →
      (a, BitVec.ofNat 64 n) ∈ st.readable →
      (b, BitVec.ofNat 64 n) ∈ st.readable →
      ∃ post, execMemEqLoop fuel bytesEqProgDecoded 0x11 retAddr st = some post ∧
        abiPostMatches st retAddr
          (if specBytesEqAux st.mem a b (64 * doneChunks) (n - 64 * doneChunks)
           then 1#64 else 0#64) post := by
  induction remChunks with
  | zero => omega
  | succ k ih =>
      intro doneChunks n fuel retAddr a b st hn hsum hfuel hrdi hrsi hrdx hr8 hr10 hnf ha_r hb_r
      have hchunk_le : 64 * doneChunks + 64 ≤ n := by omega
      have ha_ok : inAnyRangeSpanB (a + BitVec.ofNat 64 (64 * doneChunks)) 64
          (st.readable ++ st.writable) = true :=
        inAnyRangeSpanB_of_mem (List.mem_append_left _ ha_r)
          (inRangeSpanB_of_chunk a (64 * doneChunks) 64 n hn hchunk_le)
      have hb_ok : inAnyRangeSpanB (b + BitVec.ofNat 64 (64 * doneChunks)) 64
          (st.readable ++ st.writable) = true :=
        inAnyRangeSpanB_of_mem (List.mem_append_left _ hb_r)
          (inRangeSpanB_of_chunk b (64 * doneChunks) 64 n hn hchunk_le)
      obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 6 := ⟨fuel - 6, by omega⟩
      rcases step_vmovdqu8_zmm0_unmasked st a (64 * doneChunks) hrdi hr8 ha_ok with
        ⟨st1, hstep11, hp01, hr8_1, hz0_1⟩
      rw [exec_step_instr find_me_11 hstep11]
      have hb_ok1 : inAnyRangeSpanB (b + BitVec.ofNat 64 (64 * doneChunks)) 64
          (st1.readable ++ st1.writable) = true := by
        rw [hp01.2.1, hp01.2.2.1]; exact hb_ok
      rcases step_vmovdqu8_zmm1_unmasked st1 b (64 * doneChunks)
        (hp01.2.2.2.2.2.1.trans hrsi) (hr8_1.trans hr8) hb_ok1 with
        ⟨st2, hstep18, hp12, hr8_2, hz0_2, hz1_2⟩
      rw [exec_step_instr find_me_18 hstep18]
      have hp02 := samePreserved_trans hp01 hp12
      have hz0_eq : getZmm st2 .ymm0 = readU512 st.mem (a + BitVec.ofNat 64 (64 * doneChunks)) :=
        hz0_2.trans hz0_1
      have hz1_eq : getZmm st2 .ymm1 = readU512 st.mem (b + BitVec.ofNat 64 (64 * doneChunks)) := by
        rw [hz1_2, hp01.1]
      rcases step_vpcmpeqb_k1 st2 _ _ hz0_eq hz1_eq with ⟨st3, hstep1f, hp23, hr8_3, hk1_3⟩
      rw [exec_step_instr find_me_1f hstep1f]
      have hp03 := samePreserved_trans hp02 hp23
      rcases step_kmovq_r9_k1 st3 _ hk1_3 with ⟨st4, hstep25, hp34, hr8_4, hr9_4⟩
      rw [exec_step_instr find_me_25 hstep25]
      have hp04 := samePreserved_trans hp03 hp34
      rcases step_cmp64_r9_neg1 st4 _ hr9_4 with ⟨st5, hstep2a, hp45, hr8_5, hfl_5⟩
      rw [exec_step_instr find_me_2a hstep2a]
      have hp05 := samePreserved_trans hp04 hp45
      have hr8_5eq : st5.r8 = BitVec.ofNat 64 (64 * doneChunks) :=
        hr8_5.trans (hr8_4.trans (hr8_3.trans (hr8_2.trans (hr8_1.trans hr8))))
      have hcond_ne : evalCond .ne st5.flags =
          some (!(avx512PcmpeqbK
            (readU512 st.mem (a + BitVec.ofNat 64 (64 * doneChunks)))
            (readU512 st.mem (b + BitVec.ofNat 64 (64 * doneChunks)))
            none == -1#64)) := by
        rw [hfl_5]; exact evalCond_ne_subFlags64 _ _
      rw [exec_step_jcc find_me_2e hcond_ne]
      have hk1_spec : (avx512PcmpeqbK
          (readU512 st.mem (a + BitVec.ofNat 64 (64 * doneChunks)))
          (readU512 st.mem (b + BitVec.ofNat 64 (64 * doneChunks)))
          none == -1#64) = specBytesEqAux st.mem a b (64 * doneChunks) 64 :=
        avx512PcmpeqbK_full_eq_neg1 st.mem a b (64 * doneChunks)
      rw [hk1_spec]
      have hsplit : n - 64 * doneChunks = 64 + (n - 64 * (doneChunks + 1)) := by omega
      have hspec_split :
          specBytesEqAux st.mem a b (64 * doneChunks) (n - 64 * doneChunks) =
          (specBytesEqAux st.mem a b (64 * doneChunks) 64 &&
           specBytesEqAux st.mem a b (64 * (doneChunks + 1)) (n - 64 * (doneChunks + 1))) := by
        rw [hsplit, specBytesEqAux_add]
        have hadd : 64 * doneChunks + 64 = 64 * (doneChunks + 1) := by omega
        rw [hadd]
      rw [hspec_split]
      cases hchunk : specBytesEqAux st.mem a b (64 * doneChunks) 64
      · simp only [Bool.not_false, Bool.false_and, ↓reduceIte]
        rcases exec_ret_zero_vzu f1 (by omega) retAddr st5 (hp05.2.2.2.1.trans hnf) with ⟨post, hloop, habi⟩
        exact ⟨post, hloop, abiPostMatches_of_preserved hp05 habi⟩
      · simp only [Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
        obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 3 := ⟨f1 - 3, by omega⟩
        have hr8_next : BitVec.ofNat 64 (64 * doneChunks) + 64#64 =
            BitVec.ofNat 64 (64 * (doneChunks + 1)) := by
          have := add_ofNat_lt64 (64 * doneChunks) 64 (by omega)
          simpa [show 64 * doneChunks + 64 = 64 * (doneChunks + 1) by omega] using this
        rcases step_add64_r8_64 st5 _ _ hr8_5eq hr8_next with ⟨st6, hstep30, hp56, hr8_6⟩
        rw [exec_step_instr find_me_30 hstep30]
        have hp06 := samePreserved_trans hp05 hp56
        rcases step_cmp64_r8_r10 st6 _ _ hr8_6 (hp06.2.2.2.2.2.2.2.1.trans hr10) with
          ⟨st7, hstep34, hp67, hr8_7, hfl_7⟩
        rw [exec_step_instr find_me_34 hstep34]
        have hp07 := samePreserved_trans hp06 hp67
        have hcond_b : evalCond .b st7.flags =
            some (BitVec.ult (BitVec.ofNat 64 (64 * (doneChunks + 1)))
                             (BitVec.ofNat 64 (64 * (n / 64)))) := by
          rw [hfl_7]; exact evalCond_b_subFlags64 _ _
        rw [exec_step_jcc find_me_37 hcond_b]
        have hrdi7 : st7.rdi = a := hp07.2.2.2.2.1.trans hrdi
        have hrsi7 : st7.rsi = b := hp07.2.2.2.2.2.1.trans hrsi
        have hrdx7 : st7.rdx = BitVec.ofNat 64 n := hp07.2.2.2.2.2.2.1.trans hrdx
        have hr10_7 : st7.r10 = BitVec.ofNat 64 (64 * (n / 64)) := hp07.2.2.2.2.2.2.2.1.trans hr10
        have hnf7 : st7.fault = false := hp07.2.2.2.1.trans hnf
        have ha_r7 : (a, BitVec.ofNat 64 n) ∈ st7.readable := by rw [hp07.2.1]; exact ha_r
        have hb_r7 : (b, BitVec.ofNat 64 n) ∈ st7.readable := by rw [hp07.2.1]; exact hb_r
        cases k with
        | zero =>
            have heq_done : 64 * (doneChunks + 1) = 64 * (n / 64) := by omega
            have hult : BitVec.ult (BitVec.ofNat 64 (64 * (doneChunks + 1)))
                (BitVec.ofNat 64 (64 * (n / 64))) = false := by
              rw [heq_done]; simp [BitVec.ult]
            rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte]
            rcases exec_tail f2 (by omega) retAddr a b (64 * (doneChunks + 1)) n st7
              hn (by omega) (by omega) hrdi7 hrsi7 hrdx7 hr8_7 hnf7 ha_r7 hb_r7 with ⟨post, hloop, habi⟩
            rw [hp07.1] at habi
            exact ⟨post, hloop, abiPostMatches_of_preserved hp07 habi⟩
        | succ k' =>
            have hult : BitVec.ult (BitVec.ofNat 64 (64 * (doneChunks + 1)))
                (BitVec.ofNat 64 (64 * (n / 64))) = true := by
              simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
                Nat.mod_eq_of_lt (show 64 * (doneChunks + 1) < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show 64 * (n / 64) < 2 ^ 64 by omega)]
              omega
            rw [hult]; simp only [↓reduceIte]
            rcases ih (by omega) (doneChunks + 1) n f2 retAddr a b st7
              hn (by omega) (by omega) hrdi7 hrsi7 hrdx7 hr8_7 hr10_7 hnf7 ha_r7 hb_r7 with ⟨post, hloop, habi⟩
            rw [hp07.1] at habi
            exact ⟨post, hloop, abiPostMatches_of_preserved hp07 habi⟩

/-- **Flagship Unbounded Refinement Theorem (`GPU-HW-55C`)**:
For EVERY real Noble `.nssa` byte-slice equality program `prog` recognized by `extractBytesEqProg`
(including `bytesEqNobleProg`), EVERY unbounded length `n < 2^62`, EVERY non-wrapping readable
byte spans `[a, a + n)` and `[b, b + n)` (no disjointness required — aliased `a == b` works!),
EVERY initial GPR/ZMM/opmask/memory state, and ANY `fuel ≥ bytesEqLinearFuel n`:
1. `bytesEqAvx512Bytes` decodes cleanly and terminates with ZERO faults/traps/OOB reads.
2. `post.rax` and `post.mem` refine the EXACT unbounded `NobleMemSem` evaluation of `prog`.
3. `post.rax = 1#64` iff `∀ i < n, mem0 (a + i) = mem0 (b + i)`, else `0#64`.
4. Pure read-only: `post.mem = init.base.mem0` (zero memory writes!).
5. System V AMD64 ABI preservation: `rbx, rbp, r12..r15`, `rsp = rsp0 + 8`, and `retPc`. -/
theorem bytes_eq_avx512_unbounded_refines
    (prog : MemProgram) (hprog : extractBytesEqProg prog = true)
    (a b : BitVec 64) (n : Nat) (hn : n < 2 ^ 62)
    (writable : List MemRange) (fuel : Nat) (hfuel : bytesEqLinearFuel n ≤ fuel)
    (init : Avx2AbiInitState)
    (hrdi : init.base.rdi = a)
    (hrsi : init.base.rsi = b)
    (hrdx : init.base.rdx = BitVec.ofNat 64 n)
    (_hwrapA : noWrapB (a, BitVec.ofNat 64 n) = true)
    (_hwrapB : noWrapB (b, BitVec.ofNat 64 n) = true)
    (ha_r : (a, BitVec.ofNat 64 n) ∈ init.base.readable)
    (hb_r : (b, BitVec.ofNat 64 n) ∈ init.base.readable) :
    ∃ post : Avx2AbiPostState,
      execMemEqAbi bytesEqAvx512Bytes writable fuel init = some post ∧
      evalUnboundedLoopProg prog [a, b, BitVec.ofNat 64 n] n init.base.mem0 =
        some { retVal := post.rax, mem := post.mem } ∧
      post.rax = (if specBytesEq init.base.mem0 a b n then 1#64 else 0#64) ∧
      (post.rax = 1#64 ↔
        ∀ i < n, init.base.mem0 (a + BitVec.ofNat 64 i) = init.base.mem0 (b + BitVec.ofNat 64 i)) ∧
      post.mem = init.base.mem0 ∧
      post.rbx = init.base.rbx0 ∧
      post.rbp = init.base.rbp0 ∧
      post.r12 = init.base.r12_0 ∧
      post.r13 = init.base.r13_0 ∧
      post.r14 = init.base.r14_0 ∧
      post.r15 = init.base.r15_0 ∧
      post.rsp = init.base.rsp0 + 8#64 ∧
      post.retPc = init.base.retAddr := by
  unfold bytesEqLinearFuel at hfuel
  have hnoble := extractBytesEqProg_sound hprog a b n init.base.mem0
  have hexec : ∃ post,
      execMemEqLoop fuel bytesEqProgDecoded 0 init.base.retAddr
        (initAvx2StateFromAbi writable init) = some post ∧
      abiPostMatches (initAvx2StateFromAbi writable init) init.base.retAddr
        (if specBytesEq init.base.mem0 a b n then 1#64 else 0#64) post := by
    obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 2 := ⟨fuel - 2, by omega⟩
    rw [exec_step_instr find_me_00 rfl]
    simp only [getGpr64, initAvx2StateFromAbi, hrdx]
    rw [exec_step_jcc find_me_03 (evalCond_le_test_ofNat n hn)]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hspec0 : specBytesEq init.base.mem0 a b 0 = true := rfl
      rw [hspec0]; simp only [↓reduceIte]
      exact exec_ret_one_no_vzu f1 (by omega) init.base.retAddr _ rfl
    · rw [beq_false_of_ne hn0]; simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 4 := ⟨f1 - 4, by omega⟩
      rw [exec_step_instr find_me_05 rfl]
      rw [exec_step_instr find_me_08 rfl]
      rw [exec_step_instr find_me_0b rfl]
      simp only [getGpr32, setGpr32, getGpr64, setGpr64, BitVec.xor_self, and_neg64_eq_mul_div64 n hn]
      rw [exec_step_jcc find_me_0f rfl]
      by_cases hchunks : n / 64 = 0
      · have hz : BitVec.ofNat 64 (64 * (n / 64)) = 0#64 := by rw [hchunks]
        rw [hz]; simp only [beq_self_eq_true, ↓reduceIte]
        have hspec_eq : specBytesEq init.base.mem0 a b n =
            specBytesEqAux init.base.mem0 a b 0 (n - 0) := by
          simp [specBytesEq]
        rw [hspec_eq]
        exact exec_tail f2 (by omega) init.base.retAddr a b 0 n _
          hn (Nat.zero_le _) (by omega) hrdi hrsi rfl rfl rfl ha_r hb_r
      · have hne0 : BitVec.ofNat 64 (64 * (n / 64)) ≠ 0#64 := by
          intro heq
          have hnat := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show 64 * (n / 64) < 2 ^ 64 by omega)] at hnat
          omega
        rw [beq_false_of_ne hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hspec_eq : specBytesEq init.base.mem0 a b n =
            specBytesEqAux init.base.mem0 a b (64 * 0) (n - 64 * 0) := by
          simp [specBytesEq]
        rw [hspec_eq]
        exact exec_main_loop (n / 64) (by omega) 0 n f2 init.base.retAddr a b _
          hn (by omega) (by omega) hrdi hrsi rfl rfl rfl rfl ha_r hb_r
  rcases hexec with ⟨post, hloop, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  simp only [initAvx2StateFromAbi] at hmem hrbx hrbp hr12 hr13 hr14 hr15 hrsp
  refine ⟨post, ?_, ?_, hrax, ?_, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  · unfold execMemEqAbi
    rw [decodeMemEqProgram_bytesEqAvx512Bytes]
    exact hloop
  · rw [hnoble, hrax, hmem]
  · rw [hrax]
    rw [← specBytesEq_eq_true_iff]
    cases specBytesEq init.base.mem0 a b n <;> simp

/-- Direct corollary specialized to the canonical `bytesEqNobleProg` AST matching `pcc_mem.rs`. -/
theorem bytes_eq_avx512_refines_canonical_noble
    (a b : BitVec 64) (n : Nat) (hn : n < 2 ^ 62)
    (writable : List MemRange) (fuel : Nat) (hfuel : bytesEqLinearFuel n ≤ fuel)
    (init : Avx2AbiInitState)
    (hrdi : init.base.rdi = a) (hrsi : init.base.rsi = b) (hrdx : init.base.rdx = BitVec.ofNat 64 n)
    (hwrapA : noWrapB (a, BitVec.ofNat 64 n) = true)
    (hwrapB : noWrapB (b, BitVec.ofNat 64 n) = true)
    (ha_r : (a, BitVec.ofNat 64 n) ∈ init.base.readable)
    (hb_r : (b, BitVec.ofNat 64 n) ∈ init.base.readable) :
    ∃ post : Avx2AbiPostState,
      execMemEqAbi bytesEqAvx512Bytes writable fuel init = some post ∧
      evalUnboundedLoopProg (bytesEqNobleProg 0) [a, b, BitVec.ofNat 64 n] n init.base.mem0 =
        some { retVal := post.rax, mem := post.mem } ∧
      post.mem = init.base.mem0 ∧
      (post.rax = 1#64 ↔
        ∀ i < n, init.base.mem0 (a + BitVec.ofNat 64 i) = init.base.mem0 (b + BitVec.ofNat 64 i)) := by
  rcases bytes_eq_avx512_unbounded_refines (bytesEqNobleProg 0)
      (extractBytesEqProg_bytesEqNobleProg 0) a b n hn writable fuel hfuel init
      hrdi hrsi hrdx hwrapA hwrapB ha_r hb_r with
    ⟨post, hex, hnob, _, hiff, hmem, _⟩
  exact ⟨post, hex, hnob, hmem, hiff⟩

/-- Direct corollary connecting `bytesEqAvx512Bytes` to `NobleMemSem.evalMemProgram` for any
bounded unroll cap `maxUnroll ≥ n`. -/
theorem bytes_eq_avx512_refines_evalMemProgram
    (maxUnroll : Nat) (a b : BitVec 64) (n : Nat) (hn : n < 2 ^ 62) (hcap : n ≤ maxUnroll)
    (writable : List MemRange) (fuel : Nat) (hfuel : bytesEqLinearFuel n ≤ fuel)
    (init : Avx2AbiInitState)
    (hrdi : init.base.rdi = a) (hrsi : init.base.rsi = b) (hrdx : init.base.rdx = BitVec.ofNat 64 n)
    (hwrapA : noWrapB (a, BitVec.ofNat 64 n) = true)
    (hwrapB : noWrapB (b, BitVec.ofNat 64 n) = true)
    (ha_r : (a, BitVec.ofNat 64 n) ∈ init.base.readable)
    (hb_r : (b, BitVec.ofNat 64 n) ∈ init.base.readable) :
    ∃ post : Avx2AbiPostState,
      execMemEqAbi bytesEqAvx512Bytes writable fuel init = some post ∧
      evalMemProgram (bytesEqNobleProg maxUnroll) [a, b, BitVec.ofNat 64 n] init.base.mem0 =
        { retVal := post.rax, mem := post.mem } := by
  rcases bytes_eq_avx512_unbounded_refines (bytesEqNobleProg maxUnroll)
      (extractBytesEqProg_bytesEqNobleProg maxUnroll) a b n hn writable fuel hfuel init
      hrdi hrsi hrdx hwrapA hwrapB ha_r hb_r with
    ⟨post, hex, _, hrax, _, hmem, _⟩
  refine ⟨post, hex, ?_⟩
  rw [evalMemProgram_bytesEqNobleProg maxUnroll a b n init.base.mem0 (by omega) hcap, hrax, hmem]

/-! ## 6. Fail-Closed Tamper & OOB-Fault Rejection Theorems -/

/-- Decidable exact binary validator for `bytesEqAvx512Bytes`. -/
def validateBytesEqBinary (bytes : List UInt8) : Bool :=
  bytes == bytesEqAvx512Bytes

/-- Tamper #1: 1-byte EVEX opcode mutation (`0x6F -> 0xFE` at byte `0x15`) inside the main loop. -/
def bytesEqTamperedOpcode : List UInt8 :=
  bytesEqAvx512Bytes.set 0x15 0xFE

/-- Tamper #2: 1-bit branch inversion (`jne 0x80` (`0x75`) -> `je 0x80` (`0x74`) at byte `0x2E`). -/
def bytesEqTamperedBranch : List UInt8 :=
  bytesEqAvx512Bytes.set 0x2E 0x74

private theorem decode_tampered_opcode_at_11 :
    decodeMemEqInstrAt bytesEqTamperedOpcode 0x11 = none := rfl

private theorem decode_tampered_opcode_none :
    decodeMemEqProgram bytesEqTamperedOpcode = none := by
  unfold decodeMemEqProgram
  have hsz : listLen8 bytesEqTamperedOpcode = 134 := rfl
  rw [hsz]
  have step : ∀ pc nextPc ins fuel,
      pc ≠ 134 → pc < nextPc →
      decodeMemEqInstrAt bytesEqTamperedOpcode pc = some ⟨pc, nextPc, ins⟩ →
      decodeMemEqProgLoop bytesEqTamperedOpcode 134 fuel nextPc = none →
      decodeMemEqProgLoop bytesEqTamperedOpcode 134 (fuel + 1) pc = none := by
    intro pc nextPc ins fuel hne hlt hd hr
    unfold decodeMemEqProgLoop
    rw [beq_false_of_ne hne]; simp [hd, hlt, hr]
  refine step 0x00 0x03 _ _ (by decide) (by decide) rfl ?_
  refine step 0x03 0x05 _ _ (by decide) (by decide) rfl ?_
  refine step 0x05 0x08 _ _ (by decide) (by decide) rfl ?_
  refine step 0x08 0x0B _ _ (by decide) (by decide) rfl ?_
  refine step 0x0B 0x0F _ _ (by decide) (by decide) rfl ?_
  refine step 0x0F 0x11 _ _ (by decide) (by decide) rfl ?_
  unfold decodeMemEqProgLoop
  have hb : (0x11 == 134) = false := rfl
  rw [hb]; simp [decode_tampered_opcode_at_11]

/-- Fail-closed rejection of mutated EVEX opcode: decoder returns `none` and `execMemEqAbi`
refuses execution on ALL inputs. -/
theorem tampered_opcode_rejected (writable : List MemRange) (fuel : Nat) (init : Avx2AbiInitState) :
    validateBytesEqBinary bytesEqTamperedOpcode = false ∧
    execMemEqAbi bytesEqTamperedOpcode writable fuel init = none := by
  refine ⟨rfl, ?_⟩
  unfold execMemEqAbi
  rw [decode_tampered_opcode_none]

private theorem execMemEqInstr_fault_sticky {st st' : Avx2State} {ins : MemEqInstr}
    (hf : st.fault = true) (h : execMemEqInstr st ins = some st') : st'.fault = true := by
  cases ins with
  | xor32RR dst _ | mov32RI dst _ =>
      simp only [execMemEqInstr, Option.some.injEq] at h; subst h
      cases dst <;> exact hf
  | mov64RI dst _ | mov64RR dst _ | and64RI dst _ | add64RI dst _
  | sub64RR dst _ | shr64CL dst | kmovqToR64 dst _ =>
      simp only [execMemEqInstr, Option.some.injEq] at h; subst h
      cases dst <;> exact hf
  | test64RR _ _ | cmp64RR _ _ | cmp64RI _ _ | kmovqFromR64 _ _
  | evexVpcmpeqbK _ _ _ _ | vzeroupper =>
      simp only [execMemEqInstr, Option.some.injEq] at h; subst h; exact hf
  | evexVmovdqu8Load _ _ km _ =>
      simp only [execMemEqInstr] at h
      cases km with
      | none =>
          simp only at h
          split at h
          · injection h with h'; subst h'; exact hf
          · injection h with h'; subst h'; rfl
      | some _ =>
          simp only at h
          split at h
          · injection h with h'; subst h'; exact hf
          · injection h with h'; subst h'; rfl
  | jcc _ _ | ret => simp [execMemEqInstr] at h

private theorem execMemEqLoop_fault_none :
    ∀ (fuel : Nat) (prog : List DecodedMemEqInstr) (pc : Nat) (retAddr : BitVec 64) (st : Avx2State),
      st.fault = true → execMemEqLoop fuel prog pc retAddr st = none
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, prog, pc, retAddr, st, hf => by
      unfold execMemEqLoop
      cases hfind : findMemEqInstr prog pc with
      | none => rfl
      | some d =>
          dsimp only
          cases hins : d.instr with
          | ret => simp [hf]
          | jcc cc tgt =>
              dsimp only
              cases evalCond cc st.flags with
              | none => rfl
              | some taken =>
                  exact execMemEqLoop_fault_none fuel prog (if taken then tgt else d.nextPc) retAddr st hf
          | _ =>
              dsimp only
              cases hstep : execMemEqInstr st _ with
              | none => rfl
              | some st' =>
                  exact execMemEqLoop_fault_none fuel prog d.nextPc retAddr st'
                    (execMemEqInstr_fault_sticky hf hstep)

private def tamperedBranchProgDecoded : List DecodedMemEqInstr :=
  bytesEqProgDecoded.set 11 ⟨0x2E, 0x30, .jcc .e 0x80⟩

private theorem decode_tb_step {fuel pc nextPc : Nat} {ins : MemEqInstr}
    {rest : List DecodedMemEqInstr}
    (hne : pc ≠ 134) (hlt : pc < nextPc)
    (hdec : decodeMemEqInstrAt bytesEqTamperedBranch pc = some ⟨pc, nextPc, ins⟩)
    (hrest : decodeMemEqProgLoop bytesEqTamperedBranch 134 fuel nextPc = some rest) :
    decodeMemEqProgLoop bytesEqTamperedBranch 134 (fuel + 1) pc = some (⟨pc, nextPc, ins⟩ :: rest) := by
  unfold decodeMemEqProgLoop
  rw [beq_false_of_ne hne]
  simp only [Bool.false_eq_true, ↓reduceIte, hdec, hlt, hrest]

private theorem decode_tb_chunk2 :
    decodeMemEqProgLoop bytesEqTamperedBranch 134 110 0x58 = some [
      ⟨0x58, 0x5F, .evexVmovdqu8Load .ymm0 ⟨some .rdi, some .r8, 1, 0#64⟩ (some .k2) true⟩,
      ⟨0x5F, 0x66, .evexVmovdqu8Load .ymm1 ⟨some .rsi, some .r8, 1, 0#64⟩ (some .k2) true⟩,
      ⟨0x66, 0x6C, .evexVpcmpeqbK .k1 .ymm0 .ymm1 none⟩,
      ⟨0x6C, 0x71, .kmovqToR64 .r9 .k1⟩,
      ⟨0x71, 0x75, .cmp64RI .r9 (-1#64)⟩,
      ⟨0x75, 0x77, .jcc .ne 0x80⟩,
      ⟨0x77, 0x7A, .vzeroupper⟩,
      ⟨0x7A, 0x7F, .mov32RI .rax 1#32⟩,
      ⟨0x7F, 0x80, .ret⟩,
      ⟨0x80, 0x83, .vzeroupper⟩,
      ⟨0x83, 0x85, .xor32RR .rax .rax⟩,
      ⟨0x85, 0x86, .ret⟩
    ] := by
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  rfl

private theorem decode_tb_chunk1 :
    decodeMemEqProgLoop bytesEqTamperedBranch 134 122 0x2E = some (
      [ ⟨0x2E, 0x30, .jcc .e 0x80⟩,
        ⟨0x30, 0x34, .add64RI .r8 64#64⟩,
        ⟨0x34, 0x37, .cmp64RR .r8 .r10⟩,
        ⟨0x37, 0x39, .jcc .b 0x11⟩,
        ⟨0x39, 0x3C, .mov64RR .r10 .rdx⟩,
        ⟨0x3C, 0x3F, .sub64RR .r10 .r8⟩,
        ⟨0x3F, 0x41, .jcc .e 0x77⟩,
        ⟨0x41, 0x48, .mov64RI .r9 (-1#64)⟩,
        ⟨0x48, 0x4D, .mov32RI .rcx 64#32⟩,
        ⟨0x4D, 0x50, .sub64RR .rcx .r10⟩,
        ⟨0x50, 0x53, .shr64CL .r9⟩,
        ⟨0x53, 0x58, .kmovqFromR64 .k2 .r9⟩ ] ++
      [ ⟨0x58, 0x5F, .evexVmovdqu8Load .ymm0 ⟨some .rdi, some .r8, 1, 0#64⟩ (some .k2) true⟩,
        ⟨0x5F, 0x66, .evexVmovdqu8Load .ymm1 ⟨some .rsi, some .r8, 1, 0#64⟩ (some .k2) true⟩,
        ⟨0x66, 0x6C, .evexVpcmpeqbK .k1 .ymm0 .ymm1 none⟩,
        ⟨0x6C, 0x71, .kmovqToR64 .r9 .k1⟩,
        ⟨0x71, 0x75, .cmp64RI .r9 (-1#64)⟩,
        ⟨0x75, 0x77, .jcc .ne 0x80⟩,
        ⟨0x77, 0x7A, .vzeroupper⟩,
        ⟨0x7A, 0x7F, .mov32RI .rax 1#32⟩,
        ⟨0x7F, 0x80, .ret⟩,
        ⟨0x80, 0x83, .vzeroupper⟩,
        ⟨0x83, 0x85, .xor32RR .rax .rax⟩,
        ⟨0x85, 0x86, .ret⟩ ]
    ) := by
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  exact decode_tb_chunk2

private theorem decode_tampered_branch_prog :
    decodeMemEqProgram bytesEqTamperedBranch = some tamperedBranchProgDecoded := by
  unfold decodeMemEqProgram
  have hlen : listLen8 bytesEqTamperedBranch = 134 := rfl
  rw [hlen]
  unfold tamperedBranchProgDecoded bytesEqProgDecoded
  dsimp only [List.set]
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  refine decode_tb_step (by decide) (by decide) rfl ?_
  exact decode_tb_chunk1

private theorem exec_step_instr_prog {prog : List DecodedMemEqInstr} {f pc nextPc : Nat}
    {ins : MemEqInstr} {retAddr : BitVec 64} {st st' : Avx2State}
    (hfind : findMemEqInstr prog pc = some ⟨pc, nextPc, ins⟩)
    (hstep : execMemEqInstr st ins = some st') :
    execMemEqLoop (f + 1) prog pc retAddr st = execMemEqLoop f prog nextPc retAddr st' := by
  conv => lhs; unfold execMemEqLoop
  rw [hfind]
  cases ins with
  | ret => simp [execMemEqInstr] at hstep
  | jcc _ _ => simp [execMemEqInstr] at hstep
  | _ => dsimp only; rw [hstep]

private theorem exec_step_jcc_prog {prog : List DecodedMemEqInstr} {f pc nextPc tgt : Nat}
    {cc : CondCode} {retAddr : BitVec 64} {st : Avx2State} {taken : Bool}
    (hfind : findMemEqInstr prog pc = some ⟨pc, nextPc, .jcc cc tgt⟩)
    (hcond : evalCond cc st.flags = some taken) :
    execMemEqLoop (f + 1) prog pc retAddr st =
      execMemEqLoop f prog (if taken then tgt else nextPc) retAddr st := by
  conv => lhs; unfold execMemEqLoop
  rw [hfind]; dsimp only; rw [hcond]

private theorem exec_tb_from_11 (st : Avx2State) (post : Avx2AbiPostState)
    (hrdi : st.rdi = 0x1000#64) (hrsi : st.rsi = 0x2000#64) (hr8 : st.r8 = 0#64)
    (hmem : st.mem = fun _ => 0) (hnf : st.fault = false)
    (hread : st.readable ++ st.writable = [(0x1000#64, 64#64), (0x2000#64, 64#64)])
    (hpost : execMemEqLoop 194 tamperedBranchProgDecoded 0x11 0x9000#64 st = some post) :
    post.rax ≠ 1#64 := by
  generalize hz0Def : readU512 st.mem (0x1000#64 + 0#64) = z0
  generalize hz1Def : readU512 st.mem (0x2000#64 + 0#64) = z1
  have hokA : inAnyRangeSpanB (0x1000#64 + 0#64) 64 (st.readable ++ st.writable) = true := by
    rw [hread]; decide
  have hokB : inAnyRangeSpanB (0x2000#64 + 0#64) 64 (st.readable ++ st.writable) = true := by
    rw [hread]; decide
  have h11 : execMemEqInstr st (.evexVmovdqu8Load .ymm0 ⟨some .rdi, some .r8, 1, 0#64⟩ none false) =
      some (setZmm st .ymm0 z0) := by
    simp only [execMemEqInstr, evalAvx2Addr_base_idx, getGpr64, hrdi, hr8, hokA, ↓reduceIte, hz0Def]
  rw [exec_step_instr_prog (pc := 0x11) rfl h11] at hpost
  have h18 : execMemEqInstr (setZmm st .ymm0 z0)
      (.evexVmovdqu8Load .ymm1 ⟨some .rsi, some .r8, 1, 0#64⟩ none false) =
      some (setZmm (setZmm st .ymm0 z0) .ymm1 z1) := by
    simp only [execMemEqInstr, evalAvx2Addr_base_idx, getGpr64]
    have h1' : (setZmm st .ymm0 z0).rsi = 0x2000#64 := hrsi
    have h2' : (setZmm st .ymm0 z0).r8 = 0#64 := hr8
    have h3' : (setZmm st .ymm0 z0).readable = st.readable := rfl
    have h4' : (setZmm st .ymm0 z0).writable = st.writable := rfl
    have h5' : (setZmm st .ymm0 z0).mem = st.mem := rfl
    rw [h1', h2', h3', h4', h5', hokB]
    simp only [↓reduceIte, hz1Def]
  rw [exec_step_instr_prog (pc := 0x18) rfl h18] at hpost
  generalize hk1Def : avx512PcmpeqbK z0 z1 none = k1Val
  have h1f : execMemEqInstr (setZmm (setZmm st .ymm0 z0) .ymm1 z1)
      (.evexVpcmpeqbK .k1 .ymm0 .ymm1 none) =
      some (setKreg (setZmm (setZmm st .ymm0 z0) .ymm1 z1) .k1 k1Val) := by
    simp only [execMemEqInstr, Option.map, getZmm_setZmm_eq,
      getZmm_setZmm_ne _ .ymm1 .ymm0 _ (by decide), hk1Def]
  rw [exec_step_instr_prog (pc := 0x1F) rfl h1f] at hpost
  have h25 : execMemEqInstr (setKreg (setZmm (setZmm st .ymm0 z0) .ymm1 z1) .k1 k1Val)
      (.kmovqToR64 .r9 .k1) =
      some (setGpr64 (setKreg (setZmm (setZmm st .ymm0 z0) .ymm1 z1) .k1 k1Val) .r9 k1Val) := by
    simp only [execMemEqInstr, getKreg, setKreg, beq_self_eq_true, ↓reduceIte]
  rw [exec_step_instr_prog (pc := 0x25) rfl h25] at hpost
  have h2a : execMemEqInstr
      (setGpr64 (setKreg (setZmm (setZmm st .ymm0 z0) .ymm1 z1) .k1 k1Val) .r9 k1Val)
      (.cmp64RI .r9 (-1#64)) =
      some { setGpr64 (setKreg (setZmm (setZmm st .ymm0 z0) .ymm1 z1) .k1 k1Val) .r9 k1Val with
             flags := subFlags64 k1Val (-1#64) } := by
    simp only [execMemEqInstr, getGpr64, setGpr64]
  rw [exec_step_instr_prog (pc := 0x2A) rfl h2a] at hpost
  have hk1_eq : k1Val = -1#64 := by
    rw [← hk1Def, ← hz0Def, ← hz1Def]
    have h := avx512PcmpeqbK_full_eq_neg1 st.mem 0x1000#64 0x2000#64 0
    have hspec : specBytesEqAux st.mem 0x1000#64 0x2000#64 0 64 = true := by rw [hmem]; rfl
    rw [hspec] at h
    exact beq_iff_eq.mp h
  rw [exec_step_jcc_prog (pc := 0x2E) rfl (evalCond_e_subFlags64 k1Val (-1#64))] at hpost
  rw [hk1_eq] at hpost
  simp only [beq_self_eq_true, ↓reduceIte] at hpost
  rw [exec_step_instr_prog (pc := 0x80) rfl rfl] at hpost
  rw [exec_step_instr_prog (pc := 0x83) rfl rfl] at hpost
  unfold execMemEqLoop at hpost
  rw [show findMemEqInstr tamperedBranchProgDecoded 0x85 = some ⟨0x85, 0x86, .ret⟩ from rfl] at hpost
  simp only [setGpr32, setGpr64, getGpr32, getGpr64, BitVec.xor_self, setZmm, setKreg,
    hnf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hpost
  have hrax : post.rax = BitVec.zeroExtend 64 0#32 := by rw [← hpost]
  rw [hrax]; decide

/-- Fail-closed rejection of inverted branch (`jne -> je` at `0x2E`): rejected by validator
AND mathematically refuted on a 64-byte all-zero equal buffer witness (`returns 0 ≠ 1`). -/
theorem tampered_branch_rejected :
    validateBytesEqBinary bytesEqTamperedBranch = false ∧
    let init : Avx2AbiInitState :=
      { base :=
          { rdi := 0x1000#64, rsi := 0x2000#64, rdx := 64#64, rcx := 0#64,
            rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
            rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
            rsp0 := 0x7000#64, retAddr := 0x9000#64,
            zf0 := none, sf0 := none, of0 := none, cf0 := none,
            mem0 := fun _ => 0,
            readable := [(0x1000#64, 64#64), (0x2000#64, 64#64)] } }
    specBytesEq init.base.mem0 0x1000#64 0x2000#64 64 = true ∧
    ∀ post, execMemEqAbi bytesEqTamperedBranch [] 200 init = some post → post.rax ≠ 1#64 := by
  refine ⟨rfl, rfl, ?_⟩
  intro post hpost
  unfold execMemEqAbi at hpost
  rw [decode_tampered_branch_prog] at hpost
  dsimp only at hpost
  rw [exec_step_instr_prog (pc := 0x00) rfl rfl] at hpost
  rw [exec_step_jcc_prog (pc := 0x03) rfl (taken := false) rfl] at hpost
  simp only [Bool.false_eq_true, ↓reduceIte] at hpost
  rw [exec_step_instr_prog (pc := 0x05) rfl rfl] at hpost
  rw [exec_step_instr_prog (pc := 0x08) rfl rfl] at hpost
  rw [exec_step_instr_prog (pc := 0x0B) rfl rfl] at hpost
  rw [exec_step_jcc_prog (pc := 0x0F) rfl (taken := false) rfl] at hpost
  simp only [Bool.false_eq_true, ↓reduceIte] at hpost
  exact exec_tb_from_11 _ post rfl rfl rfl rfl rfl rfl hpost

private theorem exec_oob_from_58 (st : Avx2State)
    (hrdi : st.rdi = 0x1000#64) (hrsi : st.rsi = 0x2000#64) (hr8 : st.r8 = 0#64)
    (hk2 : st.kregs .k2 = (-1#64 : BitVec 64) >>> ((64#64 - (17#64 - 0#64)) &&& 63#64).toNat)
    (hread : st.readable ++ st.writable = [(0x1000#64, 17#64), (0x2000#64, 16#64)]) :
    execMemEqLoop 186 bytesEqProgDecoded 0x58 0x9000#64 st = none := by
  generalize hk2Def : ((-1#64 : BitVec 64) >>> ((64#64 - (17#64 - 0#64)) &&& 63#64).toNat) = k2Val at hk2
  have ha_ok : allMaskedLanesReadable (0x1000#64 + 0#64) k2Val (st.readable ++ st.writable) = true := by
    rw [hread, ← hk2Def]; decide
  have hb_bad : allMaskedLanesReadable (0x2000#64 + 0#64) k2Val (st.readable ++ st.writable) = false := by
    rw [hread, ← hk2Def]; decide
  generalize hz0Def : readU512Masked st.mem (0x1000#64 + 0#64) k2Val true (getZmm st .ymm0) = z0
  have h58 : execMemEqInstr st
      (.evexVmovdqu8Load .ymm0 ⟨some .rdi, some .r8, 1, 0#64⟩ (some .k2) true) =
      some (setZmm st .ymm0 z0) := by
    simp only [execMemEqInstr, evalAvx2Addr_base_idx, getGpr64, getKreg, hrdi, hr8, hk2, ha_ok, ↓reduceIte, hz0Def]
  rw [exec_step_instr find_me_58 h58]
  have h5f : execMemEqInstr (setZmm st .ymm0 z0)
      (.evexVmovdqu8Load .ymm1 ⟨some .rsi, some .r8, 1, 0#64⟩ (some .k2) true) =
      some { setZmm st .ymm0 z0 with fault := true } := by
    simp only [execMemEqInstr, evalAvx2Addr_base_idx, getGpr64, getKreg]
    have h1' : (setZmm st .ymm0 z0).rsi = 0x2000#64 := hrsi
    have h2' : (setZmm st .ymm0 z0).r8 = 0#64 := hr8
    have h3' : (setZmm st .ymm0 z0).kregs .k2 = k2Val := hk2
    have h4' : (setZmm st .ymm0 z0).readable = st.readable := rfl
    have h5' : (setZmm st .ymm0 z0).writable = st.writable := rfl
    rw [h1', h2', h3', h4', h5', hb_bad]
    simp only [Bool.false_eq_true, ↓reduceIte]
  rw [exec_step_instr find_me_5f h5f]
  exact execMemEqLoop_fault_none _ _ _ _ _ rfl

/-- Fail-closed OOB-read fault rejection: if buffer `b` is 1 byte shorter than `n = 17`
(`readable = [(a, 17), (b, 16)]`), the fault-suppressing masked tail load triggers `fault = true`
and `execMemEqAbi` returns `none`! -/
theorem oob_tail_read_faults :
    let init : Avx2AbiInitState :=
      { base :=
          { rdi := 0x1000#64, rsi := 0x2000#64, rdx := 17#64, rcx := 0#64,
            rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
            rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
            rsp0 := 0x7000#64, retAddr := 0x9000#64,
            zf0 := none, sf0 := none, of0 := none, cf0 := none,
            mem0 := fun _ => 0,
            readable := [(0x1000#64, 17#64), (0x2000#64, 16#64)] } }
    execMemEqAbi bytesEqAvx512Bytes [] 200 init = none := by
  dsimp only
  unfold execMemEqAbi
  rw [decodeMemEqProgram_bytesEqAvx512Bytes]
  dsimp only
  rw [exec_step_instr find_me_00 rfl]
  rw [exec_step_jcc find_me_03 (taken := false) rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [exec_step_instr find_me_05 rfl]
  rw [exec_step_instr find_me_08 rfl]
  rw [exec_step_instr find_me_0b rfl]
  rw [exec_step_jcc find_me_0f (taken := true) rfl]
  simp only [↓reduceIte]
  rw [exec_step_instr find_me_39 rfl]
  rw [exec_step_instr find_me_3c rfl]
  rw [exec_step_jcc find_me_3f (taken := false) rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [exec_step_instr find_me_41 rfl]
  rw [exec_step_instr find_me_48 rfl]
  rw [exec_step_instr find_me_4d rfl]
  rw [exec_step_instr find_me_50 rfl]
  rw [exec_step_instr find_me_53 rfl]
  exact exec_oob_from_58 _ rfl rfl rfl (by simp [setKreg, setGpr64, setGpr32, getGpr64, initAvx2StateFromAbi]) rfl

end X86_64MemEqSem
