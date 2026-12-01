import NobleMemSem
import X86_64MemSem
import X86_64LoopInv

/-!
# Formal Pure-Kernel Proof of Load-Bearing Noble-to-x86_64 64-Bit FNV-1a Hasher (`GPU-HW-55A`)

Pure Lean 4.35 kernel semantics, Noble `.nssa` FNV-1a recognizer (`extractFnv1aProg`),
factored byte-level x86_64 decoder & frame-checked semantics (`decodeFnv1aProgram`,
`execFnv1aAbi`), and unbounded `∀ n < 2^62` formal binary translation validation (BTV) proof
for `fnv1a_hash_u8` (47-byte standalone PIC x86_64 machine code compiled from real Noble
`.nssa` source):

```noble
fn fnv1a_hash_u8(buf.u8 %input, %n: i64) -> i64 {
  %h_fin = iterate %n (%i, %h = 0xcbf29ce484222325) {
    %b = buf.load.u8 %input, %i
    %x = i64.xor %h, %b
    %m = i64.mul %x, 0x100000001b3
    yield %m
  }
  ret %h_fin
}
```

System V AMD64 C ABI contract (bit-for-bit identical to `unikernel_resp.rs::kv_fnv1a_64`):
```c
uint64_t noble_fnv1a_hash_u8(const uint8_t *input, int64_t n);
// %rdi = input : readable span [input, input + n)
// %rsi = n     : 0 <= n < 2^62
// returns %rax : 64-bit FNV-1a hash (offset = 0xcbf29ce484222325, prime = 0x100000001b3)
```

Properties proved with **ZERO `sorryAx`**, **ZERO native axioms**
(`["propext", "Classical.choice", "Quot.sound"]` or subset strictly), and independently
re-checked by `nanoda_bin` (on default 8 MB stack) and `leanchecker-paranoid --fresh`:
1. Direct refinement against the exact `pcc_mem.rs`-parsed `NobleMemSem.MemProgram`
   (`fnv1aNobleProg` and `fnv1aNobleSliceProg`), generalized over ANY `(offsetBasis, prime)`
   recognized purely in-kernel by `extractFnv1aProg`.
2. Explicit linear-fuel termination (`fnv1aLinearFuel n = 8 + 6 * n`) with zero faults/traps
   and zero out-of-bounds reads (strictly authorized on `[rdi, rdi + n)`, zero reads when `n = 0`).
3. Exact return value: `post.rax` equals the unbounded `NobleMemSem` evaluation of `fnv1aNobleProg`
   (and equals `fnv1aFold init.mem0 init.rdi 0xcbf29ce484222325#64 0x100000001b3#64 n.toNat`).
4. Pure read-only memory invariance: `post.mem = init.mem0` (`writable = []`, `memFramePreserved`).
5. Strict preservation of all 6 callee-saved GPRs (`rbx, rbp, r12..r15`), `rsp = rsp0 + 8`,
   and `retPc = retAddr`, with zero stack allocations and zero `.rodata` RIP-relative refs.
6. Fail-closed negative theorems: 1-bit prime tamper (`0x100000001b3 ^ 1`), 1-bit offset-basis
   tamper (`0xcbf29ce484222325 ^ 1`), truncated binary, and unauthorized OOB read are all rejected
   and mathematically refuted.
-/

namespace X86_64Fnv1aSem

open NobleMemSem X86_64MemSem X86_64LoopInv

/-! ## 1. Pure Functional 64-Bit FNV-1a Specification -/

/-- Standard 64-bit FNV-1a offset basis (`0xcbf29ce484222325 = 14695981039346656037`). -/
def fnv1aOffsetBasis : BitVec 64 := 0xcbf29ce484222325#64

/-- Standard 64-bit FNV-1a prime (`0x00000100000001b3 = 1099511628211`). -/
def fnv1aPrime : BitVec 64 := 0x00000100000001b3#64

/-- Parameter bundle for a 64-bit FNV-1a kernel. -/
structure Fnv1aParams where
  offsetBasis : BitVec 64
  prime       : BitVec 64
  deriving DecidableEq, Repr

/-- Canonical 64-bit FNV-1a parameters matching `unikernel_resp.rs::kv_fnv1a_64`. -/
def fnv1aStdParams : Fnv1aParams :=
  { offsetBasis := fnv1aOffsetBasis, prime := fnv1aPrime }

/-- Single-byte FNV-1a mixing step: `(h XOR zeroExtend64(byte)) * prime` (mod 2^64). -/
@[simp] def fnv1aStep (prime : BitVec 64) (h : BitVec 64) (byte : UInt8) : BitVec 64 :=
  (h ^^^ BitVec.zeroExtend 64 byte.toBitVec) * prime

/-- Pure functional FNV-1a fold over `k` bytes starting at `base` in `mem`. -/
@[simp] def fnv1aFold (mem : Mem) (base offsetBasis prime : BitVec 64) : Nat → BitVec 64
  | 0 => offsetBasis
  | k + 1 => fnv1aStep prime (fnv1aFold mem base offsetBasis prime k) (mem (base + BitVec.ofNat 64 k))

theorem fnv1aFold_zero (mem : Mem) (base offsetBasis prime : BitVec 64) :
    fnv1aFold mem base offsetBasis prime 0 = offsetBasis := rfl

theorem fnv1aFold_succ (mem : Mem) (base offsetBasis prime : BitVec 64) (k : Nat) :
    fnv1aFold mem base offsetBasis prime (k + 1) =
      (fnv1aFold mem base offsetBasis prime k ^^^ readU8Zext64 mem (base + BitVec.ofNat 64 k)) * prime := rfl

/-! ## 2. Real Noble `.nssa` Source AST & Parameterized Recognizer (`extractFnv1aProg`) -/

/-- Exact `NobleMemSem.MemProgram` produced by `pcc_mem.rs::parse_pcc_mem_ssa_function`
for the real Noble `.nssa` source:
```noble
fn fnv1a_hash_u8(buf.u8 %input, %n: i64) -> i64 {
  %h_fin = iterate %n (%i, %h = 0xcbf29ce484222325) {
    %b = buf.load.u8 %input, %i
    %x = i64.xor %h, %b
    %m = i64.mul %x, 0x100000001b3
    yield %m
  }
  ret %h_fin
}
```
Parameter IDs: `0 = %input` (`%rdi`), `1 = %n` (`%rsi`).
SSA IDs: `2 = %h_fin`, `3 = %i`, `4 = %h`, `5 = %b`, `6 = %x`, `7 = %m`. -/
def fnv1aNobleProg : MemProgram :=
  { stmts := [
      .forLoop 3 (.var 1) [(4, .imm fnv1aOffsetBasis)] [
        .bufLoadU8 5 (.var 0) (.var 3),
        .bin 6 .xor (.var 4) (.var 5),
        .bin 7 .mul (.var 6) (.imm fnv1aPrime)
      ] [.var 7] [2] 0
    ],
    ret := .var 2 }

/-- Exact `NobleMemSem.MemProgram` produced by `pcc_mem.rs::parse_pcc_mem_ssa_function`
for the bounds-checked `slice.view.u8` + `slice.load.u8` Noble `.nssa` variant:
```noble
fn fnv1a_hash_u8_slice(buf.u8 %input, %n: i64) -> i64 {
  %in_s = slice.view.u8 %input, 0, %n
  %h_fin = iterate %n (%i, %h = 0xcbf29ce484222325) {
    %b = slice.load.u8 %in_s, %i
    %x = i64.xor %h, %b
    %m = i64.mul %x, 0x100000001b3
    yield %m
  }
  ret %h_fin
}
``` -/
def fnv1aNobleSliceProg : MemProgram :=
  { stmts := [
      .forLoop 3 (.var 1) [(4, .imm fnv1aOffsetBasis)] [
        .sliceLoadU8 5 (.var 0) (.var 1) (.var 3),
        .bin 6 .xor (.var 4) (.var 5),
        .bin 7 .mul (.var 6) (.imm fnv1aPrime)
      ] [.var 7] [2] 0
    ],
    ret := .var 2 }

/-- Match a single byte load `buf.load.u8 %0, %iterVar` or `slice.load.u8 (%0, %1), %iterVar`. -/
private def matchFnv1aLoad (iterVar : Nat) : MemStmt → Option Nat
  | .bufLoadU8 bId (.var 0) (.var iId) =>
      if iId == iterVar then some bId else none
  | .sliceLoadU8 bId (.var 0) (.var 1) (.var iId) =>
      if iId == iterVar then some bId else none
  | _ => none

/-- Match commutative XOR `dst = acc XOR b` or `dst = b XOR acc`. -/
private def matchFnv1aXor (accId bId : Nat) : MemStmt → Option Nat
  | .bin xId .xor (.var u) (.var v) =>
      if (u == accId && v == bId) || (u == bId && v == accId) then some xId else none
  | _ => none

/-- Match commutative MUL `dst = x * prime` or `dst = prime * x`. -/
private def matchFnv1aMul (xId : Nat) : MemStmt → Option (Nat × BitVec 64)
  | .bin mId .mul (.var u) (.imm prime) =>
      if u == xId then some (mId, prime) else none
  | .bin mId .mul (.imm prime) (.var u) =>
      if u == xId then some (mId, prime) else none
  | _ => none

/-- Pure-kernel recognizer extracting `(offsetBasis, prime)` from any `NobleMemSem.MemProgram`
implementing a 64-bit FNV-1a byte-buffer hash loop `(buf.u8 %0, %1: i64) -> i64`.
Accepts both `buf.load.u8` and `slice.load.u8`, arbitrary distinct SSA variable IDs,
and either operand order on commutative `xor`/`mul`. Fails closed (`none`) otherwise. -/
def extractFnv1aProg (prog : MemProgram) : Option (BitVec 64 × BitVec 64) :=
  match prog.stmts, prog.ret with
  | [.forLoop iterVar (.var 1) [(accId, .imm offsetBasis)] [sLoad, sXor, sMul] [.var yId] [finId] _],
    .var retId =>
      if retId == finId then
        if iterVar == 0 || iterVar == 1 || accId == 0 || accId == 1 || iterVar == accId then none
        else
          match matchFnv1aLoad iterVar sLoad with
          | none => none
          | some bId =>
              if bId == accId then none
              else
                match matchFnv1aXor accId bId sXor with
                | none => none
                | some xId =>
                    match matchFnv1aMul xId sMul with
                    | none => none
                    | some (mId, prime) =>
                        if yId == mId then some (offsetBasis, prime) else none
      else none
  | _, _ => none

theorem extractFnv1aProg_fnv1aNobleProg :
    extractFnv1aProg fnv1aNobleProg = some (fnv1aOffsetBasis, fnv1aPrime) := rfl

theorem extractFnv1aProg_fnv1aNobleSliceProg :
    extractFnv1aProg fnv1aNobleSliceProg = some (fnv1aOffsetBasis, fnv1aPrime) := rfl

private theorem lookupMemEnv_cons_eq (k : Nat) (v : BitVec 64) (env : MemEnv) :
    lookupMemEnv ((k, v) :: env) k = v := by
  simp [lookupMemEnv]

private theorem lookupMemEnv_cons_ne {k id : Nat} (hne : k ≠ id) (v : BitVec 64) (env : MemEnv) :
    lookupMemEnv ((k, v) :: env) id = lookupMemEnv env id := by
  have hb : Nat.beq k id = false := by
    cases h : Nat.beq k id
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) hne
  simp [lookupMemEnv, hb]

private theorem sliceIdxInBounds_of_lt {i : Nat} {n : BitVec 64}
    (hi : i < n.toNat) (hn : n.toNat < 2 ^ 62) :
    sliceIdxInBounds (BitVec.ofNat 64 i) n = true := by
  simp only [sliceIdxInBounds, Bool.and_eq_true, BitVec.sle, BitVec.slt, decide_eq_true_iff]
  have h0 : (0#64 : BitVec 64).toInt = 0 := rfl
  have hiInt : (BitVec.ofNat 64 i).toInt = (i : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat]
    have hmod : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    split <;> omega
  have hnInt : n.toInt = (n.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  omega

private theorem matchFnv1aLoad_eval {iterVar bId : Nat} {sLoad : MemStmt}
    (hLoad : matchFnv1aLoad iterVar sLoad = some bId)
    (outerEnv : MemEnv) (input n h : BitVec 64) (mem0 : Mem) (accId k : Nat)
    (h0 : lookupMemEnv outerEnv 0 = input) (h1 : lookupMemEnv outerEnv 1 = n)
    (hi0 : iterVar ≠ 0) (hi1 : iterVar ≠ 1) (ha0 : accId ≠ 0) (ha1 : accId ≠ 1)
    (hk : k < n.toNat) (hn : n.toNat < 2 ^ 62) :
    let bodyEnv : MemEnv := (iterVar, BitVec.ofNat 64 k) :: (accId, h) :: outerEnv
    evalMemStmt { env := bodyEnv, mem := mem0 } sLoad =
      { env := (bId, readU8Zext64 mem0 (input + BitVec.ofNat 64 k)) :: bodyEnv, mem := mem0 } := by
  intro bodyEnv
  cases sLoad with
  | bufLoadU8 d baseOp idxOp =>
      cases baseOp with
      | imm _ => simp [matchFnv1aLoad] at hLoad
      | var b0 =>
          cases b0 with
          | succ _ => simp [matchFnv1aLoad] at hLoad
          | zero =>
              cases idxOp with
              | imm _ => simp [matchFnv1aLoad] at hLoad
              | var i0 =>
                  simp only [matchFnv1aLoad] at hLoad
                  split at hLoad
                  · rename_i hi0eq
                    have hi0' : i0 = iterVar := beq_iff_eq.mp hi0eq
                    injection hLoad with hd; subst hd; subst hi0'
                    simp only [evalMemStmt, evalMemOperand, bodyEnv,
                      lookupMemEnv_cons_ne hi0, lookupMemEnv_cons_ne ha0,
                      lookupMemEnv_cons_eq, h0]
                  · cases hLoad
  | sliceLoadU8 d baseOp lenOp idxOp =>
      cases baseOp with
      | imm _ => simp [matchFnv1aLoad] at hLoad
      | var b0 =>
          cases b0 with
          | succ _ => simp [matchFnv1aLoad] at hLoad
          | zero =>
              cases lenOp with
              | imm _ => simp [matchFnv1aLoad] at hLoad
              | var l0 =>
                  cases l0 with
                  | zero => simp [matchFnv1aLoad] at hLoad
                  | succ l1 =>
                      cases l1 with
                      | succ _ => simp [matchFnv1aLoad] at hLoad
                      | zero =>
                          cases idxOp with
                          | imm _ => simp [matchFnv1aLoad] at hLoad
                          | var i0 =>
                              simp only [matchFnv1aLoad] at hLoad
                              split at hLoad
                              · rename_i hi0eq
                                have hi0' : i0 = iterVar := beq_iff_eq.mp hi0eq
                                injection hLoad with hd; subst hd; subst hi0'
                                have hinb := sliceIdxInBounds_of_lt hk hn
                                simp only [evalMemStmt, evalMemOperand, bodyEnv,
                                  lookupMemEnv_cons_ne hi0, lookupMemEnv_cons_ne ha0,
                                  lookupMemEnv_cons_ne hi1, lookupMemEnv_cons_ne ha1,
                                  lookupMemEnv_cons_eq, h0, h1, hinb, Bool.cond_true]
                              · cases hLoad
  | _ => simp [matchFnv1aLoad] at hLoad

private theorem matchFnv1aXor_eval {iterVar accId bId xId : Nat} {sXor : MemStmt}
    (hXor : matchFnv1aXor accId bId sXor = some xId)
    (outerEnv : MemEnv) (idxVal h byteVal : BitVec 64) (mem0 : Mem)
    (hia : iterVar ≠ accId) (hba : bId ≠ accId) :
    let env1 : MemEnv := (bId, byteVal) :: (iterVar, idxVal) :: (accId, h) :: outerEnv
    evalMemStmt { env := env1, mem := mem0 } sXor =
      { env := (xId, h ^^^ byteVal) :: env1, mem := mem0 } := by
  intro env1
  unfold matchFnv1aXor at hXor
  split at hXor
  · rename_i d u v
    split at hXor
    · rename_i huv
      injection hXor with hd; subst hd
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [evalMemStmt, evalMemOperand, evalMemBinOp, env1,
          lookupMemEnv_cons_eq, lookupMemEnv_cons_ne hba, lookupMemEnv_cons_ne hia]
      · simp only [evalMemStmt, evalMemOperand, evalMemBinOp, env1,
          lookupMemEnv_cons_eq, lookupMemEnv_cons_ne hba, lookupMemEnv_cons_ne hia,
          BitVec.xor_comm]
    · cases hXor
  · cases hXor

private theorem matchFnv1aMul_eval {xId mId : Nat} {prime : BitVec 64} {sMul : MemStmt}
    (hMul : matchFnv1aMul xId sMul = some (mId, prime))
    (envRest : MemEnv) (xVal : BitVec 64) (mem0 : Mem) :
    let env2 : MemEnv := (xId, xVal) :: envRest
    evalMemStmt { env := env2, mem := mem0 } sMul =
      { env := (mId, xVal * prime) :: env2, mem := mem0 } := by
  intro env2
  unfold matchFnv1aMul at hMul
  split at hMul
  · rename_i d u pr'
    split at hMul
    · rename_i hu
      have hu' : u = xId := beq_iff_eq.mp hu
      injection hMul with hmp
      injection hmp with hd hpr'
      subst hd; subst hpr'; subst hu'
      simp only [evalMemStmt, evalMemOperand, evalMemBinOp, env2, lookupMemEnv_cons_eq]
    · cases hMul
  · rename_i d pr' u
    split at hMul
    · rename_i hu
      have hu' : u = xId := beq_iff_eq.mp hu
      injection hMul with hmp
      injection hmp with hd hpr'
      subst hd; subst hpr'; subst hu'
      simp only [evalMemStmt, evalMemOperand, evalMemBinOp, env2,
        lookupMemEnv_cons_eq, BitVec.mul_comm]
    · cases hMul
  · cases hMul

/-- Pure-kernel soundness of `extractFnv1aProg`: for EVERY `MemProgram` accepted by
`extractFnv1aProg` with `(offsetBasis, prime)`, EVERY `n < 2^62`, EVERY initial memory `mem0`,
and EVERY argument list `[input, n, ...]`, the unbounded `NobleMemSem` evaluation returns
exact `fnv1aFold mem0 input offsetBasis prime n.toNat` and leaves `mem0` untouched! -/
theorem extractFnv1aProg_sound {prog : MemProgram} {offsetBasis prime : BitVec 64}
    (hext : extractFnv1aProg prog = some (offsetBasis, prime))
    (input n : BitVec 64) (extraArgs : List (BitVec 64)) (mem0 : Mem)
    (hn : n.toNat < 2 ^ 62) :
    let res := evalMemProgramUnbounded prog (input :: n :: extraArgs) mem0
    res.retVal = fnv1aFold mem0 input offsetBasis prime n.toNat ∧ res.mem = mem0 := by
  unfold extractFnv1aProg at hext
  split at hext
  · rename_i iterVar accId ob sLoad sXor sMul yId finId maxUnroll retId hstmts hretOp
    split at hext
    · rename_i hretEq
      have hret : retId = finId := beq_iff_eq.mp hretEq
      split at hext
      · cases hext
      rename_i hdistinct
      have hi0 : iterVar ≠ 0 := fun h => by subst h; simp at hdistinct
      have hi1 : iterVar ≠ 1 := fun h => by subst h; simp at hdistinct
      have ha0 : accId ≠ 0 := fun h => by subst h; simp at hdistinct
      have ha1 : accId ≠ 1 := fun h => by subst h; simp at hdistinct
      have hia : iterVar ≠ accId := fun h => by subst h; simp at hdistinct
      cases hLoad : matchFnv1aLoad iterVar sLoad with
      | none => rw [hLoad] at hext; cases hext
      | some bId =>
          rw [hLoad] at hext
          dsimp only at hext
          split at hext
          · cases hext
          rename_i hba_ne
          have hba : bId ≠ accId := fun h => by subst h; simp at hba_ne
          cases hXor : matchFnv1aXor accId bId sXor with
          | none => rw [hXor] at hext; cases hext
          | some xId =>
              rw [hXor] at hext
              dsimp only at hext
              cases hMul : matchFnv1aMul xId sMul with
              | none => rw [hMul] at hext; cases hext
              | some mp =>
                  rcases mp with ⟨mId, pr⟩
                  rw [hMul] at hext
                  dsimp only at hext
                  split at hext
                  · rename_i hym
                    have hy : yId = mId := beq_iff_eq.mp hym
                    injection hext with hpair
                    injection hpair with hob hpr
                    subst ob; subst pr; subst retId; subst yId
                    let outerEnv := initMemEnv (input :: n :: extraArgs)
                    have h0 : lookupMemEnv outerEnv 0 = input := rfl
                    have h1 : lookupMemEnv outerEnv 1 = n := rfl
                    let stepFn := evalLoopBodyStep outerEnv iterVar [accId] [sLoad, sXor, sMul] [.var mId]
                    have hStep : ∀ (k : Nat) (h : BitVec 64), k < n.toNat →
                        stepFn (BitVec.ofNat 64 k) ([h], mem0) =
                          ([fnv1aStep prime h (mem0 (input + BitVec.ofNat 64 k))], mem0) := by
                      intro k h hk
                      have hL := matchFnv1aLoad_eval hLoad outerEnv input n h mem0 accId k h0 h1
                        hi0 hi1 ha0 ha1 hk hn
                      have hX := matchFnv1aXor_eval hXor outerEnv (BitVec.ofNat 64 k) h
                        (readU8Zext64 mem0 (input + BitVec.ofNat 64 k)) mem0 hia hba
                      have hM := matchFnv1aMul_eval hMul
                        ((bId, readU8Zext64 mem0 (input + BitVec.ofNat 64 k)) ::
                         (iterVar, BitVec.ofNat 64 k) :: (accId, h) :: outerEnv)
                        (h ^^^ readU8Zext64 mem0 (input + BitVec.ofNat 64 k)) mem0
                      dsimp only at hL hX hM
                      simp only [stepFn, evalLoopBodyStep, bindMany, evalMemStmts]
                      rw [hL, hX, hM]
                      simp only [evalOperands, evalMemOperand, lookupMemEnv_cons_eq, fnv1aStep, readU8Zext64]
                    have hIter : ∀ k ≤ n.toNat,
                        evalIterN stepFn k ([offsetBasis], mem0) =
                          ([fnv1aFold mem0 input offsetBasis prime k], mem0) := by
                      intro k hk
                      induction k with
                      | zero => rfl
                      | succ j ih =>
                          simp only [evalIterN]
                          rw [ih (by omega), hStep j _ (by omega)]
                          rfl
                    have htrip : (if BitVec.slt 0#64 n then n.toNat else 0) = n.toNat := by
                      by_cases h0n : n.toNat = 0
                      · simp [h0n]
                      · have hslt : BitVec.slt 0#64 n = true :=
                          bv64_slt_zero_of_pos n (Nat.pos_of_ne_zero h0n) hn
                        simp [hslt]
                    have hFinal := hIter n.toNat (Nat.le_refl _)
                    dsimp only
                    simp only [evalMemProgramUnbounded, hstmts, hretOp, evalMemStmtsUnbounded,
                      evalMemStmtUnbounded, evalMemOperand, List.map]
                    change lookupMemEnv (bindMany outerEnv [finId]
                      (evalIterN stepFn (if BitVec.slt 0#64 (lookupMemEnv outerEnv 1) then
                        (lookupMemEnv outerEnv 1).toNat else 0) ([offsetBasis], mem0)).1) finId =
                        fnv1aFold mem0 input offsetBasis prime n.toNat ∧
                      (evalIterN stepFn (if BitVec.slt 0#64 (lookupMemEnv outerEnv 1) then
                        (lookupMemEnv outerEnv 1).toNat else 0) ([offsetBasis], mem0)).2 = mem0
                    rw [h1, htrip, hFinal]
                    simp [bindMany]
                  · cases hext
    · cases hext
  · cases hext

/-! ## 3. Compact Byte-Level x86_64 Instruction Set, Decoder & Frame-Checked Semantics -/

/-- Decoded x86_64 instruction set for pure-read-only 64-bit FNV-1a machine code. -/
inductive Fnv1aInstr where
  | mov64RI  (dst : Reg) (imm : BitVec 64)
  | test64RR (lhs rhs : Reg)
  | jcc      (cc : CondCode) (targetPc : Nat)
  | xor32RR  (dst src : Reg)
  | xor64RR  (dst src : Reg)
  | loadZx8  (dst : Reg) (ea : MemAddr)
  | imul64RR (dst src : Reg)
  | inc64R   (dst : Reg)
  | cmp64RR  (lhs rhs : Reg)
  | ret
  deriving DecidableEq, Repr

structure DecodedFnv1aInstr where
  offset : Nat
  nextPc : Nat
  instr  : Fnv1aInstr
  deriving DecidableEq, Repr

/-- Decode a single x86_64 instruction at byte offset `pc` within a `totalLen`-byte buffer.
Strictly fail-closed (`none`) on unknown opcodes, truncated operands, RIP-relative addressing,
or out-of-range branch targets. -/
def decodeFnv1aInstrAt (pc totalLen : Nat) (bs : List UInt8) :
    Option (DecodedFnv1aInstr × List UInt8) :=
  match bs with
  | [] => none
  | b0 :: rest0 =>
      let b0n := b0.toNat
      if b0n == 0xC3 then
        some (⟨pc, pc + 1, .ret⟩, rest0)
      else if b0n / 16 == 7 then
        match condCodeOfNat (b0n - 0x70), rest0 with
        | some cc, relB :: rest1 =>
            match addRel8 (pc + 2) relB.toNat totalLen with
            | some tgt => some (⟨pc, pc + 2, .jcc cc tgt⟩, rest1)
            | none => none
        | _, _ => none
      else
        let isRex := b0n / 16 == 4
        let rexW  := isRex && ((b0n / 8) % 2 == 1)
        let rexR  := isRex && ((b0n / 4) % 2 == 1)
        let rexX  := isRex && ((b0n / 2) % 2 == 1)
        let rexB  := isRex && (b0n % 2 == 1)
        let pfxLen := if isRex then 1 else 0
        let body := if isRex then rest0 else b0 :: rest0
        let mkReg (rb : Bool) (c3 : Nat) : Reg := regOfNat ((if rb then 8 else 0) + c3)
        match body with
        | opB :: afterOp =>
            let op := opB.toNat
            if op / 8 == 23 then
              if !rexW then none
              else
                match readU64Imm afterOp with
                | some (u64, r) =>
                    some (⟨pc, pc + pfxLen + 9, .mov64RI (mkReg rexB (op - 0xB8)) (BitVec.ofNat 64 u64)⟩, r)
                | none => none
            else if op == 0x85 then
              if !rexW then none
              else
                match decodeModRM rexX rexB afterOp with
                | some (reg3, .inl rm3, m, r) =>
                    some (⟨pc, pc + pfxLen + 1 + m, .test64RR (mkReg rexB rm3) (mkReg rexR reg3)⟩, r)
                | _ => none
            else if op == 0x31 then
              match decodeModRM rexX rexB afterOp with
              | some (reg3, .inl rm3, m, r) =>
                  let dst := mkReg rexB rm3
                  let src := mkReg rexR reg3
                  let ins := if rexW then .xor64RR dst src else .xor32RR dst src
                  some (⟨pc, pc + pfxLen + 1 + m, ins⟩, r)
              | _ => none
            else if op == 0x39 then
              if !rexW then none
              else
                match decodeModRM rexX rexB afterOp with
                | some (reg3, .inl rm3, m, r) =>
                    some (⟨pc, pc + pfxLen + 1 + m, .cmp64RR (mkReg rexB rm3) (mkReg rexR reg3)⟩, r)
                | _ => none
            else if op == 0xFF then
              if !rexW then none
              else
                match decodeModRM rexX rexB afterOp with
                | some (0, .inl rm3, m, r) =>
                    some (⟨pc, pc + pfxLen + 1 + m, .inc64R (mkReg rexB rm3)⟩, r)
                | _ => none
            else if op == 0x0F then
              match afterOp with
              | 0xAF :: afterOp2 =>
                  if !rexW then none
                  else
                    match decodeModRM rexX rexB afterOp2 with
                    | some (reg3, .inl rm3, m, r) =>
                        some (⟨pc, pc + pfxLen + 2 + m, .imul64RR (mkReg rexR reg3) (mkReg rexB rm3)⟩, r)
                    | _ => none
              | 0xB6 :: afterOp2 =>
                  match decodeModRM rexX rexB afterOp2 with
                  | some (reg3, .inr ea, m, r) =>
                      some (⟨pc, pc + pfxLen + 2 + m, .loadZx8 (mkReg rexR reg3) ea⟩, r)
                  | _ => none
              | _ => none
            else none
        | [] => none

/-- Fuel-based total program decoder over raw x86_64 machine bytes. -/
def decodeFnv1aLoop : Nat → Nat → Nat → List UInt8 → Option (List DecodedFnv1aInstr)
  | _, _, _, [] => some []
  | 0, _, _, _ :: _ => none
  | f + 1, pc, totalLen, b :: bs =>
      match decodeFnv1aInstrAt pc totalLen (b :: bs) with
      | none => none
      | some (di, rest) =>
          match decodeFnv1aLoop f di.nextPc totalLen rest with
          | none => none
          | some tail => some (di :: tail)

/-- Decode an entire x86_64 machine-byte stream into decoded instructions (fail-closed). -/
def decodeFnv1aProgram (bytes : List UInt8) : Option (List DecodedFnv1aInstr) :=
  decodeFnv1aLoop bytes.length 0 bytes.length bytes

/-- Look up decoded instruction at `pc`. -/
@[simp] def findFnv1aInstr : List DecodedFnv1aInstr → Nat → Option DecodedFnv1aInstr
  | [], _ => none
  | d :: rest, pc => if d.offset == pc then some d else findFnv1aInstr rest pc

/-- Execute one non-branch, non-ret instruction on `X86_64MemSem.MemState` with strict
Intel SDM flag semantics and fail-closed read-authorization checks. -/
@[simp] def execFnv1aInstr (st : MemState) : Fnv1aInstr → Option MemState
  | .mov64RI dst imm =>
      some (setReg64 st dst imm)
  | .test64RR lhs rhs =>
      some { st with flags := logicFlags (getReg64 st lhs &&& getReg64 st rhs) }
  | .xor32RR dst src =>
      let r := getReg32 st dst ^^^ getReg32 st src
      some { setReg32 st dst r with flags := logicFlags r }
  | .xor64RR dst src =>
      let r := getReg64 st dst ^^^ getReg64 st src
      some { setReg64 st dst r with flags := logicFlags r }
  | .loadZx8 dst ea =>
      let (v, st1) := readMem8Checked st (evalMemAddr st ea)
      some (setReg64 st1 dst (BitVec.zeroExtend 64 v))
  | .imul64RR dst src =>
      let a := getReg64 st dst
      let b := getReg64 st src
      let r := a * b
      let ov := BitVec.signExtend 128 a * BitVec.signExtend 128 b != BitVec.signExtend 128 r
      some { setReg64 st dst r with
        flags := { zf := none, sf := none, of := some ov, cf := some ov } }
  | .inc64R dst =>
      let a := getReg64 st dst
      let fl := addFlags a 1#64
      some { setReg64 st dst (a + 1#64) with flags := { fl with cf := st.flags.cf } }
  | .cmp64RR lhs rhs =>
      some { st with flags := subFlags (getReg64 st lhs) (getReg64 st rhs) }
  | .jcc _ _ => none
  | .ret => none

/-- Fuel-bounded execution loop over decoded instructions (strictly fail-closed on fault,
unbalanced stack, poison flag read, invalid PC, or fuel exhaustion). -/
def execFnv1aLoop : Nat → List DecodedFnv1aInstr → Nat → BitVec 64 → MemState →
    Option MemAbiPostState
  | 0, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, st =>
      match findFnv1aInstr prog pc with
      | none => none
      | some d =>
          match d.instr with
          | .ret =>
              if !st.rspDirty && st.stack.isEmpty && st.stackAlloc == 0 && !st.fault then
                some {
                  rax := st.rax, rbx := st.rbx, rbp := st.rbp,
                  r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                  rsp := st.rsp + 8#64, retPc := retAddr,
                  flags := st.flags, mem := st.mem
                }
              else none
          | .jcc cc targetPc =>
              match evalCond cc st.flags with
              | none => none
              | some taken =>
                  execFnv1aLoop fuel prog (if taken then targetPc else d.nextPc) retAddr st
          | ins =>
              match execFnv1aInstr st ins with
              | none => none
              | some st' => execFnv1aLoop fuel prog d.nextPc retAddr st'

/-- Top-level fail-closed System V AMD64 execution semantics for `fnv1a_hash_u8` machine bytes. -/
def execFnv1aAbi (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  match decodeFnv1aProgram bytes with
  | none => none
  | some prog => execFnv1aLoop fuel prog 0 init.retAddr (initMemStateFromAbi writable init)

private theorem setReg64_mem (st : MemState) (r : Reg) (v : BitVec 64) :
    (setReg64 st r v).mem = st.mem := by
  cases r <;> rfl

theorem execFnv1aInstr_mem_unchanged {st st' : MemState} {ins : Fnv1aInstr}
    (h : execFnv1aInstr st ins = some st') :
    st'.mem = st.mem := by
  cases ins with
  | mov64RI dst _ | xor64RR dst _ | imul64RR dst _ | inc64R dst =>
      simp only [execFnv1aInstr, Option.some.injEq] at h; subst h
      exact setReg64_mem st dst _
  | xor32RR dst _ =>
      simp only [execFnv1aInstr, Option.some.injEq] at h; subst h
      exact setReg64_mem st dst _
  | loadZx8 dst ea =>
      simp only [execFnv1aInstr, Option.some.injEq] at h; subst h
      rw [setReg64_mem]
      unfold readMem8Checked
      cases st.stackAlloc <;> rfl
  | test64RR _ _ | cmp64RR _ _ =>
      simp only [execFnv1aInstr, Option.some.injEq] at h; subst h; rfl
  | jcc _ _ | ret => simp [execFnv1aInstr] at h

/-- Universal read-only memory invariance: EVERY successful execution of `execFnv1aLoop`
leaves caller memory `st.mem` completely untouched! -/
theorem execFnv1aLoop_mem_unchanged {fuel : Nat} {prog : List DecodedFnv1aInstr}
    {pc : Nat} {retAddr : BitVec 64} {st : MemState} {post : MemAbiPostState}
    (h : execFnv1aLoop fuel prog pc retAddr st = some post) :
    post.mem = st.mem := by
  induction fuel generalizing pc st with
  | zero => simp [execFnv1aLoop] at h
  | succ f ih =>
      simp only [execFnv1aLoop] at h
      cases hf : findFnv1aInstr prog pc with
      | none => rw [hf] at h; cases h
      | some d =>
          rw [hf] at h; dsimp only at h
          cases hins : d.instr with
          | ret =>
              rw [hins] at h; dsimp only at h
              split at h
              · injection h with h'; subst h'; rfl
              · cases h
          | jcc cc tgt =>
              rw [hins] at h; dsimp only at h
              cases hc : evalCond cc st.flags with
              | none => rw [hc] at h; cases h
              | some b => rw [hc] at h; dsimp only at h; exact ih h
          | mov64RI _ _ | test64RR _ _ | xor32RR _ _ | xor64RR _ _
          | loadZx8 _ _ | imul64RR _ _ | inc64R _ | cmp64RR _ _ =>
              simp only [hins] at h
              split at h
              · cases h
              · rename_i st' hs
                rw [ih h, execFnv1aInstr_mem_unchanged hs]

theorem execFnv1aAbi_mem_unchanged {bytes : List UInt8} {writable : List MemRange}
    {fuel : Nat} {init : MemAbiInitState} {post : MemAbiPostState}
    (h : execFnv1aAbi bytes writable fuel init = some post) :
    post.mem = init.mem0 := by
  unfold execFnv1aAbi at h
  cases hd : decodeFnv1aProgram bytes with
  | none => simp only [hd] at h; cases h
  | some prog =>
      simp only [hd] at h
      exact execFnv1aLoop_mem_unchanged h

theorem execFnv1aLoop_fuel_mono {f1 f2 : Nat} {prog : List DecodedFnv1aInstr}
    {pc : Nat} {retAddr : BitVec 64} {st : MemState} {post : MemAbiPostState}
    (hle : f1 ≤ f2) (h : execFnv1aLoop f1 prog pc retAddr st = some post) :
    execFnv1aLoop f2 prog pc retAddr st = some post := by
  induction f1 generalizing f2 pc st with
  | zero => simp [execFnv1aLoop] at h
  | succ k ih =>
      cases f2 with
      | zero => omega
      | succ k2 =>
          simp only [execFnv1aLoop] at h ⊢
          cases hf : findFnv1aInstr prog pc with
          | none => simp only [hf] at h; cases h
          | some d =>
              simp only [hf] at h ⊢
              cases hins : d.instr with
              | ret => simp only [hins] at h ⊢; exact h
              | jcc cc tgt =>
                  simp only [hins] at h ⊢
                  cases hc : evalCond cc st.flags with
                  | none => simp only [hc] at h; cases h
                  | some b => simp only [hc] at h ⊢; exact ih (by omega) h
              | mov64RI _ _ | test64RR _ _ | xor32RR _ _ | xor64RR _ _
              | loadZx8 _ _ | imul64RR _ _ | inc64R _ | cmp64RR _ _ =>
                  simp only [hins] at h ⊢
                  cases hs : execFnv1aInstr st _ with
                  | none => simp only [hs] at h; cases h
                  | some st' => simp only [hs] at h ⊢; exact ih (by omega) h

theorem execFnv1aAbi_fuel_mono {bytes : List UInt8} {writable : List MemRange}
    {f1 f2 : Nat} {init : MemAbiInitState} {post : MemAbiPostState}
    (hle : f1 ≤ f2) (h : execFnv1aAbi bytes writable f1 init = some post) :
    execFnv1aAbi bytes writable f2 init = some post := by
  unfold execFnv1aAbi at h ⊢
  cases hd : decodeFnv1aProgram bytes with
  | none => simp only [hd] at h; cases h
  | some prog => simp only [hd] at h ⊢; exact execFnv1aLoop_fuel_mono hle h

/-! ### Clean Single-Step Reduction Lemmas (O(1) Proof Term Size for `nanoda_bin`) -/

private theorem step_mov64RI {fuel pc nextPc : Nat} {prog : List DecodedFnv1aInstr}
    {retAddr : BitVec 64} {st : MemState} {dst : Reg} {imm : BitVec 64}
    (hf : findFnv1aInstr prog pc = some ⟨pc, nextPc, .mov64RI dst imm⟩) :
    execFnv1aLoop (fuel + 1) prog pc retAddr st =
      execFnv1aLoop fuel prog nextPc retAddr (setReg64 st dst imm) := by
  simp only [execFnv1aLoop, hf, execFnv1aInstr]

private theorem step_test64RR {fuel pc nextPc : Nat} {prog : List DecodedFnv1aInstr}
    {retAddr : BitVec 64} {st : MemState} {lhs rhs : Reg}
    (hf : findFnv1aInstr prog pc = some ⟨pc, nextPc, .test64RR lhs rhs⟩) :
    execFnv1aLoop (fuel + 1) prog pc retAddr st =
      execFnv1aLoop fuel prog nextPc retAddr
        { st with flags := logicFlags (getReg64 st lhs &&& getReg64 st rhs) } := by
  simp only [execFnv1aLoop, hf, execFnv1aInstr]

private theorem step_xor32RR {fuel pc nextPc : Nat} {prog : List DecodedFnv1aInstr}
    {retAddr : BitVec 64} {st : MemState} {dst src : Reg}
    (hf : findFnv1aInstr prog pc = some ⟨pc, nextPc, .xor32RR dst src⟩) :
    execFnv1aLoop (fuel + 1) prog pc retAddr st =
      execFnv1aLoop fuel prog nextPc retAddr
        { setReg32 st dst (getReg32 st dst ^^^ getReg32 st src) with
          flags := logicFlags (getReg32 st dst ^^^ getReg32 st src) } := by
  simp only [execFnv1aLoop, hf, execFnv1aInstr]

private theorem step_xor64RR {fuel pc nextPc : Nat} {prog : List DecodedFnv1aInstr}
    {retAddr : BitVec 64} {st : MemState} {dst src : Reg}
    (hf : findFnv1aInstr prog pc = some ⟨pc, nextPc, .xor64RR dst src⟩) :
    execFnv1aLoop (fuel + 1) prog pc retAddr st =
      execFnv1aLoop fuel prog nextPc retAddr
        { setReg64 st dst (getReg64 st dst ^^^ getReg64 st src) with
          flags := logicFlags (getReg64 st dst ^^^ getReg64 st src) } := by
  simp only [execFnv1aLoop, hf, execFnv1aInstr]

private theorem step_loadZx8 {fuel pc nextPc : Nat} {prog : List DecodedFnv1aInstr}
    {retAddr : BitVec 64} {st : MemState} {dst : Reg} {ea : MemAddr}
    (hf : findFnv1aInstr prog pc = some ⟨pc, nextPc, .loadZx8 dst ea⟩) :
    let p := readMem8Checked st (evalMemAddr st ea)
    execFnv1aLoop (fuel + 1) prog pc retAddr st =
      execFnv1aLoop fuel prog nextPc retAddr (setReg64 p.2 dst (BitVec.zeroExtend 64 p.1)) := by
  simp only [execFnv1aLoop, hf, execFnv1aInstr]

private theorem step_imul64RR {fuel pc nextPc : Nat} {prog : List DecodedFnv1aInstr}
    {retAddr : BitVec 64} {st : MemState} {dst src : Reg}
    (hf : findFnv1aInstr prog pc = some ⟨pc, nextPc, .imul64RR dst src⟩) :
    let a := getReg64 st dst
    let b := getReg64 st src
    let r := a * b
    let ov := BitVec.signExtend 128 a * BitVec.signExtend 128 b != BitVec.signExtend 128 r
    execFnv1aLoop (fuel + 1) prog pc retAddr st =
      execFnv1aLoop fuel prog nextPc retAddr
        { setReg64 st dst r with flags := { zf := none, sf := none, of := some ov, cf := some ov } } := by
  simp only [execFnv1aLoop, hf, execFnv1aInstr]

private theorem step_inc64R {fuel pc nextPc : Nat} {prog : List DecodedFnv1aInstr}
    {retAddr : BitVec 64} {st : MemState} {dst : Reg}
    (hf : findFnv1aInstr prog pc = some ⟨pc, nextPc, .inc64R dst⟩) :
    execFnv1aLoop (fuel + 1) prog pc retAddr st =
      execFnv1aLoop fuel prog nextPc retAddr
        { setReg64 st dst (getReg64 st dst + 1#64) with
          flags := { addFlags (getReg64 st dst) 1#64 with cf := st.flags.cf } } := by
  simp only [execFnv1aLoop, hf, execFnv1aInstr]

private theorem step_cmp64RR {fuel pc nextPc : Nat} {prog : List DecodedFnv1aInstr}
    {retAddr : BitVec 64} {st : MemState} {lhs rhs : Reg}
    (hf : findFnv1aInstr prog pc = some ⟨pc, nextPc, .cmp64RR lhs rhs⟩) :
    execFnv1aLoop (fuel + 1) prog pc retAddr st =
      execFnv1aLoop fuel prog nextPc retAddr
        { st with flags := subFlags (getReg64 st lhs) (getReg64 st rhs) } := by
  simp only [execFnv1aLoop, hf, execFnv1aInstr]

private theorem step_jcc {fuel pc nextPc targetPc : Nat} {prog : List DecodedFnv1aInstr}
    {retAddr : BitVec 64} {st : MemState} {cc : CondCode} {taken : Bool}
    (hf : findFnv1aInstr prog pc = some ⟨pc, nextPc, .jcc cc targetPc⟩)
    (hc : evalCond cc st.flags = some taken) :
    execFnv1aLoop (fuel + 1) prog pc retAddr st =
      execFnv1aLoop fuel prog (if taken then targetPc else nextPc) retAddr st := by
  simp only [execFnv1aLoop, hf, hc]

private theorem step_ret_ok {fuel pc nextPc : Nat} {prog : List DecodedFnv1aInstr}
    {retAddr : BitVec 64} {st : MemState}
    (hf : findFnv1aInstr prog pc = some ⟨pc, nextPc, .ret⟩)
    (hd : st.rspDirty = false) (hs : st.stack = []) (ha : st.stackAlloc = 0) (hfl : st.fault = false) :
    execFnv1aLoop (fuel + 1) prog pc retAddr st =
      some {
        rax := st.rax, rbx := st.rbx, rbp := st.rbp,
        r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
        rsp := st.rsp + 8#64, retPc := retAddr,
        flags := st.flags, mem := st.mem
      } := by
  simp only [execFnv1aLoop, hf, hd, hs, ha, hfl, List.isEmpty_nil, beq_self_eq_true,
    Bool.not_false, Bool.and_true, ↓reduceIte]

private theorem step_ret_fault {fuel pc nextPc : Nat} {prog : List DecodedFnv1aInstr}
    {retAddr : BitVec 64} {st : MemState}
    (hf : findFnv1aInstr prog pc = some ⟨pc, nextPc, .ret⟩)
    (hfl : st.fault = true) :
    execFnv1aLoop (fuel + 1) prog pc retAddr st = none := by
  simp only [execFnv1aLoop, hf, hfl, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-! ## 4. Parameterized 47-Byte Standalone PIC x86_64 Binary & Factored Decode Proof -/

/-- Little-endian 8-byte serialization of a 64-bit immediate. -/
def u64ToLeBytes (v : BitVec 64) : List UInt8 :=
  [ UInt8.ofBitVec (BitVec.extractLsb' 0 8 v),
    UInt8.ofBitVec (BitVec.extractLsb' 8 8 v),
    UInt8.ofBitVec (BitVec.extractLsb' 16 8 v),
    UInt8.ofBitVec (BitVec.extractLsb' 24 8 v),
    UInt8.ofBitVec (BitVec.extractLsb' 32 8 v),
    UInt8.ofBitVec (BitVec.extractLsb' 40 8 v),
    UInt8.ofBitVec (BitVec.extractLsb' 48 8 v),
    UInt8.ofBitVec (BitVec.extractLsb' 56 8 v) ]

/-- Little-endian 8-byte deserialization into `BitVec 64`. -/
def leBytesToU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  let lo := b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216
  let hi := b4.toNat + b5.toNat * 256 + b6.toNat * 65536 + b7.toNat * 16777216
  BitVec.ofNat 64 (lo + hi * 4294967296)

private theorem uint8_extract_toNat (v : BitVec 64) (s : Nat) :
    (UInt8.ofBitVec (BitVec.extractLsb' s 8 v)).toNat = (v.toNat / 2 ^ s) % 256 := by
  simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

private theorem u64_le_reconstruct (x : Nat) (hx : x < 2 ^ 64) :
    (x / 2 ^ 0 % 256 + x / 2 ^ 8 % 256 * 256 + x / 2 ^ 16 % 256 * 65536 +
      x / 2 ^ 24 % 256 * 16777216) +
    (x / 2 ^ 32 % 256 + x / 2 ^ 40 % 256 * 256 + x / 2 ^ 48 % 256 * 65536 +
      x / 2 ^ 56 % 256 * 16777216) * 4294967296 = x := by
  omega

private theorem readU64Imm_u64ToLeBytes (v : BitVec 64) (rest : List UInt8) :
    readU64Imm (u64ToLeBytes v ++ rest) = some (v.toNat, rest) := by
  simp only [u64ToLeBytes, List.cons_append, List.nil_append, readU64Imm, uint8_extract_toNat]
  rw [u64_le_reconstruct v.toNat v.isLt]

private theorem u64ToLeBytes_leBytesToU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    u64ToLeBytes (leBytesToU64 b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt
  have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt
  have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  simp only [u64ToLeBytes, leBytesToU64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq;
     simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow];
     change _ = UInt8.toNat _; omega)

/-- Fixed instruction segments of the 47-byte standalone PIC `fnv1a_hash_u8` machine code:
```
0x00: 48 b8 <offsetBasis:8>          movabsq $offsetBasis, %rax
0x0a: 48 85 f6                       testq   %rsi, %rsi
0x0d: 7e 1f                          jle     0x2e
0x0f: 49 b8 <prime:8>                movabsq $prime, %r8
0x19: 31 c9                          xorl    %ecx, %ecx
0x1b: 0f b6 14 0f                    movzbl  (%rdi,%rcx), %edx
0x1f: 48 31 d0                       xorq    %rdx, %rax
0x22: 49 0f af c0                    imulq   %r8, %rax
0x26: 48 ff c1                       incq    %rcx
0x29: 48 39 f1                       cmpq    %rsi, %rcx
0x2c: 72 ed                          jb      0x1b
0x2e: c3                             retq
``` -/
private def fnv1aSeg0 : List UInt8 := [0x48, 0xB8]
private def fnv1aSeg1 : List UInt8 := [0x48, 0x85, 0xF6, 0x7E, 0x1F, 0x49, 0xB8]
private def fnv1aSeg2 : List UInt8 :=
  [0x31, 0xC9, 0x0F, 0xB6, 0x14, 0x0F, 0x48, 0x31, 0xD0,
   0x49, 0x0F, 0xAF, 0xC0, 0x48, 0xFF, 0xC1, 0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]

/-- Parameterized 47-byte standalone PIC x86_64 FNV-1a kernel for any `(offsetBasis, prime)`. -/
def buildFnv1aBytes (p : Fnv1aParams) : List UInt8 :=
  fnv1aSeg0 ++ u64ToLeBytes p.offsetBasis ++ fnv1aSeg1 ++ u64ToLeBytes p.prime ++ fnv1aSeg2

/-- Canonical 47-byte standalone PIC x86_64 machine code for `fnv1a_hash_u8`
(exact standard 64-bit FNV-1a offset basis `0xcbf29ce484222325` and prime `0x100000001b3`). -/
def fnv1aHashU8Bytes : List UInt8 := buildFnv1aBytes fnv1aStdParams

theorem fnv1aHashU8Bytes_eq_literal :
    fnv1aHashU8Bytes =
      [0x48, 0xB8, 0x25, 0x23, 0x22, 0x84, 0xE4, 0x9C, 0xF2, 0xCB,
       0x48, 0x85, 0xF6,
       0x7E, 0x1F,
       0x49, 0xB8, 0xB3, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
       0x31, 0xC9,
       0x0F, 0xB6, 0x14, 0x0F,
       0x48, 0x31, 0xD0,
       0x49, 0x0F, 0xAF, 0xC0,
       0x48, 0xFF, 0xC1,
       0x48, 0x39, 0xF1,
       0x72, 0xED,
       0xC3] := rfl

theorem buildFnv1aBytes_length (p : Fnv1aParams) : (buildFnv1aBytes p).length = 47 := by
  simp [buildFnv1aBytes, fnv1aSeg0, fnv1aSeg1, fnv1aSeg2, u64ToLeBytes]

/-- Exact 12-instruction decoded program of `buildFnv1aBytes p`. -/
def fnv1aProgDecoded (p : Fnv1aParams) : List DecodedFnv1aInstr := [
  ⟨0x00, 0x0A, .mov64RI .rax p.offsetBasis⟩,
  ⟨0x0A, 0x0D, .test64RR .rsi .rsi⟩,
  ⟨0x0D, 0x0F, .jcc .le 0x2E⟩,
  ⟨0x0F, 0x19, .mov64RI .r8 p.prime⟩,
  ⟨0x19, 0x1B, .xor32RR .rcx .rcx⟩,
  ⟨0x1B, 0x1F, .loadZx8 .rdx { base := some .rdi, index := some (.rcx, 0), disp := none }⟩,
  ⟨0x1F, 0x22, .xor64RR .rax .rdx⟩,
  ⟨0x22, 0x26, .imul64RR .rax .r8⟩,
  ⟨0x26, 0x29, .inc64R .rcx⟩,
  ⟨0x29, 0x2C, .cmp64RR .rcx .rsi⟩,
  ⟨0x2C, 0x2E, .jcc .b 0x1B⟩,
  ⟨0x2E, 0x2F, .ret⟩
]

/-- Fail-closed structural byte validator & parameter extractor for `buildFnv1aBytes`.
Checks EVERY non-immediate byte; returns `none` if even 1 bit of any opcode/register/disp deviates. -/
def extractFnv1aParams (bytes : List UInt8) : Option Fnv1aParams :=
  match bytes with
  | 0x48 :: 0xB8 :: o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 ::
    0x48 :: 0x85 :: 0xF6 :: 0x7E :: 0x1F ::
    0x49 :: 0xB8 :: p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: p7 ::
    rest =>
      if rest == fnv1aSeg2 then
        some { offsetBasis := leBytesToU64 o0 o1 o2 o3 o4 o5 o6 o7,
               prime       := leBytesToU64 p0 p1 p2 p3 p4 p5 p6 p7 }
      else none
  | _ => none

theorem extractFnv1aParams_sound {bytes : List UInt8} {p : Fnv1aParams}
    (h : extractFnv1aParams bytes = some p) :
    bytes = buildFnv1aBytes p := by
  unfold extractFnv1aParams at h
  split at h
  · rename_i o0 o1 o2 o3 o4 o5 o6 o7 p0 p1 p2 p3 p4 p5 p6 p7 rest
    split at h
    · rename_i hrest
      have hrest' : rest = fnv1aSeg2 := beq_iff_eq.mp hrest
      injection h with hp
      subst hp; subst hrest'
      simp only [buildFnv1aBytes, fnv1aSeg0, fnv1aSeg1,
        u64ToLeBytes_leBytesToU64, List.cons_append, List.nil_append]
    · cases h
  · cases h

/-- Fail-closed validator checking that raw `.text` bytes match the exact 47-byte FNV-1a template
for target `(offsetBasis, prime)`. -/
def validateFnv1aMatch (bytes : List UInt8) (offsetBasis prime : BitVec 64) : Bool :=
  match extractFnv1aParams bytes with
  | some p => (p.offsetBasis == offsetBasis) && (p.prime == prime)
  | none => false

theorem validateFnv1aMatch_sound {bytes : List UInt8} {offsetBasis prime : BitVec 64}
    (h : validateFnv1aMatch bytes offsetBasis prime = true) :
    bytes = buildFnv1aBytes { offsetBasis := offsetBasis, prime := prime } := by
  unfold validateFnv1aMatch at h
  cases he : extractFnv1aParams bytes with
  | none => rw [he] at h; cases h
  | some p =>
      rw [he] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨h1, h2⟩
      have hb := extractFnv1aParams_sound he
      cases p; simp only at h1 h2; subst h1; subst h2; exact hb

/-! ### Factored Per-Instruction Byte-Level Decode Lemmas (Low Stack Depth for `nanoda_bin` 8 MB) -/

private def fnv1aTail0A (p : Fnv1aParams) : List UInt8 :=
  fnv1aSeg1 ++ u64ToLeBytes p.prime ++ fnv1aSeg2

private def fnv1aTail0D (p : Fnv1aParams) : List UInt8 :=
  [0x7E, 0x1F, 0x49, 0xB8] ++ u64ToLeBytes p.prime ++ fnv1aSeg2

private def fnv1aTail0F (p : Fnv1aParams) : List UInt8 :=
  [0x49, 0xB8] ++ u64ToLeBytes p.prime ++ fnv1aSeg2

private def fnv1aTail19 : List UInt8 := fnv1aSeg2
private def fnv1aTail1B : List UInt8 :=
  [0x0F, 0xB6, 0x14, 0x0F, 0x48, 0x31, 0xD0, 0x49, 0x0F, 0xAF, 0xC0,
   0x48, 0xFF, 0xC1, 0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]
private def fnv1aTail1F : List UInt8 :=
  [0x48, 0x31, 0xD0, 0x49, 0x0F, 0xAF, 0xC0, 0x48, 0xFF, 0xC1, 0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]
private def fnv1aTail22 : List UInt8 :=
  [0x49, 0x0F, 0xAF, 0xC0, 0x48, 0xFF, 0xC1, 0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]
private def fnv1aTail26 : List UInt8 :=
  [0x48, 0xFF, 0xC1, 0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]
private def fnv1aTail29 : List UInt8 :=
  [0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]
private def fnv1aTail2C : List UInt8 := [0x72, 0xED, 0xC3]
private def fnv1aTail2E : List UInt8 := [0xC3]

private theorem decode_movabs_48_b8 (v : BitVec 64) (rest : List UInt8) :
    decodeFnv1aInstrAt 0x00 47 (0x48 :: 0xB8 :: (u64ToLeBytes v ++ rest)) =
      some (⟨0x00, 0x0A, .mov64RI .rax v⟩, rest) := by
  unfold decodeFnv1aInstrAt
  simp only [show (0x48 : UInt8).toNat = 72 from rfl,
    show (0xB8 : UInt8).toNat = 184 from rfl,
    show (72 == 0xC3) = false from rfl,
    show (72 / 16 == 7) = false from rfl,
    show (72 / 16 == 4) = true from rfl,
    show ((72 / 8) % 2 == 1) = true from rfl,
    show (184 / 8 == 23) = true from rfl,
    Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    readU64Imm_u64ToLeBytes]
  have hbv : BitVec.ofNat 64 v.toNat = v := by simp
  rw [hbv]
  rfl

private theorem decode_movabs_49_b8 (v : BitVec 64) (rest : List UInt8) :
    decodeFnv1aInstrAt 0x0F 47 (0x49 :: 0xB8 :: (u64ToLeBytes v ++ rest)) =
      some (⟨0x0F, 0x19, .mov64RI .r8 v⟩, rest) := by
  unfold decodeFnv1aInstrAt
  simp only [show (0x49 : UInt8).toNat = 73 from rfl,
    show (0xB8 : UInt8).toNat = 184 from rfl,
    show (73 == 0xC3) = false from rfl,
    show (73 / 16 == 7) = false from rfl,
    show (73 / 16 == 4) = true from rfl,
    show ((73 / 8) % 2 == 1) = true from rfl,
    show (184 / 8 == 23) = true from rfl,
    Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    readU64Imm_u64ToLeBytes]
  have hbv : BitVec.ofNat 64 v.toNat = v := by simp
  rw [hbv]
  rfl

private theorem decode_fnv_00 (p : Fnv1aParams) :
    decodeFnv1aInstrAt 0x00 47 (buildFnv1aBytes p) =
      some (⟨0x00, 0x0A, .mov64RI .rax p.offsetBasis⟩, fnv1aTail0A p) := by
  have hbytes : buildFnv1aBytes p = 0x48 :: 0xB8 :: (u64ToLeBytes p.offsetBasis ++ fnv1aTail0A p) := by
    simp [buildFnv1aBytes, fnv1aSeg0, fnv1aTail0A, List.append_assoc]
  rw [hbytes]
  exact decode_movabs_48_b8 p.offsetBasis (fnv1aTail0A p)

private theorem decode_fnv_0A (p : Fnv1aParams) :
    decodeFnv1aInstrAt 0x0A 47 (fnv1aTail0A p) =
      some (⟨0x0A, 0x0D, .test64RR .rsi .rsi⟩, fnv1aTail0D p) := by
  have hbytes : fnv1aTail0A p = 0x48 :: 0x85 :: 0xF6 :: fnv1aTail0D p := by
    simp [fnv1aTail0A, fnv1aSeg1, fnv1aTail0D]
  rw [hbytes]
  rfl

private theorem decode_fnv_0D (p : Fnv1aParams) :
    decodeFnv1aInstrAt 0x0D 47 (fnv1aTail0D p) =
      some (⟨0x0D, 0x0F, .jcc .le 0x2E⟩, fnv1aTail0F p) := by
  have hbytes : fnv1aTail0D p = 0x7E :: 0x1F :: fnv1aTail0F p := by
    simp [fnv1aTail0D, fnv1aTail0F]
  rw [hbytes]
  rfl

private theorem decode_fnv_0F (p : Fnv1aParams) :
    decodeFnv1aInstrAt 0x0F 47 (fnv1aTail0F p) =
      some (⟨0x0F, 0x19, .mov64RI .r8 p.prime⟩, fnv1aTail19) := by
  have hbytes : fnv1aTail0F p = 0x49 :: 0xB8 :: (u64ToLeBytes p.prime ++ fnv1aTail19) := by
    simp [fnv1aTail0F, fnv1aTail19]
  rw [hbytes]
  exact decode_movabs_49_b8 p.prime fnv1aTail19

private theorem decode_fnv_19 :
    decodeFnv1aInstrAt 0x19 47 fnv1aTail19 =
      some (⟨0x19, 0x1B, .xor32RR .rcx .rcx⟩, fnv1aTail1B) := rfl

private theorem decode_fnv_1B :
    decodeFnv1aInstrAt 0x1B 47 fnv1aTail1B =
      some (⟨0x1B, 0x1F, .loadZx8 .rdx { base := some .rdi, index := some (.rcx, 0), disp := none }⟩,
        fnv1aTail1F) := rfl

private theorem decode_fnv_1F :
    decodeFnv1aInstrAt 0x1F 47 fnv1aTail1F =
      some (⟨0x1F, 0x22, .xor64RR .rax .rdx⟩, fnv1aTail22) := rfl

private theorem decode_fnv_22 :
    decodeFnv1aInstrAt 0x22 47 fnv1aTail22 =
      some (⟨0x22, 0x26, .imul64RR .rax .r8⟩, fnv1aTail26) := rfl

private theorem decode_fnv_26 :
    decodeFnv1aInstrAt 0x26 47 fnv1aTail26 =
      some (⟨0x26, 0x29, .inc64R .rcx⟩, fnv1aTail29) := rfl

private theorem decode_fnv_29 :
    decodeFnv1aInstrAt 0x29 47 fnv1aTail29 =
      some (⟨0x29, 0x2C, .cmp64RR .rcx .rsi⟩, fnv1aTail2C) := rfl

private theorem decode_fnv_2C :
    decodeFnv1aInstrAt 0x2C 47 fnv1aTail2C =
      some (⟨0x2C, 0x2E, .jcc .b 0x1B⟩, fnv1aTail2E) := rfl

private theorem decode_fnv_2E :
    decodeFnv1aInstrAt 0x2E 47 fnv1aTail2E =
      some (⟨0x2E, 0x2F, .ret⟩, []) := rfl

private theorem decodeFnv1aLoop_step {f pc totalLen : Nat} {b : UInt8} {bs rest : List UInt8}
    {di : DecodedFnv1aInstr} {tail : List DecodedFnv1aInstr}
    (h1 : decodeFnv1aInstrAt pc totalLen (b :: bs) = some (di, rest))
    (h2 : decodeFnv1aLoop f di.nextPc totalLen rest = some tail) :
    decodeFnv1aLoop (f + 1) pc totalLen (b :: bs) = some (di :: tail) := by
  simp only [decodeFnv1aLoop, h1, h2]

private theorem decode_fnv_tail19 :
    decodeFnv1aLoop 43 0x19 47 fnv1aTail19 = some [
      ⟨0x19, 0x1B, .xor32RR .rcx .rcx⟩,
      ⟨0x1B, 0x1F, .loadZx8 .rdx { base := some .rdi, index := some (.rcx, 0), disp := none }⟩,
      ⟨0x1F, 0x22, .xor64RR .rax .rdx⟩,
      ⟨0x22, 0x26, .imul64RR .rax .r8⟩,
      ⟨0x26, 0x29, .inc64R .rcx⟩,
      ⟨0x29, 0x2C, .cmp64RR .rcx .rsi⟩,
      ⟨0x2C, 0x2E, .jcc .b 0x1B⟩,
      ⟨0x2E, 0x2F, .ret⟩
    ] := by
  refine decodeFnv1aLoop_step decode_fnv_19 ?_
  refine decodeFnv1aLoop_step decode_fnv_1B ?_
  refine decodeFnv1aLoop_step decode_fnv_1F ?_
  refine decodeFnv1aLoop_step decode_fnv_22 ?_
  refine decodeFnv1aLoop_step decode_fnv_26 ?_
  refine decodeFnv1aLoop_step decode_fnv_29 ?_
  refine decodeFnv1aLoop_step decode_fnv_2C ?_
  refine decodeFnv1aLoop_step decode_fnv_2E rfl

/-- Universal symbolic byte-level decode soundness for `buildFnv1aBytes p`:
for ANY `(offsetBasis, prime) : BitVec 64 × BitVec 64`, `decodeFnv1aProgram` decodes
all 47 raw bytes to `some (fnv1aProgDecoded p)`. -/
theorem decodeFnv1aProgram_buildFnv1aBytes (p : Fnv1aParams) :
    decodeFnv1aProgram (buildFnv1aBytes p) = some (fnv1aProgDecoded p) := by
  unfold decodeFnv1aProgram
  rw [buildFnv1aBytes_length p]
  have h00 : buildFnv1aBytes p = 0x48 :: (0xB8 :: (u64ToLeBytes p.offsetBasis ++ fnv1aTail0A p)) := by
    simp [buildFnv1aBytes, fnv1aSeg0, fnv1aTail0A, List.append_assoc]
  have h0A : fnv1aTail0A p = 0x48 :: (0x85 :: 0xF6 :: fnv1aTail0D p) := by
    simp [fnv1aTail0A, fnv1aSeg1, fnv1aTail0D]
  have h0D : fnv1aTail0D p = 0x7E :: (0x1F :: fnv1aTail0F p) := by
    simp [fnv1aTail0D, fnv1aTail0F]
  have h0F : fnv1aTail0F p = 0x49 :: (0xB8 :: (u64ToLeBytes p.prime ++ fnv1aTail19)) := by
    simp [fnv1aTail0F, fnv1aTail19]
  unfold fnv1aProgDecoded
  rw [h00]
  refine decodeFnv1aLoop_step (by rw [← h00]; exact decode_fnv_00 p) ?_
  rw [h0A]
  refine decodeFnv1aLoop_step (by rw [← h0A]; exact decode_fnv_0A p) ?_
  rw [h0D]
  refine decodeFnv1aLoop_step (by rw [← h0D]; exact decode_fnv_0D p) ?_
  rw [h0F]
  refine decodeFnv1aLoop_step (by rw [← h0F]; exact decode_fnv_0F p) ?_
  exact decode_fnv_tail19

/-! ## 5. Unbounded Arbitrary-`n` Refinement Proof (`∀ n < 2^62`) -/

/-- Precondition for unbounded pure-read-only 2-argument System V AMD64 FNV-1a hashing
`(rdi = input, rsi = n)`:
- `init.rsi = n` with `n.toNat < 2^62` (non-negative signed `i64` up to 4 EiB),
- authorized read-only span `init.readable = [(init.rdi, n)]`,
- non-wrapping input span `noWrapB (init.rdi, n) = true`. -/
@[simp] def fnv1aPrecond (init : MemAbiInitState) (n : BitVec 64) : Prop :=
  init.rsi = n ∧
  n.toNat < 2 ^ 62 ∧
  init.readable = [(init.rdi, n)] ∧
  noWrapB (init.rdi, n) = true

/-- Explicit tight linear step fuel for `fnv1a_hash_u8`: `8 + 6 * n`. -/
@[simp] def fnv1aLinearFuel (n : Nat) : Nat := 8 + 6 * n

/-- Unbounded arbitrary-`n` System V AMD64 refinement relation for pure-read-only FNV-1a kernels:
for EVERY universally quantified initial state `init` (all 17 GPRs, 4 Intel SDM poison flags,
arbitrary `mem0`) and EVERY `n < 2^62` satisfying `fnv1aPrecond init n`:
- terminates cleanly within `fuelFn n.toNat` steps with ZERO traps/OOB reads,
- `post.rax` matches the exact unbounded `NobleMemSem` evaluation of `prog`,
- `post.mem = init.mem0` (ZERO memory writes anywhere!) and `memFramePreserved init.mem0 post.mem []`,
- all 6 callee-saved GPRs (`rbx, rbp, r12..r15`), `rsp = rsp0 + 8`, and `retPc = retAddr` preserved. -/
def memAbiRefinesFnv1a
    (bytes : List UInt8)
    (prog : MemProgram)
    (fuelFn : Nat → Nat) : Prop :=
  ∀ (init : MemAbiInitState) (n : BitVec 64),
    fnv1aPrecond init n →
    let spec := evalMemProgramUnbounded prog
      [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] init.mem0
    ∃ post,
      execFnv1aAbi bytes [] (fuelFn n.toNat) init = some post ∧
      post.rax = spec.retVal ∧
      post.mem = init.mem0 ∧
      memFramePreserved init.mem0 post.mem [] ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr

private theorem inRangeSpanB_input_byte (base n : BitVec 64) (k : Nat)
    (hk : k < n.toNat) (hn : n.toNat < 2 ^ 62) :
    inRangeSpanB (base + BitVec.ofNat 64 k) 1 (base, n) = true := by
  simp only [inRangeSpanB, Bool.and_eq_true, BitVec.ule, decide_eq_true_iff]
  have hsub : (base + BitVec.ofNat 64 k) - base = BitVec.ofNat 64 k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_sub]
  have h1 : 1 % 2 ^ 64 = 1 := by decide
  have hk_mod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [h1, hk_mod]
  constructor
  · omega
  · have : (2 ^ 64 - 1 + n.toNat) % 2 ^ 64 = n.toNat - 1 := by omega
    omega

private theorem evalCond_le_zero :
    evalCond .le (logicFlags (0#64 &&& 0#64)) = some true := rfl

private theorem evalCond_b_sub_lt (n : BitVec 64) (k : Nat)
    (hk : k < n.toNat) (hn : n.toNat < 2 ^ 62) :
    evalCond .b (subFlags (BitVec.ofNat 64 (k + 1)) n) = some (decide (k + 1 < n.toNat)) := by
  simp only [evalCond, subFlags, BitVec.ult, BitVec.toNat_ofNat]
  congr 1
  have hmod : (k + 1) % 2 ^ 64 = k + 1 := Nat.mod_eq_of_lt (by omega)
  rw [hmod]

/-- Loop invariant at the head of `.Lloop` (`pc = 0x1B`) after `k` bytes have been hashed. -/
private def fnv1aLoopInv (p : Fnv1aParams) (init : MemAbiInitState) (n : BitVec 64)
    (k : Nat) (st : MemState) : Prop :=
  st.rax = fnv1aFold init.mem0 init.rdi p.offsetBasis p.prime k ∧
  st.rdi = init.rdi ∧
  st.rsi = n ∧
  st.rcx = BitVec.ofNat 64 k ∧
  st.r8  = p.prime ∧
  st.mem = init.mem0 ∧
  st.readable = [(init.rdi, n)] ∧
  st.writable = [] ∧
  st.fault = false ∧
  st.rspDirty = false ∧
  st.stack = [] ∧
  st.stackAlloc = 0 ∧
  st.rbx = init.rbx0 ∧
  st.rbp = init.rbp0 ∧
  st.r12 = init.r12_0 ∧
  st.r13 = init.r13_0 ∧
  st.r14 = init.r14_0 ∧
  st.r15 = init.r15_0 ∧
  st.rsp = init.rsp0

/-- Zero-trip execution proof (`n = 0`): executes 4 instructions (`movabsq`, `testq`, `jle`, `ret`)
with ZERO memory reads and returns `p.offsetBasis`. -/
private theorem fnv1a_exec_zero (p : Fnv1aParams) (init : MemAbiInitState) (n : BitVec 64)
    (hpre : fnv1aPrecond init n) (h0 : n.toNat = 0) :
    ∃ post,
      execFnv1aLoop 4 (fnv1aProgDecoded p) 0 init.retAddr (initMemStateFromAbi [] init) = some post ∧
      post.rax = p.offsetBasis ∧
      post.mem = init.mem0 ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
  rcases hpre with ⟨hrsi, _, _, _⟩
  have hn0 : n = 0#64 := bv64_toNat_zero_eq n h0
  subst hn0
  refine ⟨{ rax := p.offsetBasis, rbx := init.rbx0, rbp := init.rbp0,
            r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
            rsp := init.rsp0 + 8#64, retPc := init.retAddr,
            flags := logicFlags (0#64 &&& 0#64), mem := init.mem0 },
    ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_mov64RI (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x00 = some ⟨0x00, 0x0A, .mov64RI .rax p.offsetBasis⟩)]
  rw [step_test64RR (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x0A = some ⟨0x0A, 0x0D, .test64RR .rsi .rsi⟩)]
  have hc : evalCond .le (logicFlags (init.rsi &&& init.rsi)) = some true := by
    rw [hrsi]; exact evalCond_le_zero
  rw [step_jcc (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x0D = some ⟨0x0D, 0x0F, .jcc .le 0x2E⟩) hc]
  simp only [↓reduceIte]
  rw [step_ret_ok (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x2E = some ⟨0x2E, 0x2F, .ret⟩) rfl rfl rfl rfl]
  simp [initMemStateFromAbi, hrsi]

/-- Single loop iteration (`k < n.toNat`): executes all 6 loop instructions from `0x1B`,
stepping to `0x1B` (if `k + 1 < n`) or `0x2E` (if `k + 1 = n`) and preserving `fnv1aLoopInv`. -/
private theorem fnv1a_exec_body_step (p : Fnv1aParams) (init : MemAbiInitState) (n : BitVec 64)
    (hpre : fnv1aPrecond init n) (k : Nat) (st : MemState) (fuel : Nat)
    (hk : k < n.toNat) (hInv : fnv1aLoopInv p init n k st) :
    ∃ st',
      execFnv1aLoop (6 + fuel) (fnv1aProgDecoded p) 0x1B init.retAddr st =
        execFnv1aLoop fuel (fnv1aProgDecoded p) (if k + 1 < n.toNat then 0x1B else 0x2E) init.retAddr st' ∧
      fnv1aLoopInv p init n (k + 1) st' := by
  rcases hpre with ⟨_, hn, _, _⟩
  rcases hInv with ⟨hrax, hrdi, hrsi, hrcx, hr8, hmem, hrd, hwr, hfault, hrspD, hstk, hstkA,
    hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩
  have hIn : inRangeSpanB (init.rdi + BitVec.ofNat 64 k) 1 (init.rdi, n) = true :=
    inRangeSpanB_input_byte init.rdi n k hk hn
  have hrcx_next : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hjb : evalCond .b (subFlags (BitVec.ofNat 64 (k + 1)) n) = some (decide (k + 1 < n.toNat)) :=
    evalCond_b_sub_lt n k hk hn
  let byte64 : BitVec 64 := BitVec.zeroExtend 64 (readU8Bv init.mem0 (init.rdi + BitVec.ofNat 64 k))
  let nextHash : BitVec 64 := (fnv1aFold init.mem0 init.rdi p.offsetBasis p.prime k ^^^ byte64) * p.prime
  let st' : MemState := {
    st with
    rdx := byte64
    rax := nextHash
    rcx := BitVec.ofNat 64 (k + 1)
    flags := subFlags (BitVec.ofNat 64 (k + 1)) n
    fault := false
  }
  refine ⟨st', ?_, ?_⟩
  · have h6 : 6 + fuel = fuel + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [h6]
    rw [step_loadZx8 (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x1B =
          some ⟨0x1B, 0x1F, .loadZx8 .rdx { base := some .rdi, index := some (.rcx, 0), disp := none }⟩)]
    rw [step_xor64RR (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x1F = some ⟨0x1F, 0x22, .xor64RR .rax .rdx⟩)]
    rw [step_imul64RR (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x22 = some ⟨0x22, 0x26, .imul64RR .rax .r8⟩)]
    rw [step_inc64R (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x26 = some ⟨0x26, 0x29, .inc64R .rcx⟩)]
    rw [step_cmp64RR (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x29 = some ⟨0x29, 0x2C, .cmp64RR .rcx .rsi⟩)]
    have hnorm : ∀ s : MemState, s = st' →
        execFnv1aLoop (fuel + 1) (fnv1aProgDecoded p) 0x2C init.retAddr s =
          execFnv1aLoop fuel (fnv1aProgDecoded p) (if k + 1 < n.toNat then 0x1B else 0x2E) init.retAddr st' := by
      intro s hs; subst hs
      rw [step_jcc (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x2C = some ⟨0x2C, 0x2E, .jcc .b 0x1B⟩) hjb]
      by_cases hlt : k + 1 < n.toNat <;> simp [hlt]
    apply hnorm
    simp only [evalMemAddr, readMem8Checked, canReadCaller, inAnyRangeSpanB, getReg64, setReg64,
      hrax, hrdi, hrsi, hrcx, hr8, hmem, hrd, hwr, hfault, hstkA, hIn, hrcx_next,
      Bool.or_false, Bool.not_true, Bool.or_self, byte64, nextHash, st']
  · simp only [fnv1aLoopInv, st', fnv1aFold_succ, nextHash, byte64, readU8Zext64, readU8Bv,
      hrdi, hrsi, hr8, hmem, hrd, hwr, hrspD, hstk, hstkA, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp,
      and_self]

/-- Inductive loop runner: starting at `pc = 0x1B` with `rem ≥ 1` remaining bytes (`k + rem = n.toNat`),
executes `rem` iterations + `ret` in `6 * rem + 1` steps. -/
private theorem fnv1a_exec_loop_ind (p : Fnv1aParams) (init : MemAbiInitState) (n : BitVec 64)
    (hpre : fnv1aPrecond init n) :
    ∀ (rem k : Nat) (st : MemState),
      k + rem = n.toNat → 1 ≤ rem → fnv1aLoopInv p init n k st →
      ∃ post,
        execFnv1aLoop (6 * rem + 1) (fnv1aProgDecoded p) 0x1B init.retAddr st = some post ∧
        post.rax = fnv1aFold init.mem0 init.rdi p.offsetBasis p.prime n.toNat ∧
        post.mem = init.mem0 ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1 _; omega
  | succ r ih =>
      intro k st hsum _ hInv
      cases r with
      | zero =>
          have hk : k < n.toNat := by omega
          have hnot : ¬ (k + 1 < n.toNat) := by omega
          have heq : k + 1 = n.toNat := by omega
          have hf : 6 * 1 + 1 = 6 + 1 := rfl
          rw [hf]
          rcases fnv1a_exec_body_step p init n hpre k st 1 hk hInv with ⟨st', hstep, hInv'⟩
          rw [hstep]
          simp only [hnot, ↓reduceIte]
          rw [heq] at hInv'
          rcases hInv' with ⟨hrax, _, _, _, _, hmem, _, _, hfault, hrspD, hstk, hstkA,
            hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp⟩
          refine ⟨{ rax := st'.rax, rbx := st'.rbx, rbp := st'.rbp,
                    r12 := st'.r12, r13 := st'.r13, r14 := st'.r14, r15 := st'.r15,
                    rsp := st'.rsp + 8#64, retPc := init.retAddr,
                    flags := st'.flags, mem := st'.mem },
            ?_, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, by rw [hrsp], rfl⟩
          exact step_ret_ok (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x2E = some ⟨0x2E, 0x2F, .ret⟩)
            hrspD hstk hstkA hfault
      | succ r' =>
          have hk : k < n.toNat := by omega
          have hlt : k + 1 < n.toNat := by omega
          have hf : 6 * (r' + 2) + 1 = 6 + (6 * (r' + 1) + 1) := by omega
          rw [hf]
          rcases fnv1a_exec_body_step p init n hpre k st (6 * (r' + 1) + 1) hk hInv with ⟨st', hstep, hInv'⟩
          rw [hstep]
          simp only [hlt, ↓reduceIte]
          exact ih (k + 1) st' (by omega) (by omega) hInv'

/-- Prologue (`0 < n.toNat < 2^62`): steps from `pc = 0` to `pc = 0x1B` in 5 instructions,
establishing `fnv1aLoopInv p init n 0`. -/
private theorem fnv1a_exec_prologue_pos (p : Fnv1aParams) (init : MemAbiInitState) (n : BitVec 64)
    (hpre : fnv1aPrecond init n) (hpos : 0 < n.toNat) (fuel : Nat) :
    ∃ st0,
      execFnv1aLoop (5 + fuel) (fnv1aProgDecoded p) 0 init.retAddr (initMemStateFromAbi [] init) =
        execFnv1aLoop fuel (fnv1aProgDecoded p) 0x1B init.retAddr st0 ∧
      fnv1aLoopInv p init n 0 st0 := by
  rcases hpre with ⟨hrsi, hn, hrd, _⟩
  have hjle : evalCond .le (logicFlags (n &&& n)) = some false :=
    bv64_test_jle_pos n hpos hn
  let st0 : MemState := {
    initMemStateFromAbi [] init with
    rax := p.offsetBasis
    r8 := p.prime
    rcx := 0#64
    flags := logicFlags 0#32
  }
  refine ⟨st0, ?_, ?_⟩
  · have h5 : 5 + fuel = fuel + 1 + 1 + 1 + 1 + 1 := by omega
    rw [h5]
    rw [step_mov64RI (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x00 = some ⟨0x00, 0x0A, .mov64RI .rax p.offsetBasis⟩)]
    rw [step_test64RR (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x0A = some ⟨0x0A, 0x0D, .test64RR .rsi .rsi⟩)]
    have hc : evalCond .le (logicFlags (init.rsi &&& init.rsi)) = some false := by
      rw [hrsi]; exact hjle
    rw [step_jcc (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x0D = some ⟨0x0D, 0x0F, .jcc .le 0x2E⟩) hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [step_mov64RI (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x0F = some ⟨0x0F, 0x19, .mov64RI .r8 p.prime⟩)]
    rw [step_xor32RR (by rfl : findFnv1aInstr (fnv1aProgDecoded p) 0x19 = some ⟨0x19, 0x1B, .xor32RR .rcx .rcx⟩)]
    congr 1
    simp only [initMemStateFromAbi, setReg64, setReg32, getReg32, getReg64, BitVec.xor_self, st0]
    rfl
  · simp only [fnv1aLoopInv, st0, initMemStateFromAbi, fnv1aFold_zero, hrsi, hrd, and_self]

/-- Generic unbounded refinement theorem for ANY Noble `.nssa` FNV-1a program recognized by
`extractFnv1aProg` and ANY machine bytes accepted by `validateFnv1aMatch`:
proves `memAbiRefinesFnv1a bytes prog fnv1aLinearFuel` for ALL `n < 2^62`, ALL initial GPRs,
ALL poison flags, and ALL byte-addressed caller memories! -/
theorem fnv1a_unbounded_refines_of_validate
    {bytes : List UInt8} {prog : MemProgram} {offsetBasis prime : BitVec 64}
    (hext : extractFnv1aProg prog = some (offsetBasis, prime))
    (hval : validateFnv1aMatch bytes offsetBasis prime = true) :
    memAbiRefinesFnv1a bytes prog fnv1aLinearFuel := by
  have hbytes := validateFnv1aMatch_sound hval
  subst hbytes
  let p : Fnv1aParams := { offsetBasis := offsetBasis, prime := prime }
  have hdec := decodeFnv1aProgram_buildFnv1aBytes p
  intro init n hpre
  have hspec := extractFnv1aProg_sound hext init.rdi n [init.rdx, init.rcx, init.r8_0, init.r9_0]
    init.mem0 hpre.2.1
  have hrsi : init.rsi = n := hpre.1
  by_cases h0 : n.toNat = 0
  · rcases fnv1a_exec_zero p init n hpre h0 with
      ⟨post, hexec, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    have hexecTop : execFnv1aAbi (buildFnv1aBytes p) [] (fnv1aLinearFuel n.toNat) init = some post := by
      unfold execFnv1aAbi
      rw [hdec]
      exact execFnv1aLoop_fuel_mono (by simp [fnv1aLinearFuel, h0]) hexec
    refine ⟨post, hexecTop, ?_, hmem, by rw [hmem]; exact memFramePreserved_refl _ _,
      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    rw [hrsi, hspec.1, h0, fnv1aFold_zero, hrax]
  · have hpos : 0 < n.toNat := Nat.pos_of_ne_zero h0
    rcases fnv1a_exec_prologue_pos p init n hpre hpos (6 * n.toNat + 1) with ⟨st0, hpro, hInv0⟩
    rcases fnv1a_exec_loop_ind p init n hpre n.toNat 0 st0 (Nat.zero_add n.toNat) hpos hInv0 with
      ⟨post, hloop, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    have hexecExact :
        execFnv1aLoop (5 + (6 * n.toNat + 1)) (fnv1aProgDecoded p) 0 init.retAddr
          (initMemStateFromAbi [] init) = some post := by
      rw [hpro]; exact hloop
    have hexecTop : execFnv1aAbi (buildFnv1aBytes p) [] (fnv1aLinearFuel n.toNat) init = some post := by
      unfold execFnv1aAbi
      rw [hdec]
      exact execFnv1aLoop_fuel_mono (by simp [fnv1aLinearFuel]; omega) hexecExact
    refine ⟨post, hexecTop, ?_, hmem, by rw [hmem]; exact memFramePreserved_refl _ _,
      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    rw [hrsi, hspec.1, hrax]

/-- **Flagship Unbounded Theorem (`fnv1a_hash_u8_unbounded_refines`)**:
For ALL `n < 2^62`, ALL non-wrapping `[input, input + n)`, and ALL initial GPRs/flags/memory,
the 47-byte standalone PIC x86_64 machine code `fnv1aHashU8Bytes` terminates in `8 + 6 * n` steps
with ZERO faults/OOB reads, ZERO memory writes (`post.mem = init.mem0`), preserved callee-saved
GPRs + `rsp`, and `post.rax` bit-for-bit equal to the unbounded `NobleMemSem` evaluation of
the real Noble `.nssa` program `fnv1aNobleProg`! -/
theorem fnv1a_hash_u8_unbounded_refines :
    memAbiRefinesFnv1a fnv1aHashU8Bytes fnv1aNobleProg fnv1aLinearFuel :=
  fnv1a_unbounded_refines_of_validate
    extractFnv1aProg_fnv1aNobleProg
    (by rfl : validateFnv1aMatch fnv1aHashU8Bytes fnv1aOffsetBasis fnv1aPrime = true)

/-- Unbounded refinement corollary for the `slice.view.u8` + `slice.load.u8` Noble `.nssa` variant. -/
theorem fnv1a_hash_u8_slice_unbounded_refines :
    memAbiRefinesFnv1a fnv1aHashU8Bytes fnv1aNobleSliceProg fnv1aLinearFuel :=
  fnv1a_unbounded_refines_of_validate
    extractFnv1aProg_fnv1aNobleSliceProg
    (by rfl : validateFnv1aMatch fnv1aHashU8Bytes fnv1aOffsetBasis fnv1aPrime = true)

/-- Explicit standard FNV-1a test-vector witnesses (non-vacuity + bit-exact reference checks):
- `fnv1a("")       = 0xcbf29ce484222325`
- `fnv1a("a")      = 0xaf63dc4c8601ec8c`
- `fnv1a("foobar") = 0x85944171f73967e8` -/
private def bytesMem (base : BitVec 64) (bs : List UInt8) : Mem :=
  fun addr =>
    let off := (addr - base).toNat
    bs.getD off 0

theorem fnv1a_test_vector_empty :
    fnv1aFold emptyMem 0x1000#64 fnv1aOffsetBasis fnv1aPrime 0 = 0xcbf29ce484222325#64 := rfl

theorem fnv1a_test_vector_a :
    fnv1aFold (bytesMem 0x1000#64 [0x61]) 0x1000#64 fnv1aOffsetBasis fnv1aPrime 1 =
      0xaf63dc4c8601ec8c#64 := rfl

theorem fnv1a_test_vector_foobar :
    fnv1aFold (bytesMem 0x1000#64 [0x66, 0x6F, 0x6F, 0x62, 0x61, 0x72])
      0x1000#64 fnv1aOffsetBasis fnv1aPrime 6 = 0x85944171f73967e8#64 := rfl

/-- Non-vacuity witness at `n = 1,048,576` (1 MiB): `fnv1aPrecond` is satisfiable at `1 MiB`
and yields a valid `fnv1a_hash_u8` execution with `post.mem = init.mem0`. -/
theorem fnv1a_nonvacuous_1mb :
    ∃ (init : MemAbiInitState) (post : MemAbiPostState),
      fnv1aPrecond init 1048576#64 ∧
      execFnv1aAbi fnv1aHashU8Bytes [] (fnv1aLinearFuel 1048576) init = some post ∧
      post.mem = init.mem0 := by
  let init0 := defaultMemAbiInit 0x10000#64 1048576#64 0#64 0#64 emptyMem [(0x10000#64, 1048576#64)]
  have hpre : fnv1aPrecond init0 1048576#64 := ⟨rfl, by decide, rfl, by decide⟩
  rcases fnv1a_hash_u8_unbounded_refines init0 1048576#64 hpre with ⟨post, hexec, _, hmem, _⟩
  exact ⟨init0, post, hpre, hexec, hmem⟩

/-! ## 6. Fail-Closed Negative Theorems (1-Bit Tamper, Truncation, OOB Read) -/

/-- Hostile 1-bit prime tamper: `0x100000001b3 ^ 1 = 0x100000001b2`. -/
def fnv1aTamperedPrime : BitVec 64 := fnv1aPrime ^^^ 1#64

/-- 47-byte machine code with 1-bit tampered prime (`0x100000001b2`). -/
def fnv1aTamperedPrimeBytes : List UInt8 :=
  buildFnv1aBytes { offsetBasis := fnv1aOffsetBasis, prime := fnv1aTamperedPrime }

/-- Negative (1a): 1-bit prime tamper is rejected fail-closed by `validateFnv1aMatch`. -/
theorem neg_prime_tamper_validate_rejected :
    validateFnv1aMatch fnv1aTamperedPrimeBytes fnv1aOffsetBasis fnv1aPrime = false := rfl

/-- Negative (1b): 1-bit prime tamper is mathematically refuted against `fnv1aNobleProg`
for EVERY possible fuel function `fuelFn : Nat → Nat`! -/
theorem neg_prime_tamper_refuted (fuelFn : Nat → Nat) :
    ¬ memAbiRefinesFnv1a fnv1aTamperedPrimeBytes fnv1aNobleProg fuelFn := by
  intro href
  let mem1 : Mem := bytesMem 0x1000#64 [0x61]
  let init1 := defaultMemAbiInit 0x1000#64 1#64 0#64 0#64 mem1 [(0x1000#64, 1#64)]
  have hpre : fnv1aPrecond init1 1#64 := ⟨rfl, by decide, rfl, by decide⟩
  rcases href init1 1#64 hpre with ⟨post, hexec, hrax, _⟩
  have hspec := extractFnv1aProg_sound extractFnv1aProg_fnv1aNobleProg 0x1000#64 1#64
    [0#64, 0#64, 0#64, 0#64] mem1 (by decide)
  let pBad : Fnv1aParams := { offsetBasis := fnv1aOffsetBasis, prime := fnv1aTamperedPrime }
  have hdecBad := decodeFnv1aProgram_buildFnv1aBytes pBad
  rcases fnv1a_exec_prologue_pos pBad init1 1#64 hpre (by decide) 7 with ⟨st0, hpro, hInv0⟩
  rcases fnv1a_exec_loop_ind pBad init1 1#64 hpre 1 0 st0 rfl (by decide) hInv0 with
    ⟨postBad, hloop, hraxBad, _⟩
  have hbad12 : execFnv1aAbi fnv1aTamperedPrimeBytes [] 12 init1 = some postBad := by
    unfold execFnv1aAbi fnv1aTamperedPrimeBytes
    rw [hdecBad]
    exact Eq.trans hpro hloop
  have heqPost : post = postBad := by
    have h1 := execFnv1aAbi_fuel_mono (Nat.le_max_left (fuelFn 1) 12) hexec
    have h2 := execFnv1aAbi_fuel_mono (Nat.le_max_right (fuelFn 1) 12) hbad12
    rw [h1] at h2
    exact Option.some.inj h2
  subst heqPost
  simp only [init1, defaultMemAbiInit] at hrax hraxBad
  dsimp only at hspec
  rw [hspec.1, hraxBad] at hrax
  have hne : fnv1aFold mem1 0x1000#64 fnv1aOffsetBasis fnv1aTamperedPrime 1 ≠
             fnv1aFold mem1 0x1000#64 fnv1aOffsetBasis fnv1aPrime 1 := by decide
  exact hne hrax

/-- Hostile 1-bit offset-basis tamper: `0xcbf29ce484222325 ^ 1 = 0xcbf29ce484222324`. -/
def fnv1aTamperedOffset : BitVec 64 := fnv1aOffsetBasis ^^^ 1#64

def fnv1aTamperedOffsetBytes : List UInt8 :=
  buildFnv1aBytes { offsetBasis := fnv1aTamperedOffset, prime := fnv1aPrime }

/-- Negative (2a): 1-bit offset-basis tamper is rejected fail-closed by `validateFnv1aMatch`. -/
theorem neg_offset_tamper_validate_rejected :
    validateFnv1aMatch fnv1aTamperedOffsetBytes fnv1aOffsetBasis fnv1aPrime = false := rfl

/-- Negative (2b): 1-bit offset-basis tamper is mathematically refuted even on the empty string `n = 0`
for EVERY possible fuel function `fuelFn : Nat → Nat`! -/
theorem neg_offset_tamper_refuted (fuelFn : Nat → Nat) :
    ¬ memAbiRefinesFnv1a fnv1aTamperedOffsetBytes fnv1aNobleProg fuelFn := by
  intro href
  let init0 := defaultMemAbiInit 0x1000#64 0#64 0#64 0#64 emptyMem [(0x1000#64, 0#64)]
  have hpre : fnv1aPrecond init0 0#64 := ⟨rfl, by decide, rfl, by decide⟩
  rcases href init0 0#64 hpre with ⟨post, hexec, hrax, _⟩
  let pBad : Fnv1aParams := { offsetBasis := fnv1aTamperedOffset, prime := fnv1aPrime }
  have hdecBad := decodeFnv1aProgram_buildFnv1aBytes pBad
  rcases fnv1a_exec_zero pBad init0 0#64 hpre rfl with ⟨postBad, hzero, hraxBad, _⟩
  have hbad4 : execFnv1aAbi fnv1aTamperedOffsetBytes [] 4 init0 = some postBad := by
    unfold execFnv1aAbi fnv1aTamperedOffsetBytes
    rw [hdecBad]
    exact hzero
  have heqPost : post = postBad := by
    have h1 := execFnv1aAbi_fuel_mono (Nat.le_max_left (fuelFn 0) 4) hexec
    have h2 := execFnv1aAbi_fuel_mono (Nat.le_max_right (fuelFn 0) 4) hbad4
    rw [h1] at h2
    exact Option.some.inj h2
  subst heqPost
  have hspec := extractFnv1aProg_sound extractFnv1aProg_fnv1aNobleProg 0x1000#64 0#64
    [0#64, 0#64, 0#64, 0#64] emptyMem (by decide)
  simp only [init0, defaultMemAbiInit] at hrax hraxBad
  dsimp only at hspec
  rw [hspec.1, show (0#64 : BitVec 64).toNat = 0 from rfl, fnv1aFold_zero, hraxBad] at hrax
  exact absurd hrax (by decide)

/-- Negative (3): Truncating the final `ret` byte causes fail-closed decode & validator rejection. -/
theorem neg_truncated_binary_rejected :
    validateFnv1aMatch (fnv1aHashU8Bytes.take 46) fnv1aOffsetBasis fnv1aPrime = false ∧
    extractFnv1aParams (fnv1aHashU8Bytes.take 46) = none := ⟨rfl, rfl⟩

/-- Negative (4): Unauthorized OOB read (calling `fnv1aHashU8Bytes` with `n = 1` when only
`0` bytes are authorized in `readable`) fails closed (`execFnv1aAbi = none`). -/
theorem neg_unauthorized_read_faults :
    let initBad := defaultMemAbiInit 0x1000#64 1#64 0#64 0#64 emptyMem [(0x1000#64, 0#64)]
    execFnv1aAbi fnv1aHashU8Bytes [] (fnv1aLinearFuel 1) initBad = none := by
  intro initBad
  unfold execFnv1aAbi fnv1aHashU8Bytes
  rw [decodeFnv1aProgram_buildFnv1aBytes fnv1aStdParams]
  dsimp only [fnv1aLinearFuel, initBad, defaultMemAbiInit, initMemStateFromAbi]
  rw [step_mov64RI (by rfl : findFnv1aInstr (fnv1aProgDecoded fnv1aStdParams) 0x00 =
        some ⟨0x00, 0x0A, .mov64RI .rax fnv1aOffsetBasis⟩)]
  rw [step_test64RR (by rfl : findFnv1aInstr (fnv1aProgDecoded fnv1aStdParams) 0x0A =
        some ⟨0x0A, 0x0D, .test64RR .rsi .rsi⟩)]
  rw [step_jcc (by rfl : findFnv1aInstr (fnv1aProgDecoded fnv1aStdParams) 0x0D =
        some ⟨0x0D, 0x0F, .jcc .le 0x2E⟩) (by decide : evalCond .le _ = some false)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [step_mov64RI (by rfl : findFnv1aInstr (fnv1aProgDecoded fnv1aStdParams) 0x0F =
        some ⟨0x0F, 0x19, .mov64RI .r8 fnv1aPrime⟩)]
  rw [step_xor32RR (by rfl : findFnv1aInstr (fnv1aProgDecoded fnv1aStdParams) 0x19 =
        some ⟨0x19, 0x1B, .xor32RR .rcx .rcx⟩)]
  rw [step_loadZx8 (by rfl : findFnv1aInstr (fnv1aProgDecoded fnv1aStdParams) 0x1B =
        some ⟨0x1B, 0x1F, .loadZx8 .rdx { base := some .rdi, index := some (.rcx, 0), disp := none }⟩)]
  rw [step_xor64RR (by rfl : findFnv1aInstr (fnv1aProgDecoded fnv1aStdParams) 0x1F =
        some ⟨0x1F, 0x22, .xor64RR .rax .rdx⟩)]
  rw [step_imul64RR (by rfl : findFnv1aInstr (fnv1aProgDecoded fnv1aStdParams) 0x22 =
        some ⟨0x22, 0x26, .imul64RR .rax .r8⟩)]
  rw [step_inc64R (by rfl : findFnv1aInstr (fnv1aProgDecoded fnv1aStdParams) 0x26 =
        some ⟨0x26, 0x29, .inc64R .rcx⟩)]
  rw [step_cmp64RR (by rfl : findFnv1aInstr (fnv1aProgDecoded fnv1aStdParams) 0x29 =
        some ⟨0x29, 0x2C, .cmp64RR .rcx .rsi⟩)]
  rw [step_jcc (by rfl : findFnv1aInstr (fnv1aProgDecoded fnv1aStdParams) 0x2C =
        some ⟨0x2C, 0x2E, .jcc .b 0x1B⟩) (by decide : evalCond .b _ = some false)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact step_ret_fault (by rfl : findFnv1aInstr (fnv1aProgDecoded fnv1aStdParams) 0x2E =
        some ⟨0x2E, 0x2F, .ret⟩) (by decide)

end X86_64Fnv1aSem
