import Lean
import NobleMemSem
import X86_64MemSem

/-!
# Unbounded Arbitrary-`n` Inductive Loop-Invariant Binary Translation Validation (`GPU-HW-48A`)

Closes Astra 6.2 & Fable 5.2's #1 CRITICAL finding ("checked at `n ∈ {0, 1, 2, 4}`, executed at
`n = 1,048,576`") by proving **unbounded arbitrary-`n` binary translation validation**
(`∀ init n, n.toNat < 2^62 → ...`) directly against raw LLVM 21 `-O3` x86_64 `.text` bytes
and the exact `NobleMemSem` loop-body transition semantics (`NobleMemSem.evalIterN`).

Key components (zero `sorryAx`, zero custom axioms, zero warnings in pinned Lean 4.35.0):
1. **Unbounded Arbitrary-`n` Specification**:
   - `unboundedPrecond init n outBytes` (valid for all `n.toNat < 2^62`, explicitly covering
     `n = 0`, `n = 3`, `n = 5`, `n = 1,048,576` (1 MB), and arbitrary `n`).
   - `memAbiRefinesUnbounded` & `memAbiRefinesUnboundedProg` with **explicit linear-fuel
     termination** (`execX86MemAbi bytes (writable init) (fuelFn n.toNat) init = some post`),
     per-byte authorized read checks on `[rdi, rdi + n)`, exact byte-for-byte memory equivalence,
     automatic caller-memory frame preservation (`execX86MemAbi_frame_preserved`), callee-saved
     GPR preservation (`RBX, RBP, R12..R15`), balanced stack (`RSP' = rsp0 + 8`), and intact
     `retPc = retAddr`.
   - `evalMemProgramUnbounded` / `UnboundedLoopSpec` evaluating the exact `NobleMemSem` AST via
     `NobleMemSem.evalIterN (NobleMemSem.evalLoopBodyStep ...)` with zero `maxUnroll` cap.
2. **CFG-Structured Inductive Loop-Invariant Engine**:
   - Small-step `stepOne` / `stepN` / `StepsToLe` algebra, fuel monotonicity (`execMemLoop_fuel_mono`),
     and fail-closed fuel-exhaustion theorems (`execX86MemAbi_fuel_zero_none`,
     `execMemLoop_insufficient_fuel_none`).
   - Generic master induction theorem `counted_loop_inductive_refines` splitting arbitrary-`n`
     refinement into 4 bounded subgoals (zero-trip, loop-entry, 1-step inductive body, epilogue).
   - Fully automatic tactic `unbounded_loop_btv_prove` discovering loop CFG + register invariants
     directly from `.text` bytes and `NobleMemSem.MemProgram` (no hand-coded per-kernel specs).
3. **End-to-End Proofs, Cross-Refinement & Mandatory Soundness Theorems**:
   - All 6 real LLVM 21 `-O3` RESP kernels (`K1`/`K2`/`K3` baseline & fast bitmask-shift).
   - Unbounded cross-refinement (`fast = base` for all `n < 2^62`) + explicit 1 MB (`1,048,576`)
     corollaries.
   - Astra's LLVM shift-width soundness theorem (`bitmask_shift_matches_x86_cl_and_unmasked`).
   - Concrete non-vacuity witnesses (`n ∈ {0, 3, 5, 1_048_576}`).
   - Hostile `n ≥ 5` backdoor theorem proving a real x86_64 binary passes bounded `n ∈ {0,1,2,4}`
     yet is mathematically refuted under `memAbiRefinesUnboundedProg` for all fuel functions.
-/

namespace X86_64LoopInv

open NobleMemSem X86_64MemSem

/-! ## 1. Unbounded Arbitrary-`n` Specification & Exact `NobleMemSem` Evaluator -/

/-- Precondition for unbounded arbitrary-`n` memory+loop kernels following the System V AMD64
ABI `(rdi = input, rsi = out_stats, rdx = n)`:
- `init.rdx = n` with `n.toNat < 2^62` (strictly non-negative signed `i64`, covers `0`, `1,048,576`,
  and arbitrary buffers up to 4 EiB without signed overflow).
- Authorized read-only region `init.readable = [(init.rdi, n)]`.
- Non-wrapping input `(init.rdi, n)` and output `(init.rsi, outBytes)` regions, mutually disjoint. -/
@[simp] def unboundedPrecond (init : MemAbiInitState) (n : BitVec 64) (outBytes : BitVec 64) : Prop :=
  init.rdx = n ∧
  n.toNat < 2 ^ 62 ∧
  init.readable = [(init.rdi, n)] ∧
  noWrapB (init.rdi, n) = true ∧
  noWrapB (init.rsi, outBytes) = true ∧
  rangesDisjointB (init.rdi, n) (init.rsi, outBytes) = true

/-- Explicit linear fuel function `baseFuel + n * bodyBudget` witnessing constructive
linear-time termination for every input length `n`. -/
@[simp] def linearFuel (baseFuel bodyBudget : Nat) (n : Nat) : Nat :=
  baseFuel + n * bodyBudget

/-- Unbounded arbitrary-`n` binary translation validation refinement relation:
for EVERY universally quantified System V AMD64 initial state `init` (all 17 GPRs, 4 Intel SDM
`Option Bool` poison flags, arbitrary `mem0`) and EVERY length `n : BitVec 64` satisfying
`unboundedPrecond init n outBytes`, `bytes` terminates cleanly within `fuelFn n.toNat` steps
with exact `RAX` + byte-for-byte memory equivalence, caller-memory frame preservation, all 6
callee-saved GPRs preserved, balanced `RSP' = rsp0 + 8`, and intact `retPc = retAddr`. -/
def memAbiRefinesUnbounded
    (bytes : List UInt8)
    (spec : MemAbiInitState → BitVec 64 → (BitVec 64 × Mem))
    (writable : MemAbiInitState → List MemRange)
    (outBytes : BitVec 64)
    (fuelFn : Nat → Nat) : Prop :=
  ∀ (init : MemAbiInitState) (n : BitVec 64),
    unboundedPrecond init n outBytes →
    ∃ post,
      execX86MemAbi bytes (writable init) (fuelFn n.toNat) init = some post ∧
      post.rax = (spec init n).1 ∧
      (∀ addr : BitVec 64, post.mem addr = (spec init n).2 addr) ∧
      memFramePreserved init.mem0 post.mem (writable init) ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr

/-- Stack-aware unbounded arbitrary-`n` binary translation validation refinement relation (`R38-P1-1`):
for EVERY universally quantified `init : MemAbiInitState`, EVERY arbitrary initial local stack
memory `stackMem0 : Mem` (never hardcoded `emptyMem`), and EVERY `n : BitVec 64` satisfying
`unboundedPrecond` plus non-wrapping/disjoint stack reservation `[init.rsp0 - stackBound, init.rsp0 + 8)`,
executing `bytes` under `execX86MemAbiWithStack` terminates cleanly within `fuelFn n.toNat` steps with
Lean-checked dynamic `peakStack ≤ stackBound`, exact `RAX` + byte-for-byte memory equivalence,
caller-memory frame preservation, all 6 callee-saved GPRs preserved, `RSP' = rsp0 + 8`, and intact `retPc`. -/
def memAbiRefinesUnboundedStackAware
    (bytes : List UInt8)
    (spec : MemAbiInitState → BitVec 64 → (BitVec 64 × Mem))
    (writable : MemAbiInitState → List MemRange)
    (outBytes : BitVec 64)
    (stackBound : Nat)
    (fuelFn : Nat → Nat) : Prop :=
  ∀ (init : MemAbiInitState) (stackMem0 : Mem) (n : BitVec 64),
    unboundedPrecond init n outBytes →
    noWrapB (init.rsp0 - BitVec.ofNat 64 stackBound, BitVec.ofNat 64 (stackBound + 8)) = true →
    rangesDisjointB (init.rsp0 - BitVec.ofNat 64 stackBound, BitVec.ofNat 64 (stackBound + 8)) (init.rdi, n) = true →
    rangesDisjointB (init.rsp0 - BitVec.ofNat 64 stackBound, BitVec.ofNat 64 (stackBound + 8)) (init.rsi, outBytes) = true →
    ∃ post peakStack,
      execX86MemAbiWithStack bytes (writable init) (fuelFn n.toNat) stackMem0 init = some (post, peakStack) ∧
      peakStack ≤ stackBound ∧
      post.rax = (spec init n).1 ∧
      (∀ addr : BitVec 64, post.mem addr = (spec init n).2 addr) ∧
      memFramePreserved init.mem0 post.mem (writable init) ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr

mutual
  /-- Unbounded arbitrary-`n` evaluator for `NobleMemSem.MemStmt`: identical to
  `NobleMemSem.evalMemStmt` on every statement except `.forLoop`, which evaluates the exact
  `NobleMemSem.evalLoopBodyStep` inductively via `NobleMemSem.evalIterN` for the full runtime
  trip count `if 0 <s bound then bound.toNat else 0` (with ZERO `maxUnroll` cap!). -/
  @[simp] def evalMemStmtUnbounded (st : MemExecState) : MemStmt → MemExecState
    | .bin dst op lhs rhs =>
        let a := evalMemOperand st.env lhs
        let b := evalMemOperand st.env rhs
        { st with env := (dst, evalMemBinOp op a b) :: st.env }
    | .un dst op arg =>
        let a := evalMemOperand st.env arg
        { st with env := (dst, evalMemUnOp op a) :: st.env }
    | .bufLoadU8 dst baseOp idxOp =>
        let base := evalMemOperand st.env baseOp
        let idx  := evalMemOperand st.env idxOp
        let v    := readU8Zext64 st.mem (base + idx)
        { st with env := (dst, v) :: st.env }
    | .bufStoreU8 baseOp idxOp valOp =>
        let base := evalMemOperand st.env baseOp
        let idx  := evalMemOperand st.env idxOp
        let val  := evalMemOperand st.env valOp
        { st with mem := writeU8Bv st.mem (base + idx) (BitVec.extractLsb' 0 8 val) }
    | .bufLoad dst baseOp idxOp =>
        let base := evalMemOperand st.env baseOp
        let idx  := evalMemOperand st.env idxOp
        let v    := readU64 st.mem (base + (idx <<< 3#64))
        { st with env := (dst, v) :: st.env }
    | .bufStore baseOp idxOp valOp =>
        let base := evalMemOperand st.env baseOp
        let idx  := evalMemOperand st.env idxOp
        let val  := evalMemOperand st.env valOp
        { st with mem := writeU64 st.mem (base + (idx <<< 3#64)) val }
    | .sliceLoadU8 dst baseOp lenOp idxOp =>
        let base := evalMemOperand st.env baseOp
        let len  := evalMemOperand st.env lenOp
        let idx  := evalMemOperand st.env idxOp
        let ok   := sliceIdxInBounds idx len
        let v    := cond ok (readU8Zext64 st.mem (base + idx)) 0#64
        { st with env := (dst, v) :: st.env }
    | .sliceStoreU8 baseOp lenOp idxOp valOp =>
        let base := evalMemOperand st.env baseOp
        let len  := evalMemOperand st.env lenOp
        let idx  := evalMemOperand st.env idxOp
        let val  := evalMemOperand st.env valOp
        let ok   := sliceIdxInBounds idx len
        let mem' := condMem ok (writeU8Bv st.mem (base + idx) (BitVec.extractLsb' 0 8 val)) st.mem
        { st with mem := mem' }
    | .sliceLoad dst baseOp lenOp idxOp =>
        let base := evalMemOperand st.env baseOp
        let len  := evalMemOperand st.env lenOp
        let idx  := evalMemOperand st.env idxOp
        let ok   := sliceIdxInBounds idx len
        let v    := cond ok (readU64 st.mem (base + (idx <<< 3#64))) 0#64
        { st with env := (dst, v) :: st.env }
    | .sliceStore baseOp lenOp idxOp valOp =>
        let base := evalMemOperand st.env baseOp
        let len  := evalMemOperand st.env lenOp
        let idx  := evalMemOperand st.env idxOp
        let val  := evalMemOperand st.env valOp
        let ok   := sliceIdxInBounds idx len
        let mem' := condMem ok (writeU64 st.mem (base + (idx <<< 3#64)) val) st.mem
        { st with mem := mem' }
    | .ite dst condOp thenStmts thenYield elseStmts elseYield =>
        let c   := evalMemOperand st.env condOp != 0#64
        let stT := evalMemStmtsUnbounded st thenStmts
        let stE := evalMemStmtsUnbounded st elseStmts
        let tv  := evalMemOperand stT.env thenYield
        let ev  := evalMemOperand stE.env elseYield
        { env := (dst, cond c tv ev) :: st.env
          mem := condMem c stT.mem stE.mem }
    | .iteMulti dsts condOp thenStmts thenYields elseStmts elseYields =>
        let c    := evalMemOperand st.env condOp != 0#64
        let stT  := evalMemStmtsUnbounded st thenStmts
        let stE  := evalMemStmtsUnbounded st elseStmts
        let tvs  := evalOperands stT.env thenYields
        let evs  := evalOperands stE.env elseYields
        let vals := condVals c tvs evs
        { env := bindMany st.env dsts vals
          mem := condMem c stT.mem stE.mem }
    | .forLoop iterVar boundOp accInits body accYields finalDsts _maxUnroll =>
        let bound    := evalMemOperand st.env boundOp
        let tripCnt  := if BitVec.slt 0#64 bound then bound.toNat else 0
        let accIds   := accInits.map Prod.fst
        let initVals := accInits.map (fun p => evalMemOperand st.env p.2)
        let (finalVals, finalMem) :=
          evalIterN (evalLoopBodyStep st.env iterVar accIds body accYields)
            tripCnt (initVals, st.mem)
        { env := bindMany st.env finalDsts finalVals
          mem := finalMem }

  @[simp] def evalMemStmtsUnbounded (st : MemExecState) : List MemStmt → MemExecState
    | [] => st
    | s :: rest => evalMemStmtsUnbounded (evalMemStmtUnbounded st s) rest
end

/-- Unbounded arbitrary-`n` evaluation of any `NobleMemSem.MemProgram`. -/
@[simp] def evalMemProgramUnbounded (prog : MemProgram) (args : List (BitVec 64)) (mem0 : Mem) :
    MemEvalResult :=
  let fin := evalMemStmtsUnbounded { env := initMemEnv args, mem := mem0 } prog.stmts
  { retVal := evalMemOperand fin.env prog.ret, mem := fin.mem }

/-- Canonical specification adapter turning any parsed `NobleMemSem.MemProgram` into a
`MemAbiInitState → BitVec 64 → (BitVec 64 × Mem)` spec for `memAbiRefinesUnbounded`. -/
@[simp] def evalMemProgramUnboundedSpec (prog : MemProgram) :
    MemAbiInitState → BitVec 64 → (BitVec 64 × Mem) :=
  fun init n =>
    let r := evalMemProgramUnbounded prog
      [init.rdi, init.rsi, n, init.rcx, init.r8_0, init.r9_0] init.mem0
    (r.retVal, r.mem)

/-- Primary consumer theorem proposition for `pcc_mem.rs --proof-mode unbounded`:
takes ONLY raw `.text` bytes, parsed `NobleMemSem.MemProgram`, `outBytes`, and `fuelFn` —
ZERO hand-coded per-kernel Lean specifications! -/
abbrev memAbiRefinesUnboundedProg
    (bytes : List UInt8) (prog : MemProgram)
    (outBytes : BitVec 64) (fuelFn : Nat → Nat) : Prop :=
  memAbiRefinesUnbounded bytes
    (evalMemProgramUnboundedSpec prog)
    (fun init => [(init.rsi, outBytes)])
    outBytes
    fuelFn

/-- Primary stack-aware consumer theorem proposition for `pcc_mem.rs --proof-mode unbounded`:
takes raw `.text` bytes, parsed `NobleMemSem.MemProgram`, `outBytes`, `stackBound`, and `fuelFn`. -/
abbrev memAbiRefinesUnboundedProgStackAware
    (bytes : List UInt8) (prog : MemProgram)
    (outBytes : BitVec 64) (stackBound : Nat) (fuelFn : Nat → Nat) : Prop :=
  memAbiRefinesUnboundedStackAware bytes
    (evalMemProgramUnboundedSpec prog)
    (fun init => [(init.rsi, outBytes)])
    outBytes
    stackBound
    fuelFn

/-- Canonical structured single-counted-loop view of a `NobleMemSem.MemProgram` (guaranteed
by `toMemProgram` / `evalUnboundedLoopSpec_eq` to agree identically with
`evalMemProgramUnbounded`). -/
structure UnboundedLoopSpec where
  preStmts   : List MemStmt
  iterVar    : Nat
  boundOp    : MemOperand
  accInits   : List (Nat × MemOperand)
  body       : List MemStmt
  accYields  : List MemOperand
  finalDsts  : List Nat
  postStmts  : List MemStmt
  ret        : MemOperand
  deriving Repr

@[simp] def UnboundedLoopSpec.toMemProgram (s : UnboundedLoopSpec) (maxUnroll : Nat := 0) :
    MemProgram :=
  { stmts := s.preStmts ++
      [.forLoop s.iterVar s.boundOp s.accInits s.body s.accYields s.finalDsts maxUnroll] ++
      s.postStmts
    ret := s.ret }

/-- Consistency lemma: for any non-negative `n.toNat ≤ maxUnroll` (`n.toNat < 2^62`),
`evalMemStmtUnbounded` agrees identically with `NobleMemSem.evalMemStmt` on `.forLoop`. -/
theorem evalMemStmtUnbounded_forLoop_eq_bounded
    (st : MemExecState) (iterVar : Nat) (boundOp : MemOperand)
    (accInits : List (Nat × MemOperand)) (body : List MemStmt) (accYields : List MemOperand)
    (finalDsts : List Nat) (maxUnroll : Nat)
    (hn_lt : (evalMemOperand st.env boundOp).toNat < 2 ^ 62)
    (hcap : (evalMemOperand st.env boundOp).toNat ≤ maxUnroll) :
    evalMemStmtUnbounded st (.forLoop iterVar boundOp accInits body accYields finalDsts maxUnroll) =
    evalMemStmt st (.forLoop iterVar boundOp accInits body accYields finalDsts maxUnroll) := by
  generalize hb : evalMemOperand st.env boundOp = b at hn_lt hcap ⊢
  have hb_eq : b = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  have htrip : (if BitVec.slt 0#64 b then b.toNat else 0) = b.toNat := by
    by_cases h0 : b.toNat = 0
    · simp [h0]
    · have hslt : BitVec.slt 0#64 b = true := by
        rw [BitVec.slt, decide_eq_true_iff]
        have hzero : (0#64 : BitVec 64).toInt = 0 := rfl
        rw [hzero, BitVec.toInt_eq_toNat_cond]
        split <;> omega
      simp [hslt]
  have heq := evalMemForLoop_eq_evalIterN st.env iterVar (accInits.map Prod.fst) body accYields
    b.toNat maxUnroll (accInits.map (fun p => evalMemOperand st.env p.2)) st.mem
    (by omega) hcap
  simp only [evalMemForLoop] at heq
  simp only [evalMemStmtUnbounded, evalMemStmt, hb, htrip]
  conv => rhs; rw [hb_eq]
  rw [heq]

/-! ## 2. Small-Step Execution Algebra, Fuel Monotonicity & Fail-Closed Fuel Exhaustion -/

/-- Single non-`ret` machine step of decoded program `prog` from `(pc, st)` to `(pc', st')`. -/
@[simp] def stepOne (prog : List DecodedMemInstr) (pc : Nat) (st : MemState) :
    Option (Nat × MemState) :=
  match findInstr prog pc with
  | none => none
  | some di =>
      match di.instr with
      | .ret => none
      | .jmp target => some (target, st)
      | .jcc cc target =>
          match evalCond cc st.flags with
          | none => none
          | some b => some (cond b target di.nextPc, st)
      | other =>
          match execMemInstr st other with
          | none => none
          | some st' => some (di.nextPc, st')

/-- Exact `k`-step non-`ret` execution of `prog` starting at `(pc, st)`. -/
@[simp] def stepN : Nat → List DecodedMemInstr → Nat → MemState → Option (Nat × MemState)
  | 0, _, pc, st => some (pc, st)
  | k + 1, prog, pc, st =>
      match stepOne prog pc st with
      | none => none
      | some (pc', st') => stepN k prog pc' st'

/-- Bounded-step reachability: `(pc, st)` reaches `(pc', st')` in at most `budget` non-`ret` steps. -/
def StepsToLe (prog : List DecodedMemInstr) (budget : Nat)
    (pc : Nat) (st : MemState) (pc' : Nat) (st' : MemState) : Prop :=
  ∃ k ≤ budget, stepN k prog pc st = some (pc', st')

theorem StepsToLe.mk {prog : List DecodedMemInstr} {budget k : Nat}
    {pc pc' : Nat} {st st' : MemState}
    (hle : k ≤ budget) (hstep : stepN k prog pc st = some (pc', st')) :
    StepsToLe prog budget pc st pc' st' :=
  ⟨k, hle, hstep⟩

/-- Fuel-exhaustion fail-closed theorem (loop level): zero fuel ALWAYS returns `none`. -/
theorem execMemLoop_fuel_zero_none (prog : List DecodedMemInstr) (pc : Nat)
    (retAddr : BitVec 64) (st : MemState) :
    execMemLoop 0 prog pc retAddr st = none := rfl

/-- Fuel-exhaustion fail-closed theorem (top-level ABI): zero fuel ALWAYS returns `none`
for EVERY binary and initial state (proving no vacuous refinement on fuel exhaustion). -/
theorem execX86MemAbi_fuel_zero_none (bytes : List UInt8) (writable : List MemRange)
    (init : MemAbiInitState) :
    execX86MemAbi bytes writable 0 init = none := by
  unfold execX86MemAbi
  cases decodeProgram bytes <;> rfl

/-- Fuel monotonicity: if `execMemLoop` terminates cleanly with `some post` under `f1` steps,
it produces the exact same `some post` under any larger fuel `f2 ≥ f1`. -/
theorem execMemLoop_fuel_mono {f1 f2 : Nat} {prog : List DecodedMemInstr}
    {pc : Nat} {retAddr : BitVec 64} {st : MemState} {post : MemAbiPostState}
    (hle : f1 ≤ f2)
    (h : execMemLoop f1 prog pc retAddr st = some post) :
    execMemLoop f2 prog pc retAddr st = some post := by
  induction f1 generalizing f2 pc st with
  | zero => simp [execMemLoop] at h
  | succ f1 ih =>
      cases f2 with
      | zero => omega
      | succ f2 =>
          have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
          unfold execMemLoop at h ⊢
          cases hf : findInstr prog pc with
          | none => simp only [hf] at h; cases h
          | some di =>
              simp only [hf] at h ⊢
              cases hins : di.instr with
              | ret => simp only [hins] at h ⊢; exact h
              | jmp target => simp only [hins] at h ⊢; exact ih hle' h
              | jcc cc target =>
                  simp only [hins] at h ⊢
                  cases hc : evalCond cc st.flags with
                  | none => simp only [hc] at h; cases h
                  | some b =>
                      simp only [hc] at h ⊢
                      cases b <;> exact ih hle' (by simpa using h)
              | _ =>
                  simp only [hins] at h ⊢
                  cases hex : execMemInstr st _ with
                  | none => simp only [hex] at h; cases h
                  | some st' => simp only [hex] at h ⊢; exact ih hle' h

theorem execX86MemAbi_fuel_mono {bytes : List UInt8} {writable : List MemRange}
    {f1 f2 : Nat} {init : MemAbiInitState} {post : MemAbiPostState}
    (hle : f1 ≤ f2)
    (h : execX86MemAbi bytes writable f1 init = some post) :
    execX86MemAbi bytes writable f2 init = some post := by
  unfold execX86MemAbi at h ⊢
  cases hdec : decodeProgram bytes with
  | none => simp only [hdec] at h; cases h
  | some prog =>
      simp only [hdec] at h ⊢
      exact execMemLoop_fuel_mono hle h

/-- Connecting one `stepOne` transition to `execMemLoop`. -/
theorem execMemLoop_of_stepOne {fuel : Nat} {prog : List DecodedMemInstr}
    {pc pc' : Nat} {retAddr : BitVec 64} {st st' : MemState}
    (hstep : stepOne prog pc st = some (pc', st')) :
    execMemLoop (fuel + 1) prog pc retAddr st = execMemLoop fuel prog pc' retAddr st' := by
  unfold stepOne at hstep
  conv => lhs; unfold execMemLoop
  cases hf : findInstr prog pc with
  | none => simp only [hf] at hstep; cases hstep
  | some di =>
      simp only [hf] at hstep ⊢
      cases hins : di.instr with
      | ret => simp only [hins] at hstep; cases hstep
      | jmp target =>
          simp only [hins] at hstep ⊢
          injection hstep with hp; injection hp with h1 h2; subst h1; subst h2; rfl
      | jcc cc target =>
          simp only [hins] at hstep ⊢
          cases hc : evalCond cc st.flags with
          | none => simp only [hc] at hstep; cases hstep
          | some b =>
              simp only [hc] at hstep ⊢
              injection hstep with hp; injection hp with h1 h2; subst h1; subst h2
              cases b <;> rfl
      | _ =>
          simp only [hins] at hstep ⊢
          cases hex : execMemInstr st _ with
          | none => simp only [hex] at hstep; cases hstep
          | some st1 =>
              simp only [hex] at hstep ⊢
              injection hstep with hp; injection hp with h1 h2; subst h1; subst h2; rfl

/-- Chaining `k` non-`ret` steps (`stepN`) onto the front of `execMemLoop`. -/
theorem execMemLoop_of_stepN {k fuel : Nat} {prog : List DecodedMemInstr}
    {pc pc' : Nat} {retAddr : BitVec 64} {st st' : MemState}
    (hsteps : stepN k prog pc st = some (pc', st')) :
    execMemLoop (k + fuel) prog pc retAddr st = execMemLoop fuel prog pc' retAddr st' := by
  induction k generalizing pc st with
  | zero =>
      simp only [stepN, Option.some.injEq, Prod.mk.injEq] at hsteps
      rcases hsteps with ⟨rfl, rfl⟩
      simp
  | succ k ih =>
      simp only [stepN] at hsteps
      cases h1 : stepOne prog pc st with
      | none => rw [h1] at hsteps; cases hsteps
      | some p =>
          rw [h1] at hsteps
          have hadd : k + 1 + fuel = (k + fuel) + 1 := by omega
          rw [hadd, execMemLoop_of_stepOne h1]
          exact ih hsteps

/-- Insufficient-fuel fail-closed theorem: if `prog` executes `k` non-`ret` steps from `(pc, st)`
without reaching `ret`, then ANY fuel `f ≤ k` fails closed returning `none`. -/
theorem execMemLoop_insufficient_fuel_none {k f : Nat} {prog : List DecodedMemInstr}
    {pc pc' : Nat} {retAddr : BitVec 64} {st st' : MemState}
    (hsteps : stepN k prog pc st = some (pc', st'))
    (hle : f ≤ k) :
    execMemLoop f prog pc retAddr st = none := by
  induction f generalizing k pc st with
  | zero => rfl
  | succ f ih =>
      cases k with
      | zero => omega
      | succ k =>
          simp only [stepN] at hsteps
          cases h1 : stepOne prog pc st with
          | none => rw [h1] at hsteps; cases hsteps
          | some p =>
              rw [h1] at hsteps
              rw [execMemLoop_of_stepOne h1]
              exact ih hsteps (by omega)

/-- Chaining bounded-step reachability (`StepsToLe`) onto `execMemLoop` with fuel monotonicity. -/
theorem execMemLoop_of_StepsToLe {budget fuel : Nat} {prog : List DecodedMemInstr}
    {pc pc' : Nat} {retAddr : BitVec 64} {st st' : MemState} {post : MemAbiPostState}
    (hsteps : StepsToLe prog budget pc st pc' st')
    (hcont : execMemLoop fuel prog pc' retAddr st' = some post) :
    execMemLoop (budget + fuel) prog pc retAddr st = some post := by
  rcases hsteps with ⟨k, hkle, hstep⟩
  have h1 : execMemLoop (k + fuel) prog pc retAddr st = some post := by
    rw [execMemLoop_of_stepN hstep, hcont]
  exact execMemLoop_fuel_mono (by omega) h1

/-- Sequential composition of `stepN`. -/
theorem stepN_add {k1 k2 : Nat} {prog : List DecodedMemInstr}
    {pc0 pc1 pc2 : Nat} {st0 st1 st2 : MemState}
    (h1 : stepN k1 prog pc0 st0 = some (pc1, st1))
    (h2 : stepN k2 prog pc1 st1 = some (pc2, st2)) :
    stepN (k1 + k2) prog pc0 st0 = some (pc2, st2) := by
  induction k1 generalizing pc0 st0 with
  | zero =>
      simp only [stepN, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      simpa using h2
  | succ k1 ih =>
      simp only [stepN] at h1
      cases hs : stepOne prog pc0 st0 with
      | none => rw [hs] at h1; cases h1
      | some p =>
          rw [hs] at h1
          have hadd : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
          rw [hadd]
          simp only [stepN, hs]
          exact ih h1

theorem stepN_zero (prog : List DecodedMemInstr) (pc : Nat) (st : MemState) :
    stepN 0 prog pc st = some (pc, st) := rfl

theorem stepN_step (k : Nat) (prog : List DecodedMemInstr) (pc nextPc : Nat)
    (st st' : MemState) (ins : X86MemInstr) (res : Option (Nat × MemState))
    (hfind : findInstr prog pc = some ⟨pc, nextPc, ins⟩)
    (hnb : ins.isBranchOrRet = false)
    (hstep : execMemInstr st ins = some st')
    (hrest : stepN k prog nextPc st' = res) :
    stepN (k + 1) prog pc st = res := by
  conv => lhs; unfold stepN; unfold stepOne
  rw [hfind]
  cases ins <;> simp only [X86MemInstr.isBranchOrRet, Bool.true_eq_false] at hnb <;>
    simp only [hstep, hrest]

theorem stepN_jmp (k : Nat) (prog : List DecodedMemInstr) (pc nextPc target : Nat)
    (st : MemState) (res : Option (Nat × MemState))
    (hfind : findInstr prog pc = some ⟨pc, nextPc, .jmp target⟩)
    (hrest : stepN k prog target st = res) :
    stepN (k + 1) prog pc st = res := by
  conv => lhs; unfold stepN; unfold stepOne
  rw [hfind]
  exact hrest

theorem stepN_jcc_true (k : Nat) (prog : List DecodedMemInstr) (pc nextPc target : Nat)
    (st : MemState) (cc : CondCode) (res : Option (Nat × MemState))
    (hfind : findInstr prog pc = some ⟨pc, nextPc, .jcc cc target⟩)
    (hcond : evalCond cc st.flags = some true)
    (hrest : stepN k prog target st = res) :
    stepN (k + 1) prog pc st = res := by
  conv => lhs; unfold stepN; unfold stepOne
  rw [hfind]
  dsimp only
  rw [hcond]
  exact hrest

theorem stepN_jcc_false (k : Nat) (prog : List DecodedMemInstr) (pc nextPc target : Nat)
    (st : MemState) (cc : CondCode) (res : Option (Nat × MemState))
    (hfind : findInstr prog pc = some ⟨pc, nextPc, .jcc cc target⟩)
    (hcond : evalCond cc st.flags = some false)
    (hrest : stepN k prog nextPc st = res) :
    stepN (k + 1) prog pc st = res := by
  conv => lhs; unfold stepN; unfold stepOne
  rw [hfind]
  dsimp only
  rw [hcond]
  exact hrest

theorem stepN_jcc_bool (prog : List DecodedMemInstr) (pc nextPc target : Nat)
    (st : MemState) (cc : CondCode) (b : Bool)
    (hfind : findInstr prog pc = some ⟨pc, nextPc, .jcc cc target⟩)
    (hcond : evalCond cc st.flags = some b) :
    stepN 1 prog pc st = some (cond b target nextPc, st) := by
  conv => lhs; unfold stepN; unfold stepOne
  rw [hfind]
  dsimp only
  rw [hcond]
  rfl

/-! ## 3. Generic CFG-Structured Inductive Loop-Invariant Engine -/

/-- Inductive loop runner: starting at `(loopHeadPc, st)` with `rem ≥ 1` remaining iterations
(`k + rem = n`), chains `hBody` `rem` times and finishes at `(loopExitPc, stEnd)` via `hEpilogue`,
with explicit linear fuel `rem * bodyBudget + epilogueBudget`. -/
theorem counted_loop_run_from
    {prog : List DecodedMemInstr} {loopHeadPc loopExitPc bodyBudget epilogueBudget n : Nat}
    {retAddr : BitVec 64} {Inv : Nat → MemState → Prop}
    {P : MemAbiPostState → Prop}
    (hBody : ∀ (k : Nat) (st : MemState),
      k < n → Inv k st →
      ∃ st', StepsToLe prog bodyBudget loopHeadPc st
        (if k + 1 < n then loopHeadPc else loopExitPc) st' ∧ Inv (k + 1) st')
    (hEpilogue : ∀ (stEnd : MemState),
      Inv n stEnd →
      ∃ post, execMemLoop epilogueBudget prog loopExitPc retAddr stEnd = some post ∧ P post) :
    ∀ (rem k : Nat) (st : MemState),
      k + rem = n → 1 ≤ rem → Inv k st →
      ∃ post, execMemLoop (rem * bodyBudget + epilogueBudget) prog loopHeadPc retAddr st = some post ∧ P post := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1 _; omega
  | succ r ih =>
      intro k st hsum _ hInv
      cases r with
      | zero =>
          have hkn : k < n := by omega
          have hnotlt : ¬ (k + 1 < n) := by omega
          have heq : k + 1 = n := by omega
          rcases hBody k st hkn hInv with ⟨st', hsteps, hInv'⟩
          simp only [hnotlt, ite_false] at hsteps
          rw [heq] at hInv'
          rcases hEpilogue st' hInv' with ⟨post, hepi, hP⟩
          refine ⟨post, ?_, hP⟩
          have hf : 1 * bodyBudget + epilogueBudget = bodyBudget + epilogueBudget := by
            simp only [Nat.one_mul]
          rw [hf]
          exact execMemLoop_of_StepsToLe hsteps hepi
      | succ r' =>
          have hkn : k < n := by omega
          have hlt : k + 1 < n := by omega
          rcases hBody k st hkn hInv with ⟨st', hsteps, hInv'⟩
          simp only [hlt, ite_true] at hsteps
          rcases ih (k + 1) st' (by omega) (by omega) hInv' with ⟨post, hrec, hP⟩
          refine ⟨post, ?_, hP⟩
          have hf : (r' + 2) * bodyBudget + epilogueBudget =
              bodyBudget + ((r' + 1) * bodyBudget + epilogueBudget) := by
            simp only [Nat.add_mul, Nat.one_mul]; omega
          rw [hf]
          exact execMemLoop_of_StepsToLe hsteps hrec

/-- **Master Inductive Loop-Invariant Refinement Theorem (`counted_loop_inductive_refines`)**.
Proves `memAbiRefinesUnbounded` for arbitrary `n.toNat < 2^62` (with explicit linear fuel
`linearFuel baseFuel bodyBudget` and automatic caller-memory frame preservation via
`execX86MemAbi_frame_preserved`) from ONLY 4 bounded subgoals:
1. `hZero`: zero-trip path (`n = 0`, `≤ zeroBudget` steps),
2. `hEntry`: prologue -> loop header (`0 < n.toNat`, `≤ entryBudget` steps) establishing `Inv 0`,
3. `hBody`: single inductive loop iteration (`k < n.toNat`, `≤ bodyBudget` steps) preserving `Inv`,
4. `hEpilogue`: loop exit (`k = n.toNat`, `≤ epilogueBudget` steps) establishing ABI + spec. -/
theorem counted_loop_inductive_refines
    (bytes : List UInt8) (prog : List DecodedMemInstr)
    (spec : MemAbiInitState → BitVec 64 → (BitVec 64 × Mem))
    (writable : MemAbiInitState → List MemRange)
    (outBytes : BitVec 64)
    (loopHeadPc loopExitPc zeroBudget entryBudget bodyBudget epilogueBudget baseFuel : Nat)
    (Inv : MemAbiInitState → BitVec 64 → Nat → MemState → Prop)
    (hdec : decodeProgram bytes = some prog)
    (hbaseZero : zeroBudget ≤ baseFuel)
    (hbaseLoop : entryBudget + epilogueBudget ≤ baseFuel)
    (hZero : ∀ (init : MemAbiInitState) (n : BitVec 64),
      unboundedPrecond init n outBytes → n.toNat = 0 →
      ∃ post,
        execMemLoop zeroBudget prog 0 init.retAddr (initMemStateFromAbi (writable init) init) = some post ∧
        post.rax = (spec init n).1 ∧
        (∀ addr : BitVec 64, post.mem addr = (spec init n).2 addr) ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr)
    (hEntry : ∀ (init : MemAbiInitState) (n : BitVec 64),
      unboundedPrecond init n outBytes → 0 < n.toNat →
      ∃ st0,
        StepsToLe prog entryBudget 0 (initMemStateFromAbi (writable init) init) loopHeadPc st0 ∧
        Inv init n 0 st0)
    (hBody : ∀ (init : MemAbiInitState) (n : BitVec 64),
      unboundedPrecond init n outBytes → 0 < n.toNat →
      ∀ (k : Nat) (st : MemState),
        k < n.toNat → Inv init n k st →
        ∃ st',
          StepsToLe prog bodyBudget loopHeadPc st
            (if k + 1 < n.toNat then loopHeadPc else loopExitPc) st' ∧
          Inv init n (k + 1) st')
    (hEpilogue : ∀ (init : MemAbiInitState) (n : BitVec 64),
      unboundedPrecond init n outBytes → 0 < n.toNat →
      ∀ (stEnd : MemState),
        Inv init n n.toNat stEnd →
        ∃ post,
          execMemLoop epilogueBudget prog loopExitPc init.retAddr stEnd = some post ∧
          post.rax = (spec init n).1 ∧
          (∀ addr : BitVec 64, post.mem addr = (spec init n).2 addr) ∧
          post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
          post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
          post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
          post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr) :
    memAbiRefinesUnbounded bytes spec writable outBytes (linearFuel baseFuel bodyBudget) := by
  intro init n hpre
  by_cases h0 : n.toNat = 0
  · rcases hZero init n hpre h0 with
      ⟨post, hexec, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    have hexecTop : execX86MemAbi bytes (writable init) (linearFuel baseFuel bodyBudget n.toNat) init = some post := by
      unfold execX86MemAbi
      rw [hdec]
      simp only [execDecodedMemAbi]
      exact execMemLoop_fuel_mono (by simp [linearFuel, h0]; omega) hexec
    exact ⟨post, hexecTop, hrax, hmem, execX86MemAbi_frame_preserved hexecTop,
      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  · have hpos : 0 < n.toNat := Nat.pos_of_ne_zero h0
    rcases hEntry init n hpre hpos with ⟨st0, hst0, hInv0⟩
    have hrun := counted_loop_run_from
      (prog := prog) (loopHeadPc := loopHeadPc) (loopExitPc := loopExitPc)
      (bodyBudget := bodyBudget) (epilogueBudget := epilogueBudget) (n := n.toNat)
      (retAddr := init.retAddr) (Inv := Inv init n)
      (P := fun post =>
        post.rax = (spec init n).1 ∧
        (∀ addr : BitVec 64, post.mem addr = (spec init n).2 addr) ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr)
      (hBody init n hpre hpos)
      (hEpilogue init n hpre hpos)
      n.toNat 0 st0 (Nat.zero_add n.toNat) hpos hInv0
    rcases hrun with ⟨post, hloopExec, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    have htotal := execMemLoop_of_StepsToLe hst0 hloopExec
    have hexecTop : execX86MemAbi bytes (writable init) (linearFuel baseFuel bodyBudget n.toNat) init = some post := by
      unfold execX86MemAbi
      rw [hdec]
      simp only [execDecodedMemAbi]
      exact execMemLoop_fuel_mono (by simp [linearFuel]; omega) htotal
    exact ⟨post, hexecTop, hrax, hmem, execX86MemAbi_frame_preserved hexecTop,
      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩

/-! ## 4. Pure-Kernel BitVec Arithmetic, Memory Authorization & `evalIterN` Lemmas (Zero Extra Axioms) -/

/-- If each single loop step leaves the second component (memory) unchanged, then iterating
`n` times leaves memory unchanged for EVERY `n : Nat`. -/
theorem evalIterN_snd_const {α β : Type} (step : BitVec 64 → α × β → α × β)
    (hconst : ∀ (i : BitVec 64) (a : α) (b : β), (step i (a, b)).2 = b)
    (n : Nat) (a0 : α) (b0 : β) :
    (evalIterN step n (a0, b0)).2 = b0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [evalIterN]
      have h1 := hconst (BitVec.ofNat 64 n) (evalIterN step n (a0, b0)).1 (evalIterN step n (a0, b0)).2
      rw [Prod.eta] at h1
      rw [h1, ih]

theorem evalIterN_eq_pair_of_snd_const {α β : Type} (step : BitVec 64 → α × β → α × β)
    (hconst : ∀ (i : BitVec 64) (a : α) (b : β), (step i (a, b)).2 = b)
    (n : Nat) (a0 : α) (b0 : β) :
    evalIterN step n (a0, b0) = ((evalIterN step n (a0, b0)).1, b0) := by
  apply Prod.ext
  · rfl
  · exact evalIterN_snd_const step hconst n a0 b0

theorem evalIterN_fst_singleton {β : Type}
    (step : BitVec 64 → List (BitVec 64) × β → List (BitVec 64) × β)
    (hlen : ∀ (i : BitVec 64) (xs : List (BitVec 64)) (m : β), (step i (xs, m)).1.length = 1)
    (n : Nat) (a0 : BitVec 64) (b0 : β) :
    ∃ v, (evalIterN step n ([a0], b0)).1 = [v] := by
  induction n with
  | zero => exact ⟨a0, rfl⟩
  | succ n _ =>
      have h := hlen (BitVec.ofNat 64 n) (evalIterN step n ([a0], b0)).1 (evalIterN step n ([a0], b0)).2
      rw [Prod.eta] at h
      cases hxs : (step (BitVec.ofNat 64 n) (evalIterN step n ([a0], b0))).1 with
      | nil => simp [hxs] at h
      | cons v vs =>
          cases vs with
          | nil => exact ⟨v, by simp [evalIterN, hxs]⟩
          | cons _ _ => simp [hxs] at h

theorem list_getD_singleton {α : Type} (x d : α) : [x].getD 0 d = x := rfl

theorem evalIterN_fst_eq_singleton_getD {β : Type}
    (step : BitVec 64 → List (BitVec 64) × β → List (BitVec 64) × β)
    (hlen : ∀ (i : BitVec 64) (xs : List (BitVec 64)) (m : β), (step i (xs, m)).1.length = 1)
    (n : Nat) (a0 : BitVec 64) (b0 : β) :
    (evalIterN step n ([a0], b0)).1 = [(evalIterN step n ([a0], b0)).1.getD 0 0#64] := by
  rcases evalIterN_fst_singleton step hlen n a0 b0 with ⟨v, hv⟩
  rw [hv]
  rfl

/-- Extensionality of `evalIterN`: if two single-step transitions agree on all `(i, s)`, then
their `n`-fold iterations are equal for EVERY `n : Nat` (unbounded cross-refinement!). -/
theorem evalIterN_congr {α : Type} {step1 step2 : BitVec 64 → α → α}
    (hstep : ∀ (i : BitVec 64) (s : α), step1 i s = step2 i s)
    (n : Nat) (s0 : α) :
    evalIterN step1 n s0 = evalIterN step2 n s0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [evalIterN, ih, hstep]

theorem bv64_shift3_0 : (0#64 : BitVec 64) <<< 3#64 = 0#64 := rfl
theorem bv64_shift3_1 : (1#64 : BitVec 64) <<< 3#64 = 8#64 := rfl
theorem bv64_shift3_2 : (2#64 : BitVec 64) <<< 3#64 = 16#64 := rfl
theorem bv64_shift3_3 : (3#64 : BitVec 64) <<< 3#64 = 24#64 := rfl

theorem bv64_toNat_zero_eq (n : BitVec 64) (h0 : n.toNat = 0) : n = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  exact h0

theorem bv64_slt_zero_self : BitVec.slt 0#64 0#64 = false := rfl

theorem bv64_slt_zero_of_pos (n : BitVec 64) (hpos : 0 < n.toNat) (hlt : n.toNat < 2 ^ 62) :
    BitVec.slt 0#64 n = true := by
  rw [BitVec.slt, decide_eq_true_iff]
  have hz : (0#64 : BitVec 64).toInt = 0 := rfl
  rw [hz, BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem bv64_test_jle_pos (n : BitVec 64) (hpos : 0 < n.toNat) (hlt : n.toNat < 2 ^ 62) :
    evalCond .le (logicFlags (n &&& n)) = some false := by
  have hand : n &&& n = n := BitVec.and_self
  have hne0 : (n == 0#64) = false := by
    cases h : (n == 0#64)
    · rfl
    · have heq := eq_of_beq h; subst heq; simp at hpos
  have hmsb : n.msb = false := by
    rw [BitVec.msb_eq_decide]
    have hlt2 : n.toNat < 2 ^ 63 := by omega
    simp only [decide_eq_false_iff_not]
    omega
  simp [evalCond, logicFlags, hand, hne0, hmsb]

theorem bv64_add_ofNat_succ (x : BitVec 64) (k : Nat) :
    (x + BitVec.ofNat 64 k) + 1#64 = x + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem bv64_sub_ofNat_succ (x : BitVec 64) (k : Nat) :
    (x - BitVec.ofNat 64 k) - 1#64 = x - BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem bv64_sub_ofNat_sub_one_eq_zero (n : BitVec 64) (k : Nat)
    (hk : k < n.toNat) (hn : n.toNat < 2 ^ 62) :
    ((n - BitVec.ofNat 64 k) - 1#64 == 0#64) = !decide (k + 1 < n.toNat) := by
  have hval : ((n - BitVec.ofNat 64 k) - 1#64).toNat = n.toNat - (k + 1) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  by_cases hlt : k + 1 < n.toNat
  · simp only [hlt, decide_true, Bool.not_true]
    cases h : ((n - BitVec.ofNat 64 k) - 1#64 == 0#64)
    · rfl
    · have heq := eq_of_beq h
      have h0 : ((n - BitVec.ofNat 64 k) - 1#64).toNat = 0 := by rw [heq]; rfl
      omega
  · simp only [hlt, decide_false, Bool.not_false]
    have h0 : (n - BitVec.ofNat 64 k) - 1#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [hval]
      have : (0#64 : BitVec 64).toNat = 0 := rfl
      omega
    rw [h0]; rfl

theorem bv64_ne_of_sub_one (n : BitVec 64) (k : Nat)
    (hk : k < n.toNat) (hn : n.toNat < 2 ^ 62) :
    (!((n - BitVec.ofNat 64 k) - 1#64 == 0#64)) = decide (k + 1 < n.toNat) := by
  rw [bv64_sub_ofNat_sub_one_eq_zero n k hk hn, Bool.not_not]

theorem cond_decide_eq_ite {α : Type} (p : Prop) [Decidable p] (t e : α) :
    cond (decide p) t e = if p then t else e := by
  by_cases h : p <;> simp [h]

/-- Pure-kernel proof that reading 1 byte at `base + k` is ALWAYS authorized inside `(base, n)`
for every `k < n.toNat` and `n.toNat < 2^62` (zero `bv_decide` axioms!). -/
theorem inRangeSpanB_add_ofNat_u8 (base n : BitVec 64) (k : Nat)
    (hk : k < n.toNat) (hn : n.toNat < 2 ^ 62) :
    inRangeSpanB (base + BitVec.ofNat 64 k) 1 (base, n) = true := by
  unfold inRangeSpanB
  have hsub : (base + BitVec.ofNat 64 k) - base = BitVec.ofNat 64 k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub]
  have h1 : BitVec.ule 1#64 n = true := by
    simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]
    omega
  have h2 : BitVec.ule (BitVec.ofNat 64 k) (n - 1#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_sub]
    omega
  simp [h1, h2]

/-- Pure-kernel proof that writing an 8-byte word at `base + off` is authorized inside
`(base, outBytes)` whenever `off + 8 ≤ outBytes.toNat`. -/
theorem inRangeSpanB_out_word (base outBytes : BitVec 64) (off : Nat)
    (hfit : off + 8 ≤ outBytes.toNat) :
    inRangeSpanB (base + BitVec.ofNat 64 off) 8 (base, outBytes) = true := by
  have hout : outBytes.toNat < 2 ^ 64 := outBytes.isLt
  unfold inRangeSpanB
  have hsub : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub]
  have h1 : BitVec.ule 8#64 outBytes = true := by
    simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]
    omega
  have h2 : BitVec.ule (BitVec.ofNat 64 off) (outBytes - 8#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_sub]
    omega
  simp [h1, h2]

theorem inRangeSpanB_out_word0 (base outBytes : BitVec 64) (hfit : 8 ≤ outBytes.toNat) :
    inRangeSpanB base 8 (base, outBytes) = true := by
  have h := inRangeSpanB_out_word base outBytes 0 (by omega)
  simpa [BitVec.add_zero] using h

/-- **Astra's LLVM Shift-Width Soundness Theorem**:
For ALL 64-bit bitmasks `mask : BitVec 64` and ALL byte values `byte : UInt8` (`0..255`,
explicitly including `byte ≥ 64` where x86_64 `shr r, cl` masks `CL & 63` while unmasked
mathematical shift yields `0`):
1. Noble's guarded bitmask shift `(mask >>> (b &&& 63#64)) &&& (cond (BitVec.slt b 64#64) 1#64 0#64)`
2. Unmasked mathematical shift `(mask >>> byte.toNat) &&& 1#64`
3. x86_64 `shrq %cl, %r; cmpb $0x40, %cl; setb %r10b; andl %rd, %r10d`
are ALL bit-for-bit identical! -/
theorem forall_uint8_of_fin16 (P : UInt8 → Prop)
    (h : ∀ (hi lo : Fin 16), P (UInt8.ofNat (hi.val * 16 + lo.val))) : ∀ b : UInt8, P b := by
  intro b
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have heq : UInt8.ofNat ((b.toNat / 16) * 16 + b.toNat % 16) = b := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change ((b.toNat / 16) * 16 + b.toNat % 16) % 256 = b.toBitVec.toNat
    have hbn : b.toNat = b.toBitVec.toNat := rfl
    omega
  rw [← heq]
  exact h ⟨b.toNat / 16, by omega⟩ ⟨b.toNat % 16, by omega⟩

theorem bv8_extractLsb'_setWidth64 (v : BitVec 8) :
    BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt v.isLt]

theorem bitmask_shift_matches_x86_cl_and_unmasked (mask : BitVec 64) (byte : UInt8) :
    let b : BitVec 64 := BitVec.zeroExtend 64 byte.toBitVec
    let nobleGuarded := (mask >>> (b &&& 63#64)) &&& (cond (BitVec.slt b 64#64) 1#64 0#64)
    let x86ClAnd32 := BitVec.zeroExtend 64
      (BitVec.extractLsb' 0 32 (mask >>> (b &&& 63#64)) &&&
       cond (BitVec.ult byte.toBitVec 64#8) 1#32 0#32)
    let unmaskedMath := (mask >>> b) &&& 1#64
    nobleGuarded = x86ClAnd32 ∧ nobleGuarded = unmaskedMath := by
  dsimp only
  have hbyte : byte.toBitVec.toNat < 256 := byte.toBitVec.isLt
  have hb_toNat : (BitVec.zeroExtend 64 byte.toBitVec).toNat = byte.toBitVec.toNat := by
    simp [BitVec.toNat_setWidth]
  by_cases h64 : byte.toBitVec.toNat < 64
  · have hslt : BitVec.slt (BitVec.zeroExtend 64 byte.toBitVec) 64#64 = true := by
      simp only [BitVec.slt, BitVec.toInt, hb_toNat, BitVec.toNat_ofNat, decide_eq_true_eq]
      omega
    have hult : BitVec.ult byte.toBitVec 64#8 = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
      omega
    have hand : BitVec.zeroExtend 64 byte.toBitVec &&& 63#64 = BitVec.zeroExtend 64 byte.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hb_toNat, BitVec.toNat_ofNat]
      have h63 : (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 := by decide
      rw [h63, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hslt, hult, hand]
    simp only [Bool.cond_true]
    constructor
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
        BitVec.toNat_ofNat, Nat.shiftRight_zero]
      have hmod1 : ∀ x : Nat, x &&& 1 = x % 2 := fun x => by
        simp [Nat.and_two_pow_sub_one_eq_mod x 1]
      rw [hmod1, hmod1]
      omega
    · trivial
  · have hslt : BitVec.slt (BitVec.zeroExtend 64 byte.toBitVec) 64#64 = false := by
      simp only [BitVec.slt, BitVec.toInt, hb_toNat, BitVec.toNat_ofNat, decide_eq_false_iff_not]
      omega
    have hult : BitVec.ult byte.toBitVec 64#8 = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
      omega
    rw [hslt, hult]
    simp only [Bool.cond_false, BitVec.and_zero, BitVec.setWidth_zero]
    constructor
    · trivial
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
        hb_toNat, BitVec.toNat_ofNat]
      have hshr0 : mask.toNat >>> byte.toBitVec.toNat = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le mask.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hshr0]
      rfl

theorem bitmask_shift_x86_eq_noble (mask : BitVec 64) (byte : UInt8) :
    BitVec.zeroExtend 64
      (BitVec.extractLsb' 0 32 (mask >>> (BitVec.zeroExtend 64 byte.toBitVec &&& 63#64)) &&&
       cond (BitVec.ult byte.toBitVec 64#8) 1#32 0#32) =
    (mask >>> (BitVec.zeroExtend 64 byte.toBitVec &&& 63#64)) &&&
      (cond (BitVec.slt (BitVec.zeroExtend 64 byte.toBitVec) 64#64) 1#64 0#64) :=
  (bitmask_shift_matches_x86_cl_and_unmasked mask byte).1.symm

theorem bv8_extractLsb'_mask_ff00_or_zext (x : BitVec 64) (y : BitVec 8) :
    BitVec.extractLsb' 0 8 (x &&& 18446744073709551360#64 ||| BitVec.zeroExtend 64 y) = y := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', Nat.zero_add]
  have hlt : i < 64 := by omega
  have h0 : (18446744073709551360#64)[i] = false := by
    have : ∀ j : Fin 8, (18446744073709551360#64)[j.val]'(Nat.lt_trans j.isLt (by decide)) = false := by decide
    exact this ⟨i, hi⟩
  simp [hlt, h0, BitVec.getLsbD_eq_getElem hi]

theorem bitmask_shift_x86_and32_eq_noble (mask : BitVec 64) (byte : UInt8) :
    BitVec.zeroExtend 64
      (BitVec.extractLsb' 0 32 (0#64 ||| BitVec.zeroExtend 64 (cond (byte.toBitVec.ult 64#8) 1#8 0#8)) &&&
       BitVec.extractLsb' 0 32 (mask >>> (BitVec.zeroExtend 64 byte.toBitVec &&& 63#64))) =
    (mask >>> (BitVec.zeroExtend 64 byte.toBitVec &&& 63#64)) &&&
      (cond ((BitVec.zeroExtend 64 byte.toBitVec).slt 64#64) 1#64 0#64) := by
  have h1 : BitVec.extractLsb' 0 32 (0#64 ||| BitVec.zeroExtend 64 (cond (byte.toBitVec.ult 64#8) 1#8 0#8)) =
      cond (byte.toBitVec.ult 64#8) 1#32 0#32 := by
    cases byte.toBitVec.ult 64#8 <;> decide
  rw [h1, BitVec.and_comm]
  exact (bitmask_shift_matches_x86_cl_and_unmasked mask byte).1.symm

/-! ## 5. Automated Unbounded Counted-Loop BTV Tactic (`unbounded_loop_btv_prove`) -/

section UnboundedLoopTactic
open Lean Meta Elab Tactic

private def isAllowedLoopStep (c : ConstantInfo) : Bool :=
  let n := c.name
  let root := n.getRoot
  if root == `BitVec || root == `Bool || root == `Fin || root == `UInt8 then false
  else if n == ``HAdd.hAdd || n == ``HSub.hSub || n == ``HMul.hMul ||
          n == ``HAnd.hAnd || n == ``HOr.hOr || n == ``HXor.hXor ||
          n == ``HShiftLeft.hShiftLeft || n == ``HShiftRight.hShiftRight ||
          n == ``Complement.complement || n == ``Neg.neg ||
          n == ``BEq.beq || n == ``bne || n == ``cond ||
          n == ``X86_64MemSem.execMemLoop ||
          n == ``X86_64LoopInv.stepOne ||
          n == ``X86_64LoopInv.stepN ||
          n == ``NobleMemSem.evalIterN ||
          n == ``NobleMemSem.evalLoopBodyStep ||
          n == ``List.getD ||
          n == ``NobleMemSem.evalMemStmts ||
          n == ``NobleMemSem.readU8 || n == ``NobleMemSem.readU8Bv ||
          n == ``NobleMemSem.readU8Zext64 || n == ``NobleMemSem.readU16 ||
          n == ``NobleMemSem.readU32 || n == ``NobleMemSem.readU64 ||
          n == ``NobleMemSem.writeU8 || n == ``NobleMemSem.writeU8Bv ||
          n == ``NobleMemSem.writeU16 || n == ``NobleMemSem.writeU32 ||
          n == ``NobleMemSem.writeU64 || n == ``NobleMemSem.writeU8Cond ||
          n == ``NobleMemSem.writeU8BvCond || n == ``NobleMemSem.writeU16Cond ||
          n == ``NobleMemSem.writeU32Cond || n == ``NobleMemSem.writeU64Cond ||
          n == ``NobleMemSem.condMem ||
          n == ``NobleMemSem.inRangeB || n == ``NobleMemSem.inRangeSpanB ||
          n == ``NobleMemSem.inAnyRangeB || n == ``NobleMemSem.inAnyRangeSpanB ||
          n == ``NobleMemSem.noWrapB || n == ``NobleMemSem.rangesDisjointB then false
  else true

private def normBvLit (e : Expr) : Expr :=
  if e.isAppOfArity ``BitVec.ofFin 2 then
    let w := e.getAppArgs[0]!
    let finE := e.getAppArgs[1]!
    if finE.isAppOfArity ``Fin.mk 3 then
      mkApp2 (mkConst ``BitVec.ofNat) w finE.getAppArgs[1]!
    else e
  else e

private def isGroundType (ty : Expr) : Bool :=
  ty.isConstOf ``Bool || ty.isConstOf ``Nat || ty.isAppOfArity ``BitVec 1

private abbrev LoopCache := IO.Ref (Std.HashMap Expr Expr)

private def reduceLoopExprFuel (cache : LoopCache) : Nat → Expr → MetaM Expr
  | 0, e => return e
  | fuel + 1, e => do
    if e.isFVar || e.isLit || e.isBVar then return e
    if let some hit := (← cache.get).get? e then return hit
    let res ← do
      let e := normBvLit e
      let fn0 := e.getAppFn
      if fn0.constName? == some ``BitVec.ofNat && e.getAppArgs.size == 2 then
        let args := e.getAppArgs
        if !args[1]!.hasFVar then
          let n' ← Meta.reduce args[1]! (explicitOnly := false) (skipTypes := true) (skipProofs := true)
          pure (mkApp2 fn0 args[0]! n')
        else pure e
      else if fn0.constName? == some ``OfNat.ofNat then pure e
      else if fn0.constName? == some ``X86_64MemSem.findInstr && !e.hasFVar then
        Meta.reduce e (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      else do
        if !e.hasFVar then
          let ty ← inferType e
          if isGroundType ty then
            let r ← Meta.reduce e (explicitOnly := false) (skipTypes := true) (skipProofs := true)
            return normBvLit r
        let e ← withCanUnfoldPred (fun _ c => pure (isAllowedLoopStep c)) do whnf e
        if let .proj sName idx sExpr := e then
          let sExpr' ← reduceLoopExprFuel cache fuel sExpr
          if sExpr' != sExpr then
            return ← reduceLoopExprFuel cache fuel (Expr.proj sName idx sExpr')
          return e
        let e := normBvLit e
        let fn := e.getAppFn
        if fn.constName? == some ``BitVec.ofNat && e.getAppArgs.size == 2 then
          let args := e.getAppArgs
          if !args[1]!.hasFVar then
            let n' ← Meta.reduce args[1]! (explicitOnly := false) (skipTypes := true) (skipProofs := true)
            return mkApp2 fn args[0]! n'
          return e
        if fn.constName? == some ``OfNat.ofNat then return e
        if fn.constName? == some ``X86_64MemSem.findInstr && !e.hasFVar then
          return ← Meta.reduce e (explicitOnly := false) (skipTypes := true) (skipProofs := true)
        if !e.hasFVar then
          let ty ← inferType e
          if isGroundType ty then
            let r ← Meta.reduce e (explicitOnly := false) (skipTypes := true) (skipProofs := true)
            return normBvLit r
        let args := e.getAppArgs
        if args.isEmpty then return e
        if fn.constName? == some ``NobleMemSem.evalMemStmts && args.size == 2 then
          let stE ← reduceLoopExprFuel cache fuel args[0]!
          let stmtsE ← withCanUnfoldPred (fun _ c => pure (isAllowedLoopStep c)) do whnf args[1]!
          if stmtsE.isAppOfArity ``List.nil 1 then return stE
          else if stmtsE.isAppOfArity ``List.cons 3 then
            let sa := stmtsE.getAppArgs
            let st1 ← reduceLoopExprFuel cache fuel (mkApp2 (mkConst ``NobleMemSem.evalMemStmt) stE sa[1]!)
            return ← reduceLoopExprFuel cache fuel (mkApp2 fn st1 sa[2]!)
          else return mkApp2 fn stE stmtsE
        if fn.constName? == some ``cond && args.size == 4 then
          let c' ← reduceLoopExprFuel cache fuel args[1]!
          if c'.isConstOf ``Bool.true then return ← reduceLoopExprFuel cache fuel args[2]!
          else if c'.isConstOf ``Bool.false then return ← reduceLoopExprFuel cache fuel args[3]!
          else
            let t' ← reduceLoopExprFuel cache fuel args[2]!
            let e' ← reduceLoopExprFuel cache fuel args[3]!
            return mkAppN fn #[args[0]!, c', t', e']
        if (fn.constName? == some ``Prod.fst || fn.constName? == some ``Prod.snd) && args.size == 3 then
          let p' ← reduceLoopExprFuel cache fuel args[2]!
          if p' != args[2]! then
            return ← reduceLoopExprFuel cache fuel (mkApp3 fn args[0]! args[1]! p')
          return e
        if fn.constName? == some ``Bool.or && args.size == 2 then
          let a' ← reduceLoopExprFuel cache fuel args[0]!
          if a'.isConstOf ``Bool.true then return a'
          let b' ← reduceLoopExprFuel cache fuel args[1]!
          if a'.isConstOf ``Bool.false then return b'
          return mkApp2 fn a' b'
        if fn.constName? == some ``Bool.and && args.size == 2 then
          let a' ← reduceLoopExprFuel cache fuel args[0]!
          if a'.isConstOf ``Bool.false then return a'
          let b' ← reduceLoopExprFuel cache fuel args[1]!
          if a'.isConstOf ``Bool.true then return b'
          return mkApp2 fn a' b'
        if fn.constName? == some ``Bool.not && args.size == 1 then
          let a' ← reduceLoopExprFuel cache fuel args[0]!
          if a'.isConstOf ``Bool.true then return mkConst ``Bool.false
          if a'.isConstOf ``Bool.false then return mkConst ``Bool.true
          return mkApp fn a'
        if fn.constName? == some ``NobleMemSem.inAnyRangeSpanB && args.size == 3 then
          let ranges' ← reduceLoopExprFuel cache fuel args[2]!
          if ranges'.isAppOfArity ``List.nil 1 then return mkConst ``Bool.false
          else if ranges'.isAppOfArity ``List.cons 3 then
            let rArgs := ranges'.getAppArgs
            let addr' ← reduceLoopExprFuel cache fuel args[0]!
            let w' ← reduceLoopExprFuel cache fuel args[1]!
            let headCheck ← reduceLoopExprFuel cache fuel (mkApp3 (mkConst ``NobleMemSem.inRangeSpanB) addr' w' rArgs[1]!)
            let tailCheck ← reduceLoopExprFuel cache fuel (mkApp3 fn addr' w' rArgs[2]!)
            return ← reduceLoopExprFuel cache fuel (mkApp2 (mkConst ``Bool.or) headCheck tailCheck)
        if let some fnName := fn.constName? then
          if let some info ← getMatcherInfo? fnName then
            let mut newArgs := args
            let mut changed := false
            let firstDiscr := info.numParams + 1
            let lastDiscr := firstDiscr + info.numDiscrs
            for i in [firstDiscr : Nat.min lastDiscr args.size] do
              let d := args[i]!
              let d' ← reduceLoopExprFuel cache fuel d
              if d' != d then
                newArgs := newArgs.set! i d'
                changed := true
            if changed then
              return ← reduceLoopExprFuel cache fuel (mkAppN fn newArgs)
        let mut newArgs := args
        let mut changed := false
        for i in [:args.size] do
          let arg := args[i]!
          let argTy ← inferType arg
          if !(← isProp argTy) && !argTy.isSort && !(← isClass? argTy).isSome then
            let arg' ← reduceLoopExprFuel cache fuel arg
            if arg' != arg then
              newArgs := newArgs.set! i arg'
              changed := true
        let res := if changed then mkAppN fn newArgs else e
        if changed && !res.hasFVar then
          let ty ← inferType res
          if isGroundType ty then
            let r ← Meta.reduce res (explicitOnly := false) (skipTypes := true) (skipProofs := true)
            return normBvLit r
        return res
    cache.modify (fun m => m.insert e res)
    return res

private def reduceLoopExprAux (cache : LoopCache) (e : Expr) : MetaM Expr :=
  reduceLoopExprFuel cache 100000 e

private def reduceLoopExpr (e : Expr) : MetaM Expr := do
  let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
  reduceLoopExprAux cache e

private def extractNatVal? (e : Expr) : MetaM (Option Nat) := do
  if let some n := e.rawNatLit? then return some n
  if let some n ← getNatValue? e then return some n
  if !e.hasFVar then
    let r ← Meta.reduce e (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    if let some n := r.rawNatLit? then return some n
    return ← getNatValue? r
  return none

/-- Extract the unique backward branch `(loopHeadPc, backEdgePc, loopExitPc)` from a reduced
`List DecodedMemInstr` expression. Fails closed if there are 0 or >1 backward branches. -/
private def findUniqueBackEdge (progVal : Expr) : MetaM (Nat × Nat × Nat) := do
  let mut cur := progVal
  let mut edges : Array (Nat × Nat × Nat) := #[]
  while cur.isAppOfArity ``List.cons 3 do
    let di := cur.getAppArgs[1]!
    cur := cur.getAppArgs[2]!
    let offE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 0 di) (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    let nextE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 1 di) (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    let insE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 2 di) (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    let some off ← extractNatVal? offE | continue
    let some nextPc ← extractNatVal? nextE | continue
    let fn := insE.getAppFn.constName?
    if fn == some ``X86_64MemSem.X86MemInstr.jcc then
      if let some target ← extractNatVal? insE.getAppArgs[1]! then
        if target ≤ off then
          edges := edges.push (target, off, nextPc)
    else if fn == some ``X86_64MemSem.X86MemInstr.jmp then
      if let some target ← extractNatVal? insE.getAppArgs[0]! then
        if target ≤ off then
          edges := edges.push (target, off, nextPc)
  if edges.size != 1 then
    throwError "unbounded_loop_btv_prove: expected exactly 1 backward loop branch, found {edges.size}"
  return edges[0]!

/-- Symbolically step `stepN` from `pc` until reaching `stopPc` (max `maxSteps` steps),
returning `(stepsTaken, finalSt, pf : stepN stepsTaken progE pc st = some (stopPc, finalSt))`.
Optional `jleFalsePf` supplies a proof that `evalCond .le (logicFlags (n &&& n)) = some false`
when stepping past the positive-`n` zero-trip guard in the prologue. -/
private def proveStepNUntil (cache : LoopCache)
    (progE progVal : Expr) (stopPc : Nat) :
    (maxSteps : Nat) → (pc : Nat) → (stE : Expr) → Option (Expr × Expr) →
    MetaM (Nat × Expr × Expr)
  | maxSteps, pc, stE, jleFalseOpt? => do
    let natTy := mkConst ``Nat
    let stTy := mkConst ``X86_64MemSem.MemState
    let pairTy := mkApp2 (mkConst ``Prod [0, 0]) natTy stTy
    let optDi := mkApp (mkConst ``Option [0]) (mkConst ``X86_64MemSem.DecodedMemInstr)
    let optSt := mkApp (mkConst ``Option [0]) stTy
    let optBool := mkApp (mkConst ``Option [0]) (mkConst ``Bool)
    let boolTy := mkConst ``Bool
    if pc == stopPc then
      let pf := mkApp3 (mkConst ``X86_64LoopInv.stepN_zero) progE (mkNatLit pc) stE
      return (0, stE, pf)
    match maxSteps with
    | 0 =>
      throwError "unbounded_loop_btv_prove: exceeded step budget before reaching pc={stopPc} (stuck at pc={pc})"
    | maxSteps' + 1 =>
      let pcE := mkNatLit pc
      let diOpt ← Meta.reduce (mkApp2 (mkConst ``X86_64MemSem.findInstr) progVal pcE)
        (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      let some diE := (if diOpt.isAppOfArity ``Option.some 2 then some diOpt.getAppArgs[1]! else none)
        | throwError "unbounded_loop_btv_prove: no instruction at pc={pc}"
      let nextPcE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 1 diE)
        (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      let some nextPc ← extractNatVal? nextPcE
        | throwError "unbounded_loop_btv_prove: non-concrete nextPc at pc={pc}"
      let insE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 2 diE)
        (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      let diCtor := mkApp3 (mkConst ``X86_64MemSem.DecodedMemInstr.mk) pcE nextPcE insE
      let hfind := mkApp2 (mkConst ``Eq.refl [1]) optDi
        (mkApp2 (mkConst ``Option.some [0]) (mkConst ``X86_64MemSem.DecodedMemInstr) diCtor)
      let insFn := insE.getAppFn.constName?
      if insFn == some ``X86_64MemSem.X86MemInstr.ret then
        throwError "unbounded_loop_btv_prove: hit ret at pc={pc} before target pc={stopPc}"
      else if insFn == some ``X86_64MemSem.X86MemInstr.jmp then
        let targetE := insE.getAppArgs[0]!
        let some target ← extractNatVal? targetE
          | throwError "unbounded_loop_btv_prove: non-concrete jmp target"
        let (kRest, stFin, pfRest) ← proveStepNUntil cache progE progVal stopPc maxSteps' target stE jleFalseOpt?
        let resE := mkApp2 (mkConst ``Option.some [0]) pairTy
          (mkApp4 (mkConst ``Prod.mk [0, 0]) natTy stTy (mkNatLit stopPc) stFin)
        let pf := mkAppN (mkConst ``X86_64LoopInv.stepN_jmp)
          #[mkNatLit kRest, progE, pcE, nextPcE, targetE, stE, resE, hfind, pfRest]
        return (kRest + 1, stFin, pf)
      else if insFn == some ``X86_64MemSem.X86MemInstr.jcc then
        let ccE := insE.getAppArgs[0]!
        let targetE := insE.getAppArgs[1]!
        let some target ← extractNatVal? targetE
          | throwError "unbounded_loop_btv_prove: non-concrete jcc target"
        let flagsE := mkProj ``X86_64MemSem.MemState 16 stE
        let condCall := mkApp2 (mkConst ``X86_64MemSem.evalCond) ccE flagsE
        let condOpt ← reduceLoopExprAux cache condCall
        if condOpt.isAppOfArity ``Option.some 2 then
          let bE := condOpt.getAppArgs[1]!
          if bE.isConstOf ``Bool.true then
            let hcond := mkApp2 (mkConst ``Eq.refl [1]) optBool
              (mkApp2 (mkConst ``Option.some [0]) boolTy (mkConst ``Bool.true))
            let (kRest, stFin, pfRest) ← proveStepNUntil cache progE progVal stopPc maxSteps' target stE jleFalseOpt?
            let resE := mkApp2 (mkConst ``Option.some [0]) pairTy
              (mkApp4 (mkConst ``Prod.mk [0, 0]) natTy stTy (mkNatLit stopPc) stFin)
            let pf := mkAppN (mkConst ``X86_64LoopInv.stepN_jcc_true)
              #[mkNatLit kRest, progE, pcE, nextPcE, targetE, stE, ccE, resE, hfind, hcond, pfRest]
            return (kRest + 1, stFin, pf)
          else if bE.isConstOf ``Bool.false then
            let hcond := mkApp2 (mkConst ``Eq.refl [1]) optBool
              (mkApp2 (mkConst ``Option.some [0]) boolTy (mkConst ``Bool.false))
            let (kRest, stFin, pfRest) ← proveStepNUntil cache progE progVal stopPc maxSteps' nextPc stE jleFalseOpt?
            let resE := mkApp2 (mkConst ``Option.some [0]) pairTy
              (mkApp4 (mkConst ``Prod.mk [0, 0]) natTy stTy (mkNatLit stopPc) stFin)
            let pf := mkAppN (mkConst ``X86_64LoopInv.stepN_jcc_false)
              #[mkNatLit kRest, progE, pcE, nextPcE, targetE, stE, ccE, resE, hfind, hcond, pfRest]
            return (kRest + 1, stFin, pf)
          else if let some (jleLhs, jlePf) := jleFalseOpt? then
            if ← isDefEq condCall jleLhs then
              let (kRest, stFin, pfRest) ← proveStepNUntil cache progE progVal stopPc maxSteps' nextPc stE jleFalseOpt?
              let resE := mkApp2 (mkConst ``Option.some [0]) pairTy
                (mkApp4 (mkConst ``Prod.mk [0, 0]) natTy stTy (mkNatLit stopPc) stFin)
              let pf := mkAppN (mkConst ``X86_64LoopInv.stepN_jcc_false)
                #[mkNatLit kRest, progE, pcE, nextPcE, targetE, stE, ccE, resE, hfind, jlePf, pfRest]
              return (kRest + 1, stFin, pf)
            else
              throwError "unbounded_loop_btv_prove: unexpected symbolic branch at pc={pc} (possible unverified guard/backdoor!)"
          else
            throwError "unbounded_loop_btv_prove: unexpected symbolic branch at pc={pc}"
        else
          throwError "unbounded_loop_btv_prove: poison/undefined branch condition at pc={pc}"
      else
        let nextOpt ← reduceLoopExprAux cache (mkApp2 (mkConst ``X86_64MemSem.execMemInstr) stE insE)
        if nextOpt.isAppOfArity ``Option.some 2 then
          let st' := nextOpt.getAppArgs[1]!
          let hnb := mkApp2 (mkConst ``Eq.refl [1]) boolTy (mkConst ``Bool.false)
          let hstep := mkApp2 (mkConst ``Eq.refl [1]) optSt
            (mkApp2 (mkConst ``Option.some [0]) stTy st')
          let (kRest, stFin, pfRest) ← proveStepNUntil cache progE progVal stopPc maxSteps' nextPc st' jleFalseOpt?
          let resE := mkApp2 (mkConst ``Option.some [0]) pairTy
            (mkApp4 (mkConst ``Prod.mk [0, 0]) natTy stTy (mkNatLit stopPc) stFin)
          let pf := mkAppN (mkConst ``X86_64LoopInv.stepN_step)
            #[mkNatLit kRest, progE, pcE, nextPcE, stE, st', insE, resE, hfind, hnb, hstep, pfRest]
          return (kRest + 1, stFin, pf)
        else
          throwError "unbounded_loop_btv_prove: instruction failed/trapped at pc={pc}"

/-- Symbolically run `execMemLoop` from `pc` to `ret` in ≤ `fuel` concrete steps, returning
`(resExpr, pf : execMemLoop fuel progE pc retAddr st = resExpr)`. -/
private def proveExecToRet (cache : LoopCache) :
    (fuel : Nat) → (progE progVal : Expr) → (pc : Nat) → (retAddrE stE : Expr) →
    MetaM (Expr × Expr)
  | 0, _, _, pc, _, _ =>
    throwError "unbounded_loop_btv_prove: out of fuel before ret at pc={pc}"
  | fPrev + 1, progE, progVal, pc, retAddrE, stE => do
    let fuel := fPrev + 1
    let optPost := mkApp (mkConst ``Option [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
    let optDi := mkApp (mkConst ``Option [0]) (mkConst ``X86_64MemSem.DecodedMemInstr)
    let optSt := mkApp (mkConst ``Option [0]) (mkConst ``X86_64MemSem.MemState)
    let optBool := mkApp (mkConst ``Option [0]) (mkConst ``Bool)
    let boolTy := mkConst ``Bool
    let fuelE := mkNatLit fuel
    let pcE := mkNatLit pc
    let lhs := mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fuelE progE pcE retAddrE stE
    let fPrevE := mkNatLit fPrev
    let diOpt ← Meta.reduce (mkApp2 (mkConst ``X86_64MemSem.findInstr) progVal pcE)
      (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    let some diE := (if diOpt.isAppOfArity ``Option.some 2 then some diOpt.getAppArgs[1]! else none)
      | throwError "unbounded_loop_btv_prove: no instruction at pc={pc}"
    let nextPcE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 1 diE)
      (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    let some nextPc ← extractNatVal? nextPcE
      | throwError "unbounded_loop_btv_prove: non-concrete nextPc"
    let insE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 2 diE)
      (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    let diCtor := mkApp3 (mkConst ``X86_64MemSem.DecodedMemInstr.mk) pcE nextPcE insE
    let hfind := mkApp2 (mkConst ``Eq.refl [1]) optDi
      (mkApp2 (mkConst ``Option.some [0]) (mkConst ``X86_64MemSem.DecodedMemInstr) diCtor)
    let insFn := insE.getAppFn.constName?
    if insFn == some ``X86_64MemSem.X86MemInstr.ret then
      let oneStep := mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fuelE progVal pcE retAddrE stE
      let unfolded ← withCanUnfoldPred (fun _ c => pure (c.name == ``X86_64MemSem.execMemLoop || isAllowedLoopStep c)) do
        whnf oneStep
      let res ← reduceLoopExprAux cache unfolded
      let hres := mkApp2 (mkConst ``Eq.refl [1]) optPost res
      let pf := mkAppN (mkConst ``X86_64MemSem.execMemLoop_ret_eq)
        #[fPrevE, progE, pcE, nextPcE, retAddrE, stE, res, hfind, hres]
      return (res, pf)
    else if insFn == some ``X86_64MemSem.X86MemInstr.jmp then
      let targetE := insE.getAppArgs[0]!
      let some target ← extractNatVal? targetE
        | throwError "unbounded_loop_btv_prove: non-concrete jmp target"
      let mid := mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fPrevE progE targetE retAddrE stE
      let pf1 := mkAppN (mkConst ``X86_64MemSem.execMemLoop_jmp_eq)
        #[fPrevE, progE, pcE, nextPcE, targetE, retAddrE, stE, hfind]
      let (res, pfRec) ← proveExecToRet cache fPrev progE progVal target retAddrE stE
      return (res, mkApp6 (mkConst ``Eq.trans [1]) optPost lhs mid res pf1 pfRec)
    else if insFn == some ``X86_64MemSem.X86MemInstr.jcc then
      let ccE := insE.getAppArgs[0]!
      let targetE := insE.getAppArgs[1]!
      let some target ← extractNatVal? targetE
        | throwError "unbounded_loop_btv_prove: non-concrete jcc target"
      let flagsE := mkProj ``X86_64MemSem.MemState 16 stE
      let condOpt ← reduceLoopExprAux cache (mkApp2 (mkConst ``X86_64MemSem.evalCond) ccE flagsE)
      if condOpt.isAppOfArity ``Option.some 2 then
        let bE := condOpt.getAppArgs[1]!
        let hcond := mkApp2 (mkConst ``Eq.refl [1]) optBool (mkApp2 (mkConst ``Option.some [0]) boolTy bE)
        if bE.isConstOf ``Bool.true then
          let mid := mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fPrevE progE targetE retAddrE stE
          let pf1 := mkAppN (mkConst ``X86_64MemSem.execMemLoop_jcc_true_eq)
            #[fPrevE, progE, pcE, nextPcE, targetE, retAddrE, stE, ccE, hfind, hcond]
          let (res, pfRec) ← proveExecToRet cache fPrev progE progVal target retAddrE stE
          return (res, mkApp6 (mkConst ``Eq.trans [1]) optPost lhs mid res pf1 pfRec)
        else if bE.isConstOf ``Bool.false then
          let mid := mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fPrevE progE nextPcE retAddrE stE
          let pf1 := mkAppN (mkConst ``X86_64MemSem.execMemLoop_jcc_false_eq)
            #[fPrevE, progE, pcE, nextPcE, targetE, retAddrE, stE, ccE, hfind, hcond]
          let (res, pfRec) ← proveExecToRet cache fPrev progE progVal nextPc retAddrE stE
          return (res, mkApp6 (mkConst ``Eq.trans [1]) optPost lhs mid res pf1 pfRec)
        else
          throwError "unbounded_loop_btv_prove: unexpected symbolic branch in straight-line path at pc={pc}"
      else
        throwError "unbounded_loop_btv_prove: poison branch condition at pc={pc}"
    else
      let nextOpt ← reduceLoopExprAux cache (mkApp2 (mkConst ``X86_64MemSem.execMemInstr) stE insE)
      if nextOpt.isAppOfArity ``Option.some 2 then
        let st' := nextOpt.getAppArgs[1]!
        let mid := mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fPrevE progE nextPcE retAddrE st'
        let hnb := mkApp2 (mkConst ``Eq.refl [1]) boolTy (mkConst ``Bool.false)
        let hstep := mkApp2 (mkConst ``Eq.refl [1]) optSt
          (mkApp2 (mkConst ``Option.some [0]) (mkConst ``X86_64MemSem.MemState) st')
        let pf1 := mkAppN (mkConst ``X86_64MemSem.execMemLoop_step_eq)
          #[fPrevE, progE, pcE, nextPcE, retAddrE, stE, st', insE, hfind, hnb, hstep]
        let (res, pfRec) ← proveExecToRet cache fPrev progE progVal nextPc retAddrE st'
        return (res, mkApp6 (mkConst ``Eq.trans [1]) optPost lhs mid res pf1 pfRec)
      else
        throwError "unbounded_loop_btv_prove: instruction failed at pc={pc}"

/-- Register role discovered automatically by 1-iteration symbolic execution of the loop body. -/
private inductive RegRole where
  | invariant (val : Expr)
  | inc1      (base : Expr)
  | dec1      (base : Expr)
  | acc
  | scratch
  deriving Inhabited

private def regFieldNames : Array Name :=
  #[`rax, `rcx, `rdx, `rbx, `rsp, `rbp, `rsi, `rdi,
    `r8, `r9, `r10, `r11, `r12, `r13, `r14, `r15]

private def isBv64One (e : Expr) : MetaM Bool := do
  let e := normBvLit e
  if let some n ← extractNatVal? (if e.isAppOfArity ``BitVec.ofNat 2 then e.getAppArgs[1]!
      else if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]! else e) then
    return n == 1
  return false

private def classifyRegTransition (vFVar : Expr) (entryVal : Expr) (afterVal : Expr)
    (accInitVal : Expr) : MetaM RegRole := do
  if afterVal == vFVar then
    return .invariant entryVal
  -- Check `v + 1#64`
  if afterVal.isAppOfArity ``HAdd.hAdd 6 then
    let args := afterVal.getAppArgs
    if args[4]! == vFVar && (← isBv64One args[5]!) then
      return .inc1 entryVal
  -- Check `v - 1#64`
  if afterVal.isAppOfArity ``HSub.hSub 6 then
    let args := afterVal.getAppArgs
    if args[4]! == vFVar && (← isBv64One args[5]!) then
      return .dec1 entryVal
  -- Only treat as loop-carried accumulator if it depends on its previous iteration value
  -- AND its loop-entry value matches the Noble loop's initial accumulator (excludes partial
  -- byte-register clobbers like `sete %bl` / `sete %r8b` that retain dead upper 56 bits!).
  if afterVal.containsFVar vFVar.fvarId! && (← isDefEq entryVal accInitVal) then
    return .acc
  return .scratch

/-- Deconstruct a single-loop `NobleMemSem.MemProgram` into
`(preStmts, iterVar, boundOp, accInits, body, accYields, finalDsts, postStmts, retOp)`. -/
private def parseSingleLoopMemProg (progE : Expr) :
    MetaM (Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr) := do
  let progW ← withCanUnfoldPred (fun _ c => pure (isAllowedLoopStep c)) do whnf progE
  let stmtsE ← withCanUnfoldPred (fun _ c => pure (isAllowedLoopStep c)) do
    whnf (mkProj ``NobleMemSem.MemProgram 0 progW)
  let retOpE ← withCanUnfoldPred (fun _ c => pure (isAllowedLoopStep c)) do
    whnf (mkProj ``NobleMemSem.MemProgram 1 progW)
  let stmtTy := mkConst ``NobleMemSem.MemStmt
  let mut pre : Array Expr := #[]
  let mut cur := stmtsE
  while cur.isAppOfArity ``List.cons 3 do
    let s ← withCanUnfoldPred (fun _ c => pure (isAllowedLoopStep c)) do whnf cur.getAppArgs[1]!
    let rest := cur.getAppArgs[2]!
    if s.isAppOfArity ``NobleMemSem.MemStmt.forLoop 7 then
      let sa := s.getAppArgs
      let mut preList := mkApp (mkConst ``List.nil [0]) stmtTy
      for p in pre.reverse do
        preList := mkApp3 (mkConst ``List.cons [0]) stmtTy p preList
      return (preList, sa[0]!, sa[1]!, sa[2]!, sa[3]!, sa[4]!, sa[5]!, rest, retOpE)
    pre := pre.push s
    cur ← withCanUnfoldPred (fun _ c => pure (isAllowedLoopStep c)) do whnf rest
  throwError "unbounded_loop_btv_prove: MemProgram contains no `.forLoop` statement"

/-- Build a flat `Inv` predicate expression `fun init n k st => ...` from the discovered register
roles, loop step function, and `stEntry` invariants. -/
private def buildInvExpr
    (roles : Array RegRole)
    (stEntry : Expr)
    (stepFnE initValsE : Expr)
    (initFVar nFVar kFVar stFVar : Expr)
    (outBytesE : Expr) : MetaM Expr := do
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let listBv64 := mkApp (mkConst ``List [0]) bv64
  let memTy := mkConst ``NobleMemSem.Mem
  let mem0E := mkProj ``X86_64MemSem.MemAbiInitState 21 initFVar
  let kBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) kFVar
  let iterState := mkApp4 (mkConst ``NobleMemSem.evalIterN)
    (mkApp2 (mkConst ``Prod [0, 0]) listBv64 memTy)
    stepFnE kFVar
    (mkApp4 (mkConst ``Prod.mk [0, 0]) listBv64 memTy initValsE mem0E)
  let accValE := mkApp4 (mkConst ``List.getD [0]) bv64
    (mkProj ``Prod 0 iterState) (mkNatLit 0) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0))
  let mut props : Array Expr := #[]
  for i in [:16] do
    let proj := mkProj ``X86_64MemSem.MemState i stFVar
    match roles[i]! with
    | .invariant val =>
        props := props.push (← mkEq proj val)
    | .inc1 base =>
        let expected ← mkAppM ``HAdd.hAdd #[base, kBv]
        props := props.push (← mkEq proj expected)
    | .dec1 base =>
        let expected ← mkAppM ``HSub.hSub #[base, kBv]
        props := props.push (← mkEq proj expected)
    | .acc =>
        props := props.push (← mkEq proj accValE)
    | .scratch => pure ()
  -- Memory, stackMem, stack, fault, readable, writable invariants
  let stEntryStackMem ← reduceLoopExpr (mkProj ``X86_64MemSem.MemState 18 stEntry)
  let stEntryStack ← reduceLoopExpr (mkProj ``X86_64MemSem.MemState 21 stEntry)
  let rdiE := mkProj ``X86_64MemSem.MemAbiInitState 0 initFVar
  let rsiE := mkProj ``X86_64MemSem.MemAbiInitState 1 initFVar
  let rsp0E := mkProj ``X86_64MemSem.MemAbiInitState 15 initFVar
  let rangeTy := mkConst ``NobleMemSem.MemRange
  let nilR := mkApp (mkConst ``List.nil [0]) rangeTy
  let rdRange := mkApp4 (mkConst ``Prod.mk [0, 0]) bv64 bv64 rdiE nFVar
  let wrRange := mkApp4 (mkConst ``Prod.mk [0, 0]) bv64 bv64 rsiE outBytesE
  let rdList := mkApp3 (mkConst ``List.cons [0]) rangeTy rdRange nilR
  let wrList := mkApp3 (mkConst ``List.cons [0]) rangeTy wrRange nilR
  props := props.push (← mkEq (mkProj ``X86_64MemSem.MemState 17 stFVar) mem0E)
  props := props.push (← mkEq (mkProj ``X86_64MemSem.MemState 18 stFVar) stEntryStackMem)
  props := props.push (← mkEq (mkProj ``X86_64MemSem.MemState 19 stFVar) rsp0E)
  props := props.push (← mkEq (mkProj ``X86_64MemSem.MemState 20 stFVar) (mkNatLit 0))
  props := props.push (← mkEq (mkProj ``X86_64MemSem.MemState 21 stFVar) stEntryStack)
  props := props.push (← mkEq (mkProj ``X86_64MemSem.MemState 22 stFVar) (mkConst ``Bool.false))
  props := props.push (← mkEq (mkProj ``X86_64MemSem.MemState 23 stFVar) (mkConst ``Bool.false))
  props := props.push (← mkEq (mkProj ``X86_64MemSem.MemState 24 stFVar) rdList)
  props := props.push (← mkEq (mkProj ``X86_64MemSem.MemState 25 stFVar) wrList)
  -- Right-nested conjunction
  let mut conj := props.back!
  for p in (props.pop).reverse do
    conj := mkApp2 (mkConst ``And) p conj
  return conj

/-- Helper tactic: discharge an `execMemLoop` equality goal by small-step reduction in MetaM. -/
elab "loop_exec_to_ret" fuel:num : tactic => do
  let fuelVal := fuel.getNat
  let g ← getMainGoal
  let g' ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    let some (_, lhs, rhs) := tgt.eq?
      | throwError "loop_exec_to_ret expects an equality goal `execMemLoop ... = ...`, got:\n{tgt}"
    if !lhs.isAppOfArity ``X86_64MemSem.execMemLoop 5 then
      throwError "loop_exec_to_ret expects `execMemLoop` on LHS"
    let args := lhs.getAppArgs
    let progE := args[1]!
    let pcE := args[2]!
    let retAddrE := args[3]!
    let stE := args[4]!
    let some pc ← extractNatVal? pcE
      | throwError "loop_exec_to_ret: non-concrete pc"
    let progVal ← Meta.reduce progE (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
    let stRed ← reduceLoopExprAux cache stE
    let (res, pf) ← proveExecToRet cache fuelVal progE progVal pc retAddrE stRed
    let optPost := mkApp (mkConst ``Option [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
    let fEq := Expr.lam `x optPost (mkApp3 (mkConst ``Eq [1]) optPost (Expr.bvar 0) rhs) .default
    let heq ← mkAppM ``congrArg #[fEq, pf]
    g.replaceTargetEq (← mkEq res rhs) heq
  replaceMainGoal [g']

/-- Helper tactic: discharge a `StepsToLe prog budget pc st stopPc ?st'` goal
by small-step `stepN` reduction using a positive-`n` `jle` proof hypothesis. -/
elab "loop_step_until" stopPc:num maxSteps:num "using" jleHyp:ident : tactic => do
  let stopVal := stopPc.getNat
  let maxVal := maxSteps.getNat
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    if !tgt.isAppOfArity ``X86_64LoopInv.StepsToLe 6 then
      throwError "loop_step_until expects a `StepsToLe` goal, got:\n{tgt}"
    let args := tgt.getAppArgs
    let progE := args[0]!
    let budgetE := args[1]!
    let pcE := args[2]!
    let stE := args[3]!
    let some pc ← extractNatVal? pcE
      | throwError "loop_step_until: non-concrete pc"
    let progVal ← Meta.reduce progE (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    let some decl := (← getLCtx).findFromUserName? jleHyp.getId
      | throwError "loop_step_until: hypothesis {jleHyp} not found"
    let ty ← whnf decl.type
    let some (_, jleLhs, _) := ty.eq?
      | throwError "loop_step_until: {jleHyp} is not an equality"
    let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
    let stRed ← reduceLoopExprAux cache stE
    let (kTaken, stFin, pfStepN) ← proveStepNUntil cache progE progVal stopVal maxVal pc stRed (some (jleLhs, decl.toExpr))
    let some budget ← extractNatVal? budgetE
      | throwError "loop_step_until: non-concrete budget"
    if kTaken > budget then
      throwError "loop_step_until: took {kTaken} steps exceeding budget {budget}"
    let _ ← isDefEq args[5]! stFin
    let hle ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit kTaken, budgetE])
    let pf ← mkAppM ``X86_64LoopInv.StepsToLe.mk #[hle, pfStepN]
    g.assign pf

/-- Helper tactic: discharge an exact `stepN k prog pc st = some (stopPc, ?st')` goal in O(k) steps. -/
elab "loop_step_exact" stopPc:num steps:num : tactic => do
  let stopVal := stopPc.getNat
  let stepsVal := steps.getNat
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    let some (_, lhs, rhs) := tgt.eq?
      | throwError "loop_step_exact expects an equality `stepN ... = some (stopPc, ?st')`"
    if !lhs.isAppOfArity ``X86_64LoopInv.stepN 4 then
      throwError "loop_step_exact expects `stepN` on LHS"
    let args := lhs.getAppArgs
    let progE := args[1]!
    let pcE := args[2]!
    let stE := args[3]!
    let some pc ← extractNatVal? pcE
      | throwError "loop_step_exact: non-concrete pc"
    let progVal ← Meta.reduce progE (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
    let stRed ← reduceLoopExprAux cache stE
    let (kTaken, stFin, pfStepN) ← proveStepNUntil cache progE progVal stopVal stepsVal pc stRed none
    if kTaken != stepsVal then
      throwError "loop_step_exact: took {kTaken} steps, expected exact {stepsVal}"
    let natTy := mkConst ``Nat
    let stTy := mkConst ``X86_64MemSem.MemState
    let pairTy := mkApp2 (mkConst ``Prod [0, 0]) natTy stTy
    let expectedRhs := mkApp2 (mkConst ``Option.some [0]) pairTy
      (mkApp4 (mkConst ``Prod.mk [0, 0]) natTy stTy (mkNatLit stopVal) stFin)
    let _ ← isDefEq rhs expectedRhs
    g.assign pfStepN

/-- Helper tactic: repeatedly destruct right-nested `And` in `hInv` and substitute ONLY the
LHS `st` field variable (`lhs = rhs`) so `n` and `init` variables are NEVER eliminated! -/
private def substLhsFVar (hName : Name) : TacticM Unit := do
  let g ← getMainGoal
  let pairOpt? ← g.withContext do
    let some decl := (← getLCtx).findFromUserName? hName | return none
    let ty ← whnf decl.type
    let some (_, lhs, _) := ty.eq? | return none
    let some fv := lhs.fvarId? | return none
    return some (fv, decl.fvarId)
  if let some (fv, _) := pairOpt? then
    let g' ← Meta.subst g fv
    replaceMainGoal [g']

private def destructInvHypsFuel : Nat → Name → TacticM Unit
  | 0, nm => try substLhsFVar nm catch _ => pure ()
  | fuel + 1, nm => do
    let g ← getMainGoal
    let isAnd ← g.withContext do
      let some decl := (← getLCtx).findFromUserName? nm | return false
      let ty ← whnf decl.type
      return ty.isAppOfArity ``And 2
    if isAnd then
      let hTerm : Term := mkIdent nm
      let hCurId := mkIdent `h_inv_cur
      let hRestId := mkIdent nm
      evalTactic (← `(tactic| rcases $hTerm:term with ⟨$hCurId:ident, $hRestId:ident⟩))
      try substLhsFVar `h_inv_cur catch _ => pure ()
      destructInvHypsFuel fuel nm
    else
      try substLhsFVar nm catch _ => pure ()

private def destructInvHypsLoop (nm : Name) : TacticM Unit :=
  destructInvHypsFuel 256 nm

elab "destruct_inv_hyps" hName:ident : tactic => do
  destructInvHypsLoop hName.getId

/-- Helper tactic for Subgoal 3 (`hBody`): steps `loopHeadPc -> backEdgePc` via `proveStepNUntil`,
then executes the single back-edge `jcc` via `stepN_jcc_bool`, combines via `stepN_add`,
and rewrites the resulting target PC `cond b loopHeadPc loopExitPc` to
`if k + 1 < n.toNat then loopHeadPc else loopExitPc`! -/
elab "loop_step_body_with_backedge" backEdgePc:num bodyBudget:num
    nId:ident kId:ident hkId:ident hnLtId:ident : tactic => do
  let beVal := backEdgePc.getNat
  let bbVal := bodyBudget.getNat
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    if !tgt.isAppOfArity ``X86_64LoopInv.StepsToLe 6 then
      throwError "loop_step_body_with_backedge expects a `StepsToLe` goal, got:\n{tgt}"
    let args := tgt.getAppArgs
    let progE := args[0]!
    let budgetE := args[1]!
    let pcE := args[2]!
    let stE := args[3]!
    let targetPcExpr := args[4]!
    let stOutMVar := args[5]!
    let some pc ← extractNatVal? pcE
      | throwError "loop_step_body_with_backedge: non-concrete pc"
    let progVal ← Meta.reduce progE (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
    let stRed ← reduceLoopExprAux cache stE
    let (k1, stMid, pf1) ← proveStepNUntil cache progE progVal beVal bbVal pc stRed none
    -- Now step the single back-edge `.jcc cc target` at `beVal`
    let beE := mkNatLit beVal
    let diOpt ← Meta.reduce (mkApp2 (mkConst ``X86_64MemSem.findInstr) progVal beE)
      (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    let some diE := (if diOpt.isAppOfArity ``Option.some 2 then some diOpt.getAppArgs[1]! else none)
      | throwError "loop_step_body_with_backedge: no instruction at backEdgePc={beVal}"
    let nextPcE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 1 diE)
      (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    let insE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 2 diE)
      (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    if !insE.isAppOfArity ``X86_64MemSem.X86MemInstr.jcc 2 then
      throwError "loop_step_body_with_backedge: expected jcc at backEdgePc={beVal}"
    let ccE := insE.getAppArgs[0]!
    let jTargetE := insE.getAppArgs[1]!
    let flagsE := mkProj ``X86_64MemSem.MemState 16 stMid
    let condOpt ← reduceLoopExprAux cache (mkApp2 (mkConst ``X86_64MemSem.evalCond) ccE flagsE)
    if !condOpt.isAppOfArity ``Option.some 2 then
      throwError "loop_step_body_with_backedge: back-edge condition is poison"
    let bE := condOpt.getAppArgs[1]!
    let optDi := mkApp (mkConst ``Option [0]) (mkConst ``X86_64MemSem.DecodedMemInstr)
    let optBool := mkApp (mkConst ``Option [0]) (mkConst ``Bool)
    let boolTy := mkConst ``Bool
    let natTy := mkConst ``Nat
    let diCtor := mkApp3 (mkConst ``X86_64MemSem.DecodedMemInstr.mk) beE nextPcE insE
    let hfind := mkApp2 (mkConst ``Eq.refl [1]) optDi
      (mkApp2 (mkConst ``Option.some [0]) (mkConst ``X86_64MemSem.DecodedMemInstr) diCtor)
    let hcond := mkApp2 (mkConst ``Eq.refl [1]) optBool
      (mkApp2 (mkConst ``Option.some [0]) boolTy bE)
    let pf2 := mkAppN (mkConst ``X86_64LoopInv.stepN_jcc_bool)
      #[progE, beE, nextPcE, jTargetE, stMid, ccE, bE, hfind, hcond]
    let pfComb ← mkAppM ``X86_64LoopInv.stepN_add #[pf1, pf2]
    let totalK := k1 + 1
    let some budget ← extractNatVal? budgetE
      | throwError "loop_step_body_with_backedge: non-concrete budget"
    if totalK > budget then
      throwError "loop_step_body_with_backedge: body took {totalK} steps > budget {budget}"
    -- Prove `cond bE jTargetE nextPcE = targetPcExpr` using `bv64_ne_of_sub_one` + `cond_decide_eq_ite`
    let lctx ← getLCtx
    let some nDecl := lctx.findFromUserName? nId.getId | throwError "missing n"
    let some kDecl := lctx.findFromUserName? kId.getId | throwError "missing k"
    let some hkDecl := lctx.findFromUserName? hkId.getId | throwError "missing hk"
    let some hnLtDecl := lctx.findFromUserName? hnLtId.getId | throwError "missing hn_lt"
    let hbEq := mkAppN (mkConst ``X86_64LoopInv.bv64_ne_of_sub_one)
      #[nDecl.toExpr, kDecl.toExpr, hkDecl.toExpr, hnLtDecl.toExpr]
    let condF := Expr.lam `c boolTy
      (mkApp4 (mkConst ``cond [1]) natTy (Expr.bvar 0) jTargetE nextPcE) .default
    let hPc1 ← mkAppM ``congrArg #[condF, hbEq]
    let hPc2 ← mkAppM ``X86_64LoopInv.cond_decide_eq_ite
      #[← mkAppM ``LT.lt #[← mkAppM ``HAdd.hAdd #[kDecl.toExpr, mkNatLit 1],
          mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) nDecl.toExpr],
        jTargetE, nextPcE]
    let hPc ← mkEqTrans hPc1 hPc2
    let stTy := mkConst ``X86_64MemSem.MemState
    let pairTy := mkApp2 (mkConst ``Prod [0, 0]) natTy stTy
    let wrapF := Expr.lam `p natTy
      (mkApp2 (mkConst ``Option.some [0]) pairTy
        (mkApp4 (mkConst ``Prod.mk [0, 0]) natTy stTy (Expr.bvar 0) stMid)) .default
    let hWrap ← mkAppM ``congrArg #[wrapF, hPc]
    let pfStepN ← mkEqTrans pfComb hWrap
    let _ ← isDefEq stOutMVar stMid
    let hle ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit totalK, budgetE])
    let pf ← mkAppM ``X86_64LoopInv.StepsToLe.mk #[hle, pfStepN]
    let _ := targetPcExpr
    g.assign pf

/-- **Fully Automatic Unbounded Counted-Loop BTV Tactic (`unbounded_loop_btv_prove`)**.
Proves `memAbiRefinesUnboundedProg bytes prog outBytes (linearFuel baseFuel bodyBudget)`
for arbitrary `n.toNat < 2^62` completely automatically from raw `.text` bytes + parsed
`NobleMemSem.MemProgram` — discovering loop-head PC, loop-exit PC, loop-carried registers,
invariant constants, and callee-saved stack layout directly from the decoded machine code,
then discharging all 4 inductive subgoals via kernel-checked small-step proofs + `bv_decide`. -/
elab "unbounded_loop_btv_prove" : tactic => do
  withOptions (fun o => o.set `maxRecDepth 8192) do
  let g0 ← getMainGoal
  let (bytesE, progE, outBytesE, baseFuelE, bodyBudgetE, baseFuelVal, bodyBudgetVal,
       progVal, loopHeadPc, backEdgePc, loopExitPc,
       preStmtsE, iterVarE, _boundOpE, accInitsE, bodyE, accYieldsE, finalDstsE, _postStmtsE, _retOpE) ← g0.withContext do
    let tgt ← whnf (← g0.getType)
    let tgt ← if tgt.isAppOfArity ``X86_64LoopInv.memAbiRefinesUnbounded 5 then pure tgt
      else do
        let tgt' ← g0.getType
        if tgt'.isAppOfArity ``X86_64LoopInv.memAbiRefinesUnboundedProg 4 then
          let a := tgt'.getAppArgs
          let bytesE := a[0]!; let progE := a[1]!; let outE := a[2]!; let fuelE := a[3]!
          let specE := mkApp (mkConst ``X86_64LoopInv.evalMemProgramUnboundedSpec) progE
          let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
          let rangeTy := mkConst ``NobleMemSem.MemRange
          let nilR := mkApp (mkConst ``List.nil [0]) rangeTy
          let wrE := Expr.lam `init (mkConst ``X86_64MemSem.MemAbiInitState)
            (mkApp3 (mkConst ``List.cons [0]) rangeTy
              (mkApp4 (mkConst ``Prod.mk [0, 0]) bv64 bv64
                (mkProj ``X86_64MemSem.MemAbiInitState 1 (Expr.bvar 0)) outE)
              nilR) .default
          pure (mkApp5 (mkConst ``X86_64LoopInv.memAbiRefinesUnbounded) bytesE specE wrE outE fuelE)
        else
          throwError "unbounded_loop_btv_prove expects a `memAbiRefinesUnboundedProg` or `memAbiRefinesUnbounded` goal"
    let tArgs := tgt.getAppArgs
    let bytesE := tArgs[0]!
    let specE := tArgs[1]!
    let outBytesE := tArgs[3]!
    let fuelFnE := tArgs[4]!
    if !specE.isAppOfArity ``X86_64LoopInv.evalMemProgramUnboundedSpec 1 then
      throwError "unbounded_loop_btv_prove expects spec = `evalMemProgramUnboundedSpec prog`"
    let progE ← withCanUnfoldPred (fun _ c => pure (isAllowedLoopStep c)) do
      whnf specE.getAppArgs[0]!
    if !fuelFnE.isAppOfArity ``X86_64LoopInv.linearFuel 2 then
      throwError "unbounded_loop_btv_prove expects fuelFn = `linearFuel baseFuel bodyBudget`"
    let baseFuelE := fuelFnE.getAppArgs[0]!
    let bodyBudgetE := fuelFnE.getAppArgs[1]!
    let some baseFuelVal ← extractNatVal? baseFuelE
      | throwError "unbounded_loop_btv_prove: non-concrete baseFuel"
    let some bodyBudgetVal ← extractNatVal? bodyBudgetE
      | throwError "unbounded_loop_btv_prove: non-concrete bodyBudget"
    let decVal ← Meta.reduce (mkApp (mkConst ``X86_64MemSem.decodeProgram) bytesE)
      (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    let some progVal := (if decVal.isAppOfArity ``Option.some 2 then some decVal.getAppArgs[1]! else none)
      | throwError "unbounded_loop_btv_prove: decodeProgram returned none"
    let (loopHeadPc, backEdgePc, loopExitPc) ← findUniqueBackEdge progVal
    let (preStmtsE, iterVarE, boundOpE, accInitsE, bodyE, accYieldsE, finalDstsE, postStmtsE, retOpE) ←
      parseSingleLoopMemProg progE
    pure (bytesE, progE, outBytesE, baseFuelE, bodyBudgetE, baseFuelVal, bodyBudgetVal,
          progVal, loopHeadPc, backEdgePc, loopExitPc,
          preStmtsE, iterVarE, boundOpE, accInitsE, bodyE, accYieldsE, finalDstsE, postStmtsE, retOpE)

  -- Step A: Symbolically analyze preheader & 1-iteration body to synthesize `Inv`
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let natTy := mkConst ``Nat
  let stTy := mkConst ``X86_64MemSem.MemState
  let initTy := mkConst ``X86_64MemSem.MemAbiInitState
  let rangeTy := mkConst ``NobleMemSem.MemRange
  let nilR := mkApp (mkConst ``List.nil [0]) rangeTy
  let invLam ← g0.withContext do
    withLocalDeclD `init initTy fun initFV =>
    withLocalDeclD `n bv64 fun nFV =>
    withLocalDeclD `k natTy fun kFV =>
    withLocalDeclD `st stTy fun stFV => do
      let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
      let rdiE := mkProj ``X86_64MemSem.MemAbiInitState 0 initFV
      let rsiE := mkProj ``X86_64MemSem.MemAbiInitState 1 initFV
      let rcxE := mkProj ``X86_64MemSem.MemAbiInitState 3 initFV
      let r8E  := mkProj ``X86_64MemSem.MemAbiInitState 5 initFV
      let r9E  := mkProj ``X86_64MemSem.MemAbiInitState 6 initFV
      let mem0E := mkProj ``X86_64MemSem.MemAbiInitState 21 initFV
      let rdList := mkApp3 (mkConst ``List.cons [0]) rangeTy
        (mkApp4 (mkConst ``Prod.mk [0, 0]) bv64 bv64 rdiE nFV) nilR
      let wrList := mkApp3 (mkConst ``List.cons [0]) rangeTy
        (mkApp4 (mkConst ``Prod.mk [0, 0]) bv64 bv64 rsiE outBytesE) nilR
      let st0Raw := mkAppN (mkConst ``X86_64MemSem.MemState.mk) #[
        mkProj ``X86_64MemSem.MemAbiInitState 4 initFV,
        rcxE, nFV,
        mkProj ``X86_64MemSem.MemAbiInitState 9 initFV,
        mkProj ``X86_64MemSem.MemAbiInitState 15 initFV,
        mkProj ``X86_64MemSem.MemAbiInitState 10 initFV,
        rsiE, rdiE, r8E, r9E,
        mkProj ``X86_64MemSem.MemAbiInitState 7 initFV,
        mkProj ``X86_64MemSem.MemAbiInitState 8 initFV,
        mkProj ``X86_64MemSem.MemAbiInitState 11 initFV,
        mkProj ``X86_64MemSem.MemAbiInitState 12 initFV,
        mkProj ``X86_64MemSem.MemAbiInitState 13 initFV,
        mkProj ``X86_64MemSem.MemAbiInitState 14 initFV,
        mkApp4 (mkConst ``X86_64MemSem.Flags.mk)
          (mkProj ``X86_64MemSem.MemAbiInitState 17 initFV)
          (mkProj ``X86_64MemSem.MemAbiInitState 18 initFV)
          (mkProj ``X86_64MemSem.MemAbiInitState 19 initFV)
          (mkProj ``X86_64MemSem.MemAbiInitState 20 initFV),
        mem0E, mkConst ``X86_64MemSem.emptyMem,
        mkProj ``X86_64MemSem.MemAbiInitState 15 initFV,
        mkNatLit 0, mkApp (mkConst ``List.nil [0]) bv64,
        mkConst ``Bool.false, mkConst ``Bool.false,
        rdList, wrList
      ]
      let jleLhs := mkApp2 (mkConst ``X86_64MemSem.evalCond) (mkConst ``X86_64MemSem.CondCode.le)
        (mkApp2 (mkConst ``X86_64MemSem.logicFlags) (mkNatLit 64) (← mkAppM ``HAnd.hAnd #[nFV, nFV]))
      let jleDummyTy ← mkEq jleLhs (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Bool) (mkConst ``Bool.false))
      let (_, stEntry, _) ← withLocalDeclD `hjle jleDummyTy fun hjleFV =>
        proveStepNUntil cache progVal progVal loopHeadPc 64 0 st0Raw (some (jleLhs, hjleFV))
      let nilBv := mkApp (mkConst ``List.nil [0]) bv64
      let argList :=
        mkApp3 (mkConst ``List.cons [0]) bv64 rdiE
          (mkApp3 (mkConst ``List.cons [0]) bv64 rsiE
            (mkApp3 (mkConst ``List.cons [0]) bv64 nFV
              (mkApp3 (mkConst ``List.cons [0]) bv64 rcxE
                (mkApp3 (mkConst ``List.cons [0]) bv64 r8E
                  (mkApp3 (mkConst ``List.cons [0]) bv64 r9E nilBv)))))
      let env0 ← reduceLoopExprAux cache (mkApp (mkConst ``NobleMemSem.initMemEnv) argList)
      let stPre ← reduceLoopExprAux cache
        (mkApp2 (mkConst ``NobleMemSem.evalMemStmts)
          (mkApp2 (mkConst ``NobleMemSem.MemExecState.mk) env0 mem0E) preStmtsE)
      let stPreEnv ← reduceLoopExprAux cache (mkProj ``NobleMemSem.MemExecState 0 stPre)
      let accIds ← Meta.reduce
        (← mkAppM ``List.map #[mkApp2 (mkConst ``Prod.fst [0, 0]) natTy (mkConst ``NobleMemSem.MemOperand), accInitsE])
        (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      let initVals ← reduceLoopExprAux cache
        (← mkAppM ``List.map
          #[Expr.lam `p (mkApp2 (mkConst ``Prod [0, 0]) natTy (mkConst ``NobleMemSem.MemOperand))
              (mkApp2 (mkConst ``NobleMemSem.evalMemOperand) stPreEnv (mkProj ``Prod 1 (Expr.bvar 0))) .default,
            accInitsE])
      let accInit0 := if initVals.isAppOfArity ``List.cons 3 then initVals.getAppArgs[1]!
        else mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
      let stepFnE := mkApp5 (mkConst ``NobleMemSem.evalLoopBodyStep)
        stPreEnv iterVarE accIds bodyE accYieldsE
      let declInfos : Array (Name × (Array Expr → TacticM Expr)) :=
        regFieldNames.map (fun nm => (nm, fun _ => pure bv64))
      let roles ← withLocalDeclsD declInfos fun regFVs => do
        let stEntryStack ← reduceLoopExpr (mkProj ``X86_64MemSem.MemState 21 stEntry)
        let stSym := mkAppN (mkConst ``X86_64MemSem.MemState.mk) #[
          regFVs[0]!, regFVs[1]!, regFVs[2]!, regFVs[3]!,
          regFVs[4]!, regFVs[5]!, regFVs[6]!, regFVs[7]!,
          regFVs[8]!, regFVs[9]!, regFVs[10]!, regFVs[11]!,
          regFVs[12]!, regFVs[13]!, regFVs[14]!, regFVs[15]!,
          mkApp4 (mkConst ``X86_64MemSem.Flags.mk)
            (mkApp (mkConst ``Option.none [0]) (mkConst ``Bool))
            (mkApp (mkConst ``Option.none [0]) (mkConst ``Bool))
            (mkApp (mkConst ``Option.none [0]) (mkConst ``Bool))
            (mkApp (mkConst ``Option.none [0]) (mkConst ``Bool)),
          mem0E, mkConst ``X86_64MemSem.emptyMem,
          mkProj ``X86_64MemSem.MemAbiInitState 15 initFV,
          mkNatLit 0, stEntryStack,
          mkConst ``Bool.false, mkConst ``Bool.false,
          rdList, wrList
        ]
        let (_, stAfter, _) ← proveStepNUntil cache progVal progVal backEdgePc 128 loopHeadPc stSym none
        let mut roles : Array RegRole := #[]
        for i in [:16] do
          let eVal ← reduceLoopExpr (mkProj ``X86_64MemSem.MemState i stEntry)
          let aVal ← reduceLoopExpr (mkProj ``X86_64MemSem.MemState i stAfter)
          let r ← classifyRegTransition regFVs[i]! eVal aVal accInit0
          roles := roles.push r
        pure roles
      let bodyProp ← buildInvExpr roles stEntry stepFnE initVals initFV nFV kFV stFV outBytesE
      mkLambdaFVars #[initFV, nFV, kFV, stFV] bodyProp

  -- Step B: Apply `counted_loop_inductive_refines`
  let zeroBudget := Nat.min baseFuelVal 16
  let entryBudget := Nat.min (baseFuelVal / 2) 16
  let epilogueBudget := baseFuelVal - entryBudget
  let _ := (finalDstsE, bytesE, progE, outBytesE, baseFuelE, bodyBudgetE)
  let g ← getMainGoal
  let newGoals ← g.withContext do
    let progTy := mkApp (mkConst ``List [0]) (mkConst ``X86_64MemSem.DecodedMemInstr)
    let optProg := mkApp (mkConst ``Option [0]) progTy
    let hdec := mkApp2 (mkConst ``Eq.refl [1]) optProg
      (mkApp2 (mkConst ``Option.some [0]) progTy progVal)
    let hbaseZero ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit zeroBudget, mkNatLit baseFuelVal])
    let hbaseLoop ← mkDecideProof (← mkAppM ``LE.le
      #[← mkAppM ``HAdd.hAdd #[mkNatLit entryBudget, mkNatLit epilogueBudget], mkNatLit baseFuelVal])
    let specE := mkApp (mkConst ``X86_64LoopInv.evalMemProgramUnboundedSpec) progE
    let wrE := Expr.lam `init initTy
      (mkApp3 (mkConst ``List.cons [0]) rangeTy
        (mkApp4 (mkConst ``Prod.mk [0, 0]) bv64 bv64
          (mkProj ``X86_64MemSem.MemAbiInitState 1 (Expr.bvar 0)) outBytesE)
        nilR) .default
    let app := mkAppN (mkConst ``X86_64LoopInv.counted_loop_inductive_refines) #[
      bytesE, progVal, specE, wrE, outBytesE,
      mkNatLit loopHeadPc, mkNatLit loopExitPc,
      mkNatLit zeroBudget, mkNatLit entryBudget, mkNatLit bodyBudgetVal, mkNatLit epilogueBudget,
      mkNatLit baseFuelVal, invLam, hdec, hbaseZero, hbaseLoop
    ]
    g.apply app
  setGoals newGoals

  -- Subgoal 1: hZero (n.toNat = 0)
  let zeroBudStx := Syntax.mkNumLit (toString zeroBudget)
  evalTactic (← `(tactic|
    focus (
      intro init n hpre h0
      have hn0 : n = 0#64 := X86_64LoopInv.bv64_toNat_zero_eq n h0
      subst hn0
      rcases init with ⟨rdi, rsi, rdx, rcx, rax0, r8_0, r9_0, r10_0, r11_0,
        rbx0, rbp0, r12_0, r13_0, r14_0, r15_0, rsp0, retAddr, zf0, sf0, of0, cf0, mem0, readable⟩
      rcases hpre with ⟨hrdx, _, hrd, _, _, _⟩
      dsimp only at hrdx hrd ⊢
      subst hrdx; subst hrd
      apply Exists.intro
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · loop_exec_to_ret $zeroBudStx
        simp only [
          X86_64MemSem.simpInRangeSpanB,
          Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true,
          Bool.not_true, Bool.not_false,
          X86_64MemSem.writeU64Cond_true]
        rfl
      all_goals (
        try intro addr
        try simp only [
          X86_64LoopInv.evalMemProgramUnboundedSpec,
          X86_64LoopInv.evalMemProgramUnbounded,
          X86_64LoopInv.evalMemStmtsUnbounded,
          X86_64LoopInv.evalMemStmtUnbounded,
          X86_64LoopInv.bv64_slt_zero_self, Bool.false_eq_true, ite_false,
          NobleMemSem.initMemEnv, NobleMemSem.initMemEnvAux,
          NobleMemSem.evalMemOperand, NobleMemSem.lookupMemEnv,
          NobleMemSem.evalIterN, NobleMemSem.bindMany,
          List.map,
          X86_64MemSem.writeU64Cond_true,
          X86_64MemSem.simpStackSubSub, X86_64MemSem.simpStackSubAdd,
          X86_64MemSem.readU64_writeU64_same, X86_64MemSem.simpReadU64WriteU64Stack,
          X86_64LoopInv.bv64_shift3_0, X86_64LoopInv.bv64_shift3_1,
          X86_64LoopInv.bv64_shift3_2, X86_64LoopInv.bv64_shift3_3,
          BitVec.add_zero, BitVec.sub_zero, BitVec.sub_add_cancel]
        try (repeat apply X86_64MemSem.writeU64_eq_writeU64_congr)
        all_goals (try with_reducible rfl)
        all_goals (try grind)))))

  -- Subgoal 2: hEntry (0 < n.toNat, pc 0 -> loopHeadPc)
  let lhStx := Syntax.mkNumLit (toString loopHeadPc)
  let ebStx := Syntax.mkNumLit (toString entryBudget)
  evalTactic (← `(tactic|
    focus (
      intro init n hpre hpos
      rcases init with ⟨rdi, rsi, rdx, rcx, rax0, r8_0, r9_0, r10_0, r11_0,
        rbx0, rbp0, r12_0, r13_0, r14_0, r15_0, rsp0, retAddr, zf0, sf0, of0, cf0, mem0, readable⟩
      rcases hpre with ⟨hrdx, hn_lt, hrd, _, _, _⟩
      dsimp only at hrdx hrd ⊢
      subst rdx; subst readable
      have hjle : X86_64MemSem.evalCond .le (X86_64MemSem.logicFlags (n &&& n)) = some false :=
        X86_64LoopInv.bv64_test_jle_pos n hpos hn_lt
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · loop_step_until $lhStx $ebStx using hjle
      · dsimp only
        repeat' constructor
        all_goals (
          try simp only [NobleMemSem.evalIterN, List.getD, BitVec.add_zero, BitVec.sub_zero]
          try rfl
          try grind))))

  -- Subgoal 3: hBody (k < n.toNat, loopHeadPc -> backEdgePc -> branch)
  let beStx := Syntax.mkNumLit (toString backEdgePc)
  let bbStx := Syntax.mkNumLit (toString bodyBudgetVal)
  evalTactic (← `(tactic|
    focus (
      intro init n hpre hpos k st hk hInv
      rcases init with ⟨rdi, rsi, rdx, rcx, rax0, r8_0, r9_0, r10_0, r11_0,
        rbx0, rbp0, r12_0, r13_0, r14_0, r15_0, rsp0, retAddr, zf0, sf0, of0, cf0, mem0, readable⟩
      rcases hpre with ⟨hrdx, hn_lt, hrd, _, _, _⟩
      dsimp only at hrdx hrd hInv ⊢
      subst rdx; subst readable
      cases st
      dsimp only at hInv ⊢
      destruct_inv_hyps hInv
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · loop_step_body_with_backedge $beStx $bbStx n k hk hn_lt
      · dsimp only
        repeat' constructor
        all_goals (
          try exact rfl
          try exact X86_64LoopInv.bv64_add_ofNat_succ _ _
          try exact X86_64LoopInv.bv64_sub_ofNat_succ _ _
          try (
            rw [X86_64LoopInv.inRangeSpanB_add_ofNat_u8 rdi n k hk hn_lt]
            simp only [Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false,
              Bool.not_true, Bool.not_false])
          try (
            rw [NobleMemSem.evalIterN_succ]
            conv => rhs; rw [X86_64LoopInv.evalIterN_eq_pair_of_snd_const _ (fun _ _ _ => rfl)]
            conv => rhs; rw [X86_64LoopInv.evalIterN_fst_eq_singleton_getD _ (fun _ _ _ => rfl)]
            simp only [NobleMemSem.evalLoopBodyStep, NobleMemSem.evalMemStmts,
              NobleMemSem.evalMemStmt, NobleMemSem.evalMemOperand, NobleMemSem.lookupMemEnv,
              NobleMemSem.evalMemBinOp, NobleMemSem.evalMemUnOp, NobleMemSem.bindMany,
              NobleMemSem.evalOperands, NobleMemSem.readU8Zext64, NobleMemSem.readU8Bv,
              X86_64LoopInv.list_getD_singleton,
              X86_64LoopInv.bv8_extractLsb'_setWidth64,
              X86_64LoopInv.bv8_extractLsb'_mask_ff00_or_zext,
              X86_64LoopInv.bitmask_shift_x86_eq_noble,
              X86_64LoopInv.bitmask_shift_x86_and32_eq_noble,
              Bool.cond_eq_ite]
            first
              | rfl
              | grind
              | (congr 1; generalize mem0 (rdi + BitVec.ofNat 64 k) = b; revert b; apply X86_64LoopInv.forall_uint8_of_fin16; decide))))))

  -- Subgoal 4: hEpilogue (0 < n.toNat, loopExitPc -> ret)
  let epiStx := Syntax.mkNumLit (toString epilogueBudget)
  evalTactic (← `(tactic|
    focus (
      intro init n hpre hpos stEnd hInv
      rcases init with ⟨rdi, rsi, rdx, rcx, rax0, r8_0, r9_0, r10_0, r11_0,
        rbx0, rbp0, r12_0, r13_0, r14_0, r15_0, rsp0, retAddr, zf0, sf0, of0, cf0, mem0, readable⟩
      rcases hpre with ⟨hrdx, hn_lt, hrd, _, _, _⟩
      dsimp only at hrdx hrd hInv ⊢
      subst rdx; subst readable
      cases stEnd
      dsimp only at hInv ⊢
      destruct_inv_hyps hInv
      have hslt : BitVec.slt 0#64 n = true := X86_64LoopInv.bv64_slt_zero_of_pos n hpos hn_lt
      apply Exists.intro
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · loop_exec_to_ret $epiStx
        simp only [
          X86_64MemSem.simpInRangeSpanB,
          Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true,
          Bool.not_true, Bool.not_false,
          X86_64MemSem.writeU64Cond_true]
        rfl
      all_goals (
        try intro addr
        try simp only [
          X86_64LoopInv.evalMemProgramUnboundedSpec,
          X86_64LoopInv.evalMemProgramUnbounded,
          X86_64LoopInv.evalMemStmtsUnbounded,
          X86_64LoopInv.evalMemStmtUnbounded,
          NobleMemSem.initMemEnv, NobleMemSem.initMemEnvAux,
          Nat.succ_eq_add_one, Nat.reduceAdd,
          NobleMemSem.evalMemOperand, NobleMemSem.lookupMemEnv,
          NobleMemSem.bindMany,
          List.map,
          hslt, ite_true,
          X86_64MemSem.writeU64Cond_true,
          X86_64MemSem.simpStackSubSub, X86_64MemSem.simpStackSubAdd,
          X86_64MemSem.readU64_writeU64_same, X86_64MemSem.simpReadU64WriteU64Stack,
          X86_64LoopInv.bv64_shift3_0, X86_64LoopInv.bv64_shift3_1,
          X86_64LoopInv.bv64_shift3_2, X86_64LoopInv.bv64_shift3_3,
          BitVec.add_zero, BitVec.sub_zero, BitVec.sub_add_cancel]
        try rw [X86_64LoopInv.evalIterN_snd_const _ (fun _ _ _ => rfl)]
        try (
          conv => rhs; rw [X86_64LoopInv.evalIterN_fst_eq_singleton_getD _ (fun _ _ _ => rfl)]
          simp only [NobleMemSem.bindMany, NobleMemSem.lookupMemEnv])
        try (repeat apply X86_64MemSem.writeU64_eq_writeU64_congr)
        all_goals (try with_reducible rfl)
        all_goals (try grind)))))

end UnboundedLoopTactic

/-! ## 6. All 6 Real LLVM 21 `-O3` RESP Kernels: End-to-End Unbounded `∀n` Proofs (0 `sorryAx`) -/

/-- Exact LLVM 21 `-O3` + `llc -O2` `.text` bytes of `K1_resp_wire_ctrl_scan` baseline (101 B). -/
def k1BaseBytes : List UInt8 :=
  [0x48, 0x85, 0xD2, 0x7E, 0x5A, 0x53, 0x31, 0xC0, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x0F, 0xB6, 0x0F, 0x80, 0xF9, 0x24, 0x41, 0x0F, 0x94, 0xC0, 0x80, 0xF9, 0x2B, 0x41, 0x0F, 0x94,
   0xC1, 0x80, 0xF9, 0x3A, 0x41, 0x0F, 0x94, 0xC2, 0x80, 0xF9, 0x2D, 0x41, 0x0F, 0x94, 0xC3, 0x80,
   0xF9, 0x0D, 0x0F, 0x94, 0xC3, 0x45, 0x08, 0xC1, 0x45, 0x08, 0xD3, 0x45, 0x08, 0xCB, 0x80, 0xE1,
   0xDF, 0x80, 0xF9, 0x0A, 0x0F, 0x94, 0xC1, 0x08, 0xD9, 0x44, 0x08, 0xD9, 0x0F, 0xB6, 0xC9, 0x48,
   0x01, 0xC8, 0x48, 0xFF, 0xC7, 0x48, 0xFF, 0xCA, 0x75, 0xB6, 0x5B, 0x48, 0x89, 0x06, 0xC3, 0x31,
   0xC0, 0x48, 0x89, 0x06, 0xC3]

def k1BaseProg (maxUnroll : Nat := 0) : MemProgram :=
  { stmts := [
      .forLoop 4 (.var 2) [(5, .imm 0#64)] [
        .bufLoadU8 6 (.var 0) (.var 4),
        .bin 7 .eq (.var 6) (.imm 36#64),
        .bin 8 .eq (.var 6) (.imm 43#64),
        .bin 9 .eq (.var 6) (.imm 58#64),
        .bin 10 .eq (.var 6) (.imm 45#64),
        .bin 11 .eq (.var 6) (.imm 42#64),
        .bin 12 .eq (.var 6) (.imm 13#64),
        .bin 13 .eq (.var 6) (.imm 10#64),
        .bin 14 .or (.var 7) (.var 8),
        .bin 15 .or (.var 9) (.var 10),
        .bin 16 .or (.var 11) (.var 12),
        .bin 17 .or (.var 14) (.var 15),
        .bin 18 .or (.var 16) (.var 13),
        .bin 19 .or (.var 17) (.var 18),
        .bin 20 .add (.var 5) (.var 19)
      ] [.var 20] [3] maxUnroll,
      .bufStore (.var 1) (.imm 0#64) (.var 3)
    ],
    ret := .var 3 }

/-- Exact LLVM 21 `-O3` + `llc -O2` `.text` bytes of `K1_resp_wire_ctrl_scan` fast (69 B). -/
def k1FastBytes : List UInt8 :=
  [0x31, 0xC0, 0x48, 0x85, 0xD2, 0x7E, 0x3A, 0x49, 0xB8, 0x00, 0x24, 0x00, 0x00, 0x10, 0x2C,
   0x00, 0x04, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x44,
   0x00, 0x00, 0x0F, 0xB6, 0x0F, 0x4D, 0x89, 0xC1, 0x49, 0xD3, 0xE9, 0x45, 0x31, 0xD2, 0x80,
   0xF9, 0x40, 0x41, 0x0F, 0x92, 0xC2, 0x45, 0x21, 0xCA, 0x4C, 0x01, 0xD0, 0x48, 0xFF, 0xC7,
   0x48, 0xFF, 0xCA, 0x75, 0xDF, 0x48, 0x89, 0x06, 0xC3]

def k1FastProg (maxUnroll : Nat := 0) : MemProgram :=
  { stmts := [
      .forLoop 4 (.var 2) [(5, .imm 0#64)] [
        .bufLoadU8 6 (.var 0) (.var 4),
        .bin 7 .shr (.imm 288278823382819840#64) (.var 6),
        .bin 8 .lt (.var 6) (.imm 64#64),
        .bin 9 .and (.var 7) (.var 8),
        .bin 10 .add (.var 5) (.var 9)
      ] [.var 10] [3] maxUnroll,
      .bufStore (.var 1) (.imm 0#64) (.var 3)
    ],
    ret := .var 3 }

/-- Exact LLVM 21 `-O3` + `llc -O2` `.text` bytes of `K2_resp_sigil_scan` baseline (73 B). -/
def k2BaseBytes : List UInt8 :=
  [0x31, 0xC0, 0x48, 0x85, 0xD2, 0x7E, 0x3E, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x0F, 0xB6, 0x0F, 0x80, 0xF9, 0x24, 0x41, 0x0F, 0x94, 0xC0, 0x80, 0xF9, 0x2B, 0x41, 0x0F, 0x94,
   0xC1, 0x80, 0xF9, 0x3A, 0x41, 0x0F, 0x94, 0xC2, 0x80, 0xF9, 0x2D, 0x0F, 0x94, 0xC1, 0x45, 0x08,
   0xC1, 0x44, 0x08, 0xD1, 0x44, 0x08, 0xC9, 0x0F, 0xB6, 0xC9, 0x48, 0x01, 0xC8, 0x48, 0xFF, 0xC7,
   0x48, 0xFF, 0xCA, 0x75, 0xCB, 0x48, 0x89, 0x06, 0xC3]

def k2BaseProg (maxUnroll : Nat := 0) : MemProgram :=
  { stmts := [
      .forLoop 4 (.var 2) [(5, .imm 0#64)] [
        .bufLoadU8 6 (.var 0) (.var 4),
        .bin 7 .eq (.var 6) (.imm 36#64),
        .bin 8 .eq (.var 6) (.imm 43#64),
        .bin 9 .eq (.var 6) (.imm 58#64),
        .bin 10 .eq (.var 6) (.imm 45#64),
        .bin 11 .or (.var 7) (.var 8),
        .bin 12 .or (.var 9) (.var 10),
        .bin 13 .or (.var 11) (.var 12),
        .bin 14 .add (.var 5) (.var 13)
      ] [.var 14] [3] maxUnroll,
      .bufStore (.var 1) (.imm 0#64) (.var 3)
    ],
    ret := .var 3 }

/-- Exact LLVM 21 `-O3` + `llc -O2` `.text` bytes of `K2_resp_sigil_scan` fast (69 B). -/
def k2FastBytes : List UInt8 :=
  [0x31, 0xC0, 0x48, 0x85, 0xD2, 0x7E, 0x3A, 0x49, 0xB8, 0x00, 0x00, 0x00, 0x00, 0x10, 0x28, 0x00,
   0x04, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x44, 0x00, 0x00,
   0x0F, 0xB6, 0x0F, 0x45, 0x31, 0xC9, 0x80, 0xF9, 0x40, 0x41, 0x0F, 0x92, 0xC1, 0x4D, 0x89, 0xC2,
   0x49, 0xD3, 0xEA, 0x45, 0x21, 0xD1, 0x4C, 0x01, 0xC8, 0x48, 0xFF, 0xC7, 0x48, 0xFF, 0xCA, 0x75,
   0xDF, 0x48, 0x89, 0x06, 0xC3]

def k2FastProg (maxUnroll : Nat := 0) : MemProgram :=
  { stmts := [
      .forLoop 4 (.var 2) [(5, .imm 0#64)] [
        .bufLoadU8 6 (.var 0) (.var 4),
        .bin 7 .lt (.var 6) (.imm 64#64),
        .bin 8 .shr (.imm 288274425336299520#64) (.var 6),
        .bin 9 .and (.var 8) (.var 7),
        .bin 10 .add (.var 5) (.var 9)
      ] [.var 10] [3] maxUnroll,
      .bufStore (.var 1) (.imm 0#64) (.var 3)
    ],
    ret := .var 3 }

/-- Exact LLVM 21 `-O3` + `llc -O2` `.text` bytes of `K3_lex_resp_wire_digest` baseline (128 B). -/
def k3BaseBytes : List UInt8 :=
  [0x48, 0xB8, 0x83, 0x03, 0x9D, 0x73, 0xB0, 0x0F, 0x65, 0x14, 0x48, 0x85, 0xD2, 0x7E, 0x69, 0x55,
   0x41, 0x56, 0x53, 0x48, 0x89, 0xD1, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x44, 0x0F, 0xB6, 0x07, 0x49, 0x83, 0xF8, 0x0A, 0x41, 0x0F, 0x94, 0xC1, 0x49, 0x83, 0xF8, 0x0D,
   0x41, 0x0F, 0x94, 0xC2, 0x49, 0x83, 0xF8, 0x2D, 0x41, 0x0F, 0x94, 0xC3, 0x49, 0x83, 0xF8, 0x3A,
   0x0F, 0x94, 0xC3, 0x49, 0x83, 0xF8, 0x2B, 0x40, 0x0F, 0x94, 0xC5, 0x49, 0x83, 0xF8, 0x24, 0x41,
   0x0F, 0x94, 0xC6, 0x41, 0x08, 0xEE, 0x44, 0x08, 0xDB, 0x44, 0x08, 0xF3, 0x45, 0x08, 0xCA, 0x41,
   0x08, 0xDA, 0x45, 0x0F, 0xB6, 0xCA, 0x4C, 0x31, 0xC0, 0x4C, 0x01, 0xC8, 0x48, 0xFF, 0xC7, 0x48,
   0xFF, 0xC9, 0x75, 0xAC, 0x5B, 0x41, 0x5E, 0x5D, 0x48, 0x89, 0x06, 0x48, 0x89, 0x56, 0x08, 0xC3]

def k3BaseProg (maxUnroll : Nat := 0) : MemProgram :=
  { stmts := [
      .forLoop 4 (.var 2) [(5, .imm 1469598103934665603#64)] [
        .bufLoadU8 6 (.var 0) (.var 4),
        .bin 7 .eq (.var 6) (.imm 36#64),
        .bin 8 .eq (.var 6) (.imm 43#64),
        .bin 9 .eq (.var 6) (.imm 58#64),
        .bin 10 .eq (.var 6) (.imm 45#64),
        .bin 11 .eq (.var 6) (.imm 13#64),
        .bin 12 .eq (.var 6) (.imm 10#64),
        .bin 13 .or (.var 7) (.var 8),
        .bin 14 .or (.var 9) (.var 10),
        .bin 15 .or (.var 11) (.var 12),
        .bin 16 .or (.var 13) (.var 14),
        .bin 17 .or (.var 16) (.var 15),
        .bin 18 .xor (.var 5) (.var 6),
        .bin 19 .add (.var 18) (.var 17)
      ] [.var 19] [3] maxUnroll,
      .bufStore (.var 1) (.imm 0#64) (.var 3),
      .bufStore (.var 1) (.imm 1#64) (.var 2)
    ],
    ret := .var 3 }

/-- Exact LLVM 21 `-O3` + `llc -O2` `.text` bytes of `K3_lex_resp_wire_digest` fast (77 B). -/
def k3FastBytes : List UInt8 :=
  [0x48, 0xB8, 0x83, 0x03, 0x9D, 0x73, 0xB0, 0x0F, 0x65, 0x14, 0x48, 0x85, 0xD2, 0x7E, 0x36, 0x49,
   0xB8, 0x00, 0x24, 0x00, 0x00, 0x10, 0x28, 0x00, 0x04, 0x49, 0x89, 0xD1, 0x0F, 0x1F, 0x40, 0x00,
   0x0F, 0xB6, 0x0F, 0x45, 0x31, 0xD2, 0x48, 0x83, 0xF9, 0x40, 0x41, 0x0F, 0x92, 0xC2, 0x4D, 0x89,
   0xC3, 0x49, 0xD3, 0xEB, 0x45, 0x21, 0xDA, 0x48, 0x31, 0xC8, 0x4C, 0x01, 0xD0, 0x48, 0xFF, 0xC7,
   0x49, 0xFF, 0xC9, 0x75, 0xDB, 0x48, 0x89, 0x06, 0x48, 0x89, 0x56, 0x08, 0xC3]

def k3FastProg (maxUnroll : Nat := 0) : MemProgram :=
  { stmts := [
      .forLoop 4 (.var 2) [(5, .imm 1469598103934665603#64)] [
        .bufLoadU8 6 (.var 0) (.var 4),
        .bin 7 .lt (.var 6) (.imm 64#64),
        .bin 8 .shr (.imm 288274425336308736#64) (.var 6),
        .bin 9 .and (.var 8) (.var 7),
        .bin 10 .xor (.var 5) (.var 6),
        .bin 11 .add (.var 10) (.var 9)
      ] [.var 11] [3] maxUnroll,
      .bufStore (.var 1) (.imm 0#64) (.var 3),
      .bufStore (.var 1) (.imm 1#64) (.var 2)
    ],
    ret := .var 3 }

set_option maxHeartbeats 800000 in
theorem k1_base_unbounded_refines :
    memAbiRefinesUnboundedProg k1BaseBytes (k1BaseProg 0) 8#64 (linearFuel 32 32) := by
  unbounded_loop_btv_prove

theorem k1_fast_unbounded_refines :
    memAbiRefinesUnboundedProg k1FastBytes (k1FastProg 0) 8#64 (linearFuel 32 32) := by
  unbounded_loop_btv_prove

set_option maxHeartbeats 800000 in
theorem k2_base_unbounded_refines :
    memAbiRefinesUnboundedProg k2BaseBytes (k2BaseProg 0) 8#64 (linearFuel 32 32) := by
  unbounded_loop_btv_prove

theorem k2_fast_unbounded_refines :
    memAbiRefinesUnboundedProg k2FastBytes (k2FastProg 0) 8#64 (linearFuel 32 32) := by
  unbounded_loop_btv_prove

set_option maxHeartbeats 800000 in
theorem k3_base_unbounded_refines :
    memAbiRefinesUnboundedProg k3BaseBytes (k3BaseProg 0) 16#64 (linearFuel 32 32) := by
  unbounded_loop_btv_prove

set_option maxHeartbeats 800000 in
theorem k3_fast_unbounded_refines :
    memAbiRefinesUnboundedProg k3FastBytes (k3FastProg 0) 16#64 (linearFuel 32 32) := by
  unbounded_loop_btv_prove

/-! ## 7. Unbounded Cross-Refinement (`fast = base` for ALL `n < 2^62` & 1 MB Corollaries) -/

/-- Generic unbounded cross-refinement combiner: if `fastBytes` refines `fastProg` and
`baseBytes` refines `baseProg` for all `n < 2^62`, and their unbounded Noble specs agree on
every `(init, n)`, then BOTH binaries terminate cleanly with identical `RAX`, byte-for-byte
identical post-memory, and intact caller-memory frame conditions for ALL `n < 2^62`. -/
theorem cross_refines_of_unbounded
    {fastBytes baseBytes : List UInt8}
    {fastProg baseProg : MemProgram}
    {outBytes : BitVec 64}
    {fuelFast fuelBase : Nat → Nat}
    (hFast : memAbiRefinesUnboundedProg fastBytes fastProg outBytes fuelFast)
    (hBase : memAbiRefinesUnboundedProg baseBytes baseProg outBytes fuelBase)
    (hSpec : ∀ (init : MemAbiInitState) (n : BitVec 64),
      evalMemProgramUnboundedSpec fastProg init n = evalMemProgramUnboundedSpec baseProg init n) :
    ∀ (init : MemAbiInitState) (n : BitVec 64),
      unboundedPrecond init n outBytes →
      ∃ postFast postBase,
        execX86MemAbi fastBytes [(init.rsi, outBytes)] (fuelFast n.toNat) init = some postFast ∧
        execX86MemAbi baseBytes [(init.rsi, outBytes)] (fuelBase n.toNat) init = some postBase ∧
        postFast.rax = postBase.rax ∧
        (∀ addr : BitVec 64, postFast.mem addr = postBase.mem addr) ∧
        memFramePreserved init.mem0 postFast.mem [(init.rsi, outBytes)] ∧
        memFramePreserved init.mem0 postBase.mem [(init.rsi, outBytes)] := by
  intro init n hpre
  rcases hFast init n hpre with ⟨pF, hexF, hraxF, hmemF, hfrF, _⟩
  rcases hBase init n hpre with ⟨pB, hexB, hraxB, hmemB, hfrB, _⟩
  have hsp := hSpec init n
  refine ⟨pF, pB, hexF, hexB, ?_, ?_, hfrF, hfrB⟩
  · rw [hraxF, hraxB, hsp]
  · intro addr; rw [hmemF addr, hmemB addr, hsp]

/-- Helper: two single-loop programs with identical outer structure and equivalent single-iteration
loop bodies have identical `evalMemProgramUnboundedSpec` for ALL `(init, n)`. -/
private theorem evalMemProgramUnbounded_singleLoop_congr
    (iterVar : Nat) (boundOp : MemOperand) (accInits : List (Nat × MemOperand))
    (body1 body2 : List MemStmt) (accYields1 accYields2 : List MemOperand)
    (finalDsts : List Nat) (postStmts : List MemStmt) (retOp : MemOperand)
    (init : MemAbiInitState) (n : BitVec 64)
    (hstep : ∀ (i : BitVec 64) (s : List (BitVec 64) × Mem),
      evalLoopBodyStep (initMemEnv [init.rdi, init.rsi, n, init.rcx, init.r8_0, init.r9_0])
        iterVar (accInits.map Prod.fst) body1 accYields1 i s =
      evalLoopBodyStep (initMemEnv [init.rdi, init.rsi, n, init.rcx, init.r8_0, init.r9_0])
        iterVar (accInits.map Prod.fst) body2 accYields2 i s) :
    evalMemProgramUnboundedSpec
      ({ stmts := .forLoop iterVar boundOp accInits body1 accYields1 finalDsts 0 :: postStmts, ret := retOp })
      init n =
    evalMemProgramUnboundedSpec
      ({ stmts := .forLoop iterVar boundOp accInits body2 accYields2 finalDsts 0 :: postStmts, ret := retOp })
      init n := by
  simp only [evalMemProgramUnboundedSpec, evalMemProgramUnbounded, evalMemStmtsUnbounded,
    evalMemStmtUnbounded]
  rw [evalIterN_congr hstep]

theorem k1_spec_unbounded_equiv (init : MemAbiInitState) (n : BitVec 64) :
    evalMemProgramUnboundedSpec (k1FastProg 0) init n =
    evalMemProgramUnboundedSpec (k1BaseProg 0) init n := by
  apply evalMemProgramUnbounded_singleLoop_congr
  intro i s
  rcases s with ⟨xs, m⟩
  cases xs with
  | nil =>
      simp only [evalLoopBodyStep, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
        evalMemBinOp, bindMany, evalOperands, readU8Zext64, initMemEnv, initMemEnvAux, List.map]
      congr 2; congr 1; generalize m (init.rdi + i) = b; revert b; apply forall_uint8_of_fin16; decide
  | cons a rest =>
      simp only [evalLoopBodyStep, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
        evalMemBinOp, bindMany, evalOperands, readU8Zext64, initMemEnv, initMemEnvAux, List.map]
      congr 2; congr 1; generalize m (init.rdi + i) = b; revert b; apply forall_uint8_of_fin16; decide

theorem k2_spec_unbounded_equiv (init : MemAbiInitState) (n : BitVec 64) :
    evalMemProgramUnboundedSpec (k2FastProg 0) init n =
    evalMemProgramUnboundedSpec (k2BaseProg 0) init n := by
  apply evalMemProgramUnbounded_singleLoop_congr
  intro i s
  rcases s with ⟨xs, m⟩
  cases xs with
  | nil =>
      simp only [evalLoopBodyStep, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
        evalMemBinOp, bindMany, evalOperands, readU8Zext64, initMemEnv, initMemEnvAux, List.map]
      congr 2; congr 1; generalize m (init.rdi + i) = b; revert b; apply forall_uint8_of_fin16; decide
  | cons a rest =>
      simp only [evalLoopBodyStep, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
        evalMemBinOp, bindMany, evalOperands, readU8Zext64, initMemEnv, initMemEnvAux, List.map]
      congr 2; congr 1; generalize m (init.rdi + i) = b; revert b; apply forall_uint8_of_fin16; decide

theorem k3_spec_unbounded_equiv (init : MemAbiInitState) (n : BitVec 64) :
    evalMemProgramUnboundedSpec (k3FastProg 0) init n =
    evalMemProgramUnboundedSpec (k3BaseProg 0) init n := by
  apply evalMemProgramUnbounded_singleLoop_congr
  intro i s
  rcases s with ⟨xs, m⟩
  cases xs with
  | nil =>
      simp only [evalLoopBodyStep, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
        evalMemBinOp, bindMany, evalOperands, readU8Zext64, initMemEnv, initMemEnvAux, List.map]
      congr 2; congr 1; generalize m (init.rdi + i) = b; revert b; apply forall_uint8_of_fin16; decide
  | cons a rest =>
      simp only [evalLoopBodyStep, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
        evalMemBinOp, bindMany, evalOperands, readU8Zext64, initMemEnv, initMemEnvAux, List.map]
      congr 2; congr 1; generalize m (init.rdi + i) = b; revert b; apply forall_uint8_of_fin16; decide

/-- Unbounded cross-refinement for K1 (`resp_wire_ctrl_scan`): fast 69B == baseline 101B for ALL `n < 2^62`. -/
theorem k1_cross_refines_unbounded :
    ∀ (init : MemAbiInitState) (n : BitVec 64),
      unboundedPrecond init n 8#64 →
      ∃ postFast postBase,
        execX86MemAbi k1FastBytes [(init.rsi, 8#64)] (linearFuel 32 32 n.toNat) init = some postFast ∧
        execX86MemAbi k1BaseBytes [(init.rsi, 8#64)] (linearFuel 32 32 n.toNat) init = some postBase ∧
        postFast.rax = postBase.rax ∧
        (∀ addr : BitVec 64, postFast.mem addr = postBase.mem addr) ∧
        memFramePreserved init.mem0 postFast.mem [(init.rsi, 8#64)] ∧
        memFramePreserved init.mem0 postBase.mem [(init.rsi, 8#64)] :=
  cross_refines_of_unbounded k1_fast_unbounded_refines k1_base_unbounded_refines k1_spec_unbounded_equiv

/-- Unbounded cross-refinement for K2 (`resp_sigil_scan`): fast 69B == baseline 73B for ALL `n < 2^62`. -/
theorem k2_cross_refines_unbounded :
    ∀ (init : MemAbiInitState) (n : BitVec 64),
      unboundedPrecond init n 8#64 →
      ∃ postFast postBase,
        execX86MemAbi k2FastBytes [(init.rsi, 8#64)] (linearFuel 32 32 n.toNat) init = some postFast ∧
        execX86MemAbi k2BaseBytes [(init.rsi, 8#64)] (linearFuel 32 32 n.toNat) init = some postBase ∧
        postFast.rax = postBase.rax ∧
        (∀ addr : BitVec 64, postFast.mem addr = postBase.mem addr) ∧
        memFramePreserved init.mem0 postFast.mem [(init.rsi, 8#64)] ∧
        memFramePreserved init.mem0 postBase.mem [(init.rsi, 8#64)] :=
  cross_refines_of_unbounded k2_fast_unbounded_refines k2_base_unbounded_refines k2_spec_unbounded_equiv

/-- Unbounded cross-refinement for K3 (`lex_resp_wire_digest`): fast 77B == baseline 128B for ALL `n < 2^62`. -/
theorem k3_cross_refines_unbounded :
    ∀ (init : MemAbiInitState) (n : BitVec 64),
      unboundedPrecond init n 16#64 →
      ∃ postFast postBase,
        execX86MemAbi k3FastBytes [(init.rsi, 16#64)] (linearFuel 32 32 n.toNat) init = some postFast ∧
        execX86MemAbi k3BaseBytes [(init.rsi, 16#64)] (linearFuel 32 32 n.toNat) init = some postBase ∧
        postFast.rax = postBase.rax ∧
        (∀ addr : BitVec 64, postFast.mem addr = postBase.mem addr) ∧
        memFramePreserved init.mem0 postFast.mem [(init.rsi, 16#64)] ∧
        memFramePreserved init.mem0 postBase.mem [(init.rsi, 16#64)] :=
  cross_refines_of_unbounded k3_fast_unbounded_refines k3_base_unbounded_refines k3_spec_unbounded_equiv

/-- Explicit 1 MB (`n = 1,048,576`) cross-refinement corollary for K1 (`resp_wire_ctrl_scan`). -/
theorem k1_cross_refines_1mb (init : MemAbiInitState)
    (hpre : unboundedPrecond init 1048576#64 8#64) :
    ∃ postFast postBase,
      execX86MemAbi k1FastBytes [(init.rsi, 8#64)] (linearFuel 32 32 1048576) init = some postFast ∧
      execX86MemAbi k1BaseBytes [(init.rsi, 8#64)] (linearFuel 32 32 1048576) init = some postBase ∧
      postFast.rax = postBase.rax ∧
      (∀ addr : BitVec 64, postFast.mem addr = postBase.mem addr) ∧
      memFramePreserved init.mem0 postFast.mem [(init.rsi, 8#64)] ∧
      memFramePreserved init.mem0 postBase.mem [(init.rsi, 8#64)] :=
  k1_cross_refines_unbounded init 1048576#64 hpre

/-- Explicit 1 MB (`n = 1,048,576`) cross-refinement corollary for K2 (`resp_sigil_scan`). -/
theorem k2_cross_refines_1mb (init : MemAbiInitState)
    (hpre : unboundedPrecond init 1048576#64 8#64) :
    ∃ postFast postBase,
      execX86MemAbi k2FastBytes [(init.rsi, 8#64)] (linearFuel 32 32 1048576) init = some postFast ∧
      execX86MemAbi k2BaseBytes [(init.rsi, 8#64)] (linearFuel 32 32 1048576) init = some postBase ∧
      postFast.rax = postBase.rax ∧
      (∀ addr : BitVec 64, postFast.mem addr = postBase.mem addr) ∧
      memFramePreserved init.mem0 postFast.mem [(init.rsi, 8#64)] ∧
      memFramePreserved init.mem0 postBase.mem [(init.rsi, 8#64)] :=
  k2_cross_refines_unbounded init 1048576#64 hpre

/-- Explicit 1 MB (`n = 1,048,576`) cross-refinement corollary for K3 (`lex_resp_wire_digest`). -/
theorem k3_cross_refines_1mb (init : MemAbiInitState)
    (hpre : unboundedPrecond init 1048576#64 16#64) :
    ∃ postFast postBase,
      execX86MemAbi k3FastBytes [(init.rsi, 16#64)] (linearFuel 32 32 1048576) init = some postFast ∧
      execX86MemAbi k3BaseBytes [(init.rsi, 16#64)] (linearFuel 32 32 1048576) init = some postBase ∧
      postFast.rax = postBase.rax ∧
      (∀ addr : BitVec 64, postFast.mem addr = postBase.mem addr) ∧
      memFramePreserved init.mem0 postFast.mem [(init.rsi, 16#64)] ∧
      memFramePreserved init.mem0 postBase.mem [(init.rsi, 16#64)] :=
  k3_cross_refines_unbounded init 1048576#64 hpre

/-! ## 8. Mandatory Non-Vacuity, Fuel-Exhaustion & Hostile `n ≥ 5` Backdoor Theorems -/

/-- Concrete `MemAbiInitState` witness constructor at disjoint regions
`rdi = 0x10000000`, `rsi = 0x20000000`, `rdx = n`. -/
@[simp] def concreteUnboundedWitness (n : BitVec 64) (mem0 : Mem := emptyMem) : MemAbiInitState :=
  defaultMemAbiInit 0x10000000#64 0x20000000#64 n 0#64 mem0 [(0x10000000#64, n)]

/-- **Non-Vacuity Witness Theorem (`unbounded_precond_satisfiable_1mb`)**:
explicitly constructs concrete `MemAbiInitState` witnesses satisfying `unboundedPrecond`
for `n = 0`, `n = 3`, `n = 5`, AND `n = 1,048,576` (1 MB) across both 8-byte (`K1`/`K2`)
and 16-byte (`K3`) output buffers! -/
theorem unbounded_precond_satisfiable_1mb :
    (∃ init, unboundedPrecond init 0#64 8#64) ∧
    (∃ init, unboundedPrecond init 3#64 8#64) ∧
    (∃ init, unboundedPrecond init 5#64 8#64) ∧
    (∃ init, unboundedPrecond init 1048576#64 8#64) ∧
    (∃ init, unboundedPrecond init 1048576#64 16#64) := by
  refine ⟨⟨concreteUnboundedWitness 0#64, ?_⟩,
          ⟨concreteUnboundedWitness 3#64, ?_⟩,
          ⟨concreteUnboundedWitness 5#64, ?_⟩,
          ⟨concreteUnboundedWitness 1048576#64, ?_⟩,
          ⟨concreteUnboundedWitness 1048576#64, ?_⟩⟩ <;>
  · simp only [unboundedPrecond, concreteUnboundedWitness, defaultMemAbiInit]
    refine ⟨trivial, by decide, trivial, by decide, by decide, by decide⟩

/-- Concrete fuel-exhaustion fail-closed witness on `K1_fast` at `n = 1`:
supplying insufficient fuel (`fuel = 10` < 19 required steps) fails closed returning `none`. -/
theorem k1_fast_insufficient_fuel_none :
    execX86MemAbi k1FastBytes [(0x20000000#64, 8#64)] 10 (concreteUnboundedWitness 1#64) = none := by
  rfl

/-- **Hostile `n ≥ 5` Backdoor Binary** (86 bytes):
Prepends `cmpq $5, %rdx; jae +69` (`48 83 FA 05 73 45`) to the exact 69-byte `k2FastBytes`
(preserving all PC-relative branches inside `k2FastBytes`) and appends a backdoor stub at offset
`0x4B`: `movq $0xDEAD, %rax; movq %rax, (%rsi); retq` (`48 C7 C0 AD DE 00 00 48 89 06 C3`).
- For every bounded HW-47 test length `n ∈ {0, 1, 2, 4}`, `jae` is NOT taken -> executes `k2FastBytes`!
- For `n ≥ 5` (including `n = 5` and `n = 1,048,576`), `jae` IS taken -> returns `0xDEAD`! -/
def nGe5BackdoorBytes : List UInt8 :=
  [0x48, 0x83, 0xFA, 0x05, 0x73, 0x45] ++
  k2FastBytes ++
  [0x48, 0xC7, 0xC0, 0xAD, 0xDE, 0x00, 0x00, 0x48, 0x89, 0x06, 0xC3]

/-- **Hostile `n ≥ 5` Backdoor Theorem (`neg_n_ge_5_backdoor_passes_bounded_refuted_unbounded`)**:
Formally proves BOTH halves of Astra 6.2 & Fable 5.2's #1 CRITICAL finding:
1. `nGe5BackdoorBytes` **PASSES** bounded `memAbiRefines` at ALL `n ∈ {0, 1, 2, 4}`!
2. `nGe5BackdoorBytes` is **PROVABLY REFUTED** (`¬ memAbiRefinesUnboundedProg ...`) for EVERY
   fuel function `fuelFn : Nat → Nat` — caught immediately at `n = 5`! -/
theorem neg_n_ge_5_backdoor_passes_bounded_refuted_unbounded :
    (∀ init, init.rdx = 0#64 → init.readable = [(init.rdi, 0#64)] →
      noWrapB (init.rdi, 0#64) = true → noWrapB (init.rsi, 8#64) = true →
      rangesDisjointB (init.rdi, 0#64) (init.rsi, 8#64) = true →
      memAbiRefines nGe5BackdoorBytes (k2FastProg 4) [(init.rsi, 8#64)] 256 init) ∧
    (∀ init, init.rdx = 1#64 → init.readable = [(init.rdi, 1#64)] →
      noWrapB (init.rdi, 1#64) = true → noWrapB (init.rsi, 8#64) = true →
      rangesDisjointB (init.rdi, 1#64) (init.rsi, 8#64) = true →
      memAbiRefines nGe5BackdoorBytes (k2FastProg 4) [(init.rsi, 8#64)] 256 init) ∧
    (∀ init, init.rdx = 2#64 → init.readable = [(init.rdi, 2#64)] →
      noWrapB (init.rdi, 2#64) = true → noWrapB (init.rsi, 8#64) = true →
      rangesDisjointB (init.rdi, 2#64) (init.rsi, 8#64) = true →
      memAbiRefines nGe5BackdoorBytes (k2FastProg 4) [(init.rsi, 8#64)] 256 init) ∧
    (∀ init, init.rdx = 4#64 → init.readable = [(init.rdi, 4#64)] →
      noWrapB (init.rdi, 4#64) = true → noWrapB (init.rsi, 8#64) = true →
      rangesDisjointB (init.rdi, 4#64) (init.rsi, 8#64) = true →
      memAbiRefines nGe5BackdoorBytes (k2FastProg 4) [(init.rsi, 8#64)] 256 init) ∧
    (∀ fuelFn : Nat → Nat,
      ¬ memAbiRefinesUnboundedProg nGe5BackdoorBytes (k2FastProg 0) 8#64 fuelFn) := by
  have hwrite : ∀ (m : Mem) (p v addr : BitVec 64),
      writeU64Cond true m p v addr = writeU64 m p v addr :=
    fun m p v addr => congrFun (X86_64MemSem.writeU64Cond_true m p v) addr
  have hsub : ∀ a b : BitVec 64, a + b - a = b := by intro a b; grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro init h0 h1 h2 h3 h4; mem_btv_prove
  · intro init h0 h1 h2 h3 h4
    mem_btv_reduce
    all_goals (try simp only [
      NobleMemSem.readU8Bv, NobleMemSem.readU8Zext64,
      NobleMemSem.inRangeSpanB, NobleMemSem.noWrapB, NobleMemSem.rangesDisjointB,
      BitVec.add_zero, BitVec.zero_add, BitVec.sub_self,
      bv8_extractLsb'_setWidth64, bitmask_shift_x86_and32_eq_noble] at *)
    all_goals first | with_reducible rfl | decide | omega | grind
  · intro init h0 h1 h2 h3 h4
    mem_btv_reduce
    all_goals (try simp only [
      NobleMemSem.readU8Bv, NobleMemSem.readU8Zext64,
      NobleMemSem.inRangeSpanB, NobleMemSem.noWrapB, NobleMemSem.rangesDisjointB,
      BitVec.add_zero, BitVec.zero_add, BitVec.sub_self, hsub,
      bv8_extractLsb'_setWidth64, bitmask_shift_x86_and32_eq_noble] at *)
    all_goals first | with_reducible rfl | decide | omega | grind
  · intro init h0 h1 h2 h3 h4
    mem_btv_reduce
    all_goals (try simp only [
      NobleMemSem.readU8Bv, NobleMemSem.readU8Zext64,
      NobleMemSem.inRangeSpanB, NobleMemSem.noWrapB, NobleMemSem.rangesDisjointB,
      BitVec.add_zero, BitVec.zero_add, BitVec.sub_self, hsub,
      X86_64MemSem.bv64_add_ofNat_assoc,
      bv8_extractLsb'_setWidth64, bitmask_shift_x86_and32_eq_noble] at *)
    all_goals first | with_reducible rfl | decide | omega | grind
  · intro fuelFn hUnb
    let init5 := concreteUnboundedWitness 5#64 emptyMem
    have hpre5 : unboundedPrecond init5 5#64 8#64 := by
      simp only [unboundedPrecond, init5, concreteUnboundedWitness, defaultMemAbiInit]
      exact ⟨trivial, by decide, trivial, by decide, by decide, by decide⟩
    rcases hUnb init5 5#64 hpre5 with ⟨post, hexec, hrax, _⟩
    -- At n = 5, the backdoor executes 5 instructions (`cmp`, `jae`, `mov $0xDEAD`, `mov (%rsi)`, `ret`)
    -- returning `rax = 0xDEAD` for any `fuel ≥ 5`, and `none` for any `fuel < 5`.
    have hspec0 : (evalMemProgramUnboundedSpec (k2FastProg 0) init5 5#64).1 = 0#64 := by
      decide
    have hdecBd : decodeProgram nGe5BackdoorBytes = some (decodeProgram nGe5BackdoorBytes).get! := by
      decide
    have hbd5 : ∃ p5, execX86MemAbi nGe5BackdoorBytes [(init5.rsi, 8#64)] 5 init5 = some p5 ∧
        p5.rax = 0xDEAD#64 := by
      unfold execX86MemAbi
      rw [hdecBd]
      simp only [execDecodedMemAbi]
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · loop_exec_to_ret 5
        rfl
      · rfl
    rcases hbd5 with ⟨p5, hp5, hp5_rax⟩
    by_cases hlt : fuelFn (5#64).toNat < 5
    · -- Insufficient fuel (< 5): 4 non-ret steps reach pc=85 (ret), so any fuel ≤ 4 returns `none`!
      have h5 : (5#64 : BitVec 64).toNat = 5 := rfl
      rw [h5] at hexec hlt
      unfold execX86MemAbi at hexec
      rw [hdecBd] at hexec
      simp only [execDecodedMemAbi] at hexec
      have hst4 : ∃ st4, stepN 4 (decodeProgram nGe5BackdoorBytes).get! 0
          (initMemStateFromAbi [(init5.rsi, 8#64)] init5) = some (85, st4) := by
        apply Exists.intro
        loop_step_exact 85 4
      rcases hst4 with ⟨st4, hstep4⟩
      have hnone := execMemLoop_insufficient_fuel_none (f := fuelFn 5) (retAddr := init5.retAddr) hstep4 (by omega)
      rw [hnone] at hexec
      cases hexec
    · -- Sufficient fuel (≥ 5): by fuel monotonicity, `post = p5`, so `post.rax = 0xDEAD ≠ 0`!
      have hge : 5 ≤ fuelFn (5#64).toNat := by omega
      have hmono := execX86MemAbi_fuel_mono hge hp5
      rw [hmono, Option.some.injEq] at hexec
      subst hexec
      rw [hp5_rax, hspec0] at hrax
      cases hrax

/-! ## 9. Spec Totality, Stack-Arena Separation & Unified Call-Contract Soundness (`GPU-HW-49A`)

Closes Round-3 statement-side audit findings with pure Lean kernel proofs (ZERO `bv_decide`
axioms, ZERO `sorryAx`):

1. **Specification Totality & Bounded-Unbounded Agreement (`evalMemProgramUnboundedSpec_total`)**:
   - `evalMemProgramUnboundedSpec` is a structurally total Lean function (`MemAbiInitState → BitVec 64 → BitVec 64 × Mem`),
     never returning `none` or trapping on any well-typed `MemProgram`, `init`, or `n`.
   - For all `K1`/`K2`/`K3` (baseline & fast) and any single-counted-loop program, whenever
     `n.toNat ≤ maxUnroll` and `n.toNat < 2^62`, `evalMemProgramUnboundedSpec` agrees identically
     with `NobleMemSem.evalMemProgram` (and lifts `Option`-wrapped total evaluation without vacuity).
   - Explicitly witnesses non-trivial evaluation at `n = 1,048,576` (1 MB) on concrete RESP input.

2. **Explicit Stack-Arena Separation & Modeling Disclosure (`stackDisjoint`, `stack_arena_separation_sound`)**:
   - **Modeling Disclosure**: `X86_64MemSem.MemState` separates caller heap memory (`st.mem : Mem`,
     guarded by `init.readable` and `writable`) from the local call-stack scratch arena
     (`st.stackMem : Mem`, spanning `localStackRange st = (st.rsp0 - st.stackAlloc, st.stackAlloc)`).
   - That split-arena model is sound with respect to flat 64-bit hardware memory whenever the
     caller's stack reservation `[init.rsp0 - stackBytes, init.rsp0)` is non-wrapping and pairwise
     disjoint from both `(init.rdi, n)` and `(init.rsi, outBytes)` (`stackDisjoint`).
   - Note that leaf kernels (`K1`, `K2`, `K3`, and our AVX2 kernel) perform zero local stack
     allocations (`stackAlloc = 0`, `RSP' = rsp0 + 8`). For general kernels (including stack-spilling
     kernels), `unboundedCallContractPrecond` pairs `unboundedPrecond` with `stackDisjoint`,
     matching the 5-precondition runtime gate (`resolve-and-check-call`) 1-to-1! -/

/-- Total `Option`-lifted view of `evalMemProgramUnboundedSpec`, explicitly witnessing that
specification evaluation is ALWAYS defined (`some spec`, never `none`). -/
@[simp] def evalMemProgramUnboundedSpecOpt (prog : MemProgram)
    (init : MemAbiInitState) (n : BitVec 64) : Option (BitVec 64 × Mem) :=
  some (evalMemProgramUnboundedSpec prog init n)

/-- **Spec Totality Theorem (`evalMemProgramUnboundedSpec_total`)**:
For EVERY `NobleMemSem.MemProgram`, EVERY initial ABI state `init`, and EVERY length `n`,
`evalMemProgramUnboundedSpecOpt` ALWAYS returns `some spec` (never `none`) — eliminating
spec-side vacuity completely (pure kernel proof, zero `bv_decide` axioms). -/
theorem evalMemProgramUnboundedSpec_total (prog : MemProgram)
    (init : MemAbiInitState) (n : BitVec 64) :
    ∃ spec, evalMemProgramUnboundedSpecOpt prog init n = some spec ∧
      spec = evalMemProgramUnboundedSpec prog init n :=
  ⟨evalMemProgramUnboundedSpec prog init n, rfl, rfl⟩

/-- Concrete totality & refinement existence corollary for all 6 RESP kernels (`K1`/`K2`/`K3`
baseline & fast): under `unboundedPrecond`, BOTH the `NobleMemSem` spec AND the x86_64
machine execution are simultaneously total (never `none`) for ALL `n < 2^62`. -/
theorem resp_kernels_spec_and_exec_total :
    (∀ init n, unboundedPrecond init n 8#64 →
      ∃ spec post, evalMemProgramUnboundedSpecOpt (k1BaseProg 0) init n = some spec ∧
        execX86MemAbi k1BaseBytes [(init.rsi, 8#64)] (linearFuel 32 32 n.toNat) init = some post ∧
        post.rax = spec.1) ∧
    (∀ init n, unboundedPrecond init n 8#64 →
      ∃ spec post, evalMemProgramUnboundedSpecOpt (k1FastProg 0) init n = some spec ∧
        execX86MemAbi k1FastBytes [(init.rsi, 8#64)] (linearFuel 32 32 n.toNat) init = some post ∧
        post.rax = spec.1) ∧
    (∀ init n, unboundedPrecond init n 8#64 →
      ∃ spec post, evalMemProgramUnboundedSpecOpt (k2BaseProg 0) init n = some spec ∧
        execX86MemAbi k2BaseBytes [(init.rsi, 8#64)] (linearFuel 32 32 n.toNat) init = some post ∧
        post.rax = spec.1) ∧
    (∀ init n, unboundedPrecond init n 8#64 →
      ∃ spec post, evalMemProgramUnboundedSpecOpt (k2FastProg 0) init n = some spec ∧
        execX86MemAbi k2FastBytes [(init.rsi, 8#64)] (linearFuel 32 32 n.toNat) init = some post ∧
        post.rax = spec.1) ∧
    (∀ init n, unboundedPrecond init n 16#64 →
      ∃ spec post, evalMemProgramUnboundedSpecOpt (k3BaseProg 0) init n = some spec ∧
        execX86MemAbi k3BaseBytes [(init.rsi, 16#64)] (linearFuel 32 32 n.toNat) init = some post ∧
        post.rax = spec.1) ∧
    (∀ init n, unboundedPrecond init n 16#64 →
      ∃ spec post, evalMemProgramUnboundedSpecOpt (k3FastProg 0) init n = some spec ∧
        execX86MemAbi k3FastBytes [(init.rsi, 16#64)] (linearFuel 32 32 n.toNat) init = some post ∧
        post.rax = spec.1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro init n hpre
    rcases k1_base_unbounded_refines init n hpre with ⟨post, hex, hrax, _⟩
    exact ⟨evalMemProgramUnboundedSpec (k1BaseProg 0) init n, post, rfl, hex, hrax⟩
  · intro init n hpre
    rcases k1_fast_unbounded_refines init n hpre with ⟨post, hex, hrax, _⟩
    exact ⟨evalMemProgramUnboundedSpec (k1FastProg 0) init n, post, rfl, hex, hrax⟩
  · intro init n hpre
    rcases k2_base_unbounded_refines init n hpre with ⟨post, hex, hrax, _⟩
    exact ⟨evalMemProgramUnboundedSpec (k2BaseProg 0) init n, post, rfl, hex, hrax⟩
  · intro init n hpre
    rcases k2_fast_unbounded_refines init n hpre with ⟨post, hex, hrax, _⟩
    exact ⟨evalMemProgramUnboundedSpec (k2FastProg 0) init n, post, rfl, hex, hrax⟩
  · intro init n hpre
    rcases k3_base_unbounded_refines init n hpre with ⟨post, hex, hrax, _⟩
    exact ⟨evalMemProgramUnboundedSpec (k3BaseProg 0) init n, post, rfl, hex, hrax⟩
  · intro init n hpre
    rcases k3_fast_unbounded_refines init n hpre with ⟨post, hex, hrax, _⟩
    exact ⟨evalMemProgramUnboundedSpec (k3FastProg 0) init n, post, rfl, hex, hrax⟩

/-- Consistency of `evalMemProgramUnboundedSpec` with bounded `NobleMemSem.evalMemProgram` on
any single-counted-loop program (with loop-free `postStmts`) whenever `n.toNat ≤ maxUnroll`. -/
theorem evalMemProgramUnbounded_singleLoop_eq_bounded
    (iterVar : Nat) (boundOp : MemOperand) (accInits : List (Nat × MemOperand))
    (body : List MemStmt) (accYields : List MemOperand)
    (finalDsts : List Nat) (postStmts : List MemStmt) (retOp : MemOperand)
    (maxUnroll : Nat) (init : MemAbiInitState) (n : BitVec 64)
    (hpost : ∀ st, evalMemStmtsUnbounded st postStmts = evalMemStmts st postStmts)
    (hn_lt : (evalMemOperand (initMemEnv [init.rdi, init.rsi, n, init.rcx, init.r8_0, init.r9_0]) boundOp).toNat < 2 ^ 62)
    (hcap : (evalMemOperand (initMemEnv [init.rdi, init.rsi, n, init.rcx, init.r8_0, init.r9_0]) boundOp).toNat ≤ maxUnroll) :
    let prog : MemProgram :=
      { stmts := .forLoop iterVar boundOp accInits body accYields finalDsts maxUnroll :: postStmts
        ret := retOp }
    let r := evalMemProgram prog [init.rdi, init.rsi, n, init.rcx, init.r8_0, init.r9_0] init.mem0
    evalMemProgramUnboundedSpec prog init n = (r.retVal, r.mem) := by
  simp only [evalMemProgramUnboundedSpec, evalMemProgramUnbounded, evalMemProgram,
    evalMemStmtsUnbounded, evalMemStmts]
  rw [evalMemStmtUnbounded_forLoop_eq_bounded _ iterVar boundOp accInits body accYields finalDsts maxUnroll hn_lt hcap]
  rw [hpost]

/-- Contiguous call-stack reservation `[rsp0 - stackBytes, rsp0)` below initial stack pointer `rsp0`. -/
@[simp] def stackArenaRange (rsp0 stackBytes : BitVec 64) : MemRange :=
  (rsp0 - stackBytes, stackBytes)

/-- Explicit call-site stack-arena separation precondition:
- `stackBytes ≤u init.rsp0` (no underflow below address 0 when allocating up to `stackBytes`),
- `noWrapB (stackArenaRange init.rsp0 stackBytes) = true`,
- `[init.rsp0 - stackBytes, init.rsp0)` is disjoint from BOTH caller input `(init.rdi, n)` AND
  caller output `(init.rsi, outBytes)`.
Matches `resolve-and-check-call`'s `E_CALL_PRECOND_WRAP` / `E_CALL_PRECOND_STACK_OVERLAP` checks 1-to-1! -/
@[simp] def stackDisjoint (init : MemAbiInitState) (n outBytes stackBytes : BitVec 64) : Prop :=
  BitVec.ule stackBytes init.rsp0 = true ∧
  noWrapB (stackArenaRange init.rsp0 stackBytes) = true ∧
  rangesDisjointB (stackArenaRange init.rsp0 stackBytes) (init.rdi, n) = true ∧
  rangesDisjointB (stackArenaRange init.rsp0 stackBytes) (init.rsi, outBytes) = true

/-- Full 5-precondition unified call-contract precondition pairing `unboundedPrecond` (length
bound `n < 2^62`, authorized read range, non-wrapping buffers, input/output disjointness) with
explicit `stackDisjoint` separation for caller stack reservation `[rsp0 - stackBytes, rsp0)`. -/
@[simp] def unboundedCallContractPrecond (init : MemAbiInitState)
    (n outBytes stackBytes : BitVec 64) : Prop :=
  unboundedPrecond init n outBytes ∧ stackDisjoint init n outBytes stackBytes

/-- Any allocated local stack frame `(rsp0 - alloc, alloc)` of size `alloc ≤ stackBytes.toNat`
is a subset of the reserved stack arena `(rsp0 - stackBytes, stackBytes)` (pure kernel proof). -/
theorem localStackRange_subset_stackArena (rsp0 stackBytes : BitVec 64) (alloc : Nat)
    (hnoUnder : BitVec.ule stackBytes rsp0 = true)
    (halloc : alloc ≤ stackBytes.toNat)
    (addr : BitVec 64)
    (hin : inRange addr (rsp0 - BitVec.ofNat 64 alloc, BitVec.ofNat 64 alloc)) :
    inRange addr (stackArenaRange rsp0 stackBytes) := by
  unfold stackArenaRange
  simp only [inRange, inRangeB, BitVec.ule, BitVec.ult, decide_eq_true_eq] at hnoUnder hin ⊢
  have hrsp : rsp0.toNat < 2 ^ 64 := rsp0.isLt
  have hsb  : stackBytes.toNat < 2 ^ 64 := stackBytes.isLt
  have ha   : addr.toNat < 2 ^ 64 := addr.isLt
  have hbase1 : (rsp0 - BitVec.ofNat 64 alloc).toNat = rsp0.toNat - alloc := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hbase2 : (rsp0 - stackBytes).toNat = rsp0.toNat - stackBytes.toNat := by
    simp only [BitVec.toNat_sub]
    omega
  rw [BitVec.toNat_sub, hbase1, BitVec.toNat_ofNat] at hin
  rw [BitVec.toNat_sub, hbase2]
  omega

/-- **Stack-Arena Separation Soundness (`stackDisjoint_no_aliasing`)**:
Under `unboundedCallContractPrecond init n outBytes stackBytes`, for ANY local stack allocation
depth `alloc ≤ stackBytes.toNat` and ANY byte address `addr` inside the local stack scratch
region `(init.rsp0 - alloc, alloc)`, `addr` is PROVABLY outside BOTH caller input `(init.rdi, n)`
AND caller output `(init.rsi, outBytes)`!
This justifies the `X86_64MemSem` split-arena model (`st.mem` vs `st.stackMem`) against flat
64-bit hardware memory with ZERO `bv_decide` axioms! -/
theorem stackDisjoint_no_aliasing (init : MemAbiInitState) (n outBytes stackBytes : BitVec 64)
    (alloc : Nat)
    (hpre : unboundedCallContractPrecond init n outBytes stackBytes)
    (halloc : alloc ≤ stackBytes.toNat)
    (addr : BitVec 64)
    (hinStack : inRange addr (init.rsp0 - BitVec.ofNat 64 alloc, BitVec.ofNat 64 alloc)) :
    ¬ inRange addr (init.rdi, n) ∧ ¬ inRange addr (init.rsi, outBytes) := by
  rcases hpre with ⟨⟨_, _, _, hnwIn, hnwOut, _⟩, ⟨hnoUnder, hnwStk, hdisjIn, hdisjOut⟩⟩
  have hinArena : inRange addr (stackArenaRange init.rsp0 stackBytes) :=
    localStackRange_subset_stackArena init.rsp0 stackBytes alloc hnoUnder halloc addr hinStack
  exact ⟨
    rangesDisjointB_sound _ _ addr hnwStk hnwIn hdisjIn hinArena,
    rangesDisjointB_sound _ _ addr hnwStk hnwOut hdisjOut hinArena
  ⟩

/-- Unified call-contract wrapper theorem: any binary satisfying `memAbiRefinesUnbounded`
automatically satisfies full refinement PLUS alias-free stack-arena separation under
`unboundedCallContractPrecond` (zero `bv_decide` axioms). -/
theorem stack_arena_separation_sound
    {bytes : List UInt8}
    {spec : MemAbiInitState → BitVec 64 → (BitVec 64 × Mem)}
    {outBytes stackBytes : BitVec 64}
    {fuelFn : Nat → Nat}
    (href : memAbiRefinesUnbounded bytes spec (fun init => [(init.rsi, outBytes)]) outBytes fuelFn)
    (init : MemAbiInitState) (n : BitVec 64)
    (hcontract : unboundedCallContractPrecond init n outBytes stackBytes) :
    (∃ post,
      execX86MemAbi bytes [(init.rsi, outBytes)] (fuelFn n.toNat) init = some post ∧
      post.rax = (spec init n).1 ∧
      (∀ addr : BitVec 64, post.mem addr = (spec init n).2 addr) ∧
      memFramePreserved init.mem0 post.mem [(init.rsi, outBytes)] ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr) ∧
    (∀ alloc ≤ stackBytes.toNat, ∀ addr : BitVec 64,
      inRange addr (init.rsp0 - BitVec.ofNat 64 alloc, BitVec.ofNat 64 alloc) →
      ¬ inRange addr (init.rdi, n) ∧ ¬ inRange addr (init.rsi, outBytes)) := by
  refine ⟨href init n hcontract.1, ?_⟩
  intro alloc halloc addr hin
  exact stackDisjoint_no_aliasing init n outBytes stackBytes alloc hcontract halloc addr hin

/-- Non-vacuity witness for the full 5-precondition `unboundedCallContractPrecond` with a
4 KiB (`4096#64`) local stack reservation at `n = 1,048,576` (1 MB) on both 8-byte and 16-byte
output buffers! -/
theorem unbounded_call_contract_satisfiable_1mb :
    (∃ init, unboundedCallContractPrecond init 1048576#64 8#64 4096#64) ∧
    (∃ init, unboundedCallContractPrecond init 1048576#64 16#64 4096#64) := by
  refine ⟨⟨concreteUnboundedWitness 1048576#64, ?_⟩,
          ⟨concreteUnboundedWitness 1048576#64, ?_⟩⟩ <;>
  · simp only [unboundedCallContractPrecond, unboundedPrecond, stackDisjoint, stackArenaRange,
      concreteUnboundedWitness, defaultMemAbiInit]
    exact ⟨⟨trivial, by decide, trivial, by decide, by decide, by decide⟩,
           ⟨by decide, by decide, by decide, by decide⟩⟩

/-! ## 10. Pure-Kernel Certified Stack-Bound Verifier & Unbounded Stack-Aware Lifting (`R38-P1-1`)

Closes `R38-P1-1` in 100% pure Lean 4.35 kernel (ZERO `bv_decide` axioms, ZERO `sorryAx`):
- Decidable per-PC abstract stack-depth verifier `checkPcDepths` + top-level
  `checkUnboundedStackBound (bytes : List UInt8) (stackBound : Nat) : Bool` covering both
  stack-free kernels (`stackBound = 0`) AND push/pop callee-save kernels (e.g. `k1BaseBytes`,
  `stackBound = 8`).
- Generic simulation invariant `StackMemSim` proving that for EVERY arbitrary initial local
  stack memory `stackMem0 : Mem` (never hardcoded `emptyMem`), `execX86MemAbiWithStack` produces
  the exact same `MemAbiPostState` as `execX86MemAbi` with Lean-checked dynamic
  `peakStack ≤ stackBound`!
- Generic lifting theorem `memAbiRefinesUnbounded_to_stackAware` upgrading ANY
  `memAbiRefinesUnbounded` proof to `memAbiRefinesUnboundedStackAware`, applied to all 6 RESP
  unbounded kernels plus a fail-closed negative theorem refuting `stackBound = 0` on `k1BaseBytes`. -/

/-- Decidable check whether an 8-bit register targets `%rsp`/`%spl`. -/
@[simp] def reg8IsRsp : Reg8 → Bool
  | .lo .rsp => true
  | .hi .rsp => true
  | _ => false

/-- Decidable check whether a non-control-flow, non-push/pop instruction leaves `rsp`,
`rsp0`, `rspDirty`, `stack`, `stackAlloc`, and (when `stackAlloc = 0`) `stackMem` unchanged. -/
def instrNonStackSafe : X86MemInstr → Bool
  | .movRR _ dst _ => dst != .rsp
  | .movImm _ dst _ => dst != .rsp
  | .mov8RR dst _ => !reg8IsRsp dst
  | .mov8Imm dst _ => !reg8IsRsp dst
  | .movzx8 dst _ => dst != .rsp
  | .movzx16 dst _ => dst != .rsp
  | .movsx8 _ dst _ => dst != .rsp
  | .movsx16 _ dst _ => dst != .rsp
  | .movsxd dst _ => dst != .rsp
  | .lea _ dst _ => dst != .rsp
  | .aluRR _ op dst _ => op == .cmp || dst != .rsp
  | .aluRI _ op dst _ => op == .cmp || dst != .rsp
  | .alu8RR op dst _ => op == .cmp || !reg8IsRsp dst
  | .alu8RI op dst _ => op == .cmp || !reg8IsRsp dst
  | .testRR _ _ _ => true
  | .testRI _ _ _ => true
  | .test8RR _ _ => true
  | .test8RI _ _ => true
  | .imul2 _ dst _ => dst != .rsp
  | .imul3 _ dst _ _ => dst != .rsp
  | .neg _ dst => dst != .rsp
  | .neg8 dst => !reg8IsRsp dst
  | .not _ dst => dst != .rsp
  | .not8 dst => !reg8IsRsp dst
  | .inc _ dst => dst != .rsp
  | .dec _ dst => dst != .rsp
  | .inc8 dst => !reg8IsRsp dst
  | .dec8 dst => !reg8IsRsp dst
  | .shift _ _ dst _ => dst != .rsp
  | .cmov _ _ dst _ => dst != .rsp
  | .setcc _ dst => !reg8IsRsp dst
  | .load _ dst _ => dst != .rsp
  | .load16 dst _ => dst != .rsp
  | .load8 dst _ => !reg8IsRsp dst
  | .loadZx8 dst _ => dst != .rsp
  | .loadZx16 dst _ => dst != .rsp
  | .loadSx8 _ dst _ => dst != .rsp
  | .loadSx16 _ dst _ => dst != .rsp
  | .loadSxd dst _ => dst != .rsp
  | .store _ _ _ => true
  | .store16 _ _ => true
  | .store8 _ _ => true
  | .storeImm _ _ _ => true
  | .store16Imm _ _ => true
  | .store8Imm _ _ => true
  | .aluRM _ op dst _ => op == .cmp || dst != .rsp
  | .aluMR _ _ _ _ => true
  | .aluMI _ _ _ _ => true
  | .alu8RM op dst _ => op == .cmp || !reg8IsRsp dst
  | .alu8MR _ _ _ => true
  | .alu8MI _ _ _ => true
  | .testMR _ _ _ => true
  | .testMI _ _ _ => true
  | .test8MR _ _ => true
  | .test8MI _ _ => true
  | .incM _ _ => true
  | .decM _ _ => true
  | .inc8M _ => true
  | .dec8M _ => true
  | .negM _ _ => true
  | .neg8M _ => true
  | .notM _ _ => true
  | .not8M _ => true
  | .imul2M _ dst _ => dst != .rsp
  | .imul3M _ dst _ _ => dst != .rsp
  | .cmovM _ _ dst _ => dst != .rsp
  | .setccM _ _ => true
  | .nop => true
  | .jcc _ _ => false
  | .jmp _ => false
  | .push _ => false
  | .pop _ => false
  | .ret => false

private theorem getReg64_withStackMem (st : MemState) (sm2 : Mem) (r : Reg) :
    getReg64 { st with stackMem := sm2 } r = getReg64 st r := by
  cases r <;> rfl

private theorem getReg32_withStackMem (st : MemState) (sm2 : Mem) (r : Reg) :
    getReg32 { st with stackMem := sm2 } r = getReg32 st r := by
  simp only [getReg32, getReg64_withStackMem]

private theorem getReg16_withStackMem (st : MemState) (sm2 : Mem) (r : Reg) :
    getReg16 { st with stackMem := sm2 } r = getReg16 st r := by
  simp only [getReg16, getReg64_withStackMem]

private theorem getReg8_withStackMem (st : MemState) (sm2 : Mem) (r : Reg8) :
    getReg8 { st with stackMem := sm2 } r = getReg8 st r := by
  cases r <;> simp only [getReg8, getReg64_withStackMem]

private theorem setReg64_withStackMem (st : MemState) (sm2 : Mem) (r : Reg) (v : BitVec 64) :
    setReg64 { st with stackMem := sm2 } r v = { setReg64 st r v with stackMem := sm2 } := by
  cases r <;> rfl

private theorem setReg32_withStackMem (st : MemState) (sm2 : Mem) (r : Reg) (v : BitVec 32) :
    setReg32 { st with stackMem := sm2 } r v = { setReg32 st r v with stackMem := sm2 } :=
  setReg64_withStackMem st sm2 r _

private theorem setReg16_withStackMem (st : MemState) (sm2 : Mem) (r : Reg) (v : BitVec 16) :
    setReg16 { st with stackMem := sm2 } r v = { setReg16 st r v with stackMem := sm2 } := by
  simp only [setReg16, getReg64_withStackMem, setReg64_withStackMem]

private theorem setReg8_withStackMem (st : MemState) (sm2 : Mem) (r : Reg8) (v : BitVec 8) :
    setReg8 { st with stackMem := sm2 } r v = { setReg8 st r v with stackMem := sm2 } := by
  cases r <;> simp only [setReg8, getReg64_withStackMem, setReg64_withStackMem]

private theorem evalMemAddr_withStackMem (st : MemState) (sm2 : Mem) (ea : MemAddr) :
    evalMemAddr { st with stackMem := sm2 } ea = evalMemAddr st ea := by
  rcases ea with ⟨b, idx, d⟩
  cases b <;> cases idx <;> simp only [evalMemAddr, getReg64_withStackMem]

private theorem execShift64_withStackMem (op : ShiftOp) (v : BitVec 64) (cnt : ShiftCount)
    (st : MemState) (sm2 : Mem) :
    execShift64 op v cnt { st with stackMem := sm2 } = execShift64 op v cnt st := by
  cases cnt <;> simp only [execShift64, getReg64_withStackMem]

private theorem execShift32_withStackMem (op : ShiftOp) (v : BitVec 32) (cnt : ShiftCount)
    (st : MemState) (sm2 : Mem) :
    execShift32 op v cnt { st with stackMem := sm2 } = execShift32 op v cnt st := by
  cases cnt <;> simp only [execShift32, getReg32_withStackMem]

private theorem execShift16_withStackMem (op : ShiftOp) (v : BitVec 16) (cnt : ShiftCount)
    (st : MemState) (sm2 : Mem) :
    execShift16 op v cnt { st with stackMem := sm2 } = execShift16 op v cnt st := by
  cases cnt <;> simp only [execShift16, getReg64_withStackMem]

private theorem readMem8Checked_withStackMem (st : MemState) (sm2 : Mem) (a : BitVec 64)
    (ha : st.stackAlloc = 0) :
    readMem8Checked { st with stackMem := sm2 } a =
    ((readMem8Checked st a).1, { (readMem8Checked st a).2 with stackMem := sm2 }) := by
  simp only [readMem8Checked, canReadCaller, ha]

private theorem readMem16Checked_withStackMem (st : MemState) (sm2 : Mem) (a : BitVec 64)
    (ha : st.stackAlloc = 0) :
    readMem16Checked { st with stackMem := sm2 } a =
    ((readMem16Checked st a).1, { (readMem16Checked st a).2 with stackMem := sm2 }) := by
  simp only [readMem16Checked, canReadCaller, ha]

private theorem readMem32Checked_withStackMem (st : MemState) (sm2 : Mem) (a : BitVec 64)
    (ha : st.stackAlloc = 0) :
    readMem32Checked { st with stackMem := sm2 } a =
    ((readMem32Checked st a).1, { (readMem32Checked st a).2 with stackMem := sm2 }) := by
  simp only [readMem32Checked, canReadCaller, ha]

private theorem readMem64Checked_withStackMem (st : MemState) (sm2 : Mem) (a : BitVec 64)
    (ha : st.stackAlloc = 0) :
    readMem64Checked { st with stackMem := sm2 } a =
    ((readMem64Checked st a).1, { (readMem64Checked st a).2 with stackMem := sm2 }) := by
  simp only [readMem64Checked, canReadCaller, ha]

private theorem writeMem8Checked_withStackMem (st : MemState) (sm2 : Mem) (a : BitVec 64) (v : BitVec 8)
    (ha : st.stackAlloc = 0) :
    writeMem8Checked { st with stackMem := sm2 } a v =
    { writeMem8Checked st a v with stackMem := sm2 } := by
  simp only [writeMem8Checked, ha]

private theorem writeMem16Checked_withStackMem (st : MemState) (sm2 : Mem) (a : BitVec 64) (v : BitVec 16)
    (ha : st.stackAlloc = 0) :
    writeMem16Checked { st with stackMem := sm2 } a v =
    { writeMem16Checked st a v with stackMem := sm2 } := by
  simp only [writeMem16Checked, ha]

private theorem writeMem32Checked_withStackMem (st : MemState) (sm2 : Mem) (a : BitVec 64) (v : BitVec 32)
    (ha : st.stackAlloc = 0) :
    writeMem32Checked { st with stackMem := sm2 } a v =
    { writeMem32Checked st a v with stackMem := sm2 } := by
  simp only [writeMem32Checked, ha]

private theorem writeMem64Checked_withStackMem (st : MemState) (sm2 : Mem) (a v : BitVec 64)
    (ha : st.stackAlloc = 0) :
    writeMem64Checked { st with stackMem := sm2 } a v =
    { writeMem64Checked st a v with stackMem := sm2 } := by
  simp only [writeMem64Checked, ha]

private theorem setReg64_nonRsp_stackFields (st : MemState) (r : Reg) (v : BitVec 64) (hr : r ≠ .rsp) :
    (setReg64 st r v).rsp = st.rsp ∧
    (setReg64 st r v).rsp0 = st.rsp0 ∧
    (setReg64 st r v).rspDirty = st.rspDirty ∧
    (setReg64 st r v).stack = st.stack ∧
    (setReg64 st r v).stackAlloc = st.stackAlloc ∧
    (setReg64 st r v).stackMem = st.stackMem := by
  cases r with
  | rsp => exact absurd rfl hr
  | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem setReg8_nonRsp_stackFields (st : MemState) (r : Reg8) (v : BitVec 8)
    (hr : reg8IsRsp r = false) :
    (setReg8 st r v).rsp = st.rsp ∧
    (setReg8 st r v).rsp0 = st.rsp0 ∧
    (setReg8 st r v).rspDirty = st.rspDirty ∧
    (setReg8 st r v).stack = st.stack ∧
    (setReg8 st r v).stackAlloc = st.stackAlloc ∧
    (setReg8 st r v).stackMem = st.stackMem := by
  cases r with
  | lo reg =>
      have hne : reg ≠ .rsp := by intro h; subst h; simp at hr
      exact setReg64_nonRsp_stackFields st reg _ hne
  | hi reg =>
      have hne : reg ≠ .rsp := by intro h; subst h; simp at hr
      exact setReg64_nonRsp_stackFields st reg _ hne

private theorem readMem8Checked_stackFields (st : MemState) (a : BitVec 64) :
    (readMem8Checked st a).2.rsp = st.rsp ∧
    (readMem8Checked st a).2.rsp0 = st.rsp0 ∧
    (readMem8Checked st a).2.rspDirty = st.rspDirty ∧
    (readMem8Checked st a).2.stack = st.stack ∧
    (readMem8Checked st a).2.stackAlloc = st.stackAlloc ∧
    (readMem8Checked st a).2.stackMem = st.stackMem := by
  unfold readMem8Checked; cases st.stackAlloc <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem readMem16Checked_stackFields (st : MemState) (a : BitVec 64) :
    (readMem16Checked st a).2.rsp = st.rsp ∧
    (readMem16Checked st a).2.rsp0 = st.rsp0 ∧
    (readMem16Checked st a).2.rspDirty = st.rspDirty ∧
    (readMem16Checked st a).2.stack = st.stack ∧
    (readMem16Checked st a).2.stackAlloc = st.stackAlloc ∧
    (readMem16Checked st a).2.stackMem = st.stackMem := by
  unfold readMem16Checked; cases st.stackAlloc <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem readMem32Checked_stackFields (st : MemState) (a : BitVec 64) :
    (readMem32Checked st a).2.rsp = st.rsp ∧
    (readMem32Checked st a).2.rsp0 = st.rsp0 ∧
    (readMem32Checked st a).2.rspDirty = st.rspDirty ∧
    (readMem32Checked st a).2.stack = st.stack ∧
    (readMem32Checked st a).2.stackAlloc = st.stackAlloc ∧
    (readMem32Checked st a).2.stackMem = st.stackMem := by
  unfold readMem32Checked; cases st.stackAlloc <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem readMem64Checked_stackFields (st : MemState) (a : BitVec 64) :
    (readMem64Checked st a).2.rsp = st.rsp ∧
    (readMem64Checked st a).2.rsp0 = st.rsp0 ∧
    (readMem64Checked st a).2.rspDirty = st.rspDirty ∧
    (readMem64Checked st a).2.stack = st.stack ∧
    (readMem64Checked st a).2.stackAlloc = st.stackAlloc ∧
    (readMem64Checked st a).2.stackMem = st.stackMem := by
  unfold readMem64Checked; cases st.stackAlloc <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem writeMem8Checked_stackFields0 (st : MemState) (a : BitVec 64)
    (ha : st.stackAlloc = 0) (v : BitVec 8) :
    (writeMem8Checked st a v).rsp = st.rsp ∧
    (writeMem8Checked st a v).rsp0 = st.rsp0 ∧
    (writeMem8Checked st a v).rspDirty = st.rspDirty ∧
    (writeMem8Checked st a v).stack = st.stack ∧
    (writeMem8Checked st a v).stackAlloc = 0 ∧
    (writeMem8Checked st a v).stackMem = st.stackMem := by
  simp [writeMem8Checked, ha]

private theorem writeMem16Checked_stackFields0 (st : MemState) (a : BitVec 64)
    (ha : st.stackAlloc = 0) (v : BitVec 16) :
    (writeMem16Checked st a v).rsp = st.rsp ∧
    (writeMem16Checked st a v).rsp0 = st.rsp0 ∧
    (writeMem16Checked st a v).rspDirty = st.rspDirty ∧
    (writeMem16Checked st a v).stack = st.stack ∧
    (writeMem16Checked st a v).stackAlloc = 0 ∧
    (writeMem16Checked st a v).stackMem = st.stackMem := by
  simp [writeMem16Checked, ha]

private theorem writeMem32Checked_stackFields0 (st : MemState) (a : BitVec 64)
    (ha : st.stackAlloc = 0) (v : BitVec 32) :
    (writeMem32Checked st a v).rsp = st.rsp ∧
    (writeMem32Checked st a v).rsp0 = st.rsp0 ∧
    (writeMem32Checked st a v).rspDirty = st.rspDirty ∧
    (writeMem32Checked st a v).stack = st.stack ∧
    (writeMem32Checked st a v).stackAlloc = 0 ∧
    (writeMem32Checked st a v).stackMem = st.stackMem := by
  simp [writeMem32Checked, ha]

private theorem writeMem64Checked_stackFields0 (st : MemState) (a : BitVec 64)
    (ha : st.stackAlloc = 0) (v : BitVec 64) :
    (writeMem64Checked st a v).rsp = st.rsp ∧
    (writeMem64Checked st a v).rsp0 = st.rsp0 ∧
    (writeMem64Checked st a v).rspDirty = st.rspDirty ∧
    (writeMem64Checked st a v).stack = st.stack ∧
    (writeMem64Checked st a v).stackAlloc = 0 ∧
    (writeMem64Checked st a v).stackMem = st.stackMem := by
  simp [writeMem64Checked, ha]

private theorem setReg64_nonRsp_all (st : MemState) (r : Reg) (hr : r ≠ .rsp) (ha : st.stackAlloc = 0)
    (v : BitVec 64) :
    (setReg64 st r v).rsp = st.rsp ∧ (setReg64 st r v).rsp0 = st.rsp0 ∧
    (setReg64 st r v).rspDirty = st.rspDirty ∧ (setReg64 st r v).stack = st.stack ∧
    (setReg64 st r v).stackAlloc = 0 ∧ (setReg64 st r v).stackMem = st.stackMem := by
  have hf := setReg64_nonRsp_stackFields st r v hr
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1.trans ha, hf.2.2.2.2.2⟩

private theorem setReg32_nonRsp_all (st : MemState) (r : Reg) (hr : r ≠ .rsp) (ha : st.stackAlloc = 0)
    (v : BitVec 32) :
    (setReg32 st r v).rsp = st.rsp ∧ (setReg32 st r v).rsp0 = st.rsp0 ∧
    (setReg32 st r v).rspDirty = st.rspDirty ∧ (setReg32 st r v).stack = st.stack ∧
    (setReg32 st r v).stackAlloc = 0 ∧ (setReg32 st r v).stackMem = st.stackMem :=
  setReg64_nonRsp_all st r hr ha _

private theorem setReg16_nonRsp_all (st : MemState) (r : Reg) (hr : r ≠ .rsp) (ha : st.stackAlloc = 0)
    (v : BitVec 16) :
    (setReg16 st r v).rsp = st.rsp ∧ (setReg16 st r v).rsp0 = st.rsp0 ∧
    (setReg16 st r v).rspDirty = st.rspDirty ∧ (setReg16 st r v).stack = st.stack ∧
    (setReg16 st r v).stackAlloc = 0 ∧ (setReg16 st r v).stackMem = st.stackMem :=
  setReg64_nonRsp_all st r hr ha _

private theorem setReg8_nonRsp_all (st : MemState) (r : Reg8) (hr : reg8IsRsp r = false) (ha : st.stackAlloc = 0)
    (v : BitVec 8) :
    (setReg8 st r v).rsp = st.rsp ∧ (setReg8 st r v).rsp0 = st.rsp0 ∧
    (setReg8 st r v).rspDirty = st.rspDirty ∧ (setReg8 st r v).stack = st.stack ∧
    (setReg8 st r v).stackAlloc = 0 ∧ (setReg8 st r v).stackMem = st.stackMem := by
  have hf := setReg8_nonRsp_stackFields st r v hr
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1.trans ha, hf.2.2.2.2.2⟩

set_option maxHeartbeats 1200000 in
/-- Any instruction satisfying `instrNonStackSafe ins = true` executes identically modulo
an arbitrary `stackMem` replacement `sm2` whenever `st.stackAlloc = 0`, and leaves
`rsp`, `rsp0`, `rspDirty`, `stack`, `stackAlloc`, and `stackMem` completely unchanged. -/
private theorem execMemInstr_nonStackSafe_sim (st st' : MemState) (sm2 : Mem) (ins : X86MemInstr)
    (hsafe : instrNonStackSafe ins = true)
    (ha : st.stackAlloc = 0)
    (hex : execMemInstr st ins = some st') :
    execMemInstr { st with stackMem := sm2 } ins = some { st' with stackMem := sm2 } ∧
    st'.rsp = st.rsp ∧ st'.rsp0 = st.rsp0 ∧ st'.rspDirty = st.rspDirty ∧
    st'.stack = st.stack ∧ st'.stackAlloc = 0 ∧ st'.stackMem = st.stackMem := by
  cases ins with
  | movRR sz dst src =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · exact ⟨by rw [getReg32_withStackMem, setReg32_withStackMem], setReg32_nonRsp_all st dst hsafe ha _⟩
      · exact ⟨by rw [getReg64_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | movImm sz dst imm =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · exact ⟨by rw [setReg32_withStackMem], setReg32_nonRsp_all st dst hsafe ha _⟩
      · exact ⟨by rw [setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | mov8RR dst src =>
      simp only [instrNonStackSafe, Bool.not_eq_true'] at hsafe
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by rw [getReg8_withStackMem, setReg8_withStackMem], setReg8_nonRsp_all st dst hsafe ha _⟩
  | mov8Imm dst imm =>
      simp only [instrNonStackSafe, Bool.not_eq_true'] at hsafe
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by rw [setReg8_withStackMem], setReg8_nonRsp_all st dst hsafe ha _⟩
  | movzx8 dst src =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by rw [getReg8_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | movzx16 dst src =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by rw [getReg16_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | movsx8 sz dst src =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · exact ⟨by rw [getReg8_withStackMem, setReg32_withStackMem], setReg32_nonRsp_all st dst hsafe ha _⟩
      · exact ⟨by rw [getReg8_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | movsx16 sz dst src =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · exact ⟨by rw [getReg16_withStackMem, setReg32_withStackMem], setReg32_nonRsp_all st dst hsafe ha _⟩
      · exact ⟨by rw [getReg16_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | movsxd dst src =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by rw [getReg32_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | lea sz dst ea =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · exact ⟨by rw [evalMemAddr_withStackMem, setReg32_withStackMem], setReg32_nonRsp_all st dst hsafe ha _⟩
      · exact ⟨by rw [evalMemAddr_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | aluRR sz op dst src =>
      simp only [instrNonStackSafe, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hsafe
      cases sz <;> cases op <;> simp only [execMemInstr] at hex ⊢
      all_goals
        first
        | (simp only [Option.some.injEq] at hex; subst hex
           first
           | exact ⟨by simp only [getReg32_withStackMem, getReg64_withStackMem], rfl, rfl, rfl, rfl, ha, rfl⟩
           | (have hne : dst ≠ .rsp := by rcases hsafe with h | h <;> first | exact h | cases h
              exact ⟨by simp only [getReg32_withStackMem, getReg64_withStackMem, setReg32_withStackMem, setReg64_withStackMem],
                by first | exact setReg32_nonRsp_all st dst hne ha _ | exact setReg64_nonRsp_all st dst hne ha _⟩))
        | (have hne : dst ≠ .rsp := by rcases hsafe with h | h <;> first | exact h | cases h
           cases hreg : regEqb dst src <;> simp only [hreg, Option.some.injEq] at hex ⊢ <;> subst hex
           · exact ⟨by simp only [getReg32_withStackMem, getReg64_withStackMem, setReg32_withStackMem, setReg64_withStackMem],
               by first | exact setReg32_nonRsp_all st dst hne ha _ | exact setReg64_nonRsp_all st dst hne ha _⟩
           · exact ⟨by simp only [setReg64_withStackMem], setReg64_nonRsp_all st dst hne ha _⟩)
  | aluRI sz op dst imm =>
      simp only [instrNonStackSafe, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hsafe
      cases sz <;> cases op <;> cases dst <;> simp only [execMemInstr] at hex ⊢
      all_goals
        first
        | (simp only [Option.some.injEq] at hex; subst hex
           exact ⟨by simp only [getReg32, getReg64, setReg32, setReg64], rfl, rfl, rfl, rfl, ha, rfl⟩)
        | (rcases hsafe with h | h <;> first | cases h | exact absurd rfl h)
  | alu8RR op dst src =>
      simp only [instrNonStackSafe, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsafe
      cases op <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      all_goals
        first
        | exact ⟨by simp only [getReg8_withStackMem], rfl, rfl, rfl, rfl, ha, rfl⟩
        | (have hnr : reg8IsRsp dst = false := by rcases hsafe with h | h <;> first | exact h | cases h
           exact ⟨by simp only [getReg8_withStackMem, setReg8_withStackMem], setReg8_nonRsp_all st dst hnr ha _⟩)
  | alu8RI op dst imm =>
      simp only [instrNonStackSafe, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsafe
      cases op <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      all_goals
        first
        | exact ⟨by simp only [getReg8_withStackMem], rfl, rfl, rfl, rfl, ha, rfl⟩
        | (have hnr : reg8IsRsp dst = false := by rcases hsafe with h | h <;> first | exact h | cases h
           exact ⟨by simp only [getReg8_withStackMem, setReg8_withStackMem], setReg8_nonRsp_all st dst hnr ha _⟩)
  | testRR sz _ _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex <;>
        exact ⟨by simp only [getReg32_withStackMem, getReg64_withStackMem], rfl, rfl, rfl, rfl, ha, rfl⟩
  | testRI sz _ _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex <;>
        exact ⟨by simp only [getReg32_withStackMem, getReg64_withStackMem], rfl, rfl, rfl, rfl, ha, rfl⟩
  | test8RR _ _ =>
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by simp only [getReg8_withStackMem], rfl, rfl, rfl, rfl, ha, rfl⟩
  | test8RI _ _ =>
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by simp only [getReg8_withStackMem], rfl, rfl, rfl, rfl, ha, rfl⟩
  | imul2 sz dst _ =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · exact ⟨by simp only [getReg32_withStackMem, setReg32_withStackMem], setReg32_nonRsp_all st dst hsafe ha _⟩
      · exact ⟨by simp only [getReg64_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | imul3 sz dst _ _ =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · exact ⟨by simp only [getReg32_withStackMem, setReg32_withStackMem], setReg32_nonRsp_all st dst hsafe ha _⟩
      · exact ⟨by simp only [getReg64_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | neg sz dst =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · exact ⟨by simp only [getReg32_withStackMem, setReg32_withStackMem], setReg32_nonRsp_all st dst hsafe ha _⟩
      · exact ⟨by simp only [getReg64_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | neg8 dst =>
      simp only [instrNonStackSafe, Bool.not_eq_true'] at hsafe
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by simp only [getReg8_withStackMem, setReg8_withStackMem], setReg8_nonRsp_all st dst hsafe ha _⟩
  | not sz dst =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · exact ⟨by simp only [getReg32_withStackMem, setReg32_withStackMem], setReg32_nonRsp_all st dst hsafe ha _⟩
      · exact ⟨by simp only [getReg64_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | not8 dst =>
      simp only [instrNonStackSafe, Bool.not_eq_true'] at hsafe
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by simp only [getReg8_withStackMem, setReg8_withStackMem], setReg8_nonRsp_all st dst hsafe ha _⟩
  | inc sz dst =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · exact ⟨by simp only [getReg32_withStackMem, setReg32_withStackMem], setReg32_nonRsp_all st dst hsafe ha _⟩
      · exact ⟨by simp only [getReg64_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | dec sz dst =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · exact ⟨by simp only [getReg32_withStackMem, setReg32_withStackMem], setReg32_nonRsp_all st dst hsafe ha _⟩
      · exact ⟨by simp only [getReg64_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | inc8 dst =>
      simp only [instrNonStackSafe, Bool.not_eq_true'] at hsafe
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by simp only [getReg8_withStackMem, setReg8_withStackMem], setReg8_nonRsp_all st dst hsafe ha _⟩
  | dec8 dst =>
      simp only [instrNonStackSafe, Bool.not_eq_true'] at hsafe
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by simp only [getReg8_withStackMem, setReg8_withStackMem], setReg8_nonRsp_all st dst hsafe ha _⟩
  | shift sz op dst cnt =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · exact ⟨by simp only [getReg16_withStackMem, execShift16_withStackMem, setReg16_withStackMem], setReg16_nonRsp_all st dst hsafe ha _⟩
      · exact ⟨by simp only [getReg32_withStackMem, execShift32_withStackMem, setReg32_withStackMem], setReg32_nonRsp_all st dst hsafe ha _⟩
      · exact ⟨by simp only [getReg64_withStackMem, execShift64_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | cmov sz cc dst src =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr] at hex ⊢
      · cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at hex ⊢
        · cases hex
        · subst hex; exact ⟨by simp only [getReg32_withStackMem, setReg32_withStackMem], setReg32_nonRsp_all st dst hsafe ha _⟩
      · cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at hex ⊢
        · cases hex
        · subst hex; exact ⟨by simp only [getReg64_withStackMem, setReg64_withStackMem], setReg64_nonRsp_all st dst hsafe ha _⟩
  | setcc cc dst =>
      simp only [instrNonStackSafe, Bool.not_eq_true'] at hsafe
      simp only [execMemInstr] at hex ⊢
      cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at hex ⊢
      · cases hex
      · subst hex; exact ⟨by simp only [setReg8_withStackMem], setReg8_nonRsp_all st dst hsafe ha _⟩
  | load sz dst ea =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
        have hf := setReg32_nonRsp_all (readMem32Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha) (readMem32Checked st (evalMemAddr st ea)).1
        exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha, setReg32_withStackMem],
          hf.1.trans hr.1, hf.2.1.trans hr.2.1, hf.2.2.1.trans hr.2.2.1,
          hf.2.2.2.1.trans hr.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.trans hr.2.2.2.2.2⟩
      · have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
        have hf := setReg64_nonRsp_all (readMem64Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha) (readMem64Checked st (evalMemAddr st ea)).1
        exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha, setReg64_withStackMem],
          hf.1.trans hr.1, hf.2.1.trans hr.2.1, hf.2.2.1.trans hr.2.2.1,
          hf.2.2.2.1.trans hr.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | load16 dst ea =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      have hr := readMem16Checked_stackFields st (evalMemAddr st ea)
      have hf := setReg16_nonRsp_all (readMem16Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha) (readMem16Checked st (evalMemAddr st ea)).1
      exact ⟨by rw [evalMemAddr_withStackMem, readMem16Checked_withStackMem _ _ _ ha, setReg16_withStackMem],
        hf.1.trans hr.1, hf.2.1.trans hr.2.1, hf.2.2.1.trans hr.2.2.1,
        hf.2.2.2.1.trans hr.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | load8 dst ea =>
      simp only [instrNonStackSafe, Bool.not_eq_true'] at hsafe
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
      have hf := setReg8_nonRsp_all (readMem8Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha) (readMem8Checked st (evalMemAddr st ea)).1
      exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha, setReg8_withStackMem],
        hf.1.trans hr.1, hf.2.1.trans hr.2.1, hf.2.2.1.trans hr.2.2.1,
        hf.2.2.2.1.trans hr.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | loadZx8 dst ea =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
      have hf := setReg64_nonRsp_all (readMem8Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha)
      exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha, setReg64_withStackMem],
        (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
        (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | loadZx16 dst ea =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      have hr := readMem16Checked_stackFields st (evalMemAddr st ea)
      have hf := setReg64_nonRsp_all (readMem16Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha)
      exact ⟨by rw [evalMemAddr_withStackMem, readMem16Checked_withStackMem _ _ _ ha, setReg64_withStackMem],
        (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
        (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | loadSx8 sz dst ea =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
        have hf := setReg32_nonRsp_all (readMem8Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha)
        exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha, setReg32_withStackMem],
          (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
          (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
      · have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
        have hf := setReg64_nonRsp_all (readMem8Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha)
        exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha, setReg64_withStackMem],
          (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
          (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | loadSx16 sz dst ea =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · have hr := readMem16Checked_stackFields st (evalMemAddr st ea)
        have hf := setReg32_nonRsp_all (readMem16Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha)
        exact ⟨by rw [evalMemAddr_withStackMem, readMem16Checked_withStackMem _ _ _ ha, setReg32_withStackMem],
          (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
          (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
      · have hr := readMem16Checked_stackFields st (evalMemAddr st ea)
        have hf := setReg64_nonRsp_all (readMem16Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha)
        exact ⟨by rw [evalMemAddr_withStackMem, readMem16Checked_withStackMem _ _ _ ha, setReg64_withStackMem],
          (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
          (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | loadSxd dst ea =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
      have hf := setReg64_nonRsp_all (readMem32Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha)
      exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha, setReg64_withStackMem],
        (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
        (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | store sz ea src =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · exact ⟨by rw [evalMemAddr_withStackMem, getReg32_withStackMem, writeMem32Checked_withStackMem _ _ _ _ ha],
          writeMem32Checked_stackFields0 st _ ha _⟩
      · exact ⟨by rw [evalMemAddr_withStackMem, getReg64_withStackMem, writeMem64Checked_withStackMem _ _ _ _ ha],
          writeMem64Checked_stackFields0 st _ ha _⟩
  | store16 ea src =>
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by rw [evalMemAddr_withStackMem, getReg16_withStackMem, writeMem16Checked_withStackMem _ _ _ _ ha],
        writeMem16Checked_stackFields0 st _ ha _⟩
  | store8 ea src =>
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by rw [evalMemAddr_withStackMem, getReg8_withStackMem, writeMem8Checked_withStackMem _ _ _ _ ha],
        writeMem8Checked_stackFields0 st _ ha _⟩
  | storeImm sz ea imm =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · exact ⟨by rw [evalMemAddr_withStackMem, writeMem32Checked_withStackMem _ _ _ _ ha],
          writeMem32Checked_stackFields0 st _ ha _⟩
      · exact ⟨by rw [evalMemAddr_withStackMem, writeMem64Checked_withStackMem _ _ _ _ ha],
          writeMem64Checked_stackFields0 st _ ha _⟩
  | store16Imm ea imm =>
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by rw [evalMemAddr_withStackMem, writeMem16Checked_withStackMem _ _ _ _ ha],
        writeMem16Checked_stackFields0 st _ ha _⟩
  | store8Imm ea imm =>
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨by rw [evalMemAddr_withStackMem, writeMem8Checked_withStackMem _ _ _ _ ha],
        writeMem8Checked_stackFields0 st _ ha _⟩
  | aluRM sz op dst ea =>
      simp only [instrNonStackSafe, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hsafe
      cases sz
      · cases op with
        | cmp =>
            simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
            have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
            exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha, getReg32_withStackMem],
              hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1.trans ha, hr.2.2.2.2.2⟩
        | _ =>
            simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
            have hne : dst ≠ .rsp := by rcases hsafe with h | h <;> first | exact h | cases h
            have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
            have hf := setReg32_nonRsp_all (readMem32Checked st (evalMemAddr st ea)).2 dst hne (hr.2.2.2.2.1.trans ha)
            exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha, getReg32_withStackMem, setReg32_withStackMem],
              (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
              (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
      · cases op with
        | cmp =>
            simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
            have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
            exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha, getReg64_withStackMem],
              hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1.trans ha, hr.2.2.2.2.2⟩
        | _ =>
            simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
            have hne : dst ≠ .rsp := by rcases hsafe with h | h <;> first | exact h | cases h
            have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
            have hf := setReg64_nonRsp_all (readMem64Checked st (evalMemAddr st ea)).2 dst hne (hr.2.2.2.2.1.trans ha)
            exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha, getReg64_withStackMem, setReg64_withStackMem],
              (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
              (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | aluMR sz op ea src =>
      cases sz
      · cases op with
        | cmp =>
            simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
            have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
            have ha1 : (readMem32Checked st (evalMemAddr st ea)).2.stackAlloc = 0 := hr.2.2.2.2.1.trans ha
            exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha, getReg32_withStackMem],
              hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ha1, hr.2.2.2.2.2⟩
        | _ =>
            simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
            have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
            have ha1 : (readMem32Checked st (evalMemAddr st ea)).2.stackAlloc = 0 := hr.2.2.2.2.1.trans ha
            have hw := writeMem32Checked_stackFields0 _ (evalMemAddr st ea) ha1
            exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha, getReg32_withStackMem, writeMem32Checked_withStackMem _ _ _ _ ha1],
              (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
              (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
      · cases op with
        | cmp =>
            simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
            have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
            have ha1 : (readMem64Checked st (evalMemAddr st ea)).2.stackAlloc = 0 := hr.2.2.2.2.1.trans ha
            exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha, getReg64_withStackMem],
              hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ha1, hr.2.2.2.2.2⟩
        | _ =>
            simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
            have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
            have ha1 : (readMem64Checked st (evalMemAddr st ea)).2.stackAlloc = 0 := hr.2.2.2.2.1.trans ha
            have hw := writeMem64Checked_stackFields0 _ (evalMemAddr st ea) ha1
            exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha, getReg64_withStackMem, writeMem64Checked_withStackMem _ _ _ _ ha1],
              (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
              (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | aluMI sz op ea imm =>
      cases sz
      · cases op with
        | cmp =>
            simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
            have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
            have ha1 : (readMem32Checked st (evalMemAddr st ea)).2.stackAlloc = 0 := hr.2.2.2.2.1.trans ha
            exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha],
              hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ha1, hr.2.2.2.2.2⟩
        | _ =>
            simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
            have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
            have ha1 : (readMem32Checked st (evalMemAddr st ea)).2.stackAlloc = 0 := hr.2.2.2.2.1.trans ha
            have hw := writeMem32Checked_stackFields0 _ (evalMemAddr st ea) ha1
            exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha, writeMem32Checked_withStackMem _ _ _ _ ha1],
              (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
              (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
      · cases op with
        | cmp =>
            simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
            have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
            have ha1 : (readMem64Checked st (evalMemAddr st ea)).2.stackAlloc = 0 := hr.2.2.2.2.1.trans ha
            exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha],
              hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ha1, hr.2.2.2.2.2⟩
        | _ =>
            simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
            have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
            have ha1 : (readMem64Checked st (evalMemAddr st ea)).2.stackAlloc = 0 := hr.2.2.2.2.1.trans ha
            have hw := writeMem64Checked_stackFields0 _ (evalMemAddr st ea) ha1
            exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha, writeMem64Checked_withStackMem _ _ _ _ ha1],
              (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
              (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | alu8RM op dst ea =>
      simp only [instrNonStackSafe, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsafe
      cases op with
      | cmp =>
          simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
          have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
          exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha, getReg8_withStackMem],
            hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1.trans ha, hr.2.2.2.2.2⟩
      | _ =>
          simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
          have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
          have hnr : reg8IsRsp dst = false := by rcases hsafe with h | h <;> first | exact h | cases h
          have hf := setReg8_nonRsp_all (readMem8Checked st (evalMemAddr st ea)).2 dst hnr (hr.2.2.2.2.1.trans ha)
          exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha, getReg8_withStackMem, setReg8_withStackMem],
            (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
            (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | alu8MR op ea src =>
      cases op with
      | cmp =>
          simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
          have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
          have ha1 : (readMem8Checked st (evalMemAddr st ea)).2.stackAlloc = 0 := hr.2.2.2.2.1.trans ha
          exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha, getReg8_withStackMem],
            hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ha1, hr.2.2.2.2.2⟩
      | _ =>
          simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
          have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
          have ha1 : (readMem8Checked st (evalMemAddr st ea)).2.stackAlloc = 0 := hr.2.2.2.2.1.trans ha
          have hw := writeMem8Checked_stackFields0 _ (evalMemAddr st ea) ha1
          exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha, getReg8_withStackMem, writeMem8Checked_withStackMem _ _ _ _ ha1],
            (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
            (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | alu8MI op ea imm =>
      cases op with
      | cmp =>
          simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
          have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
          have ha1 : (readMem8Checked st (evalMemAddr st ea)).2.stackAlloc = 0 := hr.2.2.2.2.1.trans ha
          exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha],
            hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ha1, hr.2.2.2.2.2⟩
      | _ =>
          simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
          have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
          have ha1 : (readMem8Checked st (evalMemAddr st ea)).2.stackAlloc = 0 := hr.2.2.2.2.1.trans ha
          have hw := writeMem8Checked_stackFields0 _ (evalMemAddr st ea) ha1
          exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha, writeMem8Checked_withStackMem _ _ _ _ ha1],
            (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
            (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | testMR sz ea _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
        exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha, getReg32_withStackMem],
          hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1.trans ha, hr.2.2.2.2.2⟩
      · have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
        exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha, getReg64_withStackMem],
          hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1.trans ha, hr.2.2.2.2.2⟩
  | testMI sz ea _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
        exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha],
          hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1.trans ha, hr.2.2.2.2.2⟩
      · have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
        exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha],
          hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1.trans ha, hr.2.2.2.2.2⟩
  | test8MR ea _ =>
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
      exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha, getReg8_withStackMem],
        hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1.trans ha, hr.2.2.2.2.2⟩
  | test8MI ea _ =>
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
      exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha],
        hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1.trans ha, hr.2.2.2.2.2⟩
  | incM sz ea =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
        have ha1 := hr.2.2.2.2.1.trans ha
        have hw := writeMem32Checked_stackFields0 _ (evalMemAddr st ea) ha1
        exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha, writeMem32Checked_withStackMem _ _ _ _ ha1],
          (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
          (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
      · have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
        have ha1 := hr.2.2.2.2.1.trans ha
        have hw := writeMem64Checked_stackFields0 _ (evalMemAddr st ea) ha1
        exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha, writeMem64Checked_withStackMem _ _ _ _ ha1],
          (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
          (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | decM sz ea =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
        have ha1 := hr.2.2.2.2.1.trans ha
        have hw := writeMem32Checked_stackFields0 _ (evalMemAddr st ea) ha1
        exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha, writeMem32Checked_withStackMem _ _ _ _ ha1],
          (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
          (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
      · have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
        have ha1 := hr.2.2.2.2.1.trans ha
        have hw := writeMem64Checked_stackFields0 _ (evalMemAddr st ea) ha1
        exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha, writeMem64Checked_withStackMem _ _ _ _ ha1],
          (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
          (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | inc8M ea =>
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
      have ha1 := hr.2.2.2.2.1.trans ha
      have hw := writeMem8Checked_stackFields0 _ (evalMemAddr st ea) ha1
      exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha, writeMem8Checked_withStackMem _ _ _ _ ha1],
        (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
        (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | dec8M ea =>
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
      have ha1 := hr.2.2.2.2.1.trans ha
      have hw := writeMem8Checked_stackFields0 _ (evalMemAddr st ea) ha1
      exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha, writeMem8Checked_withStackMem _ _ _ _ ha1],
        (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
        (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | negM sz ea =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
        have ha1 := hr.2.2.2.2.1.trans ha
        have hw := writeMem32Checked_stackFields0 _ (evalMemAddr st ea) ha1
        exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha, writeMem32Checked_withStackMem _ _ _ _ ha1],
          (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
          (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
      · have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
        have ha1 := hr.2.2.2.2.1.trans ha
        have hw := writeMem64Checked_stackFields0 _ (evalMemAddr st ea) ha1
        exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha, writeMem64Checked_withStackMem _ _ _ _ ha1],
          (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
          (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | neg8M ea =>
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
      have ha1 := hr.2.2.2.2.1.trans ha
      have hw := writeMem8Checked_stackFields0 _ (evalMemAddr st ea) ha1
      exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha, writeMem8Checked_withStackMem _ _ _ _ ha1],
        (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
        (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | notM sz ea =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
        have ha1 := hr.2.2.2.2.1.trans ha
        have hw := writeMem32Checked_stackFields0 _ (evalMemAddr st ea) ha1
        exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha, writeMem32Checked_withStackMem _ _ _ _ ha1],
          (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
          (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
      · have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
        have ha1 := hr.2.2.2.2.1.trans ha
        have hw := writeMem64Checked_stackFields0 _ (evalMemAddr st ea) ha1
        exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha, writeMem64Checked_withStackMem _ _ _ _ ha1],
          (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
          (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | not8M ea =>
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      have hr := readMem8Checked_stackFields st (evalMemAddr st ea)
      have ha1 := hr.2.2.2.2.1.trans ha
      have hw := writeMem8Checked_stackFields0 _ (evalMemAddr st ea) ha1
      exact ⟨by rw [evalMemAddr_withStackMem, readMem8Checked_withStackMem _ _ _ ha, writeMem8Checked_withStackMem _ _ _ _ ha1],
        (hw _).1.trans hr.1, (hw _).2.1.trans hr.2.1, (hw _).2.2.1.trans hr.2.2.1,
        (hw _).2.2.2.1.trans hr.2.2.2.1, (hw _).2.2.2.2.1, (hw _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | imul2M sz dst ea =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
        have hf := setReg32_nonRsp_all (readMem32Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha)
        exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha, getReg32_withStackMem, setReg32_withStackMem],
          (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
          (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
      · have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
        have hf := setReg64_nonRsp_all (readMem64Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha)
        exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha, getReg64_withStackMem, setReg64_withStackMem],
          (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
          (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | imul3M sz dst ea _ =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hex ⊢ <;> subst hex
      · have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
        have hf := setReg32_nonRsp_all (readMem32Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha)
        exact ⟨by rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha, setReg32_withStackMem],
          (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
          (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
      · have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
        have hf := setReg64_nonRsp_all (readMem64Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha)
        exact ⟨by rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha, setReg64_withStackMem],
          (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
          (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | cmovM sz cc dst ea =>
      simp only [instrNonStackSafe, bne_iff_ne] at hsafe
      cases sz <;> simp only [execMemInstr] at hex ⊢
      · have hr := readMem32Checked_stackFields st (evalMemAddr st ea)
        rw [evalMemAddr_withStackMem, readMem32Checked_withStackMem _ _ _ ha]
        cases hc : evalCond cc (readMem32Checked st (evalMemAddr st ea)).2.flags <;>
          simp only [hc, Option.some.injEq] at hex ⊢
        · cases hex
        · subst hex
          have hf := setReg32_nonRsp_all (readMem32Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha)
          exact ⟨by rw [getReg32_withStackMem, setReg32_withStackMem],
            (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
            (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
      · have hr := readMem64Checked_stackFields st (evalMemAddr st ea)
        rw [evalMemAddr_withStackMem, readMem64Checked_withStackMem _ _ _ ha]
        cases hc : evalCond cc (readMem64Checked st (evalMemAddr st ea)).2.flags <;>
          simp only [hc, Option.some.injEq] at hex ⊢
        · cases hex
        · subst hex
          have hf := setReg64_nonRsp_all (readMem64Checked st (evalMemAddr st ea)).2 dst hsafe (hr.2.2.2.2.1.trans ha)
          exact ⟨by rw [getReg64_withStackMem, setReg64_withStackMem],
            (hf _).1.trans hr.1, (hf _).2.1.trans hr.2.1, (hf _).2.2.1.trans hr.2.2.1,
            (hf _).2.2.2.1.trans hr.2.2.2.1, (hf _).2.2.2.2.1, (hf _).2.2.2.2.2.trans hr.2.2.2.2.2⟩
  | setccM cc ea =>
      simp only [execMemInstr] at hex ⊢
      cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at hex ⊢
      · cases hex
      · subst hex
        exact ⟨by rw [evalMemAddr_withStackMem, writeMem8Checked_withStackMem _ _ _ _ ha],
          writeMem8Checked_stackFields0 st _ ha _⟩
  | nop =>
      simp only [execMemInstr, Option.some.injEq] at hex ⊢; subst hex
      exact ⟨rfl, rfl, rfl, rfl, rfl, ha, rfl⟩
  | jcc _ _ | jmp _ | push _ | pop _ | ret =>
      simp [instrNonStackSafe] at hsafe

/-- Simulation invariant relating `st1` (starting from `emptyMem`) and `st2` (starting from
arbitrary `stackMem0 : Mem`) for any `stackAlloc = 0` program with arbitrary balanced `push`/`pop`:
all architectural fields match, `st1.rsp = st1.rsp0 - 8 * st1.stack.length`, and every live pushed
qword slot in `st2.stackMem` agrees identically with `st1.stackMem`. -/
def StackMemSim (st1 st2 : MemState) : Prop :=
  st2 = { st1 with stackMem := st2.stackMem } ∧
  st1.stackAlloc = 0 ∧
  st1.stack.length ≤ 64 ∧
  st1.rsp = st1.rsp0 - BitVec.ofNat 64 (8 * st1.stack.length) ∧
  (∀ k : Nat, k < st1.stack.length →
    readU64 st2.stackMem (st1.rsp0 - BitVec.ofNat 64 (8 * (k + 1))) =
    readU64 st1.stackMem (st1.rsp0 - BitVec.ofNat 64 (8 * (k + 1))))

private theorem stackMemSim_init (writable : List MemRange) (stackMem0 : Mem) (init : MemAbiInitState) :
    StackMemSim (initMemStateFromAbi writable init)
      (initMemStateFromAbiWithStack writable stackMem0 init) := by
  refine ⟨rfl, rfl, Nat.zero_le 64, ?_, ?_⟩
  · simp only [initMemStateFromAbi, List.length_nil, Nat.mul_zero, BitVec.sub_zero]
  · intro k hk; simp [initMemStateFromAbi] at hk

private theorem stackMemSim_push {st1 st2 st1' : MemState} {src : Reg}
    (hsim : StackMemSim st1 st2)
    (hex : execMemInstr st1 (.push src) = some st1') :
    ∃ st2', execMemInstr st2 (.push src) = some st2' ∧
      StackMemSim st1' st2' ∧
      st1'.stack.length = st1.stack.length + 1 := by
  rcases hsim with ⟨heq, ha, hlen, hrsp, hslots⟩
  simp only [execMemInstr] at hex
  cases hd : st1.rspDirty with
  | true => simp [hd] at hex
  | false =>
      rw [hd, ha] at hex
      cases hb : Nat.ble 64 st1.stack.length with
      | true => simp [hb] at hex
      | false =>
          rw [hb] at hex
          simp only [Option.some.injEq] at hex; subst hex
          have hlt64 : st1.stack.length < 64 := by
            have : ¬ (64 ≤ st1.stack.length) := by
              intro hge
              have : Nat.ble 64 st1.stack.length = true := Nat.ble_eq.mpr hge
              rw [this] at hb; cases hb
            omega
          have hnewRsp : st1.rsp - 8#64 = st1.rsp0 - BitVec.ofNat 64 (8 * (st1.stack.length + 1)) := by
            rw [hrsp]
            have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
            rw [h8, X86_64MemSem.bv64_sub_sub_ofNat]
            have hmul : 8 * st1.stack.length + 8 = 8 * (st1.stack.length + 1) := by omega
            rw [hmul]
          have hex2 : execMemInstr st2 (.push src) =
              some { st1 with
                rsp := st1.rsp - 8#64
                stackMem := writeU64 st2.stackMem (st1.rsp - 8#64) (getReg64 st1 src)
                stackAlloc := 0
                rspDirty := false
                stack := 0#64 :: st1.stack } := by
            conv => lhs; rw [heq]
            simp only [execMemInstr, hd, ha, hb]
            cases src <;> rfl
          refine ⟨_, hex2, ?_, rfl⟩
          refine ⟨rfl, rfl, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; exact hnewRsp, ?_⟩
          intro k hk
          simp only [List.length_cons] at hk
          rw [hnewRsp]
          by_cases htop : k = st1.stack.length
          · subst htop
            rw [X86_64MemSem.readU64_writeU64_same, X86_64MemSem.readU64_writeU64_same]
          · have hklt : k < st1.stack.length := by omega
            have hne : st1.stack.length + 1 ≠ k + 1 := by omega
            rw [X86_64MemSem.readU64_writeU64_sub_disjoint_8 _ _ _ (st1.stack.length + 1) (k + 1) hne (by omega) (by omega)]
            rw [X86_64MemSem.readU64_writeU64_sub_disjoint_8 _ _ _ (st1.stack.length + 1) (k + 1) hne (by omega) (by omega)]
            exact hslots k hklt

private theorem stackMemSim_pop {st1 st2 st1' : MemState} {dst : Reg}
    (hnd : dst ≠ .rsp)
    (hsim : StackMemSim st1 st2)
    (hex : execMemInstr st1 (.pop dst) = some st1') :
    ∃ st2', execMemInstr st2 (.pop dst) = some st2' ∧
      StackMemSim st1' st2' ∧
      st1'.stack.length + 1 = st1.stack.length := by
  rcases hsim with ⟨heq, ha, hlen, hrsp, hslots⟩
  simp only [execMemInstr] at hex
  cases hd : st1.rspDirty with
  | true => simp [hd] at hex
  | false =>
      rw [hd, ha] at hex
      cases hs : st1.stack with
      | nil => simp [hs] at hex
      | cons _ rest =>
          rw [hs] at hex hlen hrsp hslots
          simp only [Option.some.injEq] at hex; subst hex
          simp only [List.length_cons] at hlen hrsp hslots
          have htop : readU64 st2.stackMem st1.rsp = readU64 st1.stackMem st1.rsp := by
            rw [hrsp]
            exact hslots rest.length (Nat.lt_succ_self rest.length)
          have hnewRsp : st1.rsp + 8#64 = st1.rsp0 - BitVec.ofNat 64 (8 * rest.length) := by
            rw [hrsp]
            have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
            rw [h8, X86_64MemSem.bv64_sub_add_ofNat_le _ (8 * (rest.length + 1)) 8 (by omega)]
            have hsub : 8 * (rest.length + 1) - 8 = 8 * rest.length := by omega
            rw [hsub]
          let base1 : MemState := { st1 with rsp := st1.rsp + 8#64, stackAlloc := 0, stack := rest, rspDirty := false }
          have hex2 : execMemInstr st2 (.pop dst) =
              some { setReg64 base1 dst (readU64 st1.stackMem st1.rsp) with stackMem := st2.stackMem } := by
            conv => lhs; rw [heq]
            simp only [execMemInstr, hd, ha, hs]
            rw [htop]
            exact congrArg Option.some (setReg64_withStackMem base1 st2.stackMem dst _)
          have hf := setReg64_nonRsp_stackFields base1 dst (readU64 st1.stackMem st1.rsp) hnd
          refine ⟨_, hex2, ?_, by rw [hf.2.2.2.1]; simp [base1]⟩
          refine ⟨rfl, hf.2.2.2.2.1, by rw [hf.2.2.2.1]; dsimp only [base1]; omega, ?_, ?_⟩
          · rw [hf.1, hf.2.1, hf.2.2.2.1]; exact hnewRsp
          · intro k hk
            rw [hf.2.2.2.1] at hk
            rw [hf.2.1, hf.2.2.2.2.2]
            exact hslots k (Nat.lt_trans hk (Nat.lt_succ_self rest.length))

/-- Lookup the certified abstract push-depth at PC `pc` in a finite depth table. -/
@[simp] def lookupPcDepth (depths : List (Nat × Nat)) (pc : Nat) : Option Nat :=
  match depths with
  | [] => none
  | (p, d) :: rest => if Nat.beq p pc then some d else lookupPcDepth rest pc

/-- Check one decoded instruction against a per-PC push-depth certificate and `stackBound`.
Unreachable PCs (`lookupPcDepth = none`) are skipped; every reachable PC MUST satisfy
`d * 8 ≤ stackBound`, `d ≤ 64`, and transition every successor PC to the exact expected depth. -/
def checkInstrDepth (depths : List (Nat × Nat)) (stackBound : Nat) (di : DecodedMemInstr) : Bool :=
  match lookupPcDepth depths di.offset with
  | none => true
  | some d =>
      Nat.ble (d * 8) stackBound &&
      Nat.ble d 64 &&
      match di.instr with
      | .ret => true
      | .jmp target => lookupPcDepth depths target == some d
      | .jcc _ target =>
          lookupPcDepth depths target == some d &&
          lookupPcDepth depths di.nextPc == some d
      | .push _ =>
          Nat.ble (d + 1) 64 &&
          Nat.ble ((d + 1) * 8) stackBound &&
          lookupPcDepth depths di.nextPc == some (d + 1)
      | .pop dst =>
          (dst != .rsp) &&
          Nat.ble 1 d &&
          lookupPcDepth depths di.nextPc == some (d - 1)
      | other =>
          instrNonStackSafe other &&
          lookupPcDepth depths di.nextPc == some d

/-- Decidable certificate checker verifying that PC `0` starts at depth `0` and every
instruction in `prog` preserves push-depth consistency within `stackBound`. -/
def checkPcDepths (prog : List DecodedMemInstr) (depths : List (Nat × Nat)) (stackBound : Nat) : Bool :=
  (lookupPcDepth depths 0 == some 0) &&
  prog.all (checkInstrDepth depths stackBound)

/-- Untrusted worklist depth-table generator (its output is validated strictly by `checkPcDepths`). -/
private def inferPcDepthsAux (prog : List DecodedMemInstr) :
    Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, visited => visited
  | _ + 1, [], visited => visited
  | fuel + 1, (pc, d) :: work, visited =>
      match lookupPcDepth visited pc with
      | some _ => inferPcDepthsAux prog fuel work visited
      | none =>
          let visited' := (pc, d) :: visited
          match findInstr prog pc with
          | none => inferPcDepthsAux prog fuel work visited'
          | some di =>
              let nexts : List (Nat × Nat) :=
                match di.instr with
                | .ret => []
                | .jmp target => [(target, d)]
                | .jcc _ target => [(target, d), (di.nextPc, d)]
                | .push _ => [(di.nextPc, d + 1)]
                | .pop _ => [(di.nextPc, d - 1)]
                | _ => [(di.nextPc, d)]
              inferPcDepthsAux prog fuel (nexts ++ work) visited'

/-- Infer candidate per-PC stack-depth table for `prog` starting from `(pc = 0, depth = 0)`. -/
def inferPcDepths (prog : List DecodedMemInstr) : List (Nat × Nat) :=
  inferPcDepthsAux prog (prog.length * 2 + 4) [(0, 0)] []

/-- Top-level decidable static stack-bound checker for raw `.text` bytes (`R38-P1-1`). -/
def checkUnboundedStackBound (bytes : List UInt8) (stackBound : Nat) : Bool :=
  match decodeProgram bytes with
  | none => false
  | some prog => checkPcDepths prog (inferPcDepths prog) stackBound

private theorem findInstr_mem_and_offset {prog : List DecodedMemInstr} {pc : Nat} {di : DecodedMemInstr}
    (hf : findInstr prog pc = some di) :
    di ∈ prog ∧ di.offset = pc := by
  induction prog with
  | nil => simp [findInstr] at hf
  | cons x rest ih =>
      simp only [findInstr] at hf
      cases hbeq : Nat.beq x.offset pc
      · rw [hbeq] at hf
        rcases ih hf with ⟨hmem, hoff⟩
        exact ⟨List.Mem.tail _ hmem, hoff⟩
      · rw [hbeq] at hf
        simp only [Option.some.injEq] at hf; subst hf
        exact ⟨List.Mem.head _, Nat.eq_of_beq_eq_true hbeq⟩

private theorem checkPcDepths_findInstr {prog : List DecodedMemInstr} {depths : List (Nat × Nat)}
    {stackBound pc : Nat} {di : DecodedMemInstr}
    (hchk : checkPcDepths prog depths stackBound = true)
    (hf : findInstr prog pc = some di) :
    checkInstrDepth depths stackBound di = true ∧ di.offset = pc := by
  rcases findInstr_mem_and_offset hf with ⟨hmem, hoff⟩
  simp only [checkPcDepths, Bool.and_eq_true, List.all_eq_true] at hchk
  exact ⟨hchk.2 di hmem, hoff⟩

private theorem checkInstrDepth_other_eq (depths : List (Nat × Nat)) (stackBound : Nat)
    (di : DecodedMemInstr) (d : Nat)
    (hl : lookupPcDepth depths di.offset = some d)
    (hnb : di.instr.isBranchOrRet = false)
    (hnp : ∀ r, di.instr ≠ .push r) (hnpo : ∀ r, di.instr ≠ .pop r) :
    checkInstrDepth depths stackBound di =
      (Nat.ble (d * 8) stackBound && Nat.ble d 64 &&
       (instrNonStackSafe di.instr && (lookupPcDepth depths di.nextPc == some d))) := by
  unfold checkInstrDepth
  rw [hl]
  cases h : di.instr <;>
    simp only [h, X86MemInstr.isBranchOrRet, Bool.true_eq_false] at hnb
  all_goals
    first
    | exact absurd h (hnp _)
    | exact absurd h (hnpo _)
    | rfl

private theorem execMemLoop_of_other {f : Nat} {prog : List DecodedMemInstr} {pc : Nat}
    {retAddr : BitVec 64} {st : MemState} {di : DecodedMemInstr}
    (hf : findInstr prog pc = some di)
    (hnb : di.instr.isBranchOrRet = false) :
    execMemLoop (f + 1) prog pc retAddr st =
      match execMemInstr st di.instr with
      | none => none
      | some st' => execMemLoop f prog di.nextPc retAddr st' := by
  conv => lhs; unfold execMemLoop
  rw [hf]; dsimp only
  cases h : di.instr <;>
    simp only [h, X86MemInstr.isBranchOrRet, Bool.true_eq_false] at hnb <;> rfl

private theorem execMemLoopWithPeakAux_of_other {f : Nat} {prog : List DecodedMemInstr} {pc : Nat}
    {retAddr : BitVec 64} {st : MemState} {curPeak : Nat} {di : DecodedMemInstr}
    (hf : findInstr prog pc = some di)
    (hnb : di.instr.isBranchOrRet = false) :
    execMemLoopWithPeakAux (f + 1) prog pc retAddr st curPeak =
      match execMemInstr st di.instr with
      | none => none
      | some st' => execMemLoopWithPeakAux f prog di.nextPc retAddr st' (Nat.max curPeak (curStackBytes st')) := by
  conv => lhs; unfold execMemLoopWithPeakAux
  rw [hf]; dsimp only
  cases h : di.instr <;>
    simp only [h, X86MemInstr.isBranchOrRet, Bool.true_eq_false] at hnb <;> rfl

/-- **Master Pure-Kernel Stack-Aware Simulation Theorem (`execMemLoop_to_withPeak_of_checkPcDepths`)**:
For any decoded program `prog` passing `checkPcDepths prog depths stackBound = true`, any clean
execution `execMemLoop fuel prog pc retAddr st1 = some post` lifts directly to
`execMemLoopWithPeakAux fuel prog pc retAddr st2 curPeak = some (post, peakStack)` with
`peakStack ≤ stackBound` for EVERY simulating `st2` (arbitrary initial `stackMem0 : Mem`)!
100% pure Lean 4.35 kernel (0 `bv_decide`, 0 `sorryAx`). -/
theorem execMemLoop_to_withPeak_of_checkPcDepths
    (fuel : Nat) (prog : List DecodedMemInstr) (depths : List (Nat × Nat))
    (stackBound : Nat) (pc : Nat) (retAddr : BitVec 64)
    (st1 st2 : MemState) (curPeak : Nat) (post : MemAbiPostState)
    (hchk : checkPcDepths prog depths stackBound = true)
    (hsim : StackMemSim st1 st2)
    (hpc : lookupPcDepth depths pc = some st1.stack.length)
    (hpeak : curPeak ≤ stackBound)
    (hexec : execMemLoop fuel prog pc retAddr st1 = some post) :
    ∃ peakStack,
      execMemLoopWithPeakAux fuel prog pc retAddr st2 curPeak = some (post, peakStack) ∧
      peakStack ≤ stackBound := by
  induction fuel generalizing pc st1 st2 curPeak with
  | zero => simp [execMemLoop] at hexec
  | succ f ih =>
      cases hf : findInstr prog pc with
      | none =>
          unfold execMemLoop at hexec
          rw [hf] at hexec; cases hexec
      | some di =>
          rcases checkPcDepths_findInstr hchk hf with ⟨hdi, hoff⟩
          have hl : lookupPcDepth depths di.offset = some st1.stack.length := by rw [hoff]; exact hpc
          by_cases hret : di.instr = .ret
          · unfold execMemLoop at hexec
            unfold execMemLoopWithPeakAux
            rw [hf] at hexec ⊢; dsimp only at hexec ⊢
            rw [hret] at hexec ⊢; dsimp only at hexec ⊢
            rcases hsim with ⟨heq, _, _, _, _⟩
            cases hrd : st1.rspDirty <;> cases hstk : st1.stack <;> cases hsa : st1.stackAlloc
            all_goals
              simp only [hrd, hstk, hsa] at hexec
              try cases hexec
            have h2rd : st2.rspDirty = false := by rw [heq]; exact hrd
            have h2stk : st2.stack = [] := by rw [heq]; exact hstk
            have h2sa : st2.stackAlloc = 0 := by rw [heq]; exact hsa
            have h2flt : st2.fault = st1.fault := by rw [heq]
            simp only [h2rd, h2stk, h2sa, h2flt]
            cases hflt : st1.fault
            · simp only [hflt, Bool.cond_false, Option.some.injEq] at hexec ⊢
              subst hexec
              refine ⟨curPeak, ?_, hpeak⟩
              rw [heq]
            · simp only [hflt, Bool.cond_true] at hexec; cases hexec
          · by_cases hjmp : ∃ target, di.instr = .jmp target
            · rcases hjmp with ⟨target, hins⟩
              unfold execMemLoop at hexec
              unfold execMemLoopWithPeakAux
              rw [hf] at hexec ⊢; dsimp only at hexec ⊢
              rw [hins] at hexec ⊢; dsimp only at hexec ⊢
              unfold checkInstrDepth at hdi
              rw [hl, hins] at hdi
              simp only [Bool.and_eq_true, beq_iff_eq] at hdi
              exact ih target st1 st2 curPeak hsim hdi.2 hpeak hexec
            · by_cases hjcc : ∃ cc target, di.instr = .jcc cc target
              · rcases hjcc with ⟨cc, target, hins⟩
                unfold execMemLoop at hexec
                unfold execMemLoopWithPeakAux
                rw [hf] at hexec ⊢; dsimp only at hexec ⊢
                rw [hins] at hexec ⊢; dsimp only at hexec ⊢
                unfold checkInstrDepth at hdi
                rw [hl, hins] at hdi
                simp only [Bool.and_eq_true, beq_iff_eq] at hdi
                have hfl : st2.flags = st1.flags := by rw [hsim.1]
                rw [hfl]
                cases hc : evalCond cc st1.flags with
                | none => rw [hc] at hexec; cases hexec
                | some b =>
                    rw [hc] at hexec
                    cases b
                    · exact ih di.nextPc st1 st2 curPeak hsim hdi.2.2 hpeak (by simpa using hexec)
                    · exact ih target st1 st2 curPeak hsim hdi.2.1 hpeak (by simpa using hexec)
              · have hnb : di.instr.isBranchOrRet = false := by
                  cases h : di.instr <;> try rfl
                  · exact absurd ⟨_, _, h⟩ hjcc
                  · exact absurd ⟨_, h⟩ hjmp
                  · exact absurd h hret
                rw [execMemLoop_of_other hf hnb] at hexec
                rw [execMemLoopWithPeakAux_of_other hf hnb]
                by_cases hpush : ∃ src, di.instr = .push src
                · rcases hpush with ⟨src, hins⟩
                  rw [hins] at hexec ⊢
                  unfold checkInstrDepth at hdi
                  rw [hl, hins] at hdi
                  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hdi
                  cases hex1 : execMemInstr st1 (.push src) with
                  | none => rw [hex1] at hexec; cases hexec
                  | some st1' =>
                      rw [hex1] at hexec
                      rcases stackMemSim_push hsim hex1 with ⟨st2', hex2, hsim', hlen'⟩
                      rw [hex2]
                      have hnextPeak : Nat.max curPeak (curStackBytes st2') ≤ stackBound := by
                        have hst2_stk : st2'.stack = st1'.stack := by rw [hsim'.1]
                        have hst2_sa : st2'.stackAlloc = 0 := by rw [hsim'.1]; exact hsim'.2.1
                        have hcur2 : curStackBytes st2' = (st1.stack.length + 1) * 8 := by
                          simp only [curStackBytes, hst2_stk, hst2_sa, hlen', Nat.add_zero]
                        rw [hcur2]
                        exact Nat.max_le.mpr ⟨hpeak, hdi.2.1.2⟩
                      have hpc' : lookupPcDepth depths di.nextPc = some st1'.stack.length := by
                        rw [hlen']; exact hdi.2.2
                      exact ih di.nextPc st1' st2' (Nat.max curPeak (curStackBytes st2')) hsim' hpc' hnextPeak hexec
                · by_cases hpop : ∃ dst, di.instr = .pop dst
                  · rcases hpop with ⟨dst, hins⟩
                    rw [hins] at hexec ⊢
                    unfold checkInstrDepth at hdi
                    rw [hl, hins] at hdi
                    simp only [Bool.and_eq_true, bne_iff_ne, Nat.ble_eq, beq_iff_eq] at hdi
                    cases hex1 : execMemInstr st1 (.pop dst) with
                    | none => rw [hex1] at hexec; cases hexec
                    | some st1' =>
                        rw [hex1] at hexec
                        rcases stackMemSim_pop hdi.2.1.1 hsim hex1 with ⟨st2', hex2, hsim', hlen'⟩
                        rw [hex2]
                        have hnextPeak : Nat.max curPeak (curStackBytes st2') ≤ stackBound := by
                          have hst2_stk : st2'.stack = st1'.stack := by rw [hsim'.1]
                          have hst2_sa : st2'.stackAlloc = 0 := by rw [hsim'.1]; exact hsim'.2.1
                          have hcur2 : curStackBytes st2' = st1'.stack.length * 8 := by
                            simp only [curStackBytes, hst2_stk, hst2_sa, Nat.add_zero]
                          rw [hcur2]
                          have hcurLe : st1.stack.length * 8 ≤ stackBound := hdi.1.1
                          exact Nat.max_le.mpr ⟨hpeak, by omega⟩
                        have hpc' : lookupPcDepth depths di.nextPc = some st1'.stack.length := by
                          have hsub : st1.stack.length - 1 = st1'.stack.length := by omega
                          rw [← hsub]; exact hdi.2.2
                        exact ih di.nextPc st1' st2' (Nat.max curPeak (curStackBytes st2')) hsim' hpc' hnextPeak hexec
                  · have hnp : ∀ r, di.instr ≠ .push r := fun r hr => hpush ⟨r, hr⟩
                    have hnpo : ∀ r, di.instr ≠ .pop r := fun r hr => hpop ⟨r, hr⟩
                    rw [checkInstrDepth_other_eq depths stackBound di st1.stack.length hl hnb hnp hnpo] at hdi
                    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hdi
                    cases hex1 : execMemInstr st1 di.instr with
                    | none => rw [hex1] at hexec; cases hexec
                    | some st1' =>
                        rw [hex1] at hexec
                        rcases hsim with ⟨heq, ha, hlen, hrsp, hslots⟩
                        rcases execMemInstr_nonStackSafe_sim st1 st1' st2.stackMem di.instr hdi.2.1 ha hex1 with
                          ⟨hex2, hrsp', hrsp0', _, hstk', ha', hsm'⟩
                        rw [heq, hex2]
                        have hsim' : StackMemSim st1' { st1' with stackMem := st2.stackMem } :=
                          ⟨rfl, ha', by rw [hstk']; exact hlen, by rw [hrsp', hrsp0', hstk']; exact hrsp,
                            fun k hk => by rw [hrsp0', hsm']; rw [hstk'] at hk; exact hslots k hk⟩
                        have hnextPeak : Nat.max curPeak (curStackBytes { st1' with stackMem := st2.stackMem }) ≤ stackBound := by
                          have hcur2 : curStackBytes { st1' with stackMem := st2.stackMem } = st1.stack.length * 8 := by
                            simp only [curStackBytes, hstk', ha', Nat.add_zero]
                          rw [hcur2]
                          exact Nat.max_le.mpr ⟨hpeak, hdi.1.1⟩
                        have hpc' : lookupPcDepth depths di.nextPc = some st1'.stack.length := by
                          rw [hstk']; exact hdi.2.2
                        exact ih di.nextPc st1' { st1' with stackMem := st2.stackMem }
                          (Nat.max curPeak (curStackBytes { st1' with stackMem := st2.stackMem }))
                          hsim' hpc' hnextPeak hexec

/-- **Certified Unbounded Stack-Aware Lifting Theorem (`memAbiRefinesUnbounded_to_stackAware`)**:
Upgrades ANY `memAbiRefinesUnbounded` proof to full `memAbiRefinesUnboundedStackAware`
(universally quantified over ALL arbitrary `stackMem0 : Mem` AND proving Lean-checked dynamic
`peakStack ≤ stackBound`!) whenever `checkUnboundedStackBound bytes stackBound = true`.
100% pure Lean 4.35 kernel (0 `bv_decide`, 0 `sorryAx`). -/
theorem memAbiRefinesUnbounded_to_stackAware
    {bytes : List UInt8}
    {spec : MemAbiInitState → BitVec 64 → (BitVec 64 × Mem)}
    {writable : MemAbiInitState → List MemRange}
    {outBytes : BitVec 64} {stackBound : Nat} {fuelFn : Nat → Nat}
    (href : memAbiRefinesUnbounded bytes spec writable outBytes fuelFn)
    (hchk : checkUnboundedStackBound bytes stackBound = true) :
    memAbiRefinesUnboundedStackAware bytes spec writable outBytes stackBound fuelFn := by
  intro init stackMem0 n hpre _ _ _
  rcases href init n hpre with
    ⟨post, hexec, hrax, hmem, hfr, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  unfold checkUnboundedStackBound at hchk
  unfold execX86MemAbi at hexec
  unfold execX86MemAbiWithStack
  cases hdec : decodeProgram bytes with
  | none =>
      rw [hdec] at hchk
      cases hchk
  | some prog =>
      rw [hdec] at hchk hexec
      simp only [execDecodedMemAbi] at hexec
      simp only [execDecodedMemAbiWithStack, execMemLoopWithPeak]
      have h0 : lookupPcDepth (inferPcDepths prog) 0 = some 0 := by
        simp only [checkPcDepths, Bool.and_eq_true, beq_iff_eq] at hchk
        exact hchk.1
      rcases execMemLoop_to_withPeak_of_checkPcDepths
          (fuelFn n.toNat) prog (inferPcDepths prog) stackBound 0 init.retAddr
          (initMemStateFromAbi (writable init) init)
          (initMemStateFromAbiWithStack (writable init) stackMem0 init)
          0 post hchk (stackMemSim_init (writable init) stackMem0 init)
          (by simpa [initMemStateFromAbi] using h0) (Nat.zero_le stackBound) hexec with
        ⟨peakStack, hexPeak, hpeakLe⟩
      exact ⟨post, peakStack, hexPeak, hpeakLe, hrax, hmem, hfr,
        hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩

set_option maxRecDepth 4096 in
/-- `R38-P1-1` End-to-End Stack-Aware Unbounded Refinement for `K1` baseline (`k1BaseBytes`,
uses `push %rbx`/`pop %rbx`, `stackBound = 8`, arbitrary `stackMem0 : Mem`, ALL `n < 2^62`). -/
theorem k1_base_unbounded_stack_aware :
    memAbiRefinesUnboundedProgStackAware k1BaseBytes (k1BaseProg 0) 8#64 8 (linearFuel 32 32) :=
  memAbiRefinesUnbounded_to_stackAware k1_base_unbounded_refines rfl

set_option maxRecDepth 4096 in
/-- `R38-P1-1` End-to-End Stack-Aware Unbounded Refinement for `K1` fast (`stackBound = 0`). -/
theorem k1_fast_unbounded_stack_aware :
    memAbiRefinesUnboundedProgStackAware k1FastBytes (k1FastProg 0) 8#64 0 (linearFuel 32 32) :=
  memAbiRefinesUnbounded_to_stackAware k1_fast_unbounded_refines rfl

set_option maxRecDepth 4096 in
/-- `R38-P1-1` End-to-End Stack-Aware Unbounded Refinement for `K2` baseline (`stackBound = 0`). -/
theorem k2_base_unbounded_stack_aware :
    memAbiRefinesUnboundedProgStackAware k2BaseBytes (k2BaseProg 0) 8#64 0 (linearFuel 32 32) :=
  memAbiRefinesUnbounded_to_stackAware k2_base_unbounded_refines rfl

set_option maxRecDepth 4096 in
/-- `R38-P1-1` End-to-End Stack-Aware Unbounded Refinement for `K2` fast (`stackBound = 0`). -/
theorem k2_fast_unbounded_stack_aware :
    memAbiRefinesUnboundedProgStackAware k2FastBytes (k2FastProg 0) 8#64 0 (linearFuel 32 32) :=
  memAbiRefinesUnbounded_to_stackAware k2_fast_unbounded_refines rfl

set_option maxRecDepth 4096 in
/-- `R38-P1-1` End-to-End Stack-Aware Unbounded Refinement for `K3` baseline (`k3BaseBytes`,
uses `push %rbp; push %r14; push %rbx` / `pop %rbx; pop %r14; pop %rbp`, `stackBound = 24`). -/
theorem k3_base_unbounded_stack_aware :
    memAbiRefinesUnboundedProgStackAware k3BaseBytes (k3BaseProg 0) 16#64 24 (linearFuel 32 32) :=
  memAbiRefinesUnbounded_to_stackAware k3_base_unbounded_refines rfl

set_option maxRecDepth 4096 in
/-- `R38-P1-1` End-to-End Stack-Aware Unbounded Refinement for `K3` fast (`stackBound = 0`). -/
theorem k3_fast_unbounded_stack_aware :
    memAbiRefinesUnboundedProgStackAware k3FastBytes (k3FastProg 0) 16#64 0 (linearFuel 32 32) :=
  memAbiRefinesUnbounded_to_stackAware k3_fast_unbounded_refines rfl

/-- `R38-P1-1` Negative Soundness Theorem (pure kernel, 0 `bv_decide`):
`k1BaseBytes` executes `push %rbx` on `n = 1` (reaching `peakStack = 8 > 0`), and therefore
CANNOT satisfy `memAbiRefinesUnboundedProgStackAware` with `stackBound = 0` for ANY fuel function! -/
theorem neg_k1_base_unbounded_stack_bound_0_refuted :
    ∀ fuelFn : Nat → Nat,
      ¬ memAbiRefinesUnboundedProgStackAware k1BaseBytes (k1BaseProg 0) 8#64 0 fuelFn := by
  intro fuelFn h
  let init1 := concreteUnboundedWitness 1#64 emptyMem
  have hpre1 : unboundedPrecond init1 1#64 8#64 := by
    simp only [unboundedPrecond, init1, concreteUnboundedWitness, defaultMemAbiInit]
    exact ⟨trivial, by decide, trivial, by decide, by decide, by decide⟩
  have hnw : noWrapB (init1.rsp0 - BitVec.ofNat 64 0, BitVec.ofNat 64 (0 + 8)) = true := by decide
  have hd1 : rangesDisjointB (init1.rsp0 - BitVec.ofNat 64 0, BitVec.ofNat 64 (0 + 8)) (init1.rdi, 1#64) = true := by decide
  have hd2 : rangesDisjointB (init1.rsp0 - BitVec.ofNat 64 0, BitVec.ofNat 64 (0 + 8)) (init1.rsi, 8#64) = true := by decide
  rcases h init1 emptyMem 1#64 hpre1 hnw hd1 hd2 with ⟨post, peakStack, hexec, hpeak, _⟩
  have hex64 : (execX86MemAbiWithStack k1BaseBytes [(init1.rsi, 8#64)] 64 emptyMem init1).map Prod.snd = some 8 := by
    decide
  have hexec_eq : execX86MemAbiWithStack k1BaseBytes [(init1.rsi, 8#64)] (fuelFn 1) emptyMem init1 = some (post, peakStack) := hexec
  have hpeak8 : peakStack = 8 := by
    -- Fuel monotonicity on `execMemLoopWithPeakAux`: any two terminating fuels produce identical `(post, peakStack)`!
    have hdet : ∀ (f1 f2 : Nat) (prog : List DecodedMemInstr) (pc : Nat) (retAddr : BitVec 64)
        (st : MemState) (curPeak : Nat) (r1 r2 : MemAbiPostState × Nat),
        execMemLoopWithPeakAux f1 prog pc retAddr st curPeak = some r1 →
        execMemLoopWithPeakAux f2 prog pc retAddr st curPeak = some r2 →
        r1 = r2 := by
      intro f1
      induction f1 with
      | zero => intro _ _ _ _ _ _ _ _ h1 _; simp [execMemLoopWithPeakAux] at h1
      | succ f1 ih =>
          intro f2 prog pc retAddr st curPeak r1 r2 h1 h2
          cases f2 with
          | zero => simp [execMemLoopWithPeakAux] at h2
          | succ f2 =>
              unfold execMemLoopWithPeakAux at h1 h2
              cases hf : findInstr prog pc with
              | none => rw [hf] at h1; cases h1
              | some di =>
                  by_cases hret : di.instr = .ret
                  · rw [hf] at h1 h2; dsimp only at h1 h2
                    rw [hret] at h1 h2; rw [h1] at h2; exact Option.some.inj h2
                  · by_cases hjmp : ∃ target, di.instr = .jmp target
                    · rcases hjmp with ⟨target, hins⟩
                      rw [hf] at h1 h2; dsimp only at h1 h2; rw [hins] at h1 h2
                      exact ih f2 prog target retAddr st curPeak r1 r2 h1 h2
                    · by_cases hjcc : ∃ cc target, di.instr = .jcc cc target
                      · rcases hjcc with ⟨cc, target, hins⟩
                        rw [hf] at h1 h2; dsimp only at h1 h2; rw [hins] at h1 h2; dsimp only at h1 h2
                        cases hc : evalCond cc st.flags with
                        | none => rw [hc] at h1; cases h1
                        | some b =>
                            rw [hc] at h1 h2
                            cases b
                            · exact ih f2 prog di.nextPc retAddr st curPeak r1 r2 (by simpa using h1) (by simpa using h2)
                            · exact ih f2 prog target retAddr st curPeak r1 r2 (by simpa using h1) (by simpa using h2)
                      · have hnb : di.instr.isBranchOrRet = false := by
                          cases h : di.instr <;> try rfl
                          · exact absurd ⟨_, _, h⟩ hjcc
                          · exact absurd ⟨_, h⟩ hjmp
                          · exact absurd h hret
                        have h1' : (match execMemInstr st di.instr with
                            | none => none
                            | some st' => execMemLoopWithPeakAux f1 prog di.nextPc retAddr st' (Nat.max curPeak (curStackBytes st'))) = some r1 := by
                          rw [← execMemLoopWithPeakAux_of_other hf hnb]; exact h1
                        have h2' : (match execMemInstr st di.instr with
                            | none => none
                            | some st' => execMemLoopWithPeakAux f2 prog di.nextPc retAddr st' (Nat.max curPeak (curStackBytes st'))) = some r2 := by
                          rw [← execMemLoopWithPeakAux_of_other hf hnb]; exact h2
                        cases hex : execMemInstr st di.instr with
                        | none => rw [hex] at h1'; cases h1'
                        | some st' =>
                            rw [hex] at h1' h2'
                            exact ih f2 prog di.nextPc retAddr st' (Nat.max curPeak (curStackBytes st')) r1 r2 h1' h2'
    unfold execX86MemAbiWithStack at hexec_eq hex64
    cases hdec : decodeProgram k1BaseBytes with
    | none => rw [hdec] at hexec_eq; cases hexec_eq
    | some prog =>
        rw [hdec] at hexec_eq hex64
        simp only [execDecodedMemAbiWithStack, execMemLoopWithPeak] at hexec_eq hex64
        cases h64 : execMemLoopWithPeakAux 64 prog 0 init1.retAddr
            (initMemStateFromAbiWithStack [(init1.rsi, 8#64)] emptyMem init1)
            (curStackBytes (initMemStateFromAbiWithStack [(init1.rsi, 8#64)] emptyMem init1)) with
        | none => rw [h64] at hex64; cases hex64
        | some r64 =>
            rw [h64] at hex64
            simp only [Option.map_some, Option.some.injEq] at hex64
            have heqr := hdet (fuelFn 1) 64 prog 0 init1.retAddr
              (initMemStateFromAbiWithStack [(init1.rsi, 8#64)] emptyMem init1)
              (curStackBytes (initMemStateFromAbiWithStack [(init1.rsi, 8#64)] emptyMem init1))
              (post, peakStack) r64 hexec_eq h64
            have := congrArg Prod.snd heqr
            exact this.trans hex64
  omega

end X86_64LoopInv
