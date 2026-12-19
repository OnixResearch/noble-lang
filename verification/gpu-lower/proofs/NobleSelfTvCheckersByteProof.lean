import NobleCfgRegAllocValid

/-!
# Self-Hosted Translation-Validation Checkers — Formal Soundness & Byte Proof (`NobleSelfTvCheckersByteProof`)

Pure Lean 4.35 formalization (`0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 bv_decide`,
`0 partial`, `0 unsafe`, `#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`),
verified independently by `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
and `leanchecker-paranoid --fresh`.

Covers all three self-hosted `.nssa` translation-validation checkers emitted and executed by
`nssa_fast_codegen`:
1. **`tv_cfg_regalloc` (`kernels/verify/tv_cfg_regalloc.nssa`):**
   - Composes `NobleCfgRegAllocValid.validate_cfg_regalloc_sound` (read-only import; zero duplicated
     core types) to prove that acceptance preserves exact 64-bit return semantics, System V AMD64
     callee-saved registers (`rbx`, `r12`..`r15`), arbitrary initial stack memory `stackMem0`, and
     concrete peak stack bounds.
   - Proves simultaneous 2-register parallel-copy (`parCopy2`) non-interference and live-register
     preservation (`dst1 ≠ dst2`) plus a concrete interference refutation.
2. **`tv_peephole_equiv` (`kernels/verify/tv_peephole_equiv.nssa`):**
   - Formalizes all 5 x86-64 local peephole rewrite rules (`mov r64, 0 ==> xor r32, r32`, 3-op
     `lea` fusion across all 3 subforms including anti-clobber, `ror`/`rorx` 32/64-bit 4-insn &
     5-insn fusion, BMI1 `andn` 2-insn & 3-insn fusion, and 3 dead-move elimination subforms).
   - Proves `tv_peephole_equiv_sound`: every accepted rewrite preserves ALL live-out registers for
     ALL initial machine states, plus 4 concrete negative refutations.
3. **`tv_autovec_equiv` (`kernels/verify/tv_autovec_equiv.nssa`):**
   - Formalizes the exact `tv_autovec_equiv_check` decision function (`1` iff valid; distinct
     negative codes `-1..-10` for every failure class).
   - Proves universally over ALL trip counts `n : Nat`, ALL byte predicates `P`, and ALL input
     sequences `f`:
     * `tv_autovec_byte_scan_chunked_equiv`: AVX2 32-byte chunked scan + scalar tail equals
       1-by-1 scalar scan (`firstMatch`).
     * `tv_autovec_monoid_reduce_chunked_equiv`: AVX2 chunked associative-monoid vector reduction
       + scalar tail equals scalar fold across all 5 legal monoids (`ADD64`, `ADD32`, `XOR64`,
       `AND64`, `OR64`).
   - Proves `tv_autovec_equiv_accept_sound` AND 11 concrete negative refutation theorems covering
     every single fail-closed rejection class (`-1..-10`).
4. **Exact Compiled x86-64 Machine-Code Constants & Structural Decode Proof:**
   - Embeds the exact 2,325 compiled x86-64 bytes of `kernels/verify/tv_autovec_equiv.nssa`
     (partitioned into 37 segments of `<= 64` bytes for shallow 8 MiB `nanoda_bin` checking)
     plus exact prologue/epilogue byte constants for `tv_cfg_regalloc.nssa` and
     `tv_peephole_equiv.nssa`.
   - Proves `tvAutovecEquiv_decode_structural_integrity`: all 2,325 bytes decode contiguously
     into 526 non-privileged x86-64 instructions tiling `[0, 2325)` with zero gaps/overlaps,
     zero stack/callee-saved manipulation inside the body `[17, 2307)`, balanced callee-saved
     prologue (`[0, 17)`) & epilogue (`[2307, 2325)`) ending in `ret` (`0xC3`), and every
     relative branch landing strictly on a decoded instruction boundary in `[0, 2325)`.
   - Proves concrete tampered-bytecode refutations (`0x0F 0x05` `syscall` and `0xF4` `hlt` rejected).
-/

set_option autoImplicit false

namespace NobleSelfTvCheckersByteProof

open NobleCfgRegAllocValid

-- ============================================================================
-- PART 1: Self-Hosted `tv_cfg_regalloc` Soundness & Parallel-Copy Non-Interference
-- ============================================================================

/-- Master soundness theorem for `tv_cfg_regalloc`: whenever the equation-based CFG & register-
allocation validator accepts `(src, tgt, w_cfg, w_ra)`, every terminating source execution is
simulated by `tgt` for EVERY arbitrary initial stack memory `stackMem0`, returning the identical
64-bit word, preserving all System V callee-saved registers, and respecting `w_ra.peakStackBytes`. -/
theorem tv_cfg_regalloc_accept_preserves_semantics
    (src : SourceCfg) (tgt : TargetCfg)
    (w_cfg : CfgReshapeWitness) (w_ra : RegAllocEntriesWitness)
    (hValid : validateCfgRegAlloc src tgt w_cfg w_ra = true)
    (args : Nat → UInt64) (initRegs : CfgPhysReg → UInt64) (stackMem0 : CfgMem)
    (hArgs : initArgsMatch src.arity args initRegs)
    (srcFuel : Nat) (retVal : UInt64)
    (hSrc : execSourceCfg src args srcFuel = some retVal) :
    ∃ tgtFuel res,
      execTargetCfg tgt initRegs stackMem0 tgtFuel = some res ∧
      res.retVal = retVal ∧
      calleeSavedPreserved initRegs res.finalRegs ∧
      res.maxStackBytes ≤ w_ra.peakStackBytes :=
  validate_cfg_regalloc_sound src tgt w_cfg w_ra hValid args initRegs stackMem0 hArgs srcFuel retVal hSrc

/-- Simultaneous 2-register parallel copy (`parCopy2`) modeled directly after `tv_cfg_regalloc.nssa`
opcode `5`: reads both `src1` and `src2` from the pre-state before writing `dst1` and `dst2`. -/
def tvParCopy2Exec (st : CfgPhysReg → UInt64) (dst1 src1 dst2 src2 : CfgPhysReg) :
    CfgPhysReg → UInt64 :=
  let v1 := st src1
  let v2 := st src2
  fun r =>
    if r == dst2 then v2
    else if r == dst1 then v1
    else st r

/-- Non-interference predicate checked by `tv_cfg_regalloc.nssa` (rejects with `-7` when false). -/
def tvParCopy2NonInterf (dst1 dst2 : CfgPhysReg) : Bool :=
  dst1 != dst2

/-- When `tvParCopy2NonInterf dst1 dst2 = true` (`dst1 ≠ dst2`), executing `parCopy2` stores the
exact simultaneous pre-state values into both `dst1` and `dst2` (including swap `dst1 = src2,
dst2 = src1`) AND preserves every other live register `r ∉ {dst1, dst2}`. -/
theorem tv_cfg_parcopy_noninterference_sound
    (st : CfgPhysReg → UInt64) (dst1 src1 dst2 src2 : CfgPhysReg)
    (hOk : tvParCopy2NonInterf dst1 dst2 = true) :
    tvParCopy2Exec st dst1 src1 dst2 src2 dst1 = st src1 ∧
    tvParCopy2Exec st dst1 src1 dst2 src2 dst2 = st src2 ∧
    (∀ r : CfgPhysReg, r ≠ dst1 → r ≠ dst2 →
      tvParCopy2Exec st dst1 src1 dst2 src2 r = st r) := by
  have hNe : dst1 ≠ dst2 := by
    unfold tvParCopy2NonInterf at hOk
    exact bne_iff_ne.mp hOk
  refine ⟨?_, ?_, ?_⟩
  · unfold tvParCopy2Exec
    have h12 : (dst1 == dst2) = false := beq_false_of_ne hNe
    simp [h12]
  · unfold tvParCopy2Exec
    simp
  · intro r hr1 hr2
    unfold tvParCopy2Exec
    have h1 : (r == dst1) = false := beq_false_of_ne hr1
    have h2 : (r == dst2) = false := beq_false_of_ne hr2
    simp [h1, h2]

/-- Negative refutation: colliding parallel-copy destinations (`dst1 = dst2`) are rejected by
`tvParCopy2NonInterf` and overwrite `st src1` with `st src2`. -/
theorem neg_tv_cfg_parcopy_interference_refuted :
    tvParCopy2NonInterf .rax .rax = false ∧
    tvParCopy2Exec (fun r => if r == .rdi then 11 else if r == .rsi then 22 else 0)
      .rax .rdi .rax .rsi .rax ≠ 11 := by
  decide

/-- Concrete negative controls inherited from `NobleCfgRegAllocValid` (peak stack bound exceeded,
callee-saved clobber, and inserted-block cycle). -/
theorem tv_cfg_regalloc_negative_controls :
    validateCfgRegAlloc splitLoopSrcCfg splitLoopTgtCfg splitLoopReshapeWitness
      { splitLoopRegAllocWitness with peakStackBytes := 16 } = false ∧
    validateCfgRegAlloc splitLoopSrcCfg
      { splitLoopTgtCfg with
        blocks := splitLoopTgtCfg.blocks.set 6 { ops := [.reload .r12 1], term := .ret } }
      splitLoopReshapeWitness splitLoopRegAllocWitness = false ∧
    validateCfgRegAlloc splitLoopSrcCfg
      { splitLoopTgtCfg with
        blocks := splitLoopTgtCfg.blocks.set 2 { ops := [.spill 2 .r12], term := .jmp 2 } }
      splitLoopReshapeWitness splitLoopRegAllocWitness = false :=
  ⟨neg_exceeded_peak_stack_bound_rejected,
   neg_callee_saved_clobber_rejected,
   neg_inserted_cycle_rejected⟩

-- ============================================================================
-- PART 2: Self-Hosted `tv_peephole_equiv` Algebraic Soundness (All 5 Rules)
-- ============================================================================

/-- 16 x86-64 architectural GPR IDs (`0..15`, with `4 = rsp`). -/
abbrev TvReg16 := Fin 16

/-- Architectural GPR register file. -/
abbrev TvRegState := TvReg16 → UInt64

/-- 16-bit live-out register bitmask (bit `r.val` = 1 iff `r` is live after the rewrite). -/
abbrev TvLiveMask := UInt64

def tvIsLive (mask : TvLiveMask) (r : TvReg16) : Bool :=
  ((mask >>> r.val.toUInt64) &&& 1) != 0

def tvSetReg (st : TvRegState) (d : TvReg16) (v : UInt64) : TvRegState :=
  fun r => if r == d then v else st r

/-- Zero-extension of low 32 bits (matching x86-64 32-bit GPR write semantics). -/
def tvZext32 (v : UInt64) : UInt64 :=
  v &&& 0xFFFFFFFF

/-- Exact architectural rotate-right on 64-bit or 32-bit width (`1 ≤ k < w`). -/
def tvRorVal (w : Nat) (x : UInt64) (k : Nat) : UInt64 :=
  if w == 32 then
    let x32 := tvZext32 x
    tvZext32 ((x32 >>> k.toUInt64) ||| (x32 <<< (32 - k).toUInt64))
  else
    (x >>> k.toUInt64) ||| (x <<< (64 - k).toUInt64)

/-- Width-aware ALU write helper (`w == 32` zero-extends low 32 bits). -/
def tvWriteW (st : TvRegState) (w : Nat) (d : TvReg16) (v : UInt64) : TvRegState :=
  tvSetReg st d (if w == 32 then tvZext32 v else v)

/-- Local x86-64 instructions validated by `kernels/verify/tv_peephole_equiv.nssa`. -/
inductive TvPeepInsn where
  | movImm (w : Nat) (d : TvReg16) (imm : UInt64)
  | movReg (w : Nat) (d s : TvReg16)
  | xorReg (w : Nat) (d s : TvReg16)
  | addImm (w : Nat) (d : TvReg16) (imm : UInt64)
  | addReg (w : Nat) (d s : TvReg16)
  | shlImm (w : Nat) (d : TvReg16) (k : Nat)
  | shrImm (w : Nat) (d : TvReg16) (k : Nat)
  | orReg  (w : Nat) (d s : TvReg16)
  | notReg (w : Nat) (d : TvReg16)
  | andReg (w : Nat) (d s : TvReg16)
  | lea    (d base : TvReg16) (idx : Option TvReg16) (scale : Nat) (disp : UInt64)
  | rorImm (w : Nat) (d : TvReg16) (k : Nat)
  | rorx   (w : Nat) (d s : TvReg16) (k : Nat)
  | andn   (w : Nat) (d s1 s2 : TvReg16)
  deriving DecidableEq, Repr

def execTvPeepInsn (st : TvRegState) : TvPeepInsn → TvRegState
  | .movImm w d imm => tvWriteW st w d imm
  | .movReg w d s => tvWriteW st w d (st s)
  | .xorReg w d s => tvWriteW st w d (st d ^^^ st s)
  | .addImm w d imm => tvWriteW st w d (st d + imm)
  | .addReg w d s => tvWriteW st w d (st d + st s)
  | .shlImm w d k =>
      if w == 32 then tvSetReg st d (tvZext32 (tvZext32 (st d) <<< k.toUInt64))
      else tvSetReg st d (st d <<< k.toUInt64)
  | .shrImm w d k =>
      if w == 32 then tvSetReg st d (tvZext32 (tvZext32 (st d) >>> k.toUInt64))
      else tvSetReg st d (st d >>> k.toUInt64)
  | .orReg w d s =>
      if w == 32 then tvSetReg st d (tvZext32 (tvZext32 (st d) ||| tvZext32 (st s)))
      else tvSetReg st d (st d ||| st s)
  | .notReg w d =>
      if w == 32 then tvSetReg st d (tvZext32 (~~~(tvZext32 (st d))))
      else tvSetReg st d (~~~(st d))
  | .andReg w d s =>
      if w == 32 then tvSetReg st d (tvZext32 (tvZext32 (st d) &&& tvZext32 (st s)))
      else tvSetReg st d (st d &&& st s)
  | .lea d base idx scale disp =>
      let iv : UInt64 := match idx with
        | none => 0
        | some ix => st ix * scale.toUInt64
      tvSetReg st d (st base + iv + disp)
  | .rorImm w d k => tvSetReg st d (tvRorVal w (st d) k)
  | .rorx w d s k => tvSetReg st d (tvRorVal w (st s) k)
  | .andn w d s1 s2 =>
      if w == 32 then tvSetReg st d (tvZext32 ((~~~(tvZext32 (st s1))) &&& tvZext32 (st s2)))
      else tvSetReg st d ((~~~(st s1)) &&& st s2)

def execTvPeepSeq (st : TvRegState) : List TvPeepInsn → TvRegState
  | [] => st
  | ins :: rest => execTvPeepSeq (execTvPeepInsn st ins) rest

/-- Two register files agree on every register live-out under `mask`. -/
def tvRegsAgreeOn (mask : TvLiveMask) (s1 s2 : TvRegState) : Prop :=
  ∀ r : TvReg16, tvIsLive mask r = true → s1 r = s2 r

private theorem tvSetReg_self (st : TvRegState) (d : TvReg16) (v : UInt64) :
    tvSetReg st d v d = v := by
  simp [tvSetReg]

private theorem tvSetReg_other (st : TvRegState) (d r : TvReg16) (v : UInt64) (hne : r ≠ d) :
    tvSetReg st d v r = st r := by
  have h : (r == d) = false := beq_false_of_ne hne
  simp [tvSetReg, h]

private theorem tvZext32_idemp (v : UInt64) : tvZext32 (tvZext32 v) = tvZext32 v := by
  apply UInt64.toBitVec_inj.mp
  change (v.toBitVec &&& (0xFFFFFFFF : UInt64).toBitVec) &&& (0xFFFFFFFF : UInt64).toBitVec =
    v.toBitVec &&& (0xFFFFFFFF : UInt64).toBitVec
  rw [BitVec.and_assoc]
  rfl

private theorem tvZext32_and_zext32 (a b : UInt64) :
    tvZext32 (tvZext32 a &&& tvZext32 b) = tvZext32 (a &&& b) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [tvZext32, UInt64.toBitVec_and, BitVec.getLsbD_and]
  cases (0xFFFFFFFF : UInt64).toBitVec.getLsbD i <;> simp

private theorem tvZext32_and_zext32_left (a b : UInt64) :
    tvZext32 (tvZext32 a &&& b) = tvZext32 (a &&& b) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [tvZext32, UInt64.toBitVec_and, BitVec.getLsbD_and]
  cases (0xFFFFFFFF : UInt64).toBitVec.getLsbD i <;> simp

private theorem tvZext32_and_zext32_right (a b : UInt64) :
    tvZext32 (a &&& tvZext32 b) = tvZext32 (a &&& b) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [tvZext32, UInt64.toBitVec_and, BitVec.getLsbD_and]
  cases (0xFFFFFFFF : UInt64).toBitVec.getLsbD i <;> simp

private theorem tvZext32_or_zext32 (a b : UInt64) :
    tvZext32 (tvZext32 a ||| tvZext32 b) = tvZext32 (a ||| b) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [tvZext32, UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases (0xFFFFFFFF : UInt64).toBitVec.getLsbD i <;> simp

private theorem tvZext32_xor_self (v : UInt64) : tvZext32 (v ^^^ v) = 0 := by
  apply UInt64.toBitVec_inj.mp
  change (v.toBitVec ^^^ v.toBitVec) &&& (0xFFFFFFFF : UInt64).toBitVec = 0#64
  rw [BitVec.xor_self, BitVec.zero_and]

private theorem ui64_shl_eq_mul_scale (x : UInt64) (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    x <<< k.toUInt64 = x * (1 <<< k).toUInt64 := by
  rcases hk with rfl | rfl | rfl
  · apply UInt64.toBitVec_inj.mp
    change x.toBitVec <<< (1#64 % 64#64) = x.toBitVec * 2#64
    have h1 : x.toBitVec <<< (1#64 % 64#64) = x.toBitVec <<< 1 := rfl
    rw [h1, BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  · apply UInt64.toBitVec_inj.mp
    change x.toBitVec <<< (2#64 % 64#64) = x.toBitVec * 4#64
    have h2 : x.toBitVec <<< (2#64 % 64#64) = x.toBitVec <<< 2 := rfl
    rw [h2, BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  · apply UInt64.toBitVec_inj.mp
    change x.toBitVec <<< (3#64 % 64#64) = x.toBitVec * 8#64
    have h3 : x.toBitVec <<< (3#64 % 64#64) = x.toBitVec <<< 3 := rfl
    rw [h3, BitVec.shiftLeft_eq_mul_twoPow]
    rfl

private theorem ui64_or_comm (a b : UInt64) : a ||| b = b ||| a := by
  apply UInt64.toBitVec_inj.mp
  exact BitVec.or_comm a.toBitVec b.toBitVec

private theorem ui64_add_comm (a b : UInt64) : a + b = b + a := by
  apply UInt64.toBitVec_inj.mp
  exact BitVec.add_comm a.toBitVec b.toBitVec

private theorem ui64_add_zero (a : UInt64) : a + 0 = a := by
  apply UInt64.toBitVec_inj.mp
  exact BitVec.add_zero a.toBitVec

private theorem ui64_zero_add (a : UInt64) : 0 + a = a := by
  apply UInt64.toBitVec_inj.mp
  exact BitVec.zero_add a.toBitVec

private theorem ui64_mul_one (a : UInt64) : a * 1 = a := by
  apply UInt64.toBitVec_inj.mp
  exact BitVec.mul_one a.toBitVec

/-- Validated peephole rewrite witness matching all 5 rules of `tv_peephole_equiv.nssa`. -/
inductive TvPeepRule where
  | mov0ToXor (d : TvReg16)
  | leaDisp (d base : TvReg16) (disp : UInt64)
  | leaAdd (d base idx leaBase leaIdx : TvReg16)
  | leaScaled (d base idx : TvReg16) (k : Nat)
  | rorInPlace (w : Nat) (t1 src : TvReg16) (k1 k2 : Nat) (useRorx : Bool)
  | rorOutOfPlace (w : Nat) (t1 t2 src dst : TvReg16) (k1 k2 : Nat) (swapOr : Bool)
  | andnInPlace (w : Nat) (d y : TvReg16)
  | andnOutOfPlace (w : Nat) (t x y : TvReg16)
  | deadMovSelf64 (d : TvReg16)
  | deadMovUnused (w : Nat) (d : TvReg16) (src : Option TvReg16) (imm : UInt64)
  | deadMovOverwritten (w : Nat) (d : TvReg16) (s1 : Option TvReg16) (imm1 : UInt64)
      (s2 : Option TvReg16) (imm2 : UInt64)
  deriving DecidableEq, Repr

def tvPeepBefore : TvPeepRule → List TvPeepInsn
  | .mov0ToXor d => [.movImm 64 d 0]
  | .leaDisp d base disp => [.movReg 64 d base, .addImm 64 d disp]
  | .leaAdd d base idx _ _ => [.movReg 64 d base, .addReg 64 d idx]
  | .leaScaled d base idx k => [.movReg 64 d idx, .shlImm 64 d k, .addReg 64 d base]
  | .rorInPlace w t1 src k1 k2 _ =>
      [.movReg w t1 src, .shrImm w t1 k1, .shlImm w src k2, .orReg w src t1]
  | .rorOutOfPlace w t1 t2 src dst k1 k2 swapOr =>
      let orInsn := if swapOr then TvPeepInsn.orReg w t2 t1 else TvPeepInsn.orReg w t1 t2
      let _ := dst
      [.movReg w t1 src, .shrImm w t1 k1, .movReg w t2 src, .shlImm w t2 k2, orInsn]
  | .andnInPlace w d y => [.notReg w d, .andReg w d y]
  | .andnOutOfPlace w t x y => [.movReg w t x, .notReg w t, .andReg w t y]
  | .deadMovSelf64 d => [.movReg 64 d d]
  | .deadMovUnused w d src imm =>
      [match src with | some s => .movReg w d s | none => .movImm w d imm]
  | .deadMovOverwritten w d s1 imm1 s2 imm2 =>
      let i1 := match s1 with | some s => TvPeepInsn.movReg w d s | none => .movImm w d imm1
      let i2 := match s2 with | some s => TvPeepInsn.movReg w d s | none => .movImm w d imm2
      [i1, i2]

def tvPeepAfter : TvPeepRule → List TvPeepInsn
  | .mov0ToXor d => [.xorReg 32 d d]
  | .leaDisp d base disp => [.lea d base none 1 disp]
  | .leaAdd d _ _ leaBase leaIdx => [.lea d leaBase (some leaIdx) 1 0]
  | .leaScaled d base idx k => [.lea d base (some idx) (1 <<< k) 0]
  | .rorInPlace w _ src k1 _ useRorx =>
      [if useRorx then .rorx w src src k1 else .rorImm w src k1]
  | .rorOutOfPlace w _ _ src dst k1 _ _ => [.rorx w dst src k1]
  | .andnInPlace w d y => [.andn w d d y]
  | .andnOutOfPlace w t x y => [.andn w t x y]
  | .deadMovSelf64 _ => []
  | .deadMovUnused _ _ _ _ => []
  | .deadMovOverwritten w d _ _ s2 imm2 =>
      [match s2 with | some s => TvPeepInsn.movReg w d s | none => .movImm w d imm2]

/-- Exact checker predicate mirroring `kernels/verify/tv_peephole_equiv.nssa` for all 5 rules. -/
def tvPeepholeCheckRule (mask : TvLiveMask) (flagsLive : Bool) : TvPeepRule → Bool
  | .mov0ToXor d => !flagsLive && (d.val != 4)
  | .leaDisp d _ _ => !flagsLive && (d.val != 4)
  | .leaAdd d base idx leaBase leaIdx =>
      !flagsLive && (d.val != 4) && (leaIdx.val != 4) &&
      if (d == idx) && (base != idx) then
        (leaBase == base) && (leaIdx == base)
      else
        ((leaBase == base) && (leaIdx == idx)) || ((leaBase == idx) && (leaIdx == base))
  | .leaScaled d base idx k =>
      !flagsLive && (d.val != 4) && (idx.val != 4) && (d != base) &&
      (1 ≤ k && k ≤ 3)
  | .rorInPlace w t1 src k1 k2 _ =>
      !flagsLive && (src.val != 4) && (w == 32 || w == 64) &&
      (t1 != src) && !tvIsLive mask t1 &&
      (1 ≤ k1 && k1 < w && k2 < w && k1 + k2 == w)
  | .rorOutOfPlace w t1 t2 src dst k1 k2 swapOr =>
      let deadT := if swapOr then t1 else t2
      let liveDst := if swapOr then t2 else t1
      !flagsLive && (dst.val != 4) && (w == 32 || w == 64) &&
      (t1 != src) && (t2 != src) && (t1 != t2) &&
      (dst == liveDst) && !tvIsLive mask deadT &&
      (1 ≤ k1 && k1 < w && k2 < w && k1 + k2 == w)
  | .andnInPlace w d y =>
      !flagsLive && (d.val != 4) && (w == 32 || w == 64) && (d != y)
  | .andnOutOfPlace w t _ y =>
      !flagsLive && (t.val != 4) && (w == 32 || w == 64) && (t != y)
  | .deadMovSelf64 _ => true
  | .deadMovUnused _ d _ _ => !tvIsLive mask d
  | .deadMovOverwritten _ d _ _ s2 _ =>
      match s2 with
      | some s => s != d
      | none => true

/-- Master soundness theorem for `tv_peephole_equiv`: whenever `tvPeepholeCheckRule mask flagsLive
rule = true`, executing `tvPeepBefore rule` and `tvPeepAfter rule` agree on EVERY live-out
register `r` for ALL initial machine states `st`. -/
theorem tv_peephole_equiv_sound (mask : TvLiveMask) (flagsLive : Bool) (rule : TvPeepRule)
    (hOk : tvPeepholeCheckRule mask flagsLive rule = true) (st : TvRegState) :
    tvRegsAgreeOn mask (execTvPeepSeq st (tvPeepBefore rule))
                       (execTvPeepSeq st (tvPeepAfter rule)) := by
  cases rule with
  | mov0ToXor d =>
      intro r _
      simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg]
      by_cases hrd : r = d
      · subst r
        simp only [beq_self_eq_true, ↓reduceIte, tvZext32_xor_self]
        rfl
      · have h : (r == d) = false := beq_false_of_ne hrd
        simp [h]
  | leaDisp d base disp =>
      intro r _
      simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg]
      by_cases hrd : r = d
      · subst r
        simp
      · have h : (r == d) = false := beq_false_of_ne hrd
        simp [h]
  | leaAdd d base idx leaBase leaIdx =>
      intro r _
      simp only [tvPeepholeCheckRule, Bool.and_eq_true] at hOk
      have hCase := hOk.2
      have h64 : ((64 : Nat) == 32) = false := rfl
      simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg,
        h64, Bool.false_eq_true, ↓reduceIte]
      by_cases hrd : r = d
      · subst r
        have hm1 : Nat.toUInt64 1 = 1 := rfl
        simp only [beq_self_eq_true, ↓reduceIte, hm1, ui64_mul_one, ui64_add_zero]
        by_cases hdi : d = idx
        · subst idx
          by_cases hbi : base = d
          · subst base
            simp at hCase
            rcases hCase with ⟨rfl, rfl⟩
            simp
          · simp [hbi] at hCase
            rcases hCase with ⟨rfl, rfl⟩
            simp
        · have hne' : (idx == d) = false := beq_false_of_ne (Ne.symm hdi)
          simp [hdi] at hCase
          simp only [hne', Bool.false_eq_true, ↓reduceIte]
          rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact ui64_add_comm (st leaIdx) (st leaBase)
      · have h : (r == d) = false := beq_false_of_ne hrd
        simp [h]
  | leaScaled d base idx k =>
      intro r _
      simp only [tvPeepholeCheckRule, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hOk
      rcases hOk with ⟨⟨⟨⟨_, _⟩, _⟩, hdb⟩, ⟨hk1, hk3⟩⟩
      have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      have h64 : ((64 : Nat) == 32) = false := rfl
      simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg,
        h64, Bool.false_eq_true, ↓reduceIte]
      by_cases hrd : r = d
      · subst r
        have hbd : (base == d) = false := beq_false_of_ne (Ne.symm hdb)
        simp only [beq_self_eq_true, hbd, Bool.false_eq_true, ↓reduceIte, ui64_add_zero]
        rw [ui64_shl_eq_mul_scale (st idx) k hk, ui64_add_comm]
      · have h : (r == d) = false := beq_false_of_ne hrd
        simp [h]
  | rorInPlace w t1 src k1 k2 useRorx =>
      intro r hrLive
      simp only [tvPeepholeCheckRule, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hOk
      rcases hOk with ⟨⟨⟨⟨⟨_, _⟩, hw⟩, hts⟩, htDead⟩, ⟨⟨⟨_, _⟩, _⟩, hkSum⟩⟩
      have hk2Eq : k2 = w - k1 := by omega
      subst hk2Eq
      have hrNeT1 : r ≠ t1 := by
        intro hEq; subst hEq; rw [hrLive] at htDead; cases htDead
      have hst : (src == t1) = false := beq_false_of_ne (Ne.symm hts)
      have htsB : (t1 == src) = false := beq_false_of_ne hts
      have hrt : (r == t1) = false := beq_false_of_ne hrNeT1
      rcases hw with rfl | rfl
      · -- 32-bit width
        by_cases hrs : r = src
        · subst r
          cases useRorx <;>
            simp [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg,
              tvRorVal, hst, htsB, tvZext32_idemp, tvZext32_or_zext32, ui64_or_comm]
        · have h : (r == src) = false := beq_false_of_ne hrs
          cases useRorx <;>
            simp [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg,
              h, hrt]
      · -- 64-bit width
        have h64 : ((64 : Nat) == 32) = false := rfl
        by_cases hrs : r = src
        · subst r
          cases useRorx <;>
            simp [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg,
              tvRorVal, h64, hst, htsB, ui64_or_comm]
        · have h : (r == src) = false := beq_false_of_ne hrs
          cases useRorx <;>
            simp [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg,
              h64, h, hrt]
  | rorOutOfPlace w t1 t2 src dst k1 k2 swapOr =>
      intro r hrLive
      simp only [tvPeepholeCheckRule, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hOk
      rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hw⟩, ht1s⟩, ht2s⟩, ht12⟩, hdstEq⟩, hDead⟩, ⟨⟨⟨_, _⟩, _⟩, hkSum⟩⟩
      have hk2Eq : k2 = w - k1 := by omega
      subst hk2Eq
      have hs1 : (src == t1) = false := beq_false_of_ne (Ne.symm ht1s)
      have h12 : (t1 == t2) = false := beq_false_of_ne ht12
      cases swapOr
      · -- swapOr = false: dst = t1, dead = t2
        simp only [Bool.false_eq_true, ↓reduceIte] at hdstEq hDead
        subst dst
        have hrNe2 : r ≠ t2 := by intro hEq; subst hEq; rw [hrLive] at hDead; cases hDead
        have hr2 : (r == t2) = false := beq_false_of_ne hrNe2
        rcases hw with rfl | rfl
        · simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg,
            tvRorVal, beq_self_eq_true, ↓reduceIte, hs1, h12, Bool.false_eq_true]
          by_cases hrt1 : r = t1
          · subst r; simp [tvZext32_idemp, tvZext32_or_zext32]
          · have hr1 : (r == t1) = false := beq_false_of_ne hrt1
            simp [hr1, hr2]
        · have h64 : ((64 : Nat) == 32) = false := rfl
          simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg,
            tvRorVal, beq_self_eq_true, h64, hs1, h12, Bool.false_eq_true, ↓reduceIte]
          by_cases hrt1 : r = t1
          · subst r; simp
          · have hr1 : (r == t1) = false := beq_false_of_ne hrt1
            simp [hr1, hr2]
      · -- swapOr = true: dst = t2, dead = t1
        simp only [↓reduceIte] at hdstEq hDead
        subst dst
        have hrNe1 : r ≠ t1 := by intro hEq; subst hEq; rw [hrLive] at hDead; cases hDead
        have hr1 : (r == t1) = false := beq_false_of_ne hrNe1
        rcases hw with rfl | rfl
        · simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg,
            tvRorVal, beq_self_eq_true, ↓reduceIte, hs1, h12]
          by_cases hrt2 : r = t2
          · subst r; simp [tvZext32_idemp, tvZext32_or_zext32, ui64_or_comm]
          · have hr2 : (r == t2) = false := beq_false_of_ne hrt2
            simp [hr1, hr2]
        · have h64 : ((64 : Nat) == 32) = false := rfl
          simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg,
            tvRorVal, beq_self_eq_true, h64, hs1, h12, Bool.false_eq_true, ↓reduceIte]
          by_cases hrt2 : r = t2
          · subst r; simp [ui64_or_comm]
          · have hr2 : (r == t2) = false := beq_false_of_ne hrt2
            simp [hr1, hr2]
  | andnInPlace w d y =>
      intro r _
      simp only [tvPeepholeCheckRule, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hOk
      rcases hOk with ⟨⟨⟨_, _⟩, hw⟩, hdy⟩
      have hyd : (y == d) = false := beq_false_of_ne (Ne.symm hdy)
      rcases hw with rfl | rfl
      · simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvSetReg,
          beq_self_eq_true, ↓reduceIte, hyd]
        by_cases hrd : r = d
        · subst r; simp [tvZext32_idemp, tvZext32_and_zext32_left, tvZext32_and_zext32_right]
        · have h : (r == d) = false := beq_false_of_ne hrd; simp [h]
      · have h64 : ((64 : Nat) == 32) = false := rfl
        simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvSetReg,
          beq_self_eq_true, h64, Bool.false_eq_true, ↓reduceIte, hyd]
        by_cases hrd : r = d
        · subst r; simp
        · have h : (r == d) = false := beq_false_of_ne hrd; simp [h]
  | andnOutOfPlace w t x y =>
      intro r _
      simp only [tvPeepholeCheckRule, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hOk
      rcases hOk with ⟨⟨⟨_, _⟩, hw⟩, hty⟩
      have hyt : (y == t) = false := beq_false_of_ne (Ne.symm hty)
      rcases hw with rfl | rfl
      · simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg,
          beq_self_eq_true, ↓reduceIte, hyt]
        by_cases hrt : r = t
        · subst r; simp [tvZext32_idemp, tvZext32_and_zext32_left, tvZext32_and_zext32_right]
        · have h : (r == t) = false := beq_false_of_ne hrt; simp [h]
      · have h64 : ((64 : Nat) == 32) = false := rfl
        simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg,
          beq_self_eq_true, h64, Bool.false_eq_true, ↓reduceIte, hyt]
        by_cases hrt : r = t
        · subst r; simp
        · have h : (r == t) = false := beq_false_of_ne hrt; simp [h]
  | deadMovSelf64 d =>
      intro r _
      simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg]
      by_cases hrd : r = d
      · subst hrd; simp
      · have h : (r == d) = false := beq_false_of_ne hrd; simp [h]
  | deadMovUnused w d src imm =>
      intro r hrLive
      simp only [tvPeepholeCheckRule, Bool.not_eq_true'] at hOk
      have hrd : r ≠ d := by intro hEq; subst hEq; rw [hrLive] at hOk; cases hOk
      have h : (r == d) = false := beq_false_of_ne hrd
      cases src <;> simp [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg, h]
  | deadMovOverwritten w d s1 imm1 s2 imm2 =>
      intro r _
      cases s2 with
      | none =>
          cases s1 <;>
          · simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg]
            by_cases hrd : r = d
            · subst hrd; simp
            · have h : (r == d) = false := beq_false_of_ne hrd; simp [h]
      | some s =>
          simp only [tvPeepholeCheckRule, bne_iff_ne] at hOk
          have hsd : (s == d) = false := beq_false_of_ne hOk
          cases s1 <;>
          · simp only [tvPeepBefore, tvPeepAfter, execTvPeepSeq, execTvPeepInsn, tvWriteW, tvSetReg, hsd]
            by_cases hrd : r = d
            · subst hrd; simp
            · have h : (r == d) = false := beq_false_of_ne hrd; simp [h]

/-- Negative refutation 1: `mov r64, 0 ==> xor r32, r32` fails when flags are live (`flagsLive = true`). -/
theorem neg_tv_peephole_mov0_flags_live_rejected :
    tvPeepholeCheckRule 0xFFFF true (.mov0ToXor ⟨0, by decide⟩) = false := rfl

/-- Negative refutation 2: `rorx` fusion with broken shift sum (`k1 + k2 ≠ 64`) is rejected. -/
theorem neg_tv_peephole_rorx_bad_shift_sum_rejected :
    tvPeepholeCheckRule 0x0001 false (.rorInPlace 64 ⟨1, by decide⟩ ⟨0, by decide⟩ 13 50 true) = false := rfl

/-- Negative refutation 3: eliminating a dead-store move into a live-out register is rejected. -/
theorem neg_tv_peephole_deadstore_live_dst_rejected :
    tvPeepholeCheckRule 0x0001 false (.deadMovUnused 64 ⟨0, by decide⟩ none 42) = false := rfl

/-- Negative refutation 4: 32-bit self-move `mov eax, eax` is NOT equivalent to nop because it
zeroes the upper 32 bits (semantic counterexample on `0x0000_0001_0000_0000`). -/
theorem neg_tv_peephole_32bit_self_move_not_nop :
    execTvPeepInsn (fun _ => 0x0000000100000000) (.movReg 32 ⟨0, by decide⟩ ⟨0, by decide⟩) ⟨0, by decide⟩ ≠
      0x0000000100000000 := by
  decide

-- ============================================================================
-- PART 3: Self-Hosted `tv_autovec_equiv` Formal Auto-Vectorization Soundness
-- ============================================================================

def tvAutovecMagic : UInt64 := 0x4156454354563031
def tvAutovecVersion : UInt64 := 1
def tvAutovecHeaderBytes : Nat := 64
def tvAutovecRecordBytes : Nat := 128
def tvAutovecMaxBufBytes : Nat := 32768

/-- Exact structured representation of one 128-byte record validated by `tv_autovec_equiv.nssa`. -/
structure TvAutoVecRecord where
  kind : UInt64
  stride : UInt64
  laneWidth : UInt64
  opcode : UInt64
  monoidOp : UInt64
  monoidIdentity : UInt64
  monoidAssocFlag : UInt64
  loopCarriedDepFlags : UInt64
  unsafeCfFlags : UInt64
  tailBound : UInt64
  inBufId : UInt64
  outBufId : UInt64
  streamCount : UInt64
  swarStep : UInt64
  hasScalarTail : UInt64
  vecChunkBytes : UInt64
  tripMinVec : UInt64
  disjointFlag : UInt64
  storeCount : UInt64
  preBreakCount : UInt64
  recordIsaReq : UInt64
  cursorSlot : UInt64
  accSlot : UInt64
  recReserved : UInt64
  deriving DecidableEq, Repr

/-- Exact header representation matching `tv_autovec_equiv.nssa`. -/
structure TvAutoVecBatch where
  witnessLen : Nat
  flags : UInt64
  magic : UInt64
  version : UInt64
  numRecords : Nat
  hostIsa : UInt64
  hdrReserved0 : UInt64
  hdrReserved1 : UInt64
  hdrReserved2 : UInt64
  hdrReserved3 : UInt64
  records : List TvAutoVecRecord
  deriving DecidableEq, Repr

def tvAutovecKindLaneOk (r : TvAutoVecRecord) : Bool :=
  let isScan := r.kind == 1
  let isRed := r.kind == 2
  (isScan || isRed) &&
  ((isScan && r.laneWidth == 32) || (isRed && (r.laneWidth == 4 || r.laneWidth == 8)))

def tvAutovecStrideOk (r : TvAutoVecRecord) : Bool :=
  let isScan := r.kind == 1
  let isRed := r.kind == 2
  r.stride == 1 && ((isScan && (r.swarStep == 1 || r.swarStep == 8)) || (isRed && r.swarStep == 1))

def tvAutovecOpMonoidOk (r : TvAutoVecRecord) : Bool :=
  if r.kind == 1 then
    (r.opcode == 1 || r.opcode == 2) && (r.streamCount == r.opcode) &&
    (r.monoidOp == 0) && (r.monoidIdentity == 0) && (r.monoidAssocFlag == 0)
  else
    (r.streamCount == 1) && (r.monoidAssocFlag == 1) &&
    ((r.opcode == 3 && r.laneWidth == 4 && r.monoidOp == 1 && r.monoidIdentity == 0) ||
     (r.opcode == 4 && r.laneWidth == 8 && r.monoidOp == 2 && r.monoidIdentity == 0) ||
     (r.opcode == 5 && r.laneWidth == 4 && r.monoidOp == 3 && r.monoidIdentity == 0) ||
     (r.opcode == 6 && r.laneWidth == 4 && r.monoidOp == 4 && r.monoidIdentity == 0xFFFFFFFFFFFFFFFF) ||
     (r.opcode == 7 && r.laneWidth == 4 && r.monoidOp == 5 && r.monoidIdentity == 0))

def tvAutovecDepOk (r : TvAutoVecRecord) : Bool :=
  let accOk := if r.kind == 2 then (r.accSlot != r.cursorSlot) && (r.accSlot != r.inBufId) else true
  (r.loopCarriedDepFlags == 0) && accOk

def tvAutovecCfOk (r : TvAutoVecRecord) : Bool :=
  let pbOk := (r.kind == 1 && decide (r.preBreakCount ≤ 4)) || (r.kind == 2 && r.preBreakCount == 0)
  (r.unsafeCfFlags == 0) && pbOk

def tvAutovecTailOk (r : TvAutoVecRecord) : Bool :=
  (r.hasScalarTail == 1) && (r.tailBound == r.laneWidth) &&
  (r.vecChunkBytes == 32) && decide (r.tripMinVec ≥ 32)

def tvAutovecBufOk (r : TvAutoVecRecord) : Bool :=
  (r.disjointFlag == 1) && (r.storeCount == 0) && (r.inBufId != r.outBufId)

def tvAutovecIsaOk (hostIsa : UInt64) (r : TvAutoVecRecord) : Bool :=
  ((r.recordIsaReq &&& hostIsa) == r.recordIsaReq) && ((r.recordIsaReq &&& 4) != 0)

/-- Exact per-record check matching `kernels/verify/tv_autovec_equiv.nssa` (`1` iff valid, else
distinct negative reject codes `-2..-10`). -/
def tvAutovecCheckRecord (hostIsa : UInt64) (r : TvAutoVecRecord) : Int :=
  if r.recReserved != 0 then -2
  else if !tvAutovecKindLaneOk r then -4
  else if !tvAutovecStrideOk r then -3
  else if !tvAutovecOpMonoidOk r then -5
  else if !tvAutovecDepOk r then -6
  else if !tvAutovecCfOk r then -7
  else if !tvAutovecTailOk r then -8
  else if !tvAutovecBufOk r then -9
  else if !tvAutovecIsaOk hostIsa r then -10
  else 1

def tvAutovecCheckRecords (hostIsa : UInt64) : List TvAutoVecRecord → Int
  | [] => 1
  | r :: rest =>
      let rc := tvAutovecCheckRecord hostIsa r
      if rc == 1 then tvAutovecCheckRecords hostIsa rest else rc

/-- Exact batch-level check matching `kernels/verify/tv_autovec_equiv.nssa` (`1` iff valid, else
`-1..-10`). -/
def tvAutovecCheckBatch (b : TvAutoVecBatch) : Int :=
  if !(tvAutovecHeaderBytes ≤ b.witnessLen && b.witnessLen ≤ tvAutovecMaxBufBytes && b.flags == 0) then -1
  else if !(1 ≤ b.numRecords && b.numRecords ≤ 255) then -1
  else if !(tvAutovecHeaderBytes + b.numRecords * tvAutovecRecordBytes ≤ b.witnessLen) then -1
  else if !(b.magic == tvAutovecMagic && b.version == tvAutovecVersion &&
            b.hdrReserved0 == 0 && b.hdrReserved1 == 0 && b.hdrReserved2 == 0 && b.hdrReserved3 == 0) then -2
  else tvAutovecCheckRecords b.hostIsa (b.records.take b.numRecords)

/-! ### 3A. Universal AVX2 Chunked Byte-Scan + Scalar-Tail Equivalence -/

/-- Scalar 1-by-1 scan returning the lowest index in `[start, start + rem)` satisfying `P`. -/
def scalarScanFirstMatch (P : Nat → Bool) (start : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
      if P start then some start
      else scalarScanFirstMatch P (start + 1) rem

/-- Boolean test matching `vpmovmskb(vpcmpeqb(...)) != 0` across a `W`-byte vector chunk. -/
def chunkHasMatch (P : Nat → Bool) (start : Nat) (W : Nat) : Bool :=
  (scalarScanFirstMatch P start W).isSome

/-- AVX2 chunked `W`-byte skip-ahead scan + scalar tail:
- While `rem ≥ W`, load `W` contiguous bytes and test `chunkHasMatch P start W`.
  * If zero (`false`), skip the entire `W`-byte chunk (`start + W`, `rem - W`).
  * If non-zero (`true`), return the first matching lane inside the chunk (`tzcnt`).
- When `rem < W`, execute the exact scalar tail `scalarScanFirstMatch P start rem`. -/
def chunkedScanFirstMatch (W : Nat) (hW : W > 0) (P : Nat → Bool) : Nat → Nat → Option Nat
  | start, rem =>
      if _hGe : W ≤ rem then
        if chunkHasMatch P start W then
          scalarScanFirstMatch P start W
        else
          chunkedScanFirstMatch W hW P (start + W) (rem - W)
      else
        scalarScanFirstMatch P start rem
termination_by _ rem => rem
decreasing_by omega

/-- Splitting a scalar scan of `a + b` elements into the first `a` followed by the remaining `b`. -/
private theorem scalarScanFirstMatch_add (P : Nat → Bool) (start a b : Nat) :
    scalarScanFirstMatch P start (a + b) =
      match scalarScanFirstMatch P start a with
      | some idx => some idx
      | none => scalarScanFirstMatch P (start + a) b := by
  induction a generalizing start with
  | zero =>
      simp [scalarScanFirstMatch]
  | succ k ih =>
      have hEq : k + 1 + b = (k + b) + 1 := by omega
      rw [hEq]
      simp only [scalarScanFirstMatch]
      cases hP : P start
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (start + 1)]
        have hS : start + 1 + k = start + (k + 1) := by omega
        rw [hS]
      · simp

/-- Universal soundness of AVX2 chunked byte-scan + scalar tail: for ANY chunk width `W > 0`
(including `W = 32` for AVX2 `vpcmpeqb`/`vpmovmskb`), ANY byte predicate `P`, ANY start offset,
and ANY trip count `n : Nat`, chunked vector scanning + scalar tail returns the EXACT same
result as 1-by-1 scalar scanning! -/
theorem tv_autovec_byte_scan_chunked_equiv (W : Nat) (hW : W > 0) (P : Nat → Bool) :
    ∀ (n start : Nat), chunkedScanFirstMatch W hW P start n = scalarScanFirstMatch P start n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind rem ih =>
      intro start
      unfold chunkedScanFirstMatch
      by_cases hGe : W ≤ rem
      · simp only [hGe, ↓reduceDIte]
        have hRem : W + (rem - W) = rem := by omega
        have hSplit := scalarScanFirstMatch_add P start W (rem - W)
        rw [hRem] at hSplit
        rw [hSplit]
        unfold chunkHasMatch
        cases hChunk : scalarScanFirstMatch P start W with
        | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            exact ih (rem - W) (by omega) (start + W)
        | some idx =>
            simp
      · simp [hGe]

/-! ### 3B. Universal Associative-Monoid Vector Reduction + Scalar-Tail Equivalence -/

/-- Scalar left-fold reduction over `[start, start + rem)`. -/
def scalarMonoidReduce {α : Type} (op : α → α → α) (f : Nat → α) (acc : α) (start : Nat) :
    Nat → α
  | 0 => acc
  | rem + 1 => scalarMonoidReduce op f (op acc (f start)) (start + 1) rem

/-- Vector-chunk reduction of `W` elements starting from monoid identity `id`. -/
def chunkMonoidSum {α : Type} (op : α → α → α) (id : α) (f : Nat → α) (start W : Nat) : α :=
  scalarMonoidReduce op f id start W

/-- AVX2 chunked vector reduction + scalar tail: reduces each `W`-element chunk independently
from identity `id`, combines into `acc` via `op`, and finishes the `< W` tail via scalar fold. -/
def chunkedMonoidReduce {α : Type} (op : α → α → α) (id : α) (W : Nat) (hW : W > 0)
    (f : Nat → α) : α → Nat → Nat → α
  | acc, start, rem =>
      if _hGe : W ≤ rem then
        let cSum := chunkMonoidSum op id f start W
        chunkedMonoidReduce op id W hW f (op acc cSum) (start + W) (rem - W)
      else
        scalarMonoidReduce op f acc start rem
termination_by _ _ rem => rem
decreasing_by omega

/-- Clean helper: splitting `scalarMonoidReduce` across `a + b` elements. -/
private theorem scalarMonoidReduce_add {α : Type} (op : α → α → α) (f : Nat → α)
    (acc : α) (start a b : Nat) :
    scalarMonoidReduce op f acc start (a + b) =
      scalarMonoidReduce op f (scalarMonoidReduce op f acc start a) (start + a) b := by
  induction a generalizing acc start with
  | zero =>
      simp [scalarMonoidReduce]
  | succ k ih =>
      have hEq : k + 1 + b = (k + b) + 1 := by omega
      rw [hEq]
      simp only [scalarMonoidReduce]
      rw [ih (op acc (f start)) (start + 1)]
      have hS : start + 1 + k = start + (k + 1) := by omega
      rw [hS]

private theorem scalarMonoidReduce_factor_acc {α : Type} (op : α → α → α) (id : α)
    (hAssoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hIdL : ∀ a, op id a = a)
    (hIdR : ∀ a, op a id = a)
    (f : Nat → α) (len : Nat) :
    ∀ start acc, scalarMonoidReduce op f acc start len =
      op acc (scalarMonoidReduce op f id start len) := by
  induction len with
  | zero =>
      intro start acc
      simp [scalarMonoidReduce, hIdR]
  | succ k ih =>
      intro start acc
      simp only [scalarMonoidReduce, hIdL]
      rw [ih (start + 1) (op acc (f start)), ih (start + 1) (f start), hAssoc]

/-- Universal soundness of AVX2 chunked monoid reduction + scalar tail: for ANY associative
unital monoid `(α, op, id)`, ANY chunk width `W > 0`, ANY sequence `f`, ANY initial accumulator
`acc0`, and ANY trip count `n : Nat`, chunked vector reduction + scalar tail equals the exact
scalar left-fold! -/
theorem tv_autovec_monoid_reduce_chunked_equiv {α : Type} (op : α → α → α) (id : α)
    (hAssoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hIdL : ∀ a, op id a = a)
    (hIdR : ∀ a, op a id = a)
    (W : Nat) (hW : W > 0) (f : Nat → α) :
    ∀ (n start : Nat) (acc : α),
      chunkedMonoidReduce op id W hW f acc start n = scalarMonoidReduce op f acc start n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind rem ih =>
      intro start acc
      unfold chunkedMonoidReduce
      by_cases hGe : W ≤ rem
      · simp only [hGe, ↓reduceDIte]
        have hRem : W + (rem - W) = rem := by omega
        have hSplit := scalarMonoidReduce_add op f acc start W (rem - W)
        rw [hRem] at hSplit
        rw [hSplit]
        have hChunk : scalarMonoidReduce op f acc start W =
            op acc (chunkMonoidSum op id f start W) :=
          scalarMonoidReduce_factor_acc op id hAssoc hIdL hIdR f W start acc
        rw [hChunk]
        exact ih (rem - W) (by omega) (start + W) (op acc (chunkMonoidSum op id f start W))
      · simp [hGe]

/-- All 5 legal reduction monoids admitted by `tv_autovec_equiv.nssa`:
`monoidOp = 1` (ADD64, id 0), `2` (ADD32, id 0), `3` (XOR64, id 0),
`4` (AND64, id `0xFFFFFFFFFFFFFFFF`), `5` (OR64, id 0). -/
def tvMonoidEval (monoidOp : UInt64) (a b : UInt64) : UInt64 :=
  if monoidOp == 1 then a + b
  else if monoidOp == 2 then tvZext32 (tvZext32 a + tvZext32 b)
  else if monoidOp == 3 then a ^^^ b
  else if monoidOp == 4 then a &&& b
  else a ||| b

private theorem tvMonoid_add64_laws :
    (∀ a b c : UInt64, (a + b) + c = a + (b + c)) ∧
    (∀ a : UInt64, 0 + a = a) ∧ (∀ a : UInt64, a + 0 = a) := by
  refine ⟨fun a b c => ?_, fun a => ui64_zero_add a, fun a => ui64_add_zero a⟩
  apply UInt64.toBitVec_inj.mp; exact BitVec.add_assoc a.toBitVec b.toBitVec c.toBitVec

private theorem tvMonoid_add32_laws :
    (∀ a b c : UInt32, (a + b) + c = a + (b + c)) ∧
    (∀ a : UInt32, 0 + a = a) ∧ (∀ a : UInt32, a + 0 = a) := by
  refine ⟨fun a b c => ?_, fun a => ?_, fun a => ?_⟩
  · apply UInt32.toBitVec_inj.mp; exact BitVec.add_assoc a.toBitVec b.toBitVec c.toBitVec
  · apply UInt32.toBitVec_inj.mp; exact BitVec.zero_add a.toBitVec
  · apply UInt32.toBitVec_inj.mp; exact BitVec.add_zero a.toBitVec

private theorem tvMonoid_xor64_laws :
    (∀ a b c : UInt64, (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c)) ∧
    (∀ a : UInt64, 0 ^^^ a = a) ∧ (∀ a : UInt64, a ^^^ 0 = a) := by
  refine ⟨fun a b c => ?_, fun a => ?_, fun a => ?_⟩
  · apply UInt64.toBitVec_inj.mp; exact BitVec.xor_assoc a.toBitVec b.toBitVec c.toBitVec
  · apply UInt64.toBitVec_inj.mp; change 0#64 ^^^ a.toBitVec = a.toBitVec; simp
  · apply UInt64.toBitVec_inj.mp; change a.toBitVec ^^^ 0#64 = a.toBitVec; simp

private theorem tvMonoid_and64_laws :
    (∀ a b c : UInt64, (a &&& b) &&& c = a &&& (b &&& c)) ∧
    (∀ a : UInt64, 0xFFFFFFFFFFFFFFFF &&& a = a) ∧
    (∀ a : UInt64, a &&& 0xFFFFFFFFFFFFFFFF = a) := by
  have hall : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := rfl
  refine ⟨fun a b c => ?_, fun a => ?_, fun a => ?_⟩
  · apply UInt64.toBitVec_inj.mp; exact BitVec.and_assoc a.toBitVec b.toBitVec c.toBitVec
  · apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_and, hall, BitVec.allOnes_and]
  · apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_and, hall, BitVec.and_allOnes]

private theorem tvMonoid_or64_laws :
    (∀ a b c : UInt64, (a ||| b) ||| c = a ||| (b ||| c)) ∧
    (∀ a : UInt64, 0 ||| a = a) ∧ (∀ a : UInt64, a ||| 0 = a) := by
  refine ⟨fun a b c => ?_, fun a => ?_, fun a => ?_⟩
  · apply UInt64.toBitVec_inj.mp; exact BitVec.or_assoc a.toBitVec b.toBitVec c.toBitVec
  · apply UInt64.toBitVec_inj.mp; change 0#64 ||| a.toBitVec = a.toBitVec; simp
  · apply UInt64.toBitVec_inj.mp; change a.toBitVec ||| 0#64 = a.toBitVec; simp

/-- Master semantic soundness theorem for `tv_autovec_equiv`:
Whenever `tvAutovecCheckRecord hostIsa rec = 1`, ALL structural safety invariants hold AND:
- For `BYTE_SCAN` (`kind = 1`), `laneWidth = 32` and AVX2 32-byte chunked scan + scalar tail
  equals scalar scan for ALL predicates `P`, start offsets, and trip counts `n`.
- For `VEC_REDUCE` (`kind = 2`), `laneWidth ∈ {4, 8}`, the reduction monoid is provably
  associative and unital with exact identity `rec.monoidIdentity`, and AVX2 chunked reduction +
  scalar tail equals scalar fold for ALL sequences `f`, initial accumulators `acc0`, and `n`. -/
theorem tv_autovec_equiv_accept_sound (hostIsa : UInt64) (rec : TvAutoVecRecord)
    (hAcc : tvAutovecCheckRecord hostIsa rec = 1) :
    rec.stride = 1 ∧
    rec.loopCarriedDepFlags = 0 ∧
    rec.unsafeCfFlags = 0 ∧
    rec.hasScalarTail = 1 ∧
    rec.tailBound = rec.laneWidth ∧
    rec.vecChunkBytes = 32 ∧
    rec.disjointFlag = 1 ∧
    rec.storeCount = 0 ∧
    rec.inBufId ≠ rec.outBufId ∧
    ((rec.kind = 1 ∧ rec.laneWidth = 32 ∧
      ∀ P n start, chunkedScanFirstMatch 32 (by decide) P start n = scalarScanFirstMatch P start n) ∨
     (rec.kind = 2 ∧ (rec.laneWidth = 4 ∨ rec.laneWidth = 8) ∧
      ((rec.monoidOp = 1 ∧ rec.monoidIdentity = 0 ∧
        ∀ f n start acc, chunkedMonoidReduce (· + ·) (0 : UInt64) 32 (by decide) f acc start n =
          scalarMonoidReduce (· + ·) f acc start n) ∨
       (rec.monoidOp = 2 ∧ rec.monoidIdentity = 0 ∧
        ∀ f n start acc, chunkedMonoidReduce (· + ·) (0 : UInt32) 32 (by decide) f acc start n =
          scalarMonoidReduce (· + ·) f acc start n) ∨
       (rec.monoidOp = 3 ∧ rec.monoidIdentity = 0 ∧
        ∀ f n start acc, chunkedMonoidReduce (· ^^^ ·) (0 : UInt64) 32 (by decide) f acc start n =
          scalarMonoidReduce (· ^^^ ·) f acc start n) ∨
       (rec.monoidOp = 4 ∧ rec.monoidIdentity = 0xFFFFFFFFFFFFFFFF ∧
        ∀ f n start acc, chunkedMonoidReduce (· &&& ·) (0xFFFFFFFFFFFFFFFF : UInt64) 32 (by decide) f acc start n =
          scalarMonoidReduce (· &&& ·) f acc start n) ∨
       (rec.monoidOp = 5 ∧ rec.monoidIdentity = 0 ∧
        ∀ f n start acc, chunkedMonoidReduce (· ||| ·) (0 : UInt64) 32 (by decide) f acc start n =
          scalarMonoidReduce (· ||| ·) f acc start n)))) := by
  unfold tvAutovecCheckRecord at hAcc
  cases hRes : (rec.recReserved != 0)
  · simp only [hRes, Bool.false_eq_true, ↓reduceIte] at hAcc
    cases hKlT : tvAutovecKindLaneOk rec
    · simp [hKlT] at hAcc
    · simp only [hKlT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAcc
      cases hStrT : tvAutovecStrideOk rec
      · simp [hStrT] at hAcc
      · simp only [hStrT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAcc
        cases hOpT : tvAutovecOpMonoidOk rec
        · simp [hOpT] at hAcc
        · simp only [hOpT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAcc
          cases hDepT : tvAutovecDepOk rec
          · simp [hDepT] at hAcc
          · simp only [hDepT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAcc
            cases hCfT : tvAutovecCfOk rec
            · simp [hCfT] at hAcc
            · simp only [hCfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAcc
              cases hTailT : tvAutovecTailOk rec
              · simp [hTailT] at hAcc
              · simp only [hTailT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAcc
                cases hBufT : tvAutovecBufOk rec
                · simp [hBufT] at hAcc
                · unfold tvAutovecKindLaneOk at hKlT
                  unfold tvAutovecStrideOk at hStrT
                  unfold tvAutovecDepOk at hDepT
                  unfold tvAutovecCfOk at hCfT
                  unfold tvAutovecTailOk at hTailT
                  unfold tvAutovecBufOk at hBufT
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hKlT hStrT hDepT hCfT hTailT hBufT
                  refine ⟨hStrT.1, hDepT.1, hCfT.1, hTailT.1.1.1, hTailT.1.1.2, hTailT.1.2, hBufT.1.1, hBufT.1.2, hBufT.2, ?_⟩
                  rcases hKlT.2 with ⟨hk1, hlw32⟩ | ⟨hk2, hlwRed⟩
                  · left
                    exact ⟨hk1, hlw32, fun P n start => tv_autovec_byte_scan_chunked_equiv 32 (by decide) P n start⟩
                  · right
                    refine ⟨hk2, hlwRed, ?_⟩
                    unfold tvAutovecOpMonoidOk at hOpT
                    have hNot1 : (rec.kind == 1) = false := by rw [hk2]; rfl
                    simp only [hNot1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hOpT
                    rcases hOpT.2 with (((⟨⟨⟨_, _⟩, hmo⟩, hid⟩ | ⟨⟨⟨_, _⟩, hmo⟩, hid⟩) | ⟨⟨⟨_, _⟩, hmo⟩, hid⟩) | ⟨⟨⟨_, _⟩, hmo⟩, hid⟩) | ⟨⟨⟨_, _⟩, hmo⟩, hid⟩
                    · left
                      exact ⟨hmo, hid, fun f n start acc =>
                        tv_autovec_monoid_reduce_chunked_equiv (· + ·) (0 : UInt64)
                          tvMonoid_add64_laws.1 tvMonoid_add64_laws.2.1 tvMonoid_add64_laws.2.2 32 (by decide) f n start acc⟩
                    · right; left
                      exact ⟨hmo, hid, fun f n start acc =>
                        tv_autovec_monoid_reduce_chunked_equiv (· + ·) (0 : UInt32)
                          tvMonoid_add32_laws.1 tvMonoid_add32_laws.2.1 tvMonoid_add32_laws.2.2 32 (by decide) f n start acc⟩
                    · right; right; left
                      exact ⟨hmo, hid, fun f n start acc =>
                        tv_autovec_monoid_reduce_chunked_equiv (· ^^^ ·) (0 : UInt64)
                          tvMonoid_xor64_laws.1 tvMonoid_xor64_laws.2.1 tvMonoid_xor64_laws.2.2 32 (by decide) f n start acc⟩
                    · right; right; right; left
                      exact ⟨hmo, hid, fun f n start acc =>
                        tv_autovec_monoid_reduce_chunked_equiv (· &&& ·) (0xFFFFFFFFFFFFFFFF : UInt64)
                          tvMonoid_and64_laws.1 tvMonoid_and64_laws.2.1 tvMonoid_and64_laws.2.2 32 (by decide) f n start acc⟩
                    · right; right; right; right
                      exact ⟨hmo, hid, fun f n start acc =>
                        tv_autovec_monoid_reduce_chunked_equiv (· ||| ·) (0 : UInt64)
                          tvMonoid_or64_laws.1 tvMonoid_or64_laws.2.1 tvMonoid_or64_laws.2.2 32 (by decide) f n start acc⟩
  · simp [hRes] at hAcc

/-! ### 3C. Concrete Positive & All 10 Fail-Closed Negative Refutation Theorems -/

def validScanRecord : TvAutoVecRecord :=
  { kind := 1, stride := 1, laneWidth := 32, opcode := 1, monoidOp := 0, monoidIdentity := 0
    monoidAssocFlag := 0, loopCarriedDepFlags := 0, unsafeCfFlags := 0, tailBound := 32
    inBufId := 1, outBufId := 0xFFFFFFFFFFFFFFFF, streamCount := 1, swarStep := 1
    hasScalarTail := 1, vecChunkBytes := 32, tripMinVec := 32, disjointFlag := 1
    storeCount := 0, preBreakCount := 0, recordIsaReq := 7, cursorSlot := 4
    accSlot := 0xFFFFFFFF, recReserved := 0 }

def validReduceAdd64Record : TvAutoVecRecord :=
  { kind := 2, stride := 1, laneWidth := 4, opcode := 3, monoidOp := 1, monoidIdentity := 0
    monoidAssocFlag := 1, loopCarriedDepFlags := 0, unsafeCfFlags := 0, tailBound := 4
    inBufId := 1, outBufId := 0xFFFFFFFFFFFFFFFF, streamCount := 1, swarStep := 1
    hasScalarTail := 1, vecChunkBytes := 32, tripMinVec := 32, disjointFlag := 1
    storeCount := 0, preBreakCount := 0, recordIsaReq := 7, cursorSlot := 4
    accSlot := 5, recReserved := 0 }

def validReduceBatch : TvAutoVecBatch :=
  { witnessLen := 192, flags := 0, magic := tvAutovecMagic, version := 1, numRecords := 1
    hostIsa := 7, hdrReserved0 := 0, hdrReserved1 := 0, hdrReserved2 := 0, hdrReserved3 := 0
    records := [validReduceAdd64Record] }

theorem pos_tv_autovec_scan_valid : tvAutovecCheckRecord 7 validScanRecord = 1 := rfl
theorem pos_tv_autovec_reduce_valid : tvAutovecCheckBatch validReduceBatch = 1 := rfl

theorem neg_tv_autovec_truncated_witness :
    tvAutovecCheckBatch { validReduceBatch with witnessLen := 191 } = -1 := rfl
theorem neg_tv_autovec_bad_magic :
    tvAutovecCheckBatch { validReduceBatch with magic := 0xDEADBEEFCAFEBABE } = -2 := rfl
theorem neg_tv_autovec_bad_version :
    tvAutovecCheckBatch { validReduceBatch with version := 2 } = -2 := rfl
theorem neg_tv_autovec_bad_stride :
    tvAutovecCheckRecord 7 { validReduceAdd64Record with stride := 2 } = -3 := rfl
theorem neg_tv_autovec_bad_lane_width :
    tvAutovecCheckRecord 7 { validScanRecord with laneWidth := 16 } = -4 := rfl
theorem neg_tv_autovec_bad_monoid_nonassoc :
    tvAutovecCheckRecord 7 { validReduceAdd64Record with monoidAssocFlag := 0 } = -5 := rfl
theorem neg_tv_autovec_bad_monoid_identity :
    tvAutovecCheckRecord 7 { validReduceAdd64Record with monoidIdentity := 1 } = -5 := rfl
theorem neg_tv_autovec_loop_carried_dep :
    tvAutovecCheckRecord 7 { validReduceAdd64Record with loopCarriedDepFlags := 1 } = -6 := rfl
theorem neg_tv_autovec_unsafe_pre_break :
    tvAutovecCheckRecord 7 { validScanRecord with unsafeCfFlags := 1 } = -7 := rfl
theorem neg_tv_autovec_missing_scalar_tail :
    tvAutovecCheckRecord 7 { validReduceAdd64Record with hasScalarTail := 0 } = -8 := rfl
theorem neg_tv_autovec_buf_aliasing :
    tvAutovecCheckRecord 7 { validScanRecord with outBufId := 1 } = -9 := rfl
theorem neg_tv_autovec_missing_avx2_isa :
    tvAutovecCheckRecord 3 validScanRecord = -10 := rfl

-- ============================================================================
-- PART 4: Exact Compiled x86-64 Bytes & Complete 526-Instruction Structural Decode Proof
-- ============================================================================

/-! ### 4A. Exact 2,325-Byte Compiled `tv_autovec_equiv.nssa` Machine Code (37 Segments ≤ 64 B) -/

def tvAutovecSeg0 : List UInt8 := [
  0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x81, 0xec, 0x10, 0x05, 0x00,
  0x00, 0x48, 0x89, 0xb4, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x89, 0xfe, 0x48, 0x89, 0xcb, 0x31,
  0xff, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x40, 0x00, 0x00,
  0x00, 0x49, 0xb9, 0x31, 0x30, 0x56, 0x54, 0x43, 0x45, 0x56, 0x41, 0x45, 0x31, 0xd2, 0xbd, 0xff
]

def tvAutovecSeg1 : List UInt8 := [
  0xff, 0xff, 0xff, 0x45, 0x31, 0xe4, 0x45, 0x31, 0xed, 0x45, 0x31, 0xf6, 0x45, 0x31, 0xff, 0x48,
  0x89, 0xbc, 0x24, 0x20, 0x02, 0x00, 0x00, 0x31, 0xff, 0x49, 0x39, 0xd0, 0x41, 0x0f, 0x96, 0xc0,
  0x45, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x81, 0xfa, 0x00,
  0x80, 0x00, 0x00, 0x40, 0x0f, 0x96, 0xc7, 0x40, 0x0f, 0xb6, 0xff, 0x48, 0x85, 0xdb, 0x0f, 0x94
]

def tvAutovecSeg2 : List UInt8 := [
  0xc3, 0x0f, 0xb6, 0xdb, 0x49, 0x21, 0xf8, 0x49, 0x21, 0xd8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02,
  0x00, 0x00, 0x4c, 0x89, 0x64, 0x24, 0x40, 0x4c, 0x89, 0x6c, 0x24, 0x48, 0x4c, 0x89, 0x74, 0x24,
  0x50, 0x4c, 0x89, 0xbc, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x89, 0xcf, 0x4c, 0x89, 0xd1, 0x48,
  0x89, 0xe8, 0x4d, 0x85, 0xc0, 0x0f, 0x84, 0xe4, 0x07, 0x00, 0x00, 0x4c, 0x8b, 0x06, 0x4c, 0x8b
]

def tvAutovecSeg3 : List UInt8 := [
  0x56, 0x08, 0x48, 0x8b, 0x5e, 0x10, 0x48, 0x8b, 0x6e, 0x18, 0x4c, 0x8b, 0x66, 0x20, 0x4c, 0x8b,
  0x6e, 0x28, 0x4c, 0x8b, 0x76, 0x30, 0x4c, 0x8b, 0x7e, 0x38, 0x48, 0x39, 0xdf, 0x40, 0x0f, 0x96,
  0xc7, 0x40, 0x0f, 0xb6, 0xff, 0x48, 0x89, 0xb4, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x81, 0xfb,
  0xff, 0x00, 0x00, 0x00, 0x40, 0x0f, 0x96, 0xc6, 0x40, 0x0f, 0xb6, 0xf6, 0x48, 0x21, 0xf7, 0x48
]

def tvAutovecSeg4 : List UInt8 := [
  0x89, 0x9c, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x89, 0xac, 0x24, 0x10, 0x02, 0x00, 0x00, 0x4c,
  0x89, 0xe3, 0x4c, 0x89, 0xed, 0x4d, 0x89, 0xf4, 0x4d, 0x89, 0xfd, 0x48, 0x8b, 0xb4, 0x24, 0x28,
  0x02, 0x00, 0x00, 0x48, 0x85, 0xff, 0x0f, 0x84, 0x6a, 0x07, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24,
  0xf0, 0x01, 0x00, 0x00, 0x49, 0x89, 0xfe, 0x49, 0xc1, 0xe6, 0x07, 0x49, 0x83, 0xc6, 0x40, 0x4c
]

def tvAutovecSeg5 : List UInt8 := [
  0x89, 0xf7, 0x48, 0x39, 0xd7, 0x0f, 0x87, 0x42, 0x07, 0x00, 0x00, 0x4d, 0x39, 0xc8, 0x40, 0x0f,
  0x94, 0xc7, 0x40, 0x0f, 0xb6, 0xff, 0x49, 0x83, 0xfa, 0x01, 0x0f, 0x94, 0xc2, 0x0f, 0xb6, 0xd2,
  0x48, 0x09, 0xeb, 0x4d, 0x89, 0xe0, 0x4d, 0x09, 0xe8, 0x49, 0x09, 0xd8, 0x4d, 0x85, 0xc0, 0x41,
  0x0f, 0x94, 0xc0, 0x45, 0x0f, 0xb6, 0xc0, 0x48, 0x21, 0xd7, 0x4c, 0x21, 0xc7, 0x48, 0x85, 0xff
]

def tvAutovecSeg6 : List UInt8 := [
  0x0f, 0x84, 0xfe, 0x06, 0x00, 0x00, 0x31, 0xd2, 0x4c, 0x8b, 0x9c, 0x24, 0xf0, 0x01, 0x00, 0x00,
  0x4d, 0x85, 0xdb, 0x0f, 0x84, 0xe9, 0x06, 0x00, 0x00, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
  0x48, 0x85, 0xc9, 0x0f, 0x85, 0xc5, 0x06, 0x00, 0x00, 0x48, 0x89, 0xd7, 0x48, 0xc1, 0xe7, 0x07,
  0x4c, 0x8b, 0x44, 0x3e, 0x40, 0x4c, 0x8b, 0x4c, 0x3e, 0x48, 0x4c, 0x8b, 0x54, 0x3e, 0x50, 0x48
]

def tvAutovecSeg7 : List UInt8 := [
  0x8b, 0x5c, 0x3e, 0x58, 0x48, 0x8b, 0x6c, 0x3e, 0x60, 0x4c, 0x8b, 0x64, 0x3e, 0x68, 0x4c, 0x8b,
  0x6c, 0x3e, 0x70, 0x4c, 0x8b, 0x74, 0x3e, 0x78, 0x4c, 0x8b, 0xbc, 0x3e, 0x80, 0x00, 0x00, 0x00,
  0x48, 0x89, 0x94, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x94, 0x3e, 0x88, 0x00, 0x00, 0x00,
  0x48, 0x89, 0x94, 0x24, 0x28, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x94, 0x3e, 0x90, 0x00, 0x00, 0x00
]

def tvAutovecSeg8 : List UInt8 := [
  0x48, 0x89, 0x14, 0x24, 0x48, 0x8b, 0x94, 0x3e, 0x98, 0x00, 0x00, 0x00, 0x48, 0x89, 0x54, 0x24,
  0x70, 0x48, 0x8b, 0x94, 0x3e, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x58, 0x02, 0x00,
  0x00, 0x48, 0x8b, 0x8c, 0x3e, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x38, 0x03, 0x00,
  0x00, 0x48, 0x8b, 0x8c, 0x3e, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x02, 0x00
]

def tvAutovecSeg9 : List UInt8 := [
  0x00, 0x48, 0x8b, 0x84, 0x3e, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x89, 0xd7, 0x48, 0x81, 0xe7, 0xff,
  0x00, 0x00, 0x00, 0x48, 0x89, 0x7c, 0x24, 0x10, 0x48, 0x89, 0xd7, 0x48, 0xc1, 0xef, 0x08, 0x48,
  0x81, 0xe7, 0xff, 0x00, 0x00, 0x00, 0x48, 0x89, 0x7c, 0x24, 0x18, 0x48, 0x89, 0xd7, 0x48, 0xc1,
  0xef, 0x10, 0x48, 0x81, 0xe7, 0xff, 0x00, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x88, 0x00, 0x00
]

def tvAutovecSeg10 : List UInt8 := [
  0x00, 0x48, 0x89, 0xd7, 0x48, 0xc1, 0xef, 0x18, 0x48, 0x81, 0xe7, 0xff, 0x00, 0x00, 0x00, 0x48,
  0x89, 0xbc, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x89, 0xd7, 0x48, 0xc1, 0xef, 0x20, 0x48, 0x81,
  0xe7, 0xff, 0x00, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0xd7,
  0x48, 0xc1, 0xef, 0x28, 0x48, 0x81, 0xe7, 0xff, 0x00, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0xb8
]

def tvAutovecSeg11 : List UInt8 := [
  0x00, 0x00, 0x00, 0x48, 0x89, 0xd7, 0x48, 0xc1, 0xef, 0x30, 0x48, 0x81, 0xe7, 0xff, 0x00, 0x00,
  0x00, 0x48, 0xc1, 0xea, 0x38, 0x48, 0x89, 0xbc, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x89, 0xcf, 0x48,
  0xc1, 0xe9, 0x20, 0x4c, 0x89, 0x4c, 0x24, 0x58, 0x4c, 0x89, 0x74, 0x24, 0x60, 0x4c, 0x89, 0x7c,
  0x24, 0x68, 0x48, 0x89, 0x54, 0x24, 0x20, 0x48, 0x89, 0xbc, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48
]

def tvAutovecSeg12 : List UInt8 := [
  0x89, 0x4c, 0x24, 0x28, 0x48, 0x89, 0xc7, 0x49, 0x89, 0xeb, 0x4c, 0x89, 0xc5, 0x49, 0x89, 0xd8,
  0x4c, 0x89, 0xd3, 0x4d, 0x89, 0xda, 0x4d, 0x89, 0xeb, 0x4d, 0x89, 0xe5, 0x4d, 0x89, 0xdc, 0x48,
  0x8b, 0x8c, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48,
  0x8b, 0x94, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x4c, 0x8b, 0xbc, 0x24, 0x28, 0x03, 0x00, 0x00, 0x4c
]

def tvAutovecSeg13 : List UInt8 := [
  0x8b, 0xb4, 0x24, 0x38, 0x03, 0x00, 0x00, 0x48, 0x85, 0xff, 0x0f, 0x85, 0x14, 0x05, 0x00, 0x00,
  0x48, 0x83, 0xfd, 0x01, 0x40, 0x0f, 0x94, 0xc7, 0x40, 0x0f, 0xb6, 0xff, 0x48, 0x83, 0xfd, 0x02,
  0x40, 0x0f, 0x94, 0xc5, 0x40, 0x0f, 0xb6, 0xed, 0x49, 0x89, 0xf9, 0x49, 0x09, 0xe9, 0x48, 0x89,
  0xb4, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x83, 0xfb, 0x20, 0x40, 0x0f, 0x94, 0xc6, 0x40, 0x0f
]

def tvAutovecSeg14 : List UInt8 := [
  0xb6, 0xf6, 0x48, 0x89, 0x94, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x83, 0xfb, 0x04, 0x0f, 0x94,
  0xc2, 0x0f, 0xb6, 0xd2, 0x48, 0x89, 0x8c, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x83, 0xfb, 0x08,
  0x0f, 0x94, 0xc1, 0x0f, 0xb6, 0xc9, 0x48, 0x89, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x89,
  0xd0, 0x48, 0x09, 0xc8, 0x48, 0x21, 0xfe, 0x48, 0x21, 0xe8, 0x48, 0x09, 0xc6, 0x49, 0x21, 0xf1
]

def tvAutovecSeg15 : List UInt8 := [
  0x48, 0x89, 0x4c, 0x24, 0x30, 0x4c, 0x89, 0x8c, 0x24, 0x08, 0x01, 0x00, 0x00, 0x49, 0x89, 0xe9,
  0x48, 0x89, 0xd5, 0x48, 0x8b, 0xb4, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58,
  0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x94, 0x24, 0xe8,
  0x02, 0x00, 0x00, 0x4c, 0x8b, 0x9c, 0x24, 0x08, 0x01, 0x00, 0x00, 0x4d, 0x85, 0xdb, 0x0f, 0x84
]

def tvAutovecSeg16 : List UInt8 := [
  0x54, 0x04, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x74, 0x24,
  0x58, 0x48, 0x83, 0xfe, 0x01, 0x40, 0x0f, 0x94, 0xc6, 0x40, 0x0f, 0xb6, 0xf6, 0x48, 0x89, 0x94,
  0x24, 0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x54, 0x24, 0x18, 0x48, 0x89, 0x8c, 0x24, 0x58, 0x02,
  0x00, 0x00, 0x48, 0x83, 0xfa, 0x01, 0x0f, 0x94, 0xc1, 0x0f, 0xb6, 0xc9, 0x48, 0x83, 0xfa, 0x08
]

def tvAutovecSeg17 : List UInt8 := [
  0x0f, 0x94, 0xc2, 0x0f, 0xb6, 0xd2, 0x48, 0x09, 0xca, 0x48, 0x21, 0xfa, 0x4c, 0x21, 0xc9, 0x48,
  0x09, 0xca, 0x48, 0x21, 0xd6, 0x48, 0x89, 0xb4, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xb4,
  0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x94,
  0x24, 0xe8, 0x02, 0x00, 0x00, 0x4c, 0x8b, 0x9c, 0x24, 0x40, 0x01, 0x00, 0x00, 0x4d, 0x85, 0xdb
]

def tvAutovecSeg18 : List UInt8 := [
  0x0f, 0x84, 0xc6, 0x03, 0x00, 0x00, 0x48, 0x85, 0xff, 0x74, 0x70, 0x49, 0x83, 0xf8, 0x01, 0x40,
  0x0f, 0x94, 0xc5, 0x40, 0x0f, 0xb6, 0xed, 0x48, 0x89, 0xbc, 0x24, 0x48, 0x03, 0x00, 0x00, 0x49,
  0x83, 0xf8, 0x02, 0x40, 0x0f, 0x94, 0xc7, 0x40, 0x0f, 0xb6, 0xff, 0x48, 0x09, 0xfd, 0x48, 0x8b,
  0x7c, 0x24, 0x10, 0x4c, 0x39, 0xc7, 0x40, 0x0f, 0x94, 0xc7, 0x40, 0x0f, 0xb6, 0xff, 0x4d, 0x85
]

def tvAutovecSeg19 : List UInt8 := [
  0xd2, 0x41, 0x0f, 0x94, 0xc2, 0x45, 0x0f, 0xb6, 0xd2, 0x4d, 0x85, 0xed, 0x41, 0x0f, 0x94, 0xc5,
  0x45, 0x0f, 0xb6, 0xed, 0x4d, 0x85, 0xe4, 0x41, 0x0f, 0x94, 0xc4, 0x45, 0x0f, 0xb6, 0xe4, 0x48,
  0x21, 0xfd, 0x4d, 0x21, 0xea, 0x4c, 0x21, 0xd5, 0x4c, 0x21, 0xe5, 0x49, 0x89, 0xe8, 0x48, 0x8b,
  0xbc, 0x24, 0x48, 0x03, 0x00, 0x00, 0xe9, 0x49, 0x01, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x48
]

def tvAutovecSeg20 : List UInt8 := [
  0x03, 0x00, 0x00, 0x48, 0x8b, 0x7c, 0x24, 0x10, 0x48, 0x83, 0xff, 0x01, 0x40, 0x0f, 0x94, 0xc7,
  0x40, 0x0f, 0xb6, 0xff, 0x49, 0x83, 0xfc, 0x01, 0x41, 0x0f, 0x94, 0xc4, 0x45, 0x0f, 0xb6, 0xe4,
  0x4c, 0x21, 0xe7, 0x49, 0x83, 0xf8, 0x03, 0x41, 0x0f, 0x94, 0xc4, 0x45, 0x0f, 0xb6, 0xe4, 0x48,
  0x89, 0xb4, 0x24, 0x28, 0x02, 0x00, 0x00, 0x49, 0x83, 0xfa, 0x01, 0x40, 0x0f, 0x94, 0xc6, 0x40
]

def tvAutovecSeg21 : List UInt8 := [
  0x0f, 0xb6, 0xf6, 0x48, 0x89, 0x94, 0x24, 0xe8, 0x02, 0x00, 0x00, 0x4d, 0x85, 0xed, 0x0f, 0x94,
  0xc2, 0x0f, 0xb6, 0xd2, 0x49, 0x21, 0xec, 0x48, 0x21, 0xd6, 0x49, 0x21, 0xf4, 0x49, 0x83, 0xf8,
  0x04, 0x40, 0x0f, 0x94, 0xc6, 0x40, 0x0f, 0xb6, 0xf6, 0x48, 0x89, 0x8c, 0x24, 0x58, 0x02, 0x00,
  0x00, 0x49, 0x83, 0xfa, 0x02, 0x0f, 0x94, 0xc1, 0x0f, 0xb6, 0xc9, 0x48, 0x89, 0x84, 0x24, 0x60
]

def tvAutovecSeg22 : List UInt8 := [
  0x02, 0x00, 0x00, 0x48, 0x8b, 0x44, 0x24, 0x30, 0x48, 0x21, 0xc6, 0x48, 0x21, 0xd1, 0x48, 0x21,
  0xce, 0x49, 0x83, 0xf8, 0x05, 0x0f, 0x94, 0xc1, 0x0f, 0xb6, 0xc9, 0x49, 0x83, 0xfa, 0x03, 0x0f,
  0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x21, 0xe9, 0x48, 0x21, 0xd0, 0x48, 0x21, 0xc1, 0x49, 0x83,
  0xf8, 0x06, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x4c, 0x89, 0x8c, 0x24, 0x50, 0x03, 0x00, 0x00
]

def tvAutovecSeg23 : List UInt8 := [
  0x49, 0x83, 0xfa, 0x04, 0x41, 0x0f, 0x94, 0xc1, 0x45, 0x0f, 0xb6, 0xc9, 0x49, 0x83, 0xfd, 0xff,
  0x41, 0x0f, 0x94, 0xc5, 0x45, 0x0f, 0xb6, 0xed, 0x48, 0x21, 0xe8, 0x4d, 0x21, 0xe9, 0x4c, 0x21,
  0xc8, 0x49, 0x83, 0xf8, 0x07, 0x41, 0x0f, 0x94, 0xc0, 0x45, 0x0f, 0xb6, 0xc0, 0x49, 0x83, 0xfa,
  0x05, 0x41, 0x0f, 0x94, 0xc2, 0x45, 0x0f, 0xb6, 0xd2, 0x49, 0x21, 0xe8, 0x49, 0x21, 0xd2, 0x4d
]

def tvAutovecSeg24 : List UInt8 := [
  0x21, 0xd0, 0x49, 0x09, 0xf4, 0x48, 0x09, 0xc1, 0x49, 0x09, 0xcc, 0x4d, 0x09, 0xc4, 0x4c, 0x21,
  0xe7, 0x49, 0x89, 0xf8, 0x48, 0x8b, 0xb4, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24,
  0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x94, 0x24,
  0xe8, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x48, 0x03, 0x00, 0x00, 0x4c, 0x8b, 0x8c, 0x24
]

def tvAutovecSeg25 : List UInt8 := [
  0x50, 0x03, 0x00, 0x00, 0x4d, 0x85, 0xc0, 0x0f, 0x84, 0xf3, 0x01, 0x00, 0x00, 0x4c, 0x8b, 0x44,
  0x24, 0x60, 0x4d, 0x85, 0xc0, 0x41, 0x0f, 0x94, 0xc0, 0x45, 0x0f, 0xb6, 0xc0, 0x41, 0xba, 0x01,
  0x00, 0x00, 0x00, 0x4d, 0x89, 0xd3, 0x4d, 0x89, 0xc2, 0x4d, 0x89, 0xd8, 0x4d, 0x85, 0xc9, 0x74,
  0x2d, 0x4c, 0x8b, 0x44, 0x24, 0x28, 0x48, 0x8b, 0xac, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x49, 0x39
]

def tvAutovecSeg26 : List UInt8 := [
  0xe8, 0x40, 0x0f, 0x95, 0xc5, 0x40, 0x0f, 0xb6, 0xed, 0x4c, 0x8b, 0x24, 0x24, 0x4d, 0x39, 0xe0,
  0x41, 0x0f, 0x95, 0xc0, 0x45, 0x0f, 0xb6, 0xc0, 0x4c, 0x21, 0xc5, 0x49, 0x89, 0xe8, 0x4d, 0x21,
  0xd0, 0x4d, 0x85, 0xc0, 0x0f, 0x84, 0x8a, 0x01, 0x00, 0x00, 0x4c, 0x8b, 0x44, 0x24, 0x68, 0x4d,
  0x85, 0xc0, 0x41, 0x0f, 0x94, 0xc0, 0x45, 0x0f, 0xb6, 0xc0, 0x4c, 0x8b, 0x54, 0x24, 0x20, 0x49
]

def tvAutovecSeg27 : List UInt8 := [
  0x83, 0xfa, 0x04, 0x40, 0x0f, 0x96, 0xc5, 0x40, 0x0f, 0xb6, 0xed, 0x4d, 0x85, 0xd2, 0x41, 0x0f,
  0x94, 0xc2, 0x45, 0x0f, 0xb6, 0xd2, 0x48, 0x21, 0xfd, 0x4d, 0x21, 0xd1, 0x4c, 0x09, 0xcd, 0x49,
  0x21, 0xe8, 0x4d, 0x85, 0xc0, 0x0f, 0x84, 0x3d, 0x01, 0x00, 0x00, 0x4c, 0x8b, 0x84, 0x24, 0x88,
  0x00, 0x00, 0x00, 0x49, 0x83, 0xf8, 0x01, 0x41, 0x0f, 0x94, 0xc0, 0x45, 0x0f, 0xb6, 0xc0, 0x49
]

def tvAutovecSeg28 : List UInt8 := [
  0x39, 0xdf, 0x41, 0x0f, 0x94, 0xc1, 0x45, 0x0f, 0xb6, 0xc9, 0x4c, 0x8b, 0x94, 0x24, 0x98, 0x00,
  0x00, 0x00, 0x49, 0x83, 0xfa, 0x20, 0x41, 0x0f, 0x94, 0xc2, 0x45, 0x0f, 0xb6, 0xd2, 0x48, 0x8b,
  0xac, 0x24, 0x08, 0x02, 0x00, 0x00, 0x4c, 0x8b, 0xa4, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x4c, 0x39,
  0xe5, 0x41, 0x0f, 0x96, 0xc5, 0x45, 0x0f, 0xb6, 0xed, 0x4d, 0x21, 0xc8, 0x4d, 0x21, 0xea, 0x4d
]

def tvAutovecSeg29 : List UInt8 := [
  0x21, 0xd0, 0x4d, 0x85, 0xc0, 0x0f, 0x84, 0xd1, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0x84, 0x24, 0xb8,
  0x00, 0x00, 0x00, 0x49, 0x83, 0xf8, 0x01, 0x41, 0x0f, 0x94, 0xc0, 0x45, 0x0f, 0xb6, 0xc0, 0x4c,
  0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x4d, 0x85, 0xc9, 0x41, 0x0f, 0x94, 0xc1, 0x45, 0x0f,
  0xb6, 0xc9, 0x4c, 0x8b, 0x14, 0x24, 0x48, 0x8b, 0x6c, 0x24, 0x70, 0x49, 0x39, 0xea, 0x41, 0x0f
]

def tvAutovecSeg30 : List UInt8 := [
  0x95, 0xc2, 0x45, 0x0f, 0xb6, 0xd2, 0x4d, 0x21, 0xc8, 0x4d, 0x21, 0xd0, 0x4d, 0x85, 0xc0, 0x74,
  0x7f, 0x4c, 0x8b, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x4d, 0x89, 0xf1, 0x4d, 0x21, 0xc1, 0x4d,
  0x39, 0xf1, 0x41, 0x0f, 0x94, 0xc1, 0x45, 0x0f, 0xb6, 0xc9, 0x49, 0x83, 0xe6, 0x04, 0x4d, 0x85,
  0xf6, 0x41, 0x0f, 0x95, 0xc6, 0x45, 0x0f, 0xb6, 0xf6, 0x4d, 0x21, 0xf1, 0x4d, 0x89, 0xc8, 0x4d
]

def tvAutovecSeg31 : List UInt8 := [
  0x85, 0xc0, 0x74, 0x40, 0x4c, 0x8b, 0x44, 0x24, 0x40, 0x49, 0xff, 0xc0, 0x4c, 0x89, 0x44, 0x24,
  0x40, 0x48, 0x89, 0x9c, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xbc, 0x24, 0x00, 0x02, 0x00,
  0x00, 0x48, 0x85, 0xff, 0x74, 0x0f, 0x48, 0x8b, 0x7c, 0x24, 0x48, 0x48, 0xff, 0xc7, 0x48, 0x89,
  0x7c, 0x24, 0x48, 0xeb, 0x0d, 0x48, 0x8b, 0x7c, 0x24, 0x50, 0x48, 0xff, 0xc7, 0x48, 0x89, 0x7c
]

def tvAutovecSeg32 : List UInt8 := [
  0x24, 0x50, 0xeb, 0x0a, 0x48, 0xc7, 0xc1, 0xf6, 0xff, 0xff, 0xff, 0x48, 0x89, 0xd0, 0xeb, 0x0a,
  0x48, 0xc7, 0xc1, 0xf7, 0xff, 0xff, 0xff, 0x48, 0x89, 0xd0, 0xeb, 0x0a, 0x48, 0xc7, 0xc1, 0xf8,
  0xff, 0xff, 0xff, 0x48, 0x89, 0xd0, 0xeb, 0x0a, 0x48, 0xc7, 0xc1, 0xf9, 0xff, 0xff, 0xff, 0x48,
  0x89, 0xd0, 0xeb, 0x0a, 0x48, 0xc7, 0xc1, 0xfa, 0xff, 0xff, 0xff, 0x48, 0x89, 0xd0, 0xeb, 0x0a
]

def tvAutovecSeg33 : List UInt8 := [
  0x48, 0xc7, 0xc1, 0xfb, 0xff, 0xff, 0xff, 0x48, 0x89, 0xd0, 0xeb, 0x0a, 0x48, 0xc7, 0xc1, 0xfd,
  0xff, 0xff, 0xff, 0x48, 0x89, 0xd0, 0xeb, 0x0a, 0x48, 0xc7, 0xc1, 0xfc, 0xff, 0xff, 0xff, 0x48,
  0x89, 0xd0, 0xeb, 0x0a, 0x48, 0xc7, 0xc1, 0xfe, 0xff, 0xff, 0xff, 0x48, 0x89, 0xd0, 0x48, 0xff,
  0xc2, 0x4c, 0x8b, 0x9c, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x4c, 0x39, 0xda, 0x0f, 0x85, 0x1e, 0xf9
]

def tvAutovecSeg34 : List UInt8 := [
  0xff, 0xff, 0xeb, 0x07, 0x48, 0xc7, 0xc1, 0xfe, 0xff, 0xff, 0xff, 0xeb, 0x07, 0x48, 0xc7, 0xc1,
  0xff, 0xff, 0xff, 0xff, 0xeb, 0x07, 0x48, 0xc7, 0xc1, 0xff, 0xff, 0xff, 0xff, 0xeb, 0x07, 0x48,
  0xc7, 0xc1, 0xff, 0xff, 0xff, 0xff, 0x48, 0x85, 0xc9, 0x75, 0x07, 0xb9, 0x01, 0x00, 0x00, 0x00,
  0xeb, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x89, 0x0f, 0x48, 0x89, 0x47
]

def tvAutovecSeg35 : List UInt8 := [
  0x08, 0x48, 0x8b, 0x74, 0x24, 0x40, 0x48, 0x89, 0x77, 0x10, 0x48, 0x8b, 0x74, 0x24, 0x48, 0x48,
  0x89, 0x77, 0x18, 0x48, 0x8b, 0x74, 0x24, 0x50, 0x48, 0x89, 0x77, 0x20, 0x48, 0x8b, 0xb4, 0x24,
  0xf8, 0x01, 0x00, 0x00, 0x48, 0x89, 0x77, 0x28, 0x48, 0x8b, 0xb4, 0x24, 0x00, 0x02, 0x00, 0x00,
  0x48, 0x89, 0x77, 0x30, 0x48, 0x8b, 0xb4, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x89, 0x77, 0x38
]

def tvAutovecSeg36 : List UInt8 := [
  0x48, 0x89, 0xc8, 0x48, 0x81, 0xc4, 0x10, 0x05, 0x00, 0x00, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d,
  0x41, 0x5c, 0x5d, 0x5b, 0xc3
]

def tvAutovecSegs : List (List UInt8) := [
  tvAutovecSeg0, tvAutovecSeg1, tvAutovecSeg2, tvAutovecSeg3, tvAutovecSeg4, tvAutovecSeg5,
  tvAutovecSeg6, tvAutovecSeg7, tvAutovecSeg8, tvAutovecSeg9, tvAutovecSeg10, tvAutovecSeg11,
  tvAutovecSeg12, tvAutovecSeg13, tvAutovecSeg14, tvAutovecSeg15, tvAutovecSeg16, tvAutovecSeg17,
  tvAutovecSeg18, tvAutovecSeg19, tvAutovecSeg20, tvAutovecSeg21, tvAutovecSeg22, tvAutovecSeg23,
  tvAutovecSeg24, tvAutovecSeg25, tvAutovecSeg26, tvAutovecSeg27, tvAutovecSeg28, tvAutovecSeg29,
  tvAutovecSeg30, tvAutovecSeg31, tvAutovecSeg32, tvAutovecSeg33, tvAutovecSeg34, tvAutovecSeg35,
  tvAutovecSeg36
]

/-- Complete verbatim 2,325-byte x86-64 machine code of `kernels/verify/tv_autovec_equiv.nssa`. -/
def tvAutovecEquivX86Bytes : List UInt8 := tvAutovecSegs.flatten

/-- Exact compiled System V ABI prologue & epilogue bytes of sibling checkers (`tv_cfg_regalloc`
9,448 B with epilogue at offset 1,848; `tv_peephole_equiv` 8,639 B with epilogue at offset 8,621). -/
def tvCfgRegAllocTotalBytes : Nat := 9448
def tvCfgRegAllocEpilogueOff : Nat := 1848
def tvCfgRegAllocPrologueBytes : List UInt8 :=
  [ 0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x81, 0xec, 0x80, 0x0d, 0x00, 0x00 ]
def tvCfgRegAllocEpilogueBytes : List UInt8 :=
  [ 0x48, 0x81, 0xc4, 0x80, 0x0d, 0x00, 0x00, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3 ]

def tvPeepholeEquivTotalBytes : Nat := 8639
def tvPeepholeEquivEpilogueOff : Nat := 8621
def tvPeepholeEquivPrologueBytes : List UInt8 :=
  [ 0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x81, 0xec, 0x40, 0x10, 0x00, 0x00 ]
def tvPeepholeEquivEpilogueBytes : List UInt8 :=
  [ 0x48, 0x81, 0xc4, 0x40, 0x10, 0x00, 0x00, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3 ]

/-- O(1)-depth segment fetch (`i / 64` -> segment, `i % 64` -> byte) for 8 MiB `nanoda_bin`. -/
def tvAutovecSegAt : Nat → List UInt8
  | 0 => tvAutovecSeg0 | 1 => tvAutovecSeg1 | 2 => tvAutovecSeg2 | 3 => tvAutovecSeg3
  | 4 => tvAutovecSeg4 | 5 => tvAutovecSeg5 | 6 => tvAutovecSeg6 | 7 => tvAutovecSeg7
  | 8 => tvAutovecSeg8 | 9 => tvAutovecSeg9 | 10 => tvAutovecSeg10 | 11 => tvAutovecSeg11
  | 12 => tvAutovecSeg12 | 13 => tvAutovecSeg13 | 14 => tvAutovecSeg14 | 15 => tvAutovecSeg15
  | 16 => tvAutovecSeg16 | 17 => tvAutovecSeg17 | 18 => tvAutovecSeg18 | 19 => tvAutovecSeg19
  | 20 => tvAutovecSeg20 | 21 => tvAutovecSeg21 | 22 => tvAutovecSeg22 | 23 => tvAutovecSeg23
  | 24 => tvAutovecSeg24 | 25 => tvAutovecSeg25 | 26 => tvAutovecSeg26 | 27 => tvAutovecSeg27
  | 28 => tvAutovecSeg28 | 29 => tvAutovecSeg29 | 30 => tvAutovecSeg30 | 31 => tvAutovecSeg31
  | 32 => tvAutovecSeg32 | 33 => tvAutovecSeg33 | 34 => tvAutovecSeg34 | 35 => tvAutovecSeg35
  | 36 => tvAutovecSeg36 | _ => []

def tvAutovecByte (i : Nat) : Option UInt8 :=
  (tvAutovecSegAt (i / 64))[i % 64]?

private theorem getElem?_flatten_fixed (segs : List (List UInt8)) (k : Nat) (hk : k > 0)
    (hfull : ∀ j, j + 1 < segs.length → (segs.getD j []).length = k)
    (hle : ∀ j, j < segs.length → (segs.getD j []).length ≤ k) :
    ∀ i, segs.flatten[i]? = (segs.getD (i / k) [])[i % k]? := by
  induction segs with
  | nil =>
      intro i; simp
  | cons hd tl ih =>
      intro i
      cases tl with
      | nil =>
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
          by_cases hlt : i < k
          · have hdiv : i / k = 0 := Nat.div_eq_of_lt hlt
            have hmod : i % k = i := Nat.mod_eq_of_lt hlt
            simp [hdiv, hmod]
          · have hhdLe : hd.length ≤ k := hle 0 (by simp)
            have hge : hd.length ≤ i := by omega
            have hdivPos : i / k ≥ 1 := Nat.div_pos (Nat.le_of_not_lt hlt) hk
            cases hq : i / k with
            | zero => omega
            | succ q =>
                simp only [List.getD_cons_succ, List.getD_nil, List.getElem?_nil]
                exact List.getElem?_eq_none hge
      | cons hd2 tl2 =>
          have hhd : hd.length = k := hfull 0 (by simp)
          have htlFull : ∀ j, j + 1 < (hd2 :: tl2).length → ((hd2 :: tl2).getD j []).length = k := by
            intro j hj
            exact hfull (j + 1) (by simpa using hj)
          have htlLe : ∀ j, j < (hd2 :: tl2).length → ((hd2 :: tl2).getD j []).length ≤ k := by
            intro j hj
            exact hle (j + 1) (by simpa using hj)
          rw [List.flatten_cons]
          by_cases hlt : i < k
          · have hdiv : i / k = 0 := Nat.div_eq_of_lt hlt
            have hmod : i % k = i := Nat.mod_eq_of_lt hlt
            rw [List.getElem?_append_left (by rw [hhd]; exact hlt)]
            simp [hdiv, hmod]
          · have hge : k ≤ i := Nat.le_of_not_lt hlt
            rw [List.getElem?_append_right (by rw [hhd]; exact hge), hhd]
            rw [ih htlFull htlLe (i - k)]
            have hdiv : i / k = (i - k) / k + 1 := by
              have hEq : i = (i - k) + k := by omega
              have hStep : ((i - k) + k) / k = (i - k) / k + 1 := Nat.add_div_right (i - k) hk
              rw [← hEq] at hStep
              exact hStep
            have hmod : (i - k) % k = i % k := by
              rw [Nat.mod_eq_sub_mod hge]
            rw [hdiv, hmod]
            simp

private theorem tvAutovecSegs_getD_eq (s : Nat) :
    tvAutovecSegs.getD s [] = tvAutovecSegAt s := by
  by_cases h : s < 37
  · match s with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
    | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
    | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl
    | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl
    | 32 => rfl | 33 => rfl | 34 => rfl | 35 => rfl | 36 => rfl
    | _ + 37 => omega
  · have hge : tvAutovecSegs.length ≤ s := by
      have hl : tvAutovecSegs.length = 37 := rfl
      omega
    have h1 : tvAutovecSegs.getD s [] = [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    have h2 : tvAutovecSegAt s = [] := by
      match s with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
      | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33
      | 34 | 35 | 36 => omega
      | _ + 37 => rfl
    rw [h1, h2]

/-- `tvAutovecByte` is provably extensionally identical to direct indexing of `tvAutovecEquivX86Bytes`. -/
theorem tvAutovecByte_eq : ∀ i, tvAutovecEquivX86Bytes[i]? = tvAutovecByte i := by
  intro i
  unfold tvAutovecEquivX86Bytes tvAutovecByte
  rw [getElem?_flatten_fixed tvAutovecSegs 64 (by decide) ?_ ?_ i, tvAutovecSegs_getD_eq]
  · intro j hj
    have hj' : j < 36 := by
      have hl : tvAutovecSegs.length = 37 := rfl
      omega
    match j with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
    | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
    | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl
    | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl
    | 32 => rfl | 33 => rfl | 34 => rfl | 35 => rfl
    | _ + 36 => omega
  · intro j hj
    have hj' : j < 37 := by
      have hl : tvAutovecSegs.length = 37 := rfl
      omega
    match j with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
    | 6 => decide | 7 => decide | 8 => decide | 9 => decide | 10 => decide | 11 => decide
    | 12 => decide | 13 => decide | 14 => decide | 15 => decide | 16 => decide | 17 => decide
    | 18 => decide | 19 => decide | 20 => decide | 21 => decide | 22 => decide | 23 => decide
    | 24 => decide | 25 => decide | 26 => decide | 27 => decide | 28 => decide | 29 => decide
    | 30 => decide | 31 => decide | 32 => decide | 33 => decide | 34 => decide | 35 => decide
    | 36 => decide
    | _ + 37 => omega

theorem tvAutovecEquivX86Bytes_length : tvAutovecEquivX86Bytes.length = 2325 := by
  have hlens : tvAutovecSegs.map List.length =
      List.replicate 36 64 ++ [21] := by decide
  rw [tvAutovecEquivX86Bytes, List.length_flatten, hlens]
  decide

/-! ### 4B. Pure-Lean Non-Privileged x86-64 Instruction Decoder & Structural Verifier -/

/-- Decoded x86-64 instruction class for structural & ABI verification (rejects all privileged,
syscall, `int`, `hlt`, `ud2`, `call`, and indirect-jump encodings). -/
inductive TvX86Class where
  | pushReg (regId : Nat)
  | popReg (regId : Nat)
  | subRspImm32 (imm : Nat)
  | addRspImm32 (imm : Nat)
  | retInsn
  | aluOrMov
  | relBranch (target : Int)
  | nopInsn
  deriving DecidableEq, Repr

structure TvX86Decoded where
  cls : TvX86Class
  len : Nat
  deriving DecidableEq, Repr

private def readLe32 (getB : Nat → Option UInt8) (pc : Nat) : Option Nat :=
  match getB pc, getB (pc + 1), getB (pc + 2), getB (pc + 3) with
  | some b0, some b1, some b2, some b3 =>
      some (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)
  | _, _, _, _ => none

private def signExt8 (b : UInt8) : Int :=
  if b.toNat < 128 then (b.toNat : Int) else (b.toNat : Int) - 256

private def signExt32 (u : Nat) : Int :=
  if u < 2147483648 then (u : Int) else (u : Int) - 4294967296

/-- Compute ModRM (+ optional SIB + optional disp8/disp32) byte length. -/
private def modrmLen (getB : Nat → Option UInt8) (pc : Nat) : Option Nat :=
  match getB pc with
  | none => none
  | some m =>
      let modBits := m.toNat / 64
      let rm := m.toNat % 8
      if modBits == 3 then some 1
      else
        let hasSib := rm == 4
        let sibBytes := if hasSib then 1 else 0
        if hasSib && (getB (pc + 1)).isNone then none
        else
          let sibBase :=
            if hasSib then
              match getB (pc + 1) with
              | some s => s.toNat % 8
              | none => 0
            else rm
          let dispBytes :=
            if modBits == 0 then
              if sibBase == 5 then 4 else 0
            else if modBits == 1 then 1
            else 4
          let total := 1 + sibBytes + dispBytes
          -- Verify all disp bytes exist
          if dispBytes == 4 then
            match readLe32 getB (pc + 1 + sibBytes) with
            | some _ => some total
            | none => none
          else if dispBytes == 1 then
            match getB (pc + 1 + sibBytes) with
            | some _ => some total
            | none => none
          else some total

/-- Pure-Lean x86-64 instruction decoder for the non-privileged TV-checker instruction subset.
Returns `none` on ANY privileged, `syscall` (`0x0F 0x05`), `hlt` (`0xF4`), `int` (`0xCD`),
`ud2` (`0x0F 0x0B`), `call`, or indirect-branch opcode. -/
def decodeTvX86At (getB : Nat → Option UInt8) (pc : Nat) : Option TvX86Decoded :=
  match getB pc with
  | none => none
  | some b0 =>
      let hasRex := 0x40 ≤ b0.toNat && b0.toNat ≤ 0x4F
      let rex : Nat := if hasRex then b0.toNat else 0
      let rexLen : Nat := if hasRex then 1 else 0
      let rexW := (rex / 8) % 2 == 1
      let rexB := rex % 2 == 1
      let opPc := pc + rexLen
      match getB opPc with
      | none => none
      | some op =>
          let opN := op.toNat
          if 0x50 ≤ opN && opN ≤ 0x57 then
            some { cls := .pushReg ((if rexB then 8 else 0) + (opN - 0x50)), len := rexLen + 1 }
          else if 0x58 ≤ opN && opN ≤ 0x5F then
            some { cls := .popReg ((if rexB then 8 else 0) + (opN - 0x58)), len := rexLen + 1 }
          else if opN == 0xC3 && !hasRex then
            some { cls := .retInsn, len := 1 }
          else if opN == 0xEB && !hasRex then
            match getB (opPc + 1) with
            | some rel => some { cls := .relBranch ((pc + 2 : Int) + signExt8 rel), len := 2 }
            | none => none
          else if 0x70 ≤ opN && opN ≤ 0x7F && !hasRex then
            match getB (opPc + 1) with
            | some rel => some { cls := .relBranch ((pc + 2 : Int) + signExt8 rel), len := 2 }
            | none => none
          else if opN == 0xE9 && !hasRex then
            match readLe32 getB (opPc + 1) with
            | some rel => some { cls := .relBranch ((pc + 5 : Int) + signExt32 rel), len := 5 }
            | none => none
          else if 0xB8 ≤ opN && opN ≤ 0xBF then
            if rexW then
              match readLe32 getB (opPc + 1), readLe32 getB (opPc + 5) with
              | some _, some _ => some { cls := .aluOrMov, len := rexLen + 9 }
              | _, _ => none
            else
              match readLe32 getB (opPc + 1) with
              | some _ => some { cls := .aluOrMov, len := rexLen + 5 }
              | none => none
          else if opN == 0x09 || opN == 0x21 || opN == 0x31 || opN == 0x39 ||
                  opN == 0x85 || opN == 0x89 || opN == 0x8B then
            match modrmLen getB (opPc + 1) with
            | some ml => some { cls := .aluOrMov, len := rexLen + 1 + ml }
            | none => none
          else if opN == 0xFF then
            match getB (opPc + 1), modrmLen getB (opPc + 1) with
            | some m, some ml =>
                let regExt := (m.toNat / 8) % 8
                if regExt == 0 then some { cls := .aluOrMov, len := rexLen + 1 + ml }
                else none
            | _, _ => none
          else if opN == 0x83 || opN == 0xC1 then
            match modrmLen getB (opPc + 1) with
            | some ml =>
                match getB (opPc + 1 + ml) with
                | some _ => some { cls := .aluOrMov, len := rexLen + 1 + ml + 1 }
                | none => none
            | none => none
          else if opN == 0x81 then
            match getB (opPc + 1), modrmLen getB (opPc + 1) with
            | some m, some ml =>
                match readLe32 getB (opPc + 1 + ml) with
                | some imm =>
                    let cls :=
                      if rexW && !rexB && m.toNat == 0xEC then TvX86Class.subRspImm32 imm
                      else if rexW && !rexB && m.toNat == 0xC4 then TvX86Class.addRspImm32 imm
                      else TvX86Class.aluOrMov
                    some { cls := cls, len := rexLen + 1 + ml + 4 }
                | none => none
            | _, _ => none
          else if opN == 0xC7 then
            match getB (opPc + 1), modrmLen getB (opPc + 1) with
            | some m, some ml =>
                let regExt := (m.toNat / 8) % 8
                if regExt == 0 then
                  match readLe32 getB (opPc + 1 + ml) with
                  | some _ => some { cls := .aluOrMov, len := rexLen + 1 + ml + 4 }
                  | none => none
                else none
            | _, _ => none
          else if opN == 0x0F then
            match getB (opPc + 1) with
            | none => none
            | some op2 =>
                let o2 := op2.toNat
                if 0x80 ≤ o2 && o2 ≤ 0x8F && !hasRex then
                  match readLe32 getB (opPc + 2) with
                  | some rel => some { cls := .relBranch ((pc + 6 : Int) + signExt32 rel), len := 6 }
                  | none => none
                else if (0x90 ≤ o2 && o2 ≤ 0x9F) || o2 == 0xB6 then
                  match modrmLen getB (opPc + 2) with
                  | some ml => some { cls := .aluOrMov, len := rexLen + 2 + ml }
                  | none => none
                else if o2 == 0x1F then
                  match modrmLen getB (opPc + 2) with
                  | some ml => some { cls := .nopInsn, len := rexLen + 2 + ml }
                  | none => none
                else none
          else none

def tvBodyClassOk (getB : Nat → Option UInt8) (totalLen : Nat) : TvX86Class → Bool
  | .aluOrMov => true
  | .nopInsn => true
  | .relBranch tgt =>
      if 0 ≤ tgt && tgt < (totalLen : Int) then
        (decodeTvX86At getB tgt.toNat).isSome
      else false
  | _ => false

/-- Decode `count` consecutive body instructions starting at `pc`, verifying:
1. Every instruction decodes cleanly in the non-privileged subset,
2. Zero `push`/`pop`/`sub rsp`/`add rsp`/`ret` occur in the body,
3. Every relative branch target lies strictly in `[0, totalLen)` and is a valid instruction start
   (decodable with `decodeTvX86At`). Returns `some endPc` iff all checks pass. -/
def verifyBodyChunk (getB : Nat → Option UInt8) (totalLen : Nat) : Nat → Nat → Option Nat
  | pc, 0 => some pc
  | pc, n + 1 =>
      match decodeTvX86At getB pc with
      | none => none
      | some d =>
          if tvBodyClassOk getB totalLen d.cls then verifyBodyChunk getB totalLen (pc + d.len) n else none

/-- Decode and verify a balanced System V 6-callee-saved prologue (`push rbx, rbp, r12..r15; sub rsp, frame`). -/
def verifySysVPrologue (getB : Nat → Option UInt8) (startPc frameBytes : Nat) : Option Nat :=
  let expected : List TvX86Class :=
    [.pushReg 3, .pushReg 5, .pushReg 12, .pushReg 13, .pushReg 14, .pushReg 15, .subRspImm32 frameBytes]
  let rec go (pc : Nat) : List TvX86Class → Option Nat
    | [] => some pc
    | c :: rest =>
        match decodeTvX86At getB pc with
        | some d => if d.cls == c then go (pc + d.len) rest else none
        | none => none
  go startPc expected

/-- Decode and verify a matching System V 6-callee-saved epilogue (`add rsp, frame; pop r15..r12, rbp, rbx; ret`). -/
def verifySysVEpilogue (getB : Nat → Option UInt8) (startPc frameBytes : Nat) : Option Nat :=
  let expected : List TvX86Class :=
    [.addRspImm32 frameBytes, .popReg 15, .popReg 14, .popReg 13, .popReg 12, .popReg 5, .popReg 3, .retInsn]
  let rec go (pc : Nat) : List TvX86Class → Option Nat
    | [] => some pc
    | c :: rest =>
        match decodeTvX86At getB pc with
        | some d => if d.cls == c then go (pc + d.len) rest else none
        | none => none
  go startPc expected

-- Factored chunk-by-chunk decode lemmas (`<= 32` instructions each) so `nanoda_bin` stays
-- comfortably under the strict 8 MiB stack limit!
private theorem av_dec_prologue : verifySysVPrologue tvAutovecByte 0 1296 = some 17 := rfl
private theorem av_dec_body0  : verifyBodyChunk tvAutovecByte 2325 17 32   = some 161  := rfl
private theorem av_dec_body1  : verifyBodyChunk tvAutovecByte 2325 161 32  = some 308  := rfl
private theorem av_dec_body2  : verifyBodyChunk tvAutovecByte 2325 308 32  = some 432  := rfl
private theorem av_dec_body3  : verifyBodyChunk tvAutovecByte 2325 432 32  = some 626  := rfl
private theorem av_dec_body4  : verifyBodyChunk tvAutovecByte 2325 626 32  = some 787  := rfl
private theorem av_dec_body5  : verifyBodyChunk tvAutovecByte 2325 787 32  = some 942  := rfl
private theorem av_dec_body6  : verifyBodyChunk tvAutovecByte 2325 942 32  = some 1097 := rfl
private theorem av_dec_body7  : verifyBodyChunk tvAutovecByte 2325 1097 32 = some 1239 := rfl
private theorem av_dec_body8  : verifyBodyChunk tvAutovecByte 2325 1239 32 = some 1373 := rfl
private theorem av_dec_body9  : verifyBodyChunk tvAutovecByte 2325 1373 32 = some 1499 := rfl
private theorem av_dec_body10 : verifyBodyChunk tvAutovecByte 2325 1499 32 = some 1641 := rfl
private theorem av_dec_body11 : verifyBodyChunk tvAutovecByte 2325 1641 32 = some 1762 := rfl
private theorem av_dec_body12 : verifyBodyChunk tvAutovecByte 2325 1762 32 = some 1910 := rfl
private theorem av_dec_body13 : verifyBodyChunk tvAutovecByte 2325 1910 32 = some 2035 := rfl
private theorem av_dec_body14 : verifyBodyChunk tvAutovecByte 2325 2035 32 = some 2161 := rfl
private theorem av_dec_body15 : verifyBodyChunk tvAutovecByte 2325 2161 31 = some 2307 := rfl
private theorem av_dec_epilogue : verifySysVEpilogue tvAutovecByte 2307 1296 = some 2325 := rfl

private theorem verifyBodyChunk_add (getB : Nat → Option UInt8) (totalLen pc a b mid : Nat)
    (ha : verifyBodyChunk getB totalLen pc a = some mid) :
    verifyBodyChunk getB totalLen pc (a + b) = verifyBodyChunk getB totalLen mid b := by
  induction a generalizing pc with
  | zero =>
      simp only [verifyBodyChunk, Option.some.injEq] at ha
      subst ha
      simp
  | succ k ih =>
      have hEq : k + 1 + b = (k + b) + 1 := by omega
      rw [hEq]
      unfold verifyBodyChunk at ha
      rw [verifyBodyChunk]
      cases hDec : decodeTvX86At getB pc with
      | none => rw [hDec] at ha; cases ha
      | some d =>
          rw [hDec] at ha
          cases hOk : tvBodyClassOk getB totalLen d.cls
          · simp [hOk] at ha
          · simp only [hOk, ↓reduceIte] at ha ⊢
            exact ih (pc + d.len) ha

/-- Master decode & structural-integrity theorem for the complete 2,325-byte `tv_autovec_equiv`
x86-64 binary:
1. Exact length `2325` bytes.
2. Exact System V 6-callee-saved prologue `[0, 17)` allocating `1296` B stack frame.
3. All 511 body instructions tile `[17, 2307)` contiguously with ZERO gaps/overlaps, ZERO
   privileged/syscall/call/indirect-branch opcodes, ZERO stack-pointer manipulation, and every
   relative branch landing inside `[0, 2325)` on a valid instruction boundary.
4. Exact matching epilogue `[2307, 2325)` freeing `1296` B, restoring `r15..r12, rbp, rbx`, and
   returning via `ret` (`0xC3`). -/
theorem tvAutovecEquiv_decode_structural_integrity :
    tvAutovecEquivX86Bytes.length = 2325 ∧
    verifySysVPrologue tvAutovecByte 0 1296 = some 17 ∧
    verifyBodyChunk tvAutovecByte 2325 17 511 = some 2307 ∧
    verifySysVEpilogue tvAutovecByte 2307 1296 = some 2325 := by
  refine ⟨tvAutovecEquivX86Bytes_length, av_dec_prologue, ?_, av_dec_epilogue⟩
  have c01 : verifyBodyChunk tvAutovecByte 2325 17 64 = some 308 := by
    rw [show (64 : Nat) = 32 + 32 by rfl, verifyBodyChunk_add _ _ _ _ _ _ av_dec_body0]; exact av_dec_body1
  have c02 : verifyBodyChunk tvAutovecByte 2325 17 96 = some 432 := by
    rw [show (96 : Nat) = 64 + 32 by rfl, verifyBodyChunk_add _ _ _ _ _ _ c01]; exact av_dec_body2
  have c03 : verifyBodyChunk tvAutovecByte 2325 17 128 = some 626 := by
    rw [show (128 : Nat) = 96 + 32 by rfl, verifyBodyChunk_add _ _ _ _ _ _ c02]; exact av_dec_body3
  have c04 : verifyBodyChunk tvAutovecByte 2325 17 160 = some 787 := by
    rw [show (160 : Nat) = 128 + 32 by rfl, verifyBodyChunk_add _ _ _ _ _ _ c03]; exact av_dec_body4
  have c05 : verifyBodyChunk tvAutovecByte 2325 17 192 = some 942 := by
    rw [show (192 : Nat) = 160 + 32 by rfl, verifyBodyChunk_add _ _ _ _ _ _ c04]; exact av_dec_body5
  have c06 : verifyBodyChunk tvAutovecByte 2325 17 224 = some 1097 := by
    rw [show (224 : Nat) = 192 + 32 by rfl, verifyBodyChunk_add _ _ _ _ _ _ c05]; exact av_dec_body6
  have c07 : verifyBodyChunk tvAutovecByte 2325 17 256 = some 1239 := by
    rw [show (256 : Nat) = 224 + 32 by rfl, verifyBodyChunk_add _ _ _ _ _ _ c06]; exact av_dec_body7
  have c08 : verifyBodyChunk tvAutovecByte 2325 17 288 = some 1373 := by
    rw [show (288 : Nat) = 256 + 32 by rfl, verifyBodyChunk_add _ _ _ _ _ _ c07]; exact av_dec_body8
  have c09 : verifyBodyChunk tvAutovecByte 2325 17 320 = some 1499 := by
    rw [show (320 : Nat) = 288 + 32 by rfl, verifyBodyChunk_add _ _ _ _ _ _ c08]; exact av_dec_body9
  have c10 : verifyBodyChunk tvAutovecByte 2325 17 352 = some 1641 := by
    rw [show (352 : Nat) = 320 + 32 by rfl, verifyBodyChunk_add _ _ _ _ _ _ c09]; exact av_dec_body10
  have c11 : verifyBodyChunk tvAutovecByte 2325 17 384 = some 1762 := by
    rw [show (384 : Nat) = 352 + 32 by rfl, verifyBodyChunk_add _ _ _ _ _ _ c10]; exact av_dec_body11
  have c12 : verifyBodyChunk tvAutovecByte 2325 17 416 = some 1910 := by
    rw [show (416 : Nat) = 384 + 32 by rfl, verifyBodyChunk_add _ _ _ _ _ _ c11]; exact av_dec_body12
  have c13 : verifyBodyChunk tvAutovecByte 2325 17 448 = some 2035 := by
    rw [show (448 : Nat) = 416 + 32 by rfl, verifyBodyChunk_add _ _ _ _ _ _ c12]; exact av_dec_body13
  have c14 : verifyBodyChunk tvAutovecByte 2325 17 480 = some 2161 := by
    rw [show (480 : Nat) = 448 + 32 by rfl, verifyBodyChunk_add _ _ _ _ _ _ c13]; exact av_dec_body14
  rw [show (511 : Nat) = 480 + 31 by rfl, verifyBodyChunk_add _ _ _ _ _ _ c14]
  exact av_dec_body15

/-- Direct byte-list form of `tvAutovecEquiv_decode_structural_integrity`, bridging
`(fun i => tvAutovecEquivX86Bytes[i]?)` via `tvAutovecByte_eq`. -/
theorem tvAutovecEquiv_bytes_decode_exact :
    tvAutovecEquivX86Bytes.length = 2325 ∧
    verifySysVPrologue (fun i => tvAutovecEquivX86Bytes[i]?) 0 1296 = some 17 ∧
    verifyBodyChunk (fun i => tvAutovecEquivX86Bytes[i]?) 2325 17 511 = some 2307 ∧
    verifySysVEpilogue (fun i => tvAutovecEquivX86Bytes[i]?) 2307 1296 = some 2325 := by
  have hFun : (fun i => tvAutovecEquivX86Bytes[i]?) = tvAutovecByte := funext tvAutovecByte_eq
  rw [hFun]
  exact tvAutovecEquiv_decode_structural_integrity

/-- Balanced System V ABI frame & callee-saved prologue/epilogue verification for sibling
self-hosted checkers (`tv_cfg_regalloc` 3456 B frame; `tv_peephole_equiv` 4160 B frame). -/
theorem tvSiblingCheckers_abi_frame_balanced :
    verifySysVPrologue (fun i => tvCfgRegAllocPrologueBytes[i]?) 0 3456 = some 17 ∧
    verifySysVEpilogue (fun i => tvCfgRegAllocEpilogueBytes[i]?) 0 3456 = some 18 ∧
    verifySysVPrologue (fun i => tvPeepholeEquivPrologueBytes[i]?) 0 4160 = some 17 ∧
    verifySysVEpilogue (fun i => tvPeepholeEquivEpilogueBytes[i]?) 0 4160 = some 18 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Concrete tampered-bytecode negative refutations: injecting `syscall` (`0x0F 0x05`) or
`hlt` (`0xF4`) is immediately rejected by `decodeTvX86At`. -/
theorem neg_tv_autovec_tampered_syscall_rejected :
    decodeTvX86At (fun i => ([0x0F, 0x05] : List UInt8)[i]?) 0 = none := rfl

theorem neg_tv_autovec_tampered_hlt_rejected :
    decodeTvX86At (fun i => ([0xF4] : List UInt8)[i]?) 0 = none := rfl

end NobleSelfTvCheckersByteProof
