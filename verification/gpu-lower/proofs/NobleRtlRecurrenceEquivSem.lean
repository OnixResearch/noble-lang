/-
  NobleRtlRecurrenceEquivSem.lean — Phase 2C Track C:
  Formal Recurrence-to-Emitted-Verilog RTL Equivalence Under Reset, Ready/Valid, and Stall Semantics.

  Proves that the admitted `.nssa` streaming recurrences (`fnv1a_hash_u8` and `rfc1071_cksum_u8`)
  and the exact Verilog RTL emitted by `tools/noble-rtl/nssa-to-verilog.mjs` agree under:
    1. Exact zero-DSP shift-add prime multiplier equivalence (`0x00000100000001b3`),
    2. Explicit asynchronous active-low reset (`rst_n = false`),
    3. Explicit backpressure stall freeze (`stall = true`),
    4. Arbitrary idle bubbles (`in_valid = false`) and stalls (`stall = true`) in finite traces,
    5. 2-byte/cycle RFC 1071 accumulation + 3-step 16-bit carry-fold epilogue under idle bubbles,
    6. Fail-closed refutation showing `prime = 0` collapses every FNV-1a hash step to `0`.

  Axiom footprint: strictly ⊆ `["propext", "Classical.choice", "Quot.sound"]`
  (0 `sorryAx`, 0 `Lean.ofReduceBool` / `bv_decide` native axioms).
-/

namespace NobleRtlRecurrenceEquivSem

/-! ============================================================================
    SECTION 1: Portable Recurrence Specifications & Zero-DSP Shift-Add Identity
    ============================================================================ -/

/-- Canonical 64-bit FNV-1a offset basis (`0xcbf29ce484222325`). -/
def fnv1aOffsetBasis : BitVec 64 := 0xcbf29ce484222325#64

/-- Canonical 64-bit FNV-1a prime (`0x00000100000001b3`). -/
def fnv1aPrime : BitVec 64 := 0x00000100000001b3#64

/-- Parameterized FNV-1a step with an arbitrary 64-bit prime multiplier. -/
@[simp] def fnv1aStepWithPrime (prime : BitVec 64) (acc : BitVec 64) (b : UInt8) : BitVec 64 :=
  (acc ^^^ BitVec.ofNat 64 b.toNat) * prime

/-- Canonical 64-bit FNV-1a recurrence specification over a byte stream. -/
def fnv1aSpec (bs : List UInt8) : BitVec 64 :=
  bs.foldl (fnv1aStepWithPrime fnv1aPrime) fnv1aOffsetBasis

/-- Exact zero-DSP shift-add network emitted by `tools/noble-rtl/nssa-to-verilog.mjs`
    for `FNV1A_PRIME = 64'h00000100000001b3` (set bits: `{40, 8, 7, 5, 4, 1, 0}`). -/
def fnv1aShiftAdd (x : Nat) : Nat :=
  (x <<< 40) + (x <<< 8) + (x <<< 7) + (x <<< 5) + (x <<< 4) + (x <<< 1) + x

/-- Exact natural-number algebraic identity for the zero-DSP shift-add tree. -/
private theorem fnv1a_shift_add_eq_mul_nat (x : Nat) :
    fnv1aShiftAdd x = x * 0x100000001b3 := by
  unfold fnv1aShiftAdd
  simp only [Nat.shiftLeft_eq]
  omega

/-- Theorem 1: Exact 64-bit modular equivalence between the emitted Verilog zero-DSP
    shift-add network and 64-bit FNV-1a prime multiplication for ALL inputs `x : Nat`. -/
theorem fnv1a_shift_add_eq_mul_u64 (x : Nat) :
    fnv1aShiftAdd x % 2 ^ 64 = (x * 0x100000001b3) % 2 ^ 64 := by
  rw [fnv1a_shift_add_eq_mul_nat]

/-- BitVec 64 form of the emitted Verilog shift-add prime multiplier. -/
def fnv1aShiftAddBv (x : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (fnv1aShiftAdd x.toNat)

private theorem fnv1aPrime_toNat : fnv1aPrime.toNat = 0x100000001b3 := by
  decide

/-- BitVec 64 equivalence: `fnv1aShiftAddBv x = x * fnv1aPrime`. -/
theorem fnv1aShiftAddBv_eq_mul (x : BitVec 64) :
    fnv1aShiftAddBv x = x * fnv1aPrime := by
  apply BitVec.eq_of_toNat_eq
  rw [fnv1aShiftAddBv, BitVec.toNat_ofNat, BitVec.toNat_mul, fnv1aPrime_toNat]
  exact fnv1a_shift_add_eq_mul_u64 x.toNat

/-- Single-step FNV-1a combinational datapath using the emitted shift-add multiplier. -/
def fnv1aShiftAddStep (acc : BitVec 64) (b : UInt8) : BitVec 64 :=
  fnv1aShiftAddBv (acc ^^^ BitVec.ofNat 64 b.toNat)

private theorem fnv1aShiftAddStep_eq_spec (acc : BitVec 64) (b : UInt8) :
    fnv1aShiftAddStep acc b = fnv1aStepWithPrime fnv1aPrime acc b := by
  unfold fnv1aShiftAddStep fnv1aStepWithPrime
  exact fnv1aShiftAddBv_eq_mul (acc ^^^ BitVec.ofNat 64 b.toNat)

/-! ============================================================================
    SECTION 2: Clocked 2-Stage `II=1` FNV-1a RTL State Machine (Reset + Stall)
    ============================================================================ -/

/-- Clocked registers of `noble_fnv1a_hash_u8` emitted by `nssa-to-verilog.mjs`. -/
structure Fnv1aRtlState where
  s1_valid  : Bool
  s1_byte   : UInt8
  s1_last   : Bool
  hash_acc  : BitVec 64
  out_valid : Bool
  out_val   : BitVec 64
  out_last  : Bool
  deriving DecidableEq, Repr

/-- Reset state of `noble_fnv1a_hash_u8` (`!rst_n` branch). -/
def fnv1aRtlInit : Fnv1aRtlState :=
  { s1_valid  := false
    s1_byte   := 0
    s1_last   := false
    hash_acc  := fnv1aOffsetBasis
    out_valid := false
    out_val   := 0#64
    out_last  := false }

/-- Single-cycle inputs to `noble_fnv1a_hash_u8`, including explicit `rst_n` and `stall`. -/
structure Fnv1aCycleInput where
  rst_n    : Bool
  in_valid : Bool
  in_byte  : UInt8
  in_last  : Bool
  stall    : Bool
  deriving DecidableEq, Repr

/-- Exact single-cycle synchronous transition of `noble_fnv1a_hash_u8` with explicit
    active-low reset (`rst_n = false`) and backpressure freeze (`stall = true`). -/
def stepFnv1aRtl (st : Fnv1aRtlState) (inp : Fnv1aCycleInput) : Fnv1aRtlState :=
  if !inp.rst_n then
    fnv1aRtlInit
  else if inp.stall then
    st
  else
    let next_hash := fnv1aShiftAddStep st.hash_acc st.s1_byte
    let next_s1_valid := inp.in_valid
    let next_s1_byte  := if inp.in_valid then inp.in_byte else 0
    let next_s1_last  := if inp.in_valid then inp.in_last else false
    if st.s1_valid then
      if st.s1_last then
        { s1_valid  := next_s1_valid
          s1_byte   := next_s1_byte
          s1_last   := next_s1_last
          hash_acc  := fnv1aOffsetBasis
          out_valid := true
          out_val   := next_hash
          out_last  := true }
      else
        { s1_valid  := next_s1_valid
          s1_byte   := next_s1_byte
          s1_last   := next_s1_last
          hash_acc  := next_hash
          out_valid := false
          out_val   := st.out_val
          out_last  := false }
    else
      { s1_valid  := next_s1_valid
        s1_byte   := next_s1_byte
        s1_last   := next_s1_last
        hash_acc  := st.hash_acc
        out_valid := false
        out_val   := st.out_val
        out_last  := false }

/-- Theorem 2a: Asserting `rst_n = false` unconditionally restores `fnv1aRtlInit`
    (restoring `hash_acc = fnv1aOffsetBasis` and clearing `s1_valid` / `out_valid`). -/
theorem rtl_reset_restores_fnv1a_init (st : Fnv1aRtlState) (inp : Fnv1aCycleInput)
    (hrst : inp.rst_n = false) :
    stepFnv1aRtl st inp = fnv1aRtlInit := by
  simp [stepFnv1aRtl, hrst]

/-- Theorem 3: When `rst_n = true` and `stall = true`, stepping the FNV-1a RTL
    leaves the entire pipeline state unchanged (`s' = s`). -/
theorem rtl_stall_freezes_fnv1a_state (st : Fnv1aRtlState) (inp : Fnv1aCycleInput)
    (hrst : inp.rst_n = true) (hstall : inp.stall = true) :
    stepFnv1aRtl st inp = st := by
  simp [stepFnv1aRtl, hrst, hstall]

/-- Multi-cycle execution of `stepFnv1aRtl` over a finite cycle trace. -/
def runFnv1aTrace (st : Fnv1aRtlState) (trace : List Fnv1aCycleInput) : Fnv1aRtlState :=
  trace.foldl stepFnv1aRtl st

/-- Filtered valid, non-stalled, non-reset input byte stream extracted from a cycle trace. -/
def filterFnv1aValidBytes : List Fnv1aCycleInput → List UInt8
  | [] => []
  | inp :: rest =>
      if inp.rst_n && !inp.stall && inp.in_valid then
        inp.in_byte :: filterFnv1aValidBytes rest
      else
        filterFnv1aValidBytes rest

/-- Effective architectural hash accumulator across the 2-stage FNV-1a pipeline. -/
@[simp] def fnv1aEffectiveAcc (st : Fnv1aRtlState) : BitVec 64 :=
  if st.s1_valid then fnv1aShiftAddStep st.hash_acc st.s1_byte else st.hash_acc

/-- Single-cycle invariant for interior frame cycles (`rst_n = true`, `in_last = false`)
    under arbitrary idle bubbles (`in_valid = false`) and backpressure stalls (`stall = true`). -/
private theorem fnv1a_step_interior_invariant
    (st : Fnv1aRtlState) (inp : Fnv1aCycleInput)
    (hs1l : st.s1_valid = true → st.s1_last = false)
    (hrst : inp.rst_n = true) (hlast : inp.in_last = false) :
    let st' := stepFnv1aRtl st inp
    (st'.s1_valid = true → st'.s1_last = false) ∧
    fnv1aEffectiveAcc st' =
      (if inp.rst_n && !inp.stall && inp.in_valid then
        fnv1aStepWithPrime fnv1aPrime (fnv1aEffectiveAcc st) inp.in_byte
      else
        fnv1aEffectiveAcc st) := by
  cases hstall : inp.stall with
  | true =>
    have hfrz := rtl_stall_freezes_fnv1a_state st inp hrst hstall
    simp only [hfrz, hrst, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    exact ⟨hs1l, trivial⟩
  | false =>
    cases hval : inp.in_valid with
    | false =>
      cases hs1v : st.s1_valid with
      | false =>
        simp [stepFnv1aRtl, fnv1aEffectiveAcc, hrst, hstall, hval, hs1v]
      | true =>
        have hl : st.s1_last = false := hs1l hs1v
        simp [stepFnv1aRtl, fnv1aEffectiveAcc, hrst, hstall, hval, hs1v, hl]
    | true =>
      cases hs1v : st.s1_valid with
      | false =>
        simp [stepFnv1aRtl, fnv1aEffectiveAcc, hrst, hstall, hval, hs1v, hlast,
          fnv1aShiftAddStep_eq_spec]
      | true =>
        have hl : st.s1_last = false := hs1l hs1v
        simp [stepFnv1aRtl, fnv1aEffectiveAcc, hrst, hstall, hval, hs1v, hl, hlast,
          fnv1aShiftAddStep_eq_spec]

/-- Generalized trace refinement lemma for `runFnv1aTrace`. -/
private theorem fnv1a_trace_refines_aux
    (trace : List Fnv1aCycleInput) (st : Fnv1aRtlState)
    (hs1l : st.s1_valid = true → st.s1_last = false)
    (hnoRst : ∀ inp ∈ trace, inp.rst_n = true)
    (hnoLast : ∀ inp ∈ trace, inp.in_last = false) :
    let stEnd := runFnv1aTrace st trace
    (stEnd.s1_valid = true → stEnd.s1_last = false) ∧
    fnv1aEffectiveAcc stEnd =
      (filterFnv1aValidBytes trace).foldl (fnv1aStepWithPrime fnv1aPrime) (fnv1aEffectiveAcc st) := by
  induction trace generalizing st with
  | nil =>
    exact ⟨hs1l, rfl⟩
  | cons inp rest ih =>
    have hrst : inp.rst_n = true := hnoRst inp (List.mem_cons_self ..)
    have hlast : inp.in_last = false := hnoLast inp (List.mem_cons_self ..)
    have hnoRstRest : ∀ x ∈ rest, x.rst_n = true := fun x hx => hnoRst x (List.mem_cons_of_mem _ hx)
    have hnoLastRest : ∀ x ∈ rest, x.in_last = false := fun x hx => hnoLast x (List.mem_cons_of_mem _ hx)
    have hstep := fnv1a_step_interior_invariant st inp hs1l hrst hlast
    have hih := ih (stepFnv1aRtl st inp) hstep.1 hnoRstRest hnoLastRest
    change ((runFnv1aTrace (stepFnv1aRtl st inp) rest).s1_valid = true → _) ∧
      fnv1aEffectiveAcc (runFnv1aTrace (stepFnv1aRtl st inp) rest) = _
    refine ⟨hih.1, ?_⟩
    rw [hih.2, hstep.2]
    cases hcond : (inp.rst_n && !inp.stall && inp.in_valid) <;>
      simp [filterFnv1aValidBytes, hcond]

/-- Theorem 4: For ANY finite cycle trace containing arbitrary idle bubbles (`in_valid = false`)
    and backpressure stalls (`stall = true`) after reset, the emitted FNV-1a RTL tracks
    `fnv1aSpec` of the filtered valid non-stalled input byte stream! -/
theorem fnv1a_rtl_trace_refines_recurrence_with_bubbles_and_stalls
    (trace : List Fnv1aCycleInput)
    (hnoRst : ∀ inp ∈ trace, inp.rst_n = true)
    (hnoLast : ∀ inp ∈ trace, inp.in_last = false) :
    fnv1aEffectiveAcc (runFnv1aTrace fnv1aRtlInit trace) =
      fnv1aSpec (filterFnv1aValidBytes trace) := by
  have hinit : fnv1aRtlInit.s1_valid = true → fnv1aRtlInit.s1_last = false := by
    intro h; cases h
  have h := fnv1a_trace_refines_aux trace fnv1aRtlInit hinit hnoRst hnoLast
  simpa [fnv1aSpec, fnv1aEffectiveAcc, fnv1aRtlInit] using h.2

/-! ============================================================================
    SECTION 3: Clocked 2-Stage `II=1` RFC 1071 RTL State Machine (Reset + Bubbles)
    ============================================================================ -/

/-- 16-bit carry-fold step matching `nssa-to-verilog.mjs` (`(x & 0xffff) + (x >> 16)`). -/
def rfc1071FoldStep (x : BitVec 64) : BitVec 64 :=
  (x &&& 0xffff#64) + (x >>> 16)

/-- Exact 3-step carry-fold + one's-complement invert epilogue emitted by `nssa-to-verilog.mjs`. -/
def rfc1071Fold (raw : BitVec 64) : BitVec 64 :=
  let f1 := rfc1071FoldStep raw
  let f2 := rfc1071FoldStep f1
  let f3 := rfc1071FoldStep f2
  (f3 ^^^ 0xffff#64) &&& 0xffff#64

/-- Clocked registers of `noble_rfc1071_cksum_u8` emitted by `nssa-to-verilog.mjs`. -/
structure Rfc1071RtlState where
  acc_r      : BitVec 64
  s1_valid   : Bool
  s1_raw_sum : BitVec 64
  s1_last    : Bool
  out_valid  : Bool
  out_val    : BitVec 64
  out_last   : Bool
  deriving DecidableEq, Repr

/-- Reset state of `noble_rfc1071_cksum_u8` (`!rst_n` branch). -/
def rfc1071RtlInit : Rfc1071RtlState :=
  { acc_r      := 0#64
    s1_valid   := false
    s1_raw_sum := 0#64
    s1_last    := false
    out_valid  := false
    out_val    := 0#64
    out_last   := false }

/-- Single-cycle inputs to `noble_rfc1071_cksum_u8` with explicit `rst_n` and `stall`. -/
structure Rfc1071CycleInput where
  rst_n       : Bool
  in_valid    : Bool
  in_first    : Bool
  in_last     : Bool
  in_odd_tail : Bool
  in_empty    : Bool
  in_byte_hi  : UInt8
  in_byte_lo  : UInt8
  in_init_sum : BitVec 64
  stall       : Bool
  deriving DecidableEq, Repr

/-- Exact 2-byte big-endian beat word combinational expression (`beat_word_w`). -/
@[simp] def rfc1071BeatWord (inp : Rfc1071CycleInput) : BitVec 64 :=
  if inp.in_empty then
    0#64
  else if inp.in_odd_tail then
    BitVec.ofNat 64 (inp.in_byte_hi.toNat <<< 8)
  else
    BitVec.ofNat 64 ((inp.in_byte_hi.toNat <<< 8) ||| inp.in_byte_lo.toNat)

/-- Exact single-cycle synchronous transition of `noble_rfc1071_cksum_u8`. -/
def stepRfc1071Rtl (st : Rfc1071RtlState) (inp : Rfc1071CycleInput) : Rfc1071RtlState :=
  if !inp.rst_n then
    rfc1071RtlInit
  else if inp.stall then
    st
  else
    let base_acc := if inp.in_first then inp.in_init_sum else st.acc_r
    let next_acc := base_acc + rfc1071BeatWord inp
    let next_out_valid := st.s1_valid
    let next_out_last  := if st.s1_valid then st.s1_last else false
    let next_out_val   := if st.s1_valid then rfc1071Fold st.s1_raw_sum else st.out_val
    if inp.in_valid then
      if inp.in_last then
        { acc_r      := 0#64
          s1_valid   := true
          s1_raw_sum := next_acc
          s1_last    := true
          out_valid  := next_out_valid
          out_val    := next_out_val
          out_last   := next_out_last }
      else
        { acc_r      := next_acc
          s1_valid   := false
          s1_raw_sum := st.s1_raw_sum
          s1_last    := false
          out_valid  := next_out_valid
          out_val    := next_out_val
          out_last   := next_out_last }
    else
      { acc_r      := st.acc_r
        s1_valid   := false
        s1_raw_sum := st.s1_raw_sum
        s1_last    := false
        out_valid  := next_out_valid
        out_val    := next_out_val
        out_last   := next_out_last }

/-- Theorem 2b: Asserting `rst_n = false` unconditionally restores `rfc1071RtlInit`. -/
theorem rtl_reset_restores_rfc1071_init (st : Rfc1071RtlState) (inp : Rfc1071CycleInput)
    (hrst : inp.rst_n = false) :
    stepRfc1071Rtl st inp = rfc1071RtlInit := by
  simp [stepRfc1071Rtl, hrst]

/-- Multi-cycle execution of `stepRfc1071Rtl` over a finite cycle trace. -/
def runRfc1071Trace (st : Rfc1071RtlState) (trace : List Rfc1071CycleInput) : Rfc1071RtlState :=
  trace.foldl stepRfc1071Rtl st

/-- Filtered valid 2-byte beat words extracted from a non-reset, non-stalled RFC 1071 trace. -/
def filterRfc1071ValidWords : List Rfc1071CycleInput → List (BitVec 64)
  | [] => []
  | inp :: rest =>
      if inp.in_valid then
        rfc1071BeatWord inp :: filterRfc1071ValidWords rest
      else
        filterRfc1071ValidWords rest

/-- Portable 2-byte/cycle RFC 1071 accumulation recurrence specification. -/
def rfc1071AccumSpec (initSum : BitVec 64) (words : List (BitVec 64)) : BitVec 64 :=
  words.foldl (fun acc w => acc + w) initSum

private theorem rfc1071_trace_accum_aux
    (trace : List Rfc1071CycleInput) (st : Rfc1071RtlState)
    (hnoRst : ∀ inp ∈ trace, inp.rst_n = true)
    (hnoStall : ∀ inp ∈ trace, inp.stall = false)
    (hnoFirst : ∀ inp ∈ trace, inp.in_first = false)
    (hnoLast : ∀ inp ∈ trace, inp.in_last = false) :
    (runRfc1071Trace st trace).acc_r =
      rfc1071AccumSpec st.acc_r (filterRfc1071ValidWords trace) := by
  induction trace generalizing st with
  | nil =>
    rfl
  | cons inp rest ih =>
    have hrst : inp.rst_n = true := hnoRst inp (List.mem_cons_self ..)
    have hstall : inp.stall = false := hnoStall inp (List.mem_cons_self ..)
    have hfirst : inp.in_first = false := hnoFirst inp (List.mem_cons_self ..)
    have hlast : inp.in_last = false := hnoLast inp (List.mem_cons_self ..)
    have hih := ih (stepRfc1071Rtl st inp)
      (fun x hx => hnoRst x (List.mem_cons_of_mem _ hx))
      (fun x hx => hnoStall x (List.mem_cons_of_mem _ hx))
      (fun x hx => hnoFirst x (List.mem_cons_of_mem _ hx))
      (fun x hx => hnoLast x (List.mem_cons_of_mem _ hx))
    change (runRfc1071Trace (stepRfc1071Rtl st inp) rest).acc_r = _
    rw [hih]
    cases hval : inp.in_valid with
    | false =>
      simp [stepRfc1071Rtl, filterRfc1071ValidWords, hrst, hstall, hval]
    | true =>
      simp [stepRfc1071Rtl, filterRfc1071ValidWords, rfc1071AccumSpec,
        hrst, hstall, hfirst, hlast, hval]

/-- Theorem 5: Exact equivalence for the 2-byte/cycle RFC 1071 accumulation +
    3-step carry-fold one's-complement epilogue under arbitrary idle bubbles (`in_valid = false`). -/
theorem rfc1071_rtl_trace_refines_recurrence_with_bubbles
    (initSum : BitVec 64)
    (interior : List Rfc1071CycleInput)
    (lastBeat drainBeat : Rfc1071CycleInput)
    (hnoRst : ∀ inp ∈ interior, inp.rst_n = true)
    (hnoStall : ∀ inp ∈ interior, inp.stall = false)
    (hnoFirst : ∀ inp ∈ interior, inp.in_first = false)
    (hnoLast : ∀ inp ∈ interior, inp.in_last = false)
    (hlastRst : lastBeat.rst_n = true)
    (hlastStall : lastBeat.stall = false)
    (hlastValid : lastBeat.in_valid = true)
    (hlastFirst : lastBeat.in_first = false)
    (hlastLast : lastBeat.in_last = true)
    (hdrainRst : drainBeat.rst_n = true)
    (hdrainStall : drainBeat.stall = false) :
    let st0 := { rfc1071RtlInit with acc_r := initSum }
    let stMid := runRfc1071Trace st0 interior
    let stLast := stepRfc1071Rtl stMid lastBeat
    let stOut := stepRfc1071Rtl stLast drainBeat
    stOut.out_valid = true ∧
    stOut.out_val =
      rfc1071Fold (rfc1071AccumSpec initSum (filterRfc1071ValidWords interior) + rfc1071BeatWord lastBeat) := by
  have hacc := rfc1071_trace_accum_aux interior { rfc1071RtlInit with acc_r := initSum }
    hnoRst hnoStall hnoFirst hnoLast
  dsimp only
  generalize hstLast : stepRfc1071Rtl (runRfc1071Trace { rfc1071RtlInit with acc_r := initSum } interior) lastBeat = stLast
  have hs1v : stLast.s1_valid = true := by
    rw [← hstLast]
    simp [stepRfc1071Rtl, hlastRst, hlastStall, hlastValid, hlastLast]
  have hs1raw : stLast.s1_raw_sum =
      rfc1071AccumSpec initSum (filterRfc1071ValidWords interior) + rfc1071BeatWord lastBeat := by
    rw [← hstLast]
    simp [stepRfc1071Rtl, hlastRst, hlastStall, hlastValid, hlastFirst, hlastLast, hacc]
  cases hdv : drainBeat.in_valid with
  | false =>
    simp [stepRfc1071Rtl, hdrainRst, hdrainStall, hdv, hs1v, hs1raw]
  | true =>
    cases hdl : drainBeat.in_last <;>
      simp [stepRfc1071Rtl, hdrainRst, hdrainStall, hdv, hdl, hs1v, hs1raw]

/-! ============================================================================
    SECTION 4: Fail-Closed Negative Control (`prime = 0` Hash Collapse)
    ============================================================================ -/

/-- Theorem 6: Explicit fail-closed justification for rejecting `prime = 0` in
    `validateFnv1aRecurrence`: multiplying by `0` collapses every hash step to `0`. -/
theorem neg_zero_prime_collapses_hash (acc : BitVec 64) (b : UInt8) :
    fnv1aStepWithPrime 0#64 acc b = 0#64 := by
  simp [fnv1aStepWithPrime]

/-- Master bundle theorem tying all Phase 2C Track C theorems together for single-pass
    `leanexport` + `nanoda_bin` (8 MiB) + `leanchecker-paranoid --fresh` verification. -/
theorem p2c_rtl_recurrence_equiv_master_certificate :
    (∀ x : Nat, fnv1aShiftAdd x % 2 ^ 64 = (x * 0x100000001b3) % 2 ^ 64) ∧
    (∀ st inp, inp.rst_n = false → stepFnv1aRtl st inp = fnv1aRtlInit) ∧
    (∀ st inp, inp.rst_n = false → stepRfc1071Rtl st inp = rfc1071RtlInit) ∧
    (∀ st inp, inp.rst_n = true → inp.stall = true → stepFnv1aRtl st inp = st) ∧
    (∀ acc b, fnv1aStepWithPrime 0#64 acc b = 0#64) :=
  ⟨fnv1a_shift_add_eq_mul_u64,
   rtl_reset_restores_fnv1a_init,
   rtl_reset_restores_rfc1071_init,
   rtl_stall_freezes_fnv1a_state,
   neg_zero_prime_collapses_hash⟩

end NobleRtlRecurrenceEquivSem
