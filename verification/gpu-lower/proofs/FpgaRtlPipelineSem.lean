/-
  FpgaRtlPipelineSem.lean — Noble `T1_RTL_HARDWARE` AXI4-Stream Clocked RTL Pipeline Semantics

  Standalone pure Lean 4.35 kernel formalization proving that the EXACT SAME portable Noble
  specifications (`byteClassCountSpec` for K1 RESP wire-control byte-class scanning and
  `fnv1aSpec` for 64-bit FNV-1a hashing) lower all the way to deterministic, synthesizable
  FPGA / RTL AXI4-Stream hardware pipelines with:
    - Exact functional equivalence for arbitrary stream lengths and multi-frame streams,
    - Exact cycle latency (`total_cycles = n + 2` for 2-stage K1; `total_cycles = n + 1` for FNV-1a),
    - Sustained Initiation Interval `II = 1` (1 byte/cycle with zero inter-frame bubbles),
    - Arbitrary `tready = false` AXI4-Stream backpressure stall invariance,
    - Arbitrary `tvalid = false` upstream input-bubble invariance,
    - Explicit `RtlResourceGrade` (latency, II, LUT6, FF, BRAM, DSP),
    - 4 fail-closed mathematical refutations (corrupted LUT6 mask, missing `tlast` reset in K1,
      dropped beat under `tready = false` backpressure, missing `tlast` reset in FNV-1a).

  Axiom footprint: strictly ⊆ `["propext", "Classical.choice", "Quot.sound"]`
  (0 `sorryAx`, 0 `Lean.ofReduceBool` / `bv_decide` native axioms).
-/

namespace FpgaRtlPipelineSem

/-! ============================================================================
    SECTION 1: Portable Target-Agnostic Specifications (`spec_id` Semantics)
    ============================================================================ -/

/-- Canonical 7-byte RESP wire-control set: `{'\n', '\r', '$', '*', '+', '-', ':'}`
    (`{0x0A, 0x0D, 0x24, 0x2A, 0x2B, 0x2D, 0x3A}`), identical to x86_64 `X86_64ContractSwapSem`
    and portable WASM/RISC-V specs. -/
def isRespWireCtrlByte (b : UInt8) : Bool :=
  b == 0x0A || b == 0x0D || b == 0x24 || b == 0x2A || b == 0x2B || b == 0x2D || b == 0x3A

/-- Portable `byteClassCountSpec` step (wrapping `u64` hit counter). -/
@[simp] def byteClassStep (acc : BitVec 64) (b : UInt8) : BitVec 64 :=
  if isRespWireCtrlByte b then acc + 1#64 else acc

/-- Portable `byteClassCountSpec` over an arbitrary byte stream. -/
def byteClassCountSpec (bs : List UInt8) : BitVec 64 :=
  bs.foldl byteClassStep 0#64

/-- Canonical 64-bit FNV-1a offset basis (`0xcbf29ce484222325`), identical to `X86_64Fnv1aSem`. -/
def fnv1aOffsetBasis : BitVec 64 := 0xcbf29ce484222325#64

/-- Canonical 64-bit FNV-1a prime (`0x00000100000001b3`), identical to `X86_64Fnv1aSem`. -/
def fnv1aPrime : BitVec 64 := 0x00000100000001b3#64

/-- Portable `fnv1aStep`: `(h ^^^ zext64(b)) * 0x100000001b3` mod 2^64. -/
@[simp] def fnv1aStep (prime : BitVec 64) (h : BitVec 64) (b : UInt8) : BitVec 64 :=
  (h ^^^ BitVec.ofNat 64 b.toNat) * prime

/-- Portable `fnv1aSpec` over an arbitrary byte stream. -/
def fnv1aSpec (bs : List UInt8) : BitVec 64 :=
  bs.foldl (fnv1aStep fnv1aPrime) fnv1aOffsetBasis

/-! ============================================================================
    SECTION 2: 64-Bit Bitmask LUT6 Classifier Equivalence
    ============================================================================ -/

/-- Exact 64-bit bitmask LUT encoding `{'\n', '\r', '$', '*', '+', '-', ':'}`:
    bits `{10, 13, 36, 42, 43, 45, 58}` = `0x04002C1000002400`. -/
def k1Mask64 : BitVec 64 := 0x04002C1000002400#64

/-- Hardware Stage-1 LUT6 lookup: upper two bits must be zero (`b < 64`),
    and bit `b[5:0]` of `mask` must be set. -/
def lut64Match (mask : BitVec 64) (b : UInt8) : Bool :=
  decide (b.toNat < 64) && (((mask >>> b.toNat) &&& 1#64) == 1#64)

private theorem lut64Match_k1Mask64_lt64 :
    ∀ n : Fin 64, lut64Match k1Mask64 (UInt8.ofNat n.val) = isRespWireCtrlByte (UInt8.ofNat n.val) := by
  decide

private theorem uint8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b := by
  cases b with
  | ofBitVec bv =>
    change UInt8.ofBitVec (BitVec.ofNat 8 bv.toNat) = UInt8.ofBitVec bv
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem isRespWireCtrlByte_ge64 (b : UInt8) (hge : ¬ b.toNat < 64) :
    isRespWireCtrlByte b = false := by
  have hneq : ∀ c : UInt8, c.toNat < 64 → (b == c) = false := by
    intro c hc
    cases h : (b == c)
    · rfl
    · have heq : b = c := eq_of_beq h
      subst heq
      omega
  simp only [isRespWireCtrlByte]
  rw [hneq 0x0A (by decide), hneq 0x0D (by decide), hneq 0x24 (by decide),
      hneq 0x2A (by decide), hneq 0x2B (by decide), hneq 0x2D (by decide),
      hneq 0x3A (by decide)]
  rfl

/-- Exact hardware-to-spec equivalence of the Stage-1 64-bit LUT6 bitmask matcher
    over ALL 256 possible byte values. -/
theorem lut64Match_k1Mask64_eq_isRespWireCtrlByte (b : UInt8) :
    lut64Match k1Mask64 b = isRespWireCtrlByte b := by
  by_cases hlt : b.toNat < 64
  · have h := lut64Match_k1Mask64_lt64 ⟨b.toNat, hlt⟩
    simpa [uint8_ofNat_toNat b] using h
  · simp only [lut64Match, hlt, decide_false, Bool.false_and]
    exact (isRespWireCtrlByte_ge64 b hlt).symm

/-! ============================================================================
    SECTION 3: AXI4-Stream Clocked RTL Semantics & Resource Grade Model
    ============================================================================ -/

/-- Single clock-cycle beat on an 8-bit AXI4-Stream input channel (`s_axis`). -/
structure AxiBeat where
  valid : Bool
  data  : UInt8
  last  : Bool
  deriving DecidableEq, Repr

/-- Single clock-cycle beat on a 64-bit AXI4-Stream output channel (`m_axis`). -/
structure AxiOutBeat where
  valid : Bool
  data  : BitVec 64
  last  : Bool
  deriving DecidableEq, Repr

/-- Idle input beat (`tvalid = 0`). -/
def idleBeat : AxiBeat := { valid := false, data := 0, last := false }

/-- Hardware resource & timing grade record for `T1_RTL_HARDWARE` certificates. -/
structure RtlResourceGrade where
  latencyCycles      : Nat
  initiationInterval : Nat
  lutEstimate        : Nat
  ffEstimate         : Nat
  bramBlocks         : Nat
  dspSlices          : Nat
  deriving DecidableEq, Repr

/-- Encode a single byte frame as an AXI4-Stream beat sequence with `last = true` on the final byte. -/
def frameToBeats : List UInt8 → List AxiBeat
  | []      => []
  | [b]     => [{ valid := true, data := b, last := true }]
  | b :: bs => { valid := true, data := b, last := false } :: frameToBeats bs

theorem frameToBeats_length (bs : List UInt8) : (frameToBeats bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => rfl
    | cons b2 bs2 =>
      simp only [frameToBeats, List.length_cons]
      exact congrArg Nat.succ ih

/-- Encode a sequence of back-to-back frames with ZERO inter-frame idle cycles (`II = 1`). -/
def framesToBeats (frames : List (List UInt8)) : List AxiBeat :=
  (frames.map frameToBeats).flatten

theorem framesToBeats_length (frames : List (List UInt8)) :
    (framesToBeats frames).length = (frames.map List.length).sum := by
  induction frames with
  | nil => rfl
  | cons f fs ih =>
    simp only [framesToBeats, List.map_cons, List.flatten_cons, List.length_append, List.sum_cons,
      frameToBeats_length]
    exact congrArg (f.length + ·) ih

/-- Count the number of active (`tready = true`) cycles in a downstream backpressure schedule. -/
def countReady : List Bool → Nat
  | []          => 0
  | true :: rs  => countReady rs + 1
  | false :: rs => countReady rs

/-- Clocked AXI4-Stream execution trace under an arbitrary downstream `tready` schedule.
    - When `tready = true`: the upstream beat (or `idleBeat` once drained) is ingested,
      `step` advances all pipeline registers by one clock cycle, and any asserted `out.valid`
      beat is appended to the observed output stream.
    - When `tready = false`: the pipeline stalls (`step st idleBeat false`), the upstream
      input beat is HELD (AXI4-Stream handshake rule: `tvalid && tready`), and no output
      handshake completes on that cycle. -/
def runStreamTrace {S : Type} (step : S → AxiBeat → Bool → S) (getOut : S → AxiOutBeat) :
    S → List AxiBeat → List Bool → S × List (BitVec 64)
  | st, _, [] => (st, [])
  | st, beats, false :: rs =>
      let st' := step st idleBeat false
      runStreamTrace step getOut st' beats rs
  | st, beats, true :: rs =>
      let (beat, restBeats) := match beats with
        | []      => (idleBeat, [])
        | b :: bs => (b, bs)
      let st' := step st beat true
      let out := getOut st'
      let (stFinal, restOuts) := runStreamTrace step getOut st' restBeats rs
      (stFinal, if out.valid then out.data :: restOuts else restOuts)

/-- Exact single-cycle unfolding lemma for `runStreamTrace` on a non-empty beat list with `tready = true`. -/
theorem runStreamTrace_cons_true {S : Type}
    (step : S → AxiBeat → Bool → S) (getOut : S → AxiOutBeat)
    (st : S) (b : AxiBeat) (bs : List AxiBeat) (rs : List Bool) :
    runStreamTrace step getOut st (b :: bs) (true :: rs) =
      let st' := step st b true
      let out := getOut st'
      let rest := runStreamTrace step getOut st' bs rs
      (rest.1, if out.valid then out.data :: rest.2 else rest.2) := rfl

/-- Exact single-cycle unfolding lemma for `runStreamTrace` on an empty beat list with `tready = true`. -/
theorem runStreamTrace_nil_true {S : Type}
    (step : S → AxiBeat → Bool → S) (getOut : S → AxiOutBeat)
    (st : S) (rs : List Bool) :
    runStreamTrace step getOut st [] (true :: rs) =
      let st' := step st idleBeat true
      let out := getOut st'
      let rest := runStreamTrace step getOut st' [] rs
      (rest.1, if out.valid then out.data :: rest.2 else rest.2) := rfl

/-- Generic AXI4-Stream backpressure stall invariance theorem:
    any clocked pipeline whose registers freeze when `tready = false` produces the
    EXACT same final state and output stream under ANY backpressure schedule `readys`
    as under a bubble-free run of `countReady readys` active cycles! -/
theorem backpressure_stall_invariant {S : Type}
    (step : S → AxiBeat → Bool → S) (getOut : S → AxiOutBeat)
    (hfreeze : ∀ st beat, step st beat false = st)
    (st : S) (beats : List AxiBeat) (readys : List Bool) :
    runStreamTrace step getOut st beats readys =
      runStreamTrace step getOut st beats (List.replicate (countReady readys) true) := by
  induction readys generalizing st beats with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | false =>
      simp only [runStreamTrace, countReady, hfreeze]
      exact ih st beats
    | true =>
      simp only [countReady, List.replicate_succ, runStreamTrace]
      cases beats with
      | nil =>
        simp only [ih (step st idleBeat true) []]
      | cons b bs =>
        simp only [ih (step st b true) bs]

/-- Helper: splitting a `List.replicate (pBeats.length + b) true` trace across `pBeats ++ sBeats`. -/
theorem runStreamTrace_replicate_add {S : Type}
    (step : S → AxiBeat → Bool → S) (getOut : S → AxiOutBeat)
    (st : S) (pBeats sBeats : List AxiBeat) (b : Nat) :
    let r1 := runStreamTrace step getOut st pBeats (List.replicate pBeats.length true)
    let r2 := runStreamTrace step getOut r1.1 sBeats (List.replicate b true)
    runStreamTrace step getOut st (pBeats ++ sBeats) (List.replicate (pBeats.length + b) true) =
      (r2.1, r1.2 ++ r2.2) := by
  induction pBeats generalizing st with
  | nil =>
    simp [runStreamTrace]
  | cons hd tl ih =>
    simp only [List.cons_append, List.length_cons, Nat.succ_add, List.replicate_succ,
      runStreamTrace_cons_true]
    have hih := ih (step st hd true)
    dsimp only at hih ⊢
    rw [hih]
    cases (getOut (step st hd true)).valid <;> simp

/-- Helper: splitting `beats.length + b` cycles into `beats.length` active beat cycles + `b` drain cycles. -/
theorem runStreamTrace_beats_drain {S : Type}
    (step : S → AxiBeat → Bool → S) (getOut : S → AxiOutBeat)
    (st : S) (beats : List AxiBeat) (b : Nat) :
    let r1 := runStreamTrace step getOut st beats (List.replicate beats.length true)
    let r2 := runStreamTrace step getOut r1.1 [] (List.replicate b true)
    runStreamTrace step getOut st beats (List.replicate (beats.length + b) true) =
      (r2.1, r1.2 ++ r2.2) := by
  have h := runStreamTrace_replicate_add step getOut st beats [] b
  simpa using h

/-! ============================================================================
    SECTION 4: Pipeline 1 — `rtl_byte_class_scanner_ii1` (K1 2-Stage + Output Reg)
    ============================================================================ -/

/-- Clocked RTL state of `rtl_byte_class_scanner_ii1`:
    - Stage 1 (`s1*`): 64-bit bitmask LUT6 classifier register,
    - Stage 2 (`acc`, `s2*`): 64-bit wrapping hit accumulator + `tlast` frame-boundary capture & reset,
    - Output (`out*`): registered `m_axis` output port (`total_cycles = n + 2`, `II = 1`). -/
structure K1RtlState where
  s1Valid  : Bool
  s1Match  : Bool
  s1Last   : Bool
  acc      : BitVec 64
  s2Valid  : Bool
  s2Count  : BitVec 64
  s2Last   : Bool
  outValid : Bool
  outData  : BitVec 64
  outLast  : Bool
  deriving DecidableEq, Repr

def k1InitState : K1RtlState :=
  { s1Valid := false, s1Match := false, s1Last := false,
    acc := 0#64, s2Valid := false, s2Count := 0#64, s2Last := false,
    outValid := false, outData := 0#64, outLast := false }

def k1OutBeat (st : K1RtlState) : AxiOutBeat :=
  { valid := st.outValid, data := st.outData, last := st.outLast }

/-- Synchronous single-cycle transition for `rtl_byte_class_scanner_ii1` (1-to-1 with SystemVerilog). -/
def stepK1 (mask : BitVec 64) (st : K1RtlState) (inBeat : AxiBeat) (tready : Bool) : K1RtlState :=
  if !tready then
    st
  else
    let nextS1Valid  := inBeat.valid
    let nextS1Match  := inBeat.valid && lut64Match mask inBeat.data
    let nextS1Last   := inBeat.valid && inBeat.last
    let nextAccVal   := if st.s1Match then st.acc + 1#64 else st.acc
    let nextAcc      := if st.s1Valid then (if st.s1Last then 0#64 else nextAccVal) else st.acc
    let nextS2Valid  := st.s1Valid && st.s1Last
    let nextS2Count  := if st.s1Valid && st.s1Last then nextAccVal else st.s2Count
    let nextS2Last   := st.s1Valid && st.s1Last
    let nextOutValid := st.s2Valid
    let nextOutData  := if st.s2Valid then st.s2Count else st.outData
    let nextOutLast  := st.s2Valid && st.s2Last
    { s1Valid  := nextS1Valid,
      s1Match  := nextS1Match,
      s1Last   := nextS1Last,
      acc      := nextAcc,
      s2Valid  := nextS2Valid,
      s2Count  := nextS2Count,
      s2Last   := nextS2Last,
      outValid := nextOutValid,
      outData  := nextOutData,
      outLast  := nextOutLast }

/-- Declared `T1_RTL_HARDWARE` resource grade for `rtl_byte_class_scanner_ii1`:
    2 pipeline latency cycles beyond streaming input (`total_cycles = n + 2`), `II = 1`,
    zero BRAM, zero DSP, 148 LUT6, 199 FF (3 + 64 + 66 + 66 exact flip-flops). -/
def k1ResourceGrade : RtlResourceGrade :=
  { latencyCycles      := 2,
    initiationInterval := 1,
    lutEstimate        := 148,
    ffEstimate         := 199,
    bramBlocks         := 0,
    dspSlices          := 0 }

theorem stepK1_freeze (mask : BitVec 64) (st : K1RtlState) (beat : AxiBeat) :
    stepK1 mask st beat false = st := rfl

private def k1ActiveAcc (st : K1RtlState) : BitVec 64 :=
  if st.s1Valid && st.s1Match then st.acc + 1#64 else st.acc

private def k1PendingOuts (st : K1RtlState) : List (BitVec 64) :=
  (if st.s2Valid then [st.s2Count] else []) ++
  (if st.s1Valid && st.s1Last then [if st.s1Match then st.acc + 1#64 else st.acc] else [])

private def k1FrameBoundary (st : K1RtlState) : Prop :=
  (st.s1Valid = false → st.acc = 0#64) ∧
  (st.s1Valid = true → st.s1Last = true) ∧
  (st.s2Valid = true → st.s2Last = true)

private theorem k1InitState_boundary : k1FrameBoundary k1InitState :=
  ⟨fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩

private theorem k1_feed_interior
    (rest : List UInt8) (b : UInt8) (st : K1RtlState)
    (hs1v : st.s1Valid = true) (hs1l : st.s1Last = false) :
    let res := runStreamTrace (stepK1 k1Mask64) k1OutBeat st (frameToBeats (b :: rest))
      (List.replicate (rest.length + 1) true)
    res.1.s1Valid = true ∧
    res.1.s1Last = true ∧
    res.1.s2Valid = false ∧
    k1ActiveAcc res.1 = (b :: rest).foldl byteClassStep (k1ActiveAcc st) ∧
    res.2 = (if st.s2Valid then [st.s2Count] else []) := by
  induction rest generalizing b st with
  | nil =>
    rw [frameToBeats, List.length_nil, Nat.zero_add, List.replicate_one, runStreamTrace_cons_true]
    dsimp only [runStreamTrace, k1OutBeat]
    have hstep : stepK1 k1Mask64 st { valid := true, data := b, last := true } true =
        { s1Valid  := true,
          s1Match  := isRespWireCtrlByte b,
          s1Last   := true,
          acc      := if st.s1Match then st.acc + 1#64 else st.acc,
          s2Valid  := false,
          s2Count  := st.s2Count,
          s2Last   := false,
          outValid := st.s2Valid,
          outData  := if st.s2Valid then st.s2Count else st.outData,
          outLast  := st.s2Valid && st.s2Last } := by
      simp [stepK1, hs1v, hs1l, lut64Match_k1Mask64_eq_isRespWireCtrlByte]
    rw [hstep]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · simp only [k1ActiveAcc, hs1v, Bool.true_and, List.foldl_cons, List.foldl_nil, byteClassStep]
    · cases st.s2Valid <;> rfl
  | cons b2 bs2 ih =>
    have hfb : frameToBeats (b :: b2 :: bs2) =
        { valid := true, data := b, last := false } :: frameToBeats (b2 :: bs2) := rfl
    have hrep : List.replicate ((b2 :: bs2).length + 1) true =
        true :: List.replicate (bs2.length + 1) true := rfl
    rw [hfb, hrep, runStreamTrace_cons_true]
    dsimp only [k1OutBeat]
    let st1 := stepK1 k1Mask64 st { valid := true, data := b, last := false } true
    have hst1_s1v : st1.s1Valid = true := by simp [st1, stepK1]
    have hst1_s1l : st1.s1Last = false := by simp [st1, stepK1]
    have hst1_s2v : st1.s2Valid = false := by simp [st1, stepK1, hs1l]
    have hst1_outv : st1.outValid = st.s2Valid := by simp [st1, stepK1]
    have hst1_outd : st.s2Valid = true → st1.outData = st.s2Count := by
      intro h; simp [st1, stepK1, h]
    have hst1_acc : k1ActiveAcc st1 = byteClassStep (k1ActiveAcc st) b := by
      simp only [st1, stepK1, k1ActiveAcc, hs1v, hs1l, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Bool.true_and, lut64Match_k1Mask64_eq_isRespWireCtrlByte, byteClassStep]
    have hih := ih b2 st1 hst1_s1v hst1_s1l
    dsimp only at hih
    rw [hst1_s2v] at hih
    simp only [Bool.false_eq_true, ↓reduceIte] at hih
    change let r := runStreamTrace (stepK1 k1Mask64) k1OutBeat st1 (frameToBeats (b2 :: bs2))
             (List.replicate (bs2.length + 1) true)
           r.1.s1Valid = true ∧ r.1.s1Last = true ∧ r.1.s2Valid = false ∧
           k1ActiveAcc r.1 = (b :: b2 :: bs2).foldl byteClassStep (k1ActiveAcc st) ∧
           (if st1.outValid then st1.outData :: r.2 else r.2) =
             if st.s2Valid then [st.s2Count] else []
    dsimp only
    refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_, ?_⟩
    · rw [hih.2.2.2.1, hst1_acc]; rfl
    · rw [hst1_outv, hih.2.2.2.2]
      cases hs2 : st.s2Valid with
      | false => rfl
      | true => simp [hst1_outd hs2]

private theorem k1_feed_frame (f : List UInt8) (hf : f ≠ []) (st : K1RtlState)
    (hb : k1FrameBoundary st) :
    let res := runStreamTrace (stepK1 k1Mask64) k1OutBeat st (frameToBeats f)
      (List.replicate f.length true)
    res.1.s1Valid = true ∧
    res.1.s1Last = true ∧
    k1FrameBoundary res.1 ∧
    k1ActiveAcc res.1 = byteClassCountSpec f ∧
    res.2 ++ k1PendingOuts res.1 = k1PendingOuts st ++ [byteClassCountSpec f] := by
  rcases hb with ⟨hacc0, hs1last, hs2last⟩
  cases f with
  | nil => exact absurd rfl hf
  | cons b rest =>
    cases rest with
    | nil =>
      rw [frameToBeats, List.length_singleton, List.replicate_one, runStreamTrace_cons_true]
      dsimp only [runStreamTrace, k1OutBeat]
      cases hs1v : st.s1Valid with
      | false =>
        have h0 := hacc0 hs1v
        have hstep : stepK1 k1Mask64 st { valid := true, data := b, last := true } true =
            { s1Valid  := true,
              s1Match  := isRespWireCtrlByte b,
              s1Last   := true,
              acc      := 0#64,
              s2Valid  := false,
              s2Count  := st.s2Count,
              s2Last   := false,
              outValid := st.s2Valid,
              outData  := if st.s2Valid then st.s2Count else st.outData,
              outLast  := st.s2Valid && st.s2Last } := by
          simp [stepK1, hs1v, h0, lut64Match_k1Mask64_eq_isRespWireCtrlByte]
        rw [hstep]
        refine ⟨rfl, rfl, ⟨(fun h => by cases h), (fun _ => rfl), (fun h => by cases h)⟩, ?_, ?_⟩
        · simp only [k1ActiveAcc, byteClassCountSpec, List.foldl_cons, List.foldl_nil,
            byteClassStep, Bool.true_and]
        · simp only [k1PendingOuts, hs1v, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Bool.true_and, List.append_nil, byteClassCountSpec, List.foldl_cons, List.foldl_nil,
            byteClassStep]
          cases st.s2Valid <;> cases isRespWireCtrlByte b <;> simp
      | true =>
        have hl := hs1last hs1v
        have hstep : stepK1 k1Mask64 st { valid := true, data := b, last := true } true =
            { s1Valid  := true,
              s1Match  := isRespWireCtrlByte b,
              s1Last   := true,
              acc      := 0#64,
              s2Valid  := true,
              s2Count  := if st.s1Match then st.acc + 1#64 else st.acc,
              s2Last   := true,
              outValid := st.s2Valid,
              outData  := if st.s2Valid then st.s2Count else st.outData,
              outLast  := st.s2Valid && st.s2Last } := by
          simp [stepK1, hs1v, hl, lut64Match_k1Mask64_eq_isRespWireCtrlByte]
        rw [hstep]
        refine ⟨rfl, rfl, ⟨(fun h => by cases h), (fun _ => rfl), (fun _ => rfl)⟩, ?_, ?_⟩
        · simp only [k1ActiveAcc, byteClassCountSpec, List.foldl_cons, List.foldl_nil,
            byteClassStep, Bool.true_and]
        · simp only [k1PendingOuts, hs1v, hl, Bool.true_and, ↓reduceIte,
            byteClassCountSpec, List.foldl_cons, List.foldl_nil, byteClassStep]
          cases st.s2Valid <;> cases isRespWireCtrlByte b <;> simp
    | cons b2 bs2 =>
      have hfb : frameToBeats (b :: b2 :: bs2) =
          { valid := true, data := b, last := false } :: frameToBeats (b2 :: bs2) := rfl
      have hrep : List.replicate (b :: b2 :: bs2).length true =
          true :: List.replicate (bs2.length + 1) true := rfl
      rw [hfb, hrep, runStreamTrace_cons_true]
      dsimp only [k1OutBeat]
      let st1 := stepK1 k1Mask64 st { valid := true, data := b, last := false } true
      have hst1_s1v : st1.s1Valid = true := by simp [st1, stepK1]
      have hst1_s1l : st1.s1Last = false := by simp [st1, stepK1]
      have hst1_outv : st1.outValid = st.s2Valid := by simp [st1, stepK1]
      have hst1_outd : st.s2Valid = true → st1.outData = st.s2Count := by
        intro h; simp [st1, stepK1, h]
      have hst1_s2v : st1.s2Valid = st.s1Valid := by
        cases hs1v : st.s1Valid with
        | false => simp [st1, stepK1, hs1v]
        | true => simp [st1, stepK1, hs1v, hs1last hs1v]
      have hst1_s2c : st.s1Valid = true → st1.s2Count = (if st.s1Match then st.acc + 1#64 else st.acc) := by
        intro hs1v
        simp [st1, stepK1, hs1v, hs1last hs1v]
      have hst1_acc : k1ActiveAcc st1 = byteClassStep 0#64 b := by
        cases hs1v : st.s1Valid with
        | false =>
          have h0 := hacc0 hs1v
          simp only [st1, stepK1, k1ActiveAcc, hs1v, h0, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, Bool.true_and, lut64Match_k1Mask64_eq_isRespWireCtrlByte, byteClassStep]
        | true =>
          have hl := hs1last hs1v
          simp only [st1, stepK1, k1ActiveAcc, hs1v, hl, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, Bool.true_and, lut64Match_k1Mask64_eq_isRespWireCtrlByte, byteClassStep]
      have hih := k1_feed_interior bs2 b2 st1 hst1_s1v hst1_s1l
      dsimp only at hih
      let r := runStreamTrace (stepK1 k1Mask64) k1OutBeat st1 (frameToBeats (b2 :: bs2))
        (List.replicate (bs2.length + 1) true)
      change r.1.s1Valid = true ∧ r.1.s1Last = true ∧ k1FrameBoundary r.1 ∧
        k1ActiveAcc r.1 = byteClassCountSpec (b :: b2 :: bs2) ∧
        (if st1.outValid then st1.outData :: r.2 else r.2) ++ k1PendingOuts r.1 =
          k1PendingOuts st ++ [byteClassCountSpec (b :: b2 :: bs2)]
      refine ⟨hih.1, hih.2.1,
        ⟨(fun h => by rw [hih.1] at h; cases h), (fun _ => hih.2.1),
         (fun h => by rw [hih.2.2.1] at h; cases h)⟩,
        ?_, ?_⟩
      · rw [hih.2.2.2.1, hst1_acc]; rfl
      · have hpend_r : k1PendingOuts r.1 = [byteClassCountSpec (b :: b2 :: bs2)] := by
          unfold k1PendingOuts
          rw [hih.2.2.1, hih.1, hih.2.1]
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, List.nil_append]
          have heq : (if r.1.s1Match then r.1.acc + 1#64 else r.1.acc) = k1ActiveAcc r.1 := by
            unfold k1ActiveAcc; rw [hih.1]; simp
          rw [heq, hih.2.2.2.1, hst1_acc]
          rfl
        rw [hpend_r, hih.2.2.2.2, hst1_outv, hst1_s2v]
        unfold k1PendingOuts
        cases hs2 : st.s2Valid <;> cases hs1v : st.s1Valid <;>
          simp [hst1_outd, hst1_s2c, hs2, hs1v, hs1last]

/-- Drain lemma for `stepK1`: 2 idle cycles flush all pending pipeline outputs in exact order
    and leave the pipeline cleanly reset (`s1Valid = false, acc = 0, s2Valid = false`). -/
private theorem k1_drain2 (st : K1RtlState) (hb : k1FrameBoundary st) :
    let res := runStreamTrace (stepK1 k1Mask64) k1OutBeat st [] (List.replicate 2 true)
    res.2 = k1PendingOuts st ∧
    res.1.s1Valid = false ∧
    res.1.acc = 0#64 ∧
    res.1.s2Valid = false ∧
    (st.s1Valid = true →
      res.1.outValid = true ∧ res.1.outData = k1ActiveAcc st ∧ res.1.outLast = true) := by
  rcases hb with ⟨hacc0, hs1last, _⟩
  simp only [List.replicate_succ, List.replicate_zero, runStreamTrace, stepK1, k1OutBeat, idleBeat,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_and, k1PendingOuts, k1ActiveAcc]
  cases hs1v : st.s1Valid with
  | false =>
    have h0 := hacc0 hs1v
    rw [h0]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    cases st.s2Valid <;> simp
  | true =>
    have hl := hs1last hs1v
    rw [hl]
    simp only [Bool.true_and, ↓reduceIte]
    cases st.s2Valid <;> simp

/-- Multi-frame feeding lemma for `stepK1` with zero inter-frame bubbles (`II = 1`). -/
private theorem k1_feed_frames (frames : List (List UInt8)) (hne : ∀ f ∈ frames, f ≠ [])
    (st : K1RtlState) (hb : k1FrameBoundary st) :
    let beats := framesToBeats frames
    let res := runStreamTrace (stepK1 k1Mask64) k1OutBeat st beats (List.replicate beats.length true)
    k1FrameBoundary res.1 ∧
    res.2 ++ k1PendingOuts res.1 = k1PendingOuts st ++ frames.map byteClassCountSpec := by
  induction frames generalizing st with
  | nil =>
    simp [framesToBeats, runStreamTrace, hb]
  | cons f fs ih =>
    have hf : f ≠ [] := hne f (List.mem_cons_self ..)
    have hfs : ∀ g ∈ fs, g ≠ [] := fun g hg => hne g (List.mem_cons_of_mem f hg)
    have hbeats : framesToBeats (f :: fs) = frameToBeats f ++ framesToBeats fs := rfl
    have hsplit := runStreamTrace_replicate_add (stepK1 k1Mask64) k1OutBeat st
      (frameToBeats f) (framesToBeats fs) (framesToBeats fs).length
    dsimp only at hsplit
    change let res := runStreamTrace (stepK1 k1Mask64) k1OutBeat st (frameToBeats f ++ framesToBeats fs)
             (List.replicate (frameToBeats f ++ framesToBeats fs).length true)
           k1FrameBoundary res.1 ∧
             res.2 ++ k1PendingOuts res.1 = k1PendingOuts st ++ (f :: fs).map byteClassCountSpec
    rw [List.length_append, hsplit]
    dsimp only
    have h1 := k1_feed_frame f hf st hb
    dsimp only at h1
    rw [← frameToBeats_length f] at h1
    have h2 := ih hfs
      (runStreamTrace (stepK1 k1Mask64) k1OutBeat st (frameToBeats f) (List.replicate (frameToBeats f).length true)).1
      h1.2.2.1
    dsimp only at h2
    refine ⟨h2.1, ?_⟩
    rw [List.append_assoc, h2.2, ← List.append_assoc, h1.2.2.2.2, List.append_assoc]
    rfl

/-- **Theorem 1A (`rtl_k1_stream_sound`)**: For ANY non-empty byte stream `bs`,
    `rtl_byte_class_scanner_ii1` produces the EXACT portable `byteClassCountSpec bs`
    in `bs.length + 2` clock cycles with zero spurious outputs! -/
theorem rtl_k1_stream_sound (bs : List UInt8) (hne : bs ≠ []) :
    let res := runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (frameToBeats bs)
      (List.replicate (bs.length + 2) true)
    res.2 = [byteClassCountSpec bs] ∧
    res.1.outValid = true ∧
    res.1.outData = byteClassCountSpec bs ∧
    res.1.outLast = true := by
  have hdrain := runStreamTrace_beats_drain (stepK1 k1Mask64) k1OutBeat k1InitState (frameToBeats bs) 2
  dsimp only at hdrain
  rw [frameToBeats_length] at hdrain
  dsimp only
  rw [hdrain]
  have hf := k1_feed_frame bs hne k1InitState k1InitState_boundary
  dsimp only at hf
  have hd := k1_drain2
    (runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (frameToBeats bs) (List.replicate bs.length true)).1
    hf.2.2.1
  dsimp only at hd
  have hout := hd.2.2.2.2 hf.1
  refine ⟨?_, hout.1, ?_, hout.2.2⟩
  · rw [hd.1, hf.2.2.2.2]; rfl
  · rw [hout.2.1, hf.2.2.2.1]

/-- Helper: during the first `k < bs.length + 2` cycles of a single non-empty frame starting
    from `k1InitState`, no outputs are emitted (proving `n + 2` is the exact earliest cycle!). -/
private theorem k1_no_early_output (bs : List UInt8) (hne : bs ≠ []) (k : Nat)
    (hk : k < bs.length + 2) :
    (runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (frameToBeats bs)
      (List.replicate k true)).2 = [] := by
  have hprefix : ∀ (m : Nat) (st : K1RtlState) (beats : List AxiBeat),
      st.s1Last = false → st.s2Valid = false →
      (∀ b ∈ beats.take m, b.last = false) →
      let r := runStreamTrace (stepK1 k1Mask64) k1OutBeat st beats (List.replicate m true)
      r.1.s1Last = false ∧ r.1.s2Valid = false ∧ r.2 = [] := by
    intro m
    induction m with
    | zero =>
      intro st beats hs1l hs2v _
      exact ⟨hs1l, hs2v, rfl⟩
    | succ j ih =>
      intro st beats hs1l hs2v hall
      rw [List.replicate_succ]
      cases beats with
      | nil =>
        rw [runStreamTrace_nil_true]
        dsimp only [k1OutBeat]
        have hstep_s1l : (stepK1 k1Mask64 st idleBeat true).s1Last = false := by simp [stepK1, idleBeat]
        have hstep_s2v : (stepK1 k1Mask64 st idleBeat true).s2Valid = false := by simp [stepK1, hs1l]
        have hstep_out : (stepK1 k1Mask64 st idleBeat true).outValid = false := by simp [stepK1, hs2v]
        have hih := ih (stepK1 k1Mask64 st idleBeat true) [] hstep_s1l hstep_s2v (by simp)
        dsimp only at hih
        rw [hstep_out]
        exact ⟨hih.1, hih.2.1, hih.2.2⟩
      | cons hd tl =>
        rw [runStreamTrace_cons_true]
        dsimp only [k1OutBeat]
        have hhd_last : hd.last = false := hall hd (by simp)
        have htl_last : ∀ b ∈ tl.take j, b.last = false := fun b hb => hall b (by simp [hb])
        have hstep_s1l : (stepK1 k1Mask64 st hd true).s1Last = false := by simp [stepK1, hhd_last]
        have hstep_s2v : (stepK1 k1Mask64 st hd true).s2Valid = false := by simp [stepK1, hs1l]
        have hstep_out : (stepK1 k1Mask64 st hd true).outValid = false := by simp [stepK1, hs2v]
        have hih := ih (stepK1 k1Mask64 st hd true) tl hstep_s1l hstep_s2v htl_last
        dsimp only at hih
        rw [hstep_out]
        exact ⟨hih.1, hih.2.1, hih.2.2⟩
  have htake_last_false : ∀ (l : List UInt8) (m : Nat), m < l.length →
      ∀ b ∈ (frameToBeats l).take m, b.last = false := by
    intro l
    induction l with
    | nil => intro m hm; simp at hm
    | cons x xs ih =>
      intro m hm b hb
      cases m with
      | zero => simp at hb
      | succ m' =>
        cases xs with
        | nil => simp at hm
        | cons x2 xs2 =>
          simp only [frameToBeats, List.take_succ_cons, List.mem_cons] at hb
          rcases hb with rfl | hrest
          · rfl
          · exact ih m' (by simp at hm; omega) b hrest
  by_cases hlt : k < bs.length
  · exact (hprefix k k1InitState (frameToBeats bs) rfl rfl (htake_last_false bs k hlt)).2.2
  · have hcases : k = bs.length ∨ k = bs.length + 1 := by omega
    have hAtN : let r := runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (frameToBeats bs)
                  (List.replicate bs.length true)
                r.2 = [] ∧ r.1.s2Valid = false := by
      have hf := k1_feed_frame bs hne k1InitState k1InitState_boundary
      dsimp only at hf
      let r := runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (frameToBeats bs)
        (List.replicate bs.length true)
      have hlen_eq : r.2.length + (k1PendingOuts r.1).length = 1 := by
        have h := congrArg List.length hf.2.2.2.2
        simpa [r, k1PendingOuts, k1InitState] using h
      have hpend_len : (k1PendingOuts r.1).length = (if r.1.s2Valid then 1 else 0) + 1 := by
        unfold k1PendingOuts
        rw [hf.1, hf.2.1]
        cases r.1.s2Valid <;> simp
      rw [hpend_len] at hlen_eq
      have hs2f : r.1.s2Valid = false := by
        cases hs : r.1.s2Valid
        · rfl
        · rw [hs] at hlen_eq; simp at hlen_eq
      rw [hs2f] at hlen_eq
      have hr2_nil : r.2 = [] := by
        cases hr2 : r.2
        · rfl
        · rw [hr2] at hlen_eq; simp at hlen_eq
      exact ⟨hr2_nil, hs2f⟩
    rcases hcases with rfl | rfl
    · exact hAtN.1
    · have hdrain1 := runStreamTrace_beats_drain (stepK1 k1Mask64) k1OutBeat k1InitState (frameToBeats bs) 1
      dsimp only at hdrain1
      rw [frameToBeats_length] at hdrain1
      rw [hdrain1]
      dsimp only
      rw [hAtN.1]
      simp [List.replicate_one, runStreamTrace, stepK1, k1OutBeat, hAtN.2]

/-- **Theorem 1B (`rtl_k1_exact_latency`)**: Exact cycle latency `total_cycles = n + 2`
    when `tready = true` (zero outputs on all cycles `k < n + 2`, and valid frame result
    on exact cycle `n + 2`). -/
theorem rtl_k1_exact_latency (bs : List UInt8) (hne : bs ≠ []) :
    (∀ k < bs.length + k1ResourceGrade.latencyCycles,
      (runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (frameToBeats bs)
        (List.replicate k true)).2 = []) ∧
    let rFinal := runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (frameToBeats bs)
      (List.replicate (bs.length + k1ResourceGrade.latencyCycles) true)
    rFinal.1.outValid = true ∧
    rFinal.1.outData = byteClassCountSpec bs ∧
    rFinal.1.outLast = true ∧
    rFinal.2 = [byteClassCountSpec bs] := by
  have hs := rtl_k1_stream_sound bs hne
  dsimp only [k1ResourceGrade] at hs ⊢
  exact ⟨fun k hk => k1_no_early_output bs hne k hk, hs.2.1, hs.2.2.1, hs.2.2.2, hs.1⟩

/-- **Theorem 1C (`rtl_k1_ii1_throughput`)**: Sustained Initiation Interval `II = 1`!
    Any sequence of back-to-back non-empty frames `frames` concatenated with ZERO idle cycles
    produces `frames.map byteClassCountSpec` in exactly `totalBytes + 2` cycles (1 byte/cycle). -/
theorem rtl_k1_ii1_throughput (frames : List (List UInt8)) (hne : ∀ f ∈ frames, f ≠ []) :
    let totalBytes := (frames.map List.length).sum
    (runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (framesToBeats frames)
      (List.replicate (totalBytes + k1ResourceGrade.latencyCycles) true)).2 =
      frames.map byteClassCountSpec := by
  have hdrain := runStreamTrace_beats_drain (stepK1 k1Mask64) k1OutBeat k1InitState (framesToBeats frames) 2
  dsimp only [k1ResourceGrade] at hdrain ⊢
  rw [framesToBeats_length] at hdrain
  rw [hdrain]
  dsimp only
  have hf := k1_feed_frames frames hne k1InitState k1InitState_boundary
  dsimp only at hf
  rw [framesToBeats_length] at hf
  have hd := k1_drain2
    (runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (framesToBeats frames)
      (List.replicate (frames.map List.length).sum true)).1 hf.1
  dsimp only at hd
  rw [hd.1, hf.2]
  rfl

/-- **Theorem 1D (`rtl_k1_backpressure_invariant`)**: Arbitrary `tready = false` backpressure stalls
    preserve the exact functional output stream across arbitrary back-to-back frames! -/
theorem rtl_k1_backpressure_invariant (frames : List (List UInt8)) (hne : ∀ f ∈ frames, f ≠ [])
    (readys : List Bool)
    (hready : countReady readys = (frames.map List.length).sum + k1ResourceGrade.latencyCycles) :
    (runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (framesToBeats frames) readys).2 =
      frames.map byteClassCountSpec := by
  rw [backpressure_stall_invariant (stepK1 k1Mask64) k1OutBeat (stepK1_freeze k1Mask64), hready]
  exact rtl_k1_ii1_throughput frames hne

/-- **Theorem 1E (`rtl_k1_input_bubble_invariant`)**: Inserting an arbitrary number `m` of
    `tvalid = false` upstream bubbles (carrying arbitrary garbage `data`/`last`) before a frame
    preserves the exact functional output `[byteClassCountSpec bs]`! -/
theorem rtl_k1_input_bubble_invariant (bs : List UInt8) (hne : bs ≠ [])
    (bubbles : List AxiBeat) (hbub : ∀ b ∈ bubbles, b.valid = false) :
    (runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (bubbles ++ frameToBeats bs)
      (List.replicate (bubbles.length + bs.length + 2) true)).2 = [byteClassCountSpec bs] := by
  have hzero : ∀ (l : List AxiBeat), (∀ b ∈ l, b.valid = false) →
      runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState l (List.replicate l.length true) =
        (k1InitState, []) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b bs' ih =>
      intro hall
      have hbv : b.valid = false := hall b (List.mem_cons_self ..)
      have hst : stepK1 k1Mask64 k1InitState b true = k1InitState := by
        simp [stepK1, k1InitState, hbv]
      rw [List.length_cons, List.replicate_succ, runStreamTrace_cons_true]
      dsimp only [k1OutBeat]
      rw [hst]
      exact ih (fun x hx => hall x (List.mem_cons_of_mem b hx))
  have hsplit := runStreamTrace_replicate_add (stepK1 k1Mask64) k1OutBeat k1InitState
    bubbles (frameToBeats bs) (bs.length + 2)
  dsimp only at hsplit
  have hadd : bubbles.length + bs.length + 2 = bubbles.length + (bs.length + 2) := by omega
  rw [hadd, hsplit, hzero bubbles hbub]
  simp only [List.nil_append]
  exact (rtl_k1_stream_sound bs hne).1

/-! ============================================================================
    SECTION 5: Pipeline 2 — `rtl_fnv1a_hash_ii1` (AXI4-Stream FNV-1a-64, L=1, II=1)
    ============================================================================ -/

/-- Clocked RTL state of `rtl_fnv1a_hash_ii1`:
    - Stage 1 (`s1*`): input AXI4-Stream capture register (clock-enabled on `inBeat.valid`),
    - Stage 2 (`hash`, `out*`): single-cycle FNV-1a-64 XOR + constant-prime shift-add multiply +
      `tlast` frame-boundary output register & immediate reset to `fnv1aOffsetBasis`
      (`total_cycles = n + 1`, `II = 1`, zero DSPs via shift-add constant multiplication). -/
structure Fnv1aRtlState where
  s1Valid  : Bool
  s1Data   : UInt8
  s1Last   : Bool
  hash     : BitVec 64
  outValid : Bool
  outData  : BitVec 64
  outLast  : Bool
  deriving DecidableEq, Repr

def fnv1aInitState : Fnv1aRtlState :=
  { s1Valid := false, s1Data := 0, s1Last := false,
    hash := fnv1aOffsetBasis, outValid := false, outData := 0#64, outLast := false }

def fnv1aOutBeat (st : Fnv1aRtlState) : AxiOutBeat :=
  { valid := st.outValid, data := st.outData, last := st.outLast }

/-- Synchronous single-cycle transition for `rtl_fnv1a_hash_ii1` (1-to-1 with SystemVerilog). -/
def stepFnv1a (prime : BitVec 64) (st : Fnv1aRtlState) (inBeat : AxiBeat) (tready : Bool) : Fnv1aRtlState :=
  if !tready then
    st
  else
    let nextS1Valid  := inBeat.valid
    let nextS1Data   := if inBeat.valid then inBeat.data else st.s1Data
    let nextS1Last   := inBeat.valid && inBeat.last
    let nextHashVal  := fnv1aStep prime st.hash st.s1Data
    let nextHash     := if st.s1Valid then (if st.s1Last then fnv1aOffsetBasis else nextHashVal) else st.hash
    let nextOutValid := st.s1Valid && st.s1Last
    let nextOutData  := if st.s1Valid && st.s1Last then nextHashVal else st.outData
    let nextOutLast  := st.s1Valid && st.s1Last
    { s1Valid  := nextS1Valid,
      s1Data   := nextS1Data,
      s1Last   := nextS1Last,
      hash     := nextHash,
      outValid := nextOutValid,
      outData  := nextOutData,
      outLast  := nextOutLast }

/-- Declared `T1_RTL_HARDWARE` resource grade for `rtl_fnv1a_hash_ii1`:
    1 pipeline latency cycle beyond streaming input (`total_cycles = n + 1`), `II = 1`,
    zero BRAM, zero DSP (constant `0x100000001b3` = `2^40 + 2^8 + 2^7 + 2^5 + 2^4 + 2^1 + 1` shift-add tree),
    264 LUT6, 140 FF (10 + 64 + 66 exact flip-flops). -/
def fnv1aResourceGrade : RtlResourceGrade :=
  { latencyCycles      := 1,
    initiationInterval := 1,
    lutEstimate        := 264,
    ffEstimate         := 140,
    bramBlocks         := 0,
    dspSlices          := 0 }

theorem stepFnv1a_freeze (prime : BitVec 64) (st : Fnv1aRtlState) (beat : AxiBeat) :
    stepFnv1a prime st beat false = st := rfl

private def fnv1aActiveHash (st : Fnv1aRtlState) : BitVec 64 :=
  if st.s1Valid then fnv1aStep fnv1aPrime st.hash st.s1Data else st.hash

private def fnv1aPendingOuts (st : Fnv1aRtlState) : List (BitVec 64) :=
  if st.s1Valid && st.s1Last then [fnv1aStep fnv1aPrime st.hash st.s1Data] else []

private def fnv1aFrameBoundary (st : Fnv1aRtlState) : Prop :=
  (st.s1Valid = false → st.hash = fnv1aOffsetBasis) ∧
  (st.s1Valid = true → st.s1Last = true)

private theorem fnv1aInitState_boundary : fnv1aFrameBoundary fnv1aInitState :=
  ⟨fun _ => rfl, (fun h => by cases h)⟩

private theorem fnv1a_feed_interior
    (rest : List UInt8) (b : UInt8) (st : Fnv1aRtlState)
    (hs1v : st.s1Valid = true) (hs1l : st.s1Last = false) :
    let res := runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat st (frameToBeats (b :: rest))
      (List.replicate (rest.length + 1) true)
    res.1.s1Valid = true ∧
    res.1.s1Last = true ∧
    fnv1aActiveHash res.1 = (b :: rest).foldl (fnv1aStep fnv1aPrime) (fnv1aActiveHash st) ∧
    res.2 = [] := by
  induction rest generalizing b st with
  | nil =>
    rw [frameToBeats, List.length_nil, Nat.zero_add, List.replicate_one, runStreamTrace_cons_true]
    dsimp only [runStreamTrace, fnv1aOutBeat]
    have hstep : stepFnv1a fnv1aPrime st { valid := true, data := b, last := true } true =
        { s1Valid  := true,
          s1Data   := b,
          s1Last   := true,
          hash     := fnv1aStep fnv1aPrime st.hash st.s1Data,
          outValid := false,
          outData  := st.outData,
          outLast  := false } := by
      simp [stepFnv1a, hs1v, hs1l]
    rw [hstep]
    refine ⟨rfl, rfl, ?_, rfl⟩
    simp [fnv1aActiveHash, hs1v]
  | cons b2 bs2 ih =>
    have hfb : frameToBeats (b :: b2 :: bs2) =
        { valid := true, data := b, last := false } :: frameToBeats (b2 :: bs2) := rfl
    have hrep : List.replicate ((b2 :: bs2).length + 1) true =
        true :: List.replicate (bs2.length + 1) true := rfl
    rw [hfb, hrep, runStreamTrace_cons_true]
    dsimp only [fnv1aOutBeat]
    let st1 := stepFnv1a fnv1aPrime st { valid := true, data := b, last := false } true
    have hst1_s1v : st1.s1Valid = true := by simp [st1, stepFnv1a]
    have hst1_s1l : st1.s1Last = false := by simp [st1, stepFnv1a]
    have hst1_outv : st1.outValid = false := by simp [st1, stepFnv1a, hs1l]
    have hst1_hash : fnv1aActiveHash st1 = fnv1aStep fnv1aPrime (fnv1aActiveHash st) b := by
      simp [st1, stepFnv1a, fnv1aActiveHash, hs1v, hs1l]
    have hih := ih b2 st1 hst1_s1v hst1_s1l
    dsimp only at hih
    let r := runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat st1 (frameToBeats (b2 :: bs2))
      (List.replicate (bs2.length + 1) true)
    change r.1.s1Valid = true ∧ r.1.s1Last = true ∧
      fnv1aActiveHash r.1 = (b :: b2 :: bs2).foldl (fnv1aStep fnv1aPrime) (fnv1aActiveHash st) ∧
      (if st1.outValid then st1.outData :: r.2 else r.2) = []
    rw [hst1_outv]
    refine ⟨hih.1, hih.2.1, ?_, hih.2.2.2⟩
    rw [hih.2.2.1, hst1_hash]
    simp only [List.foldl_cons]

private theorem fnv1a_feed_frame (f : List UInt8) (hf : f ≠ []) (st : Fnv1aRtlState)
    (hb : fnv1aFrameBoundary st) :
    let res := runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat st (frameToBeats f)
      (List.replicate f.length true)
    res.1.s1Valid = true ∧
    res.1.s1Last = true ∧
    fnv1aFrameBoundary res.1 ∧
    fnv1aActiveHash res.1 = fnv1aSpec f ∧
    res.2 ++ fnv1aPendingOuts res.1 = fnv1aPendingOuts st ++ [fnv1aSpec f] := by
  rcases hb with ⟨hinit, hs1last⟩
  cases f with
  | nil => exact absurd rfl hf
  | cons b rest =>
    cases rest with
    | nil =>
      rw [frameToBeats, List.length_singleton, List.replicate_one, runStreamTrace_cons_true]
      dsimp only [runStreamTrace, fnv1aOutBeat]
      cases hs1v : st.s1Valid with
      | false =>
        have h0 := hinit hs1v
        have hstep : stepFnv1a fnv1aPrime st { valid := true, data := b, last := true } true =
            { s1Valid  := true,
              s1Data   := b,
              s1Last   := true,
              hash     := fnv1aOffsetBasis,
              outValid := false,
              outData  := st.outData,
              outLast  := false } := by
          simp [stepFnv1a, hs1v, h0]
        rw [hstep]
        refine ⟨rfl, rfl, ⟨(fun h => by cases h), (fun _ => rfl)⟩, rfl, ?_⟩
        simp [fnv1aPendingOuts, hs1v, fnv1aSpec]
      | true =>
        have hl := hs1last hs1v
        have hstep : stepFnv1a fnv1aPrime st { valid := true, data := b, last := true } true =
            { s1Valid  := true,
              s1Data   := b,
              s1Last   := true,
              hash     := fnv1aOffsetBasis,
              outValid := true,
              outData  := fnv1aStep fnv1aPrime st.hash st.s1Data,
              outLast  := true } := by
          simp [stepFnv1a, hs1v, hl]
        rw [hstep]
        refine ⟨rfl, rfl, ⟨(fun h => by cases h), (fun _ => rfl)⟩, rfl, ?_⟩
        simp [fnv1aPendingOuts, hs1v, hl, fnv1aSpec]
    | cons b2 bs2 =>
      have hfb : frameToBeats (b :: b2 :: bs2) =
          { valid := true, data := b, last := false } :: frameToBeats (b2 :: bs2) := rfl
      have hrep : List.replicate (b :: b2 :: bs2).length true =
          true :: List.replicate (bs2.length + 1) true := rfl
      rw [hfb, hrep, runStreamTrace_cons_true]
      dsimp only [fnv1aOutBeat]
      let st1 := stepFnv1a fnv1aPrime st { valid := true, data := b, last := false } true
      have hst1_s1v : st1.s1Valid = true := by simp [st1, stepFnv1a]
      have hst1_s1l : st1.s1Last = false := by simp [st1, stepFnv1a]
      have hst1_outv : st1.outValid = st.s1Valid := by
        cases hs1v : st.s1Valid with
        | false => simp [st1, stepFnv1a, hs1v]
        | true => simp [st1, stepFnv1a, hs1v, hs1last hs1v]
      have hst1_outd : st.s1Valid = true → st1.outData = fnv1aStep fnv1aPrime st.hash st.s1Data := by
        intro hs1v
        simp [st1, stepFnv1a, hs1v, hs1last hs1v]
      have hst1_hash : fnv1aActiveHash st1 = fnv1aStep fnv1aPrime fnv1aOffsetBasis b := by
        cases hs1v : st.s1Valid with
        | false =>
          have h0 := hinit hs1v
          simp [st1, stepFnv1a, fnv1aActiveHash, hs1v, h0]
        | true =>
          have hl := hs1last hs1v
          simp [st1, stepFnv1a, fnv1aActiveHash, hs1v, hl]
      have hih := fnv1a_feed_interior bs2 b2 st1 hst1_s1v hst1_s1l
      dsimp only at hih
      let r := runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat st1 (frameToBeats (b2 :: bs2))
        (List.replicate (bs2.length + 1) true)
      change r.1.s1Valid = true ∧ r.1.s1Last = true ∧ fnv1aFrameBoundary r.1 ∧
        fnv1aActiveHash r.1 = fnv1aSpec (b :: b2 :: bs2) ∧
        (if st1.outValid then st1.outData :: r.2 else r.2) ++ fnv1aPendingOuts r.1 =
          fnv1aPendingOuts st ++ [fnv1aSpec (b :: b2 :: bs2)]
      refine ⟨hih.1, hih.2.1,
        ⟨(fun h => by rw [hih.1] at h; cases h), (fun _ => hih.2.1)⟩,
        ?_, ?_⟩
      · rw [hih.2.2.1, hst1_hash]; simp only [fnv1aSpec, List.foldl_cons]
      · have hpend_r : fnv1aPendingOuts r.1 = [fnv1aSpec (b :: b2 :: bs2)] := by
          unfold fnv1aPendingOuts
          rw [hih.1, hih.2.1]
          have heq : fnv1aStep fnv1aPrime r.1.hash r.1.s1Data = fnv1aActiveHash r.1 := by
            unfold fnv1aActiveHash; rw [hih.1]; rfl
          rw [heq, hih.2.2.1, hst1_hash]
          simp only [fnv1aSpec, List.foldl_cons, Bool.true_and, ↓reduceIte]
        rw [hpend_r, hih.2.2.2, hst1_outv]
        unfold fnv1aPendingOuts
        cases hs1v : st.s1Valid with
        | false => simp
        | true => simp [hst1_outd hs1v, hs1last hs1v]

private theorem fnv1a_drain1 (st : Fnv1aRtlState) (hb : fnv1aFrameBoundary st) :
    let res := runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat st [] (List.replicate 1 true)
    res.2 = fnv1aPendingOuts st ∧
    res.1.s1Valid = false ∧
    res.1.hash = fnv1aOffsetBasis ∧
    (st.s1Valid = true →
      res.1.outValid = true ∧ res.1.outData = fnv1aActiveHash st ∧ res.1.outLast = true) := by
  rcases hb with ⟨hinit, hs1last⟩
  simp only [List.replicate_one, runStreamTrace, stepFnv1a, fnv1aOutBeat, idleBeat,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_and, fnv1aPendingOuts, fnv1aActiveHash]
  cases hs1v : st.s1Valid with
  | false =>
    have h0 := hinit hs1v
    rw [h0]
    simp
  | true =>
    have hl := hs1last hs1v
    rw [hl]
    simp

private theorem fnv1a_feed_frames (frames : List (List UInt8)) (hne : ∀ f ∈ frames, f ≠ [])
    (st : Fnv1aRtlState) (hb : fnv1aFrameBoundary st) :
    let beats := framesToBeats frames
    let res := runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat st beats (List.replicate beats.length true)
    fnv1aFrameBoundary res.1 ∧
    res.2 ++ fnv1aPendingOuts res.1 = fnv1aPendingOuts st ++ frames.map fnv1aSpec := by
  induction frames generalizing st with
  | nil =>
    simp [framesToBeats, runStreamTrace, hb]
  | cons f fs ih =>
    have hf : f ≠ [] := hne f (List.mem_cons_self ..)
    have hfs : ∀ g ∈ fs, g ≠ [] := fun g hg => hne g (List.mem_cons_of_mem f hg)
    have hsplit := runStreamTrace_replicate_add (stepFnv1a fnv1aPrime) fnv1aOutBeat st
      (frameToBeats f) (framesToBeats fs) (framesToBeats fs).length
    dsimp only at hsplit
    change let res := runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat st (frameToBeats f ++ framesToBeats fs)
             (List.replicate (frameToBeats f ++ framesToBeats fs).length true)
           fnv1aFrameBoundary res.1 ∧
             res.2 ++ fnv1aPendingOuts res.1 = fnv1aPendingOuts st ++ (f :: fs).map fnv1aSpec
    rw [List.length_append, hsplit]
    dsimp only
    have h1 := fnv1a_feed_frame f hf st hb
    dsimp only at h1
    rw [← frameToBeats_length f] at h1
    have h2 := ih hfs
      (runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat st (frameToBeats f)
        (List.replicate (frameToBeats f).length true)).1 h1.2.2.1
    dsimp only at h2
    refine ⟨h2.1, ?_⟩
    rw [List.append_assoc, h2.2, ← List.append_assoc, h1.2.2.2.2, List.append_assoc]
    rfl

/-- **Theorem 2A (`rtl_fnv1a_stream_sound`)**: For ANY non-empty byte stream `bs`,
    `rtl_fnv1a_hash_ii1` produces the EXACT portable `fnv1aSpec bs` in `bs.length + 1` cycles! -/
theorem rtl_fnv1a_stream_sound (bs : List UInt8) (hne : bs ≠ []) :
    let res := runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (frameToBeats bs)
      (List.replicate (bs.length + 1) true)
    res.2 = [fnv1aSpec bs] ∧
    res.1.outValid = true ∧
    res.1.outData = fnv1aSpec bs ∧
    res.1.outLast = true := by
  have hdrain := runStreamTrace_beats_drain (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (frameToBeats bs) 1
  dsimp only at hdrain
  rw [frameToBeats_length] at hdrain
  dsimp only
  rw [hdrain]
  have hf := fnv1a_feed_frame bs hne fnv1aInitState fnv1aInitState_boundary
  dsimp only at hf
  have hd := fnv1a_drain1
    (runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (frameToBeats bs)
      (List.replicate bs.length true)).1 hf.2.2.1
  dsimp only at hd
  have hout := hd.2.2.2 hf.1
  refine ⟨?_, hout.1, ?_, hout.2.2⟩
  · rw [hd.1, hf.2.2.2.2]; rfl
  · rw [hout.2.1, hf.2.2.2.1]

private theorem fnv1a_no_early_output (bs : List UInt8) (hne : bs ≠ []) (k : Nat)
    (hk : k < bs.length + 1) :
    (runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (frameToBeats bs)
      (List.replicate k true)).2 = [] := by
  have hprefix : ∀ (m : Nat) (st : Fnv1aRtlState) (beats : List AxiBeat),
      st.s1Last = false →
      (∀ b ∈ beats.take m, b.last = false) →
      let r := runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat st beats (List.replicate m true)
      r.1.s1Last = false ∧ r.2 = [] := by
    intro m
    induction m with
    | zero =>
      intro st beats hs1l _
      exact ⟨hs1l, rfl⟩
    | succ j ih =>
      intro st beats hs1l hall
      rw [List.replicate_succ]
      cases beats with
      | nil =>
        rw [runStreamTrace_nil_true]
        dsimp only [fnv1aOutBeat]
        have hstep_s1l : (stepFnv1a fnv1aPrime st idleBeat true).s1Last = false := by
          simp [stepFnv1a, idleBeat]
        have hstep_out : (stepFnv1a fnv1aPrime st idleBeat true).outValid = false := by
          simp [stepFnv1a, hs1l]
        have hih := ih (stepFnv1a fnv1aPrime st idleBeat true) [] hstep_s1l (by simp)
        dsimp only at hih
        rw [hstep_out]
        exact ⟨hih.1, hih.2⟩
      | cons hd tl =>
        rw [runStreamTrace_cons_true]
        dsimp only [fnv1aOutBeat]
        have hhd_last : hd.last = false := hall hd (by simp)
        have htl_last : ∀ b ∈ tl.take j, b.last = false := fun b hb => hall b (by simp [hb])
        have hstep_s1l : (stepFnv1a fnv1aPrime st hd true).s1Last = false := by
          simp [stepFnv1a, hhd_last]
        have hstep_out : (stepFnv1a fnv1aPrime st hd true).outValid = false := by
          simp [stepFnv1a, hs1l]
        have hih := ih (stepFnv1a fnv1aPrime st hd true) tl hstep_s1l htl_last
        dsimp only at hih
        rw [hstep_out]
        exact ⟨hih.1, hih.2⟩
  have htake_last_false : ∀ (l : List UInt8) (m : Nat), m < l.length →
      ∀ b ∈ (frameToBeats l).take m, b.last = false := by
    intro l
    induction l with
    | nil => intro m hm; simp at hm
    | cons x xs ih =>
      intro m hm b hb
      cases m with
      | zero => simp at hb
      | succ m' =>
        cases xs with
        | nil => simp at hm
        | cons x2 xs2 =>
          simp only [frameToBeats, List.take_succ_cons, List.mem_cons] at hb
          rcases hb with rfl | hrest
          · rfl
          · exact ih m' (by simp at hm; omega) b hrest
  by_cases hlt : k < bs.length
  · exact (hprefix k fnv1aInitState (frameToBeats bs) rfl (htake_last_false bs k hlt)).2
  · have hkeq : k = bs.length := by omega
    subst hkeq
    have hf := fnv1a_feed_frame bs hne fnv1aInitState fnv1aInitState_boundary
    dsimp only at hf
    let r := runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (frameToBeats bs)
      (List.replicate bs.length true)
    have hlen_eq : r.2.length + (fnv1aPendingOuts r.1).length = 1 := by
      have h := congrArg List.length hf.2.2.2.2
      simpa [r, fnv1aPendingOuts, fnv1aInitState] using h
    have hpend_len : (fnv1aPendingOuts r.1).length = 1 := by
      unfold fnv1aPendingOuts
      rw [hf.1, hf.2.1]
      rfl
    rw [hpend_len] at hlen_eq
    cases hr2 : r.2
    · rfl
    · rw [hr2] at hlen_eq; simp at hlen_eq

/-- **Theorem 2B (`rtl_fnv1a_exact_latency`)**: Exact cycle latency `total_cycles = n + 1`
    when `tready = true` (zero outputs on all cycles `k < n + 1`, and valid frame hash
    on exact cycle `n + 1`). -/
theorem rtl_fnv1a_exact_latency (bs : List UInt8) (hne : bs ≠ []) :
    (∀ k < bs.length + fnv1aResourceGrade.latencyCycles,
      (runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (frameToBeats bs)
        (List.replicate k true)).2 = []) ∧
    let rFinal := runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (frameToBeats bs)
      (List.replicate (bs.length + fnv1aResourceGrade.latencyCycles) true)
    rFinal.1.outValid = true ∧
    rFinal.1.outData = fnv1aSpec bs ∧
    rFinal.1.outLast = true ∧
    rFinal.2 = [fnv1aSpec bs] := by
  have hs := rtl_fnv1a_stream_sound bs hne
  dsimp only [fnv1aResourceGrade] at hs ⊢
  exact ⟨fun k hk => fnv1a_no_early_output bs hne k hk, hs.2.1, hs.2.2.1, hs.2.2.2, hs.1⟩

/-- **Theorem 2C (`rtl_fnv1a_ii1_throughput`)**: Sustained Initiation Interval `II = 1`!
    Any sequence of back-to-back non-empty frames concatenated with ZERO idle cycles
    produces `frames.map fnv1aSpec` in exactly `totalBytes + 1` cycles (1 byte/cycle). -/
theorem rtl_fnv1a_ii1_throughput (frames : List (List UInt8)) (hne : ∀ f ∈ frames, f ≠ []) :
    let totalBytes := (frames.map List.length).sum
    (runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (framesToBeats frames)
      (List.replicate (totalBytes + fnv1aResourceGrade.latencyCycles) true)).2 =
      frames.map fnv1aSpec := by
  have hdrain := runStreamTrace_beats_drain (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState
    (framesToBeats frames) 1
  dsimp only [fnv1aResourceGrade] at hdrain ⊢
  rw [framesToBeats_length] at hdrain
  rw [hdrain]
  dsimp only
  have hf := fnv1a_feed_frames frames hne fnv1aInitState fnv1aInitState_boundary
  dsimp only at hf
  rw [framesToBeats_length] at hf
  have hd := fnv1a_drain1
    (runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (framesToBeats frames)
      (List.replicate (frames.map List.length).sum true)).1 hf.1
  dsimp only at hd
  rw [hd.1, hf.2]
  rfl

/-- **Theorem 2D (`rtl_fnv1a_backpressure_invariant`)**: Arbitrary `tready = false` backpressure stalls
    preserve the exact functional output stream across arbitrary back-to-back frames! -/
theorem rtl_fnv1a_backpressure_invariant (frames : List (List UInt8)) (hne : ∀ f ∈ frames, f ≠ [])
    (readys : List Bool)
    (hready : countReady readys = (frames.map List.length).sum + fnv1aResourceGrade.latencyCycles) :
    (runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (framesToBeats frames) readys).2 =
      frames.map fnv1aSpec := by
  rw [backpressure_stall_invariant (stepFnv1a fnv1aPrime) fnv1aOutBeat (stepFnv1a_freeze fnv1aPrime), hready]
  exact rtl_fnv1a_ii1_throughput frames hne

/-- **Theorem 2E (`rtl_fnv1a_input_bubble_invariant`)**: Upstream `tvalid = false` bubbles
    preserve exact functional output `[fnv1aSpec bs]`. -/
theorem rtl_fnv1a_input_bubble_invariant (bs : List UInt8) (hne : bs ≠ [])
    (bubbles : List AxiBeat) (hbub : ∀ b ∈ bubbles, b.valid = false) :
    (runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (bubbles ++ frameToBeats bs)
      (List.replicate (bubbles.length + bs.length + 1) true)).2 = [fnv1aSpec bs] := by
  have hzero : ∀ (l : List AxiBeat), (∀ b ∈ l, b.valid = false) →
      runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState l (List.replicate l.length true) =
        (fnv1aInitState, []) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b bs' ih =>
      intro hall
      have hbv : b.valid = false := hall b (List.mem_cons_self ..)
      have hst : stepFnv1a fnv1aPrime fnv1aInitState b true = fnv1aInitState := by
        simp [stepFnv1a, fnv1aInitState, hbv]
      rw [List.length_cons, List.replicate_succ, runStreamTrace_cons_true]
      dsimp only [fnv1aOutBeat]
      rw [hst]
      exact ih (fun x hx => hall x (List.mem_cons_of_mem b hx))
  have hsplit := runStreamTrace_replicate_add (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState
    bubbles (frameToBeats bs) (bs.length + 1)
  dsimp only at hsplit
  have hadd : bubbles.length + bs.length + 1 = bubbles.length + (bs.length + 1) := by omega
  rw [hadd, hsplit, hzero bubbles hbub]
  simp only [List.nil_append]
  exact (rtl_fnv1a_stream_sound bs hne).1

/-! ============================================================================
    SECTION 6: Fail-Closed Negative Controls (4 Mathematical Refutations)
    ============================================================================ -/

/-- **Negative Control 1 (`neg_corrupted_k1_lut_mask_refuted`)**:
    A 1-bit corruption of the 64-bit LUT6 mask (clearing bit 10 = `'\n'`) is mathematically
    refuted against `byteClassCountSpec` on witness `[0x0A]`. -/
def k1CorruptedMask64 : BitVec 64 := k1Mask64 ^^^ (1#64 <<< 10)

theorem neg_corrupted_k1_lut_mask_refuted :
    ¬ (∀ bs : List UInt8, bs ≠ [] →
        (runStreamTrace (stepK1 k1CorruptedMask64) k1OutBeat k1InitState (frameToBeats bs)
          (List.replicate (bs.length + 2) true)).2 = [byteClassCountSpec bs]) := by
  intro hall
  have h := hall [0x0A] (by decide)
  have hne : (runStreamTrace (stepK1 k1CorruptedMask64) k1OutBeat k1InitState (frameToBeats [0x0A])
      (List.replicate 3 true)).2 ≠ [byteClassCountSpec [0x0A]] := by
    decide
  exact hne h

/-- Buggy K1 transition that FORGETS to reset `acc := 0#64` on `s1Last = true`. -/
def stepK1BuggyNoReset (mask : BitVec 64) (st : K1RtlState) (inBeat : AxiBeat) (tready : Bool) : K1RtlState :=
  if !tready then
    st
  else
    let nextS1Valid  := inBeat.valid
    let nextS1Match  := inBeat.valid && lut64Match mask inBeat.data
    let nextS1Last   := inBeat.valid && inBeat.last
    let nextAccVal   := if st.s1Match then st.acc + 1#64 else st.acc
    -- BUG: missing `if st.s1Last then 0#64 else nextAccVal` reset!
    let nextAcc      := if st.s1Valid then nextAccVal else st.acc
    let nextS2Valid  := st.s1Valid && st.s1Last
    let nextS2Count  := if st.s1Valid && st.s1Last then nextAccVal else st.s2Count
    let nextS2Last   := st.s1Valid && st.s1Last
    let nextOutValid := st.s2Valid
    let nextOutData  := if st.s2Valid then st.s2Count else st.outData
    let nextOutLast  := st.s2Valid && st.s2Last
    { s1Valid  := nextS1Valid,
      s1Match  := nextS1Match,
      s1Last   := nextS1Last,
      acc      := nextAcc,
      s2Valid  := nextS2Valid,
      s2Count  := nextS2Count,
      s2Last   := nextS2Last,
      outValid := nextOutValid,
      outData  := nextOutData,
      outLast  := nextOutLast }

/-- **Negative Control 2 (`neg_missing_tlast_reset_breaks_back_to_back_frames`)**:
    Omitting `tlast` accumulator reset breaks back-to-back frame isolation:
    on `frames = [[0x0A], [0x0A]]`, spec is `[1, 1]` while buggy RTL outputs `[1, 2]`. -/
theorem neg_missing_tlast_reset_breaks_back_to_back_frames :
    ¬ (∀ frames : List (List UInt8), (∀ f ∈ frames, f ≠ []) →
        (runStreamTrace (stepK1BuggyNoReset k1Mask64) k1OutBeat k1InitState (framesToBeats frames)
          (List.replicate ((frames.map List.length).sum + 2) true)).2 =
        frames.map byteClassCountSpec) := by
  intro hall
  have h := hall [[0x0A], [0x0A]] (by decide)
  have hne : (runStreamTrace (stepK1BuggyNoReset k1Mask64) k1OutBeat k1InitState
      (framesToBeats [[0x0A], [0x0A]]) (List.replicate 4 true)).2 ≠
      [[0x0A], [0x0A]].map byteClassCountSpec := by
    decide
  exact hne h

/-- Buggy K1 transition that advances Stage 1 even when `tready = false` (overwriting/dropping
    the in-flight beat during a backpressure stall!). -/
def stepK1BuggyDropOnStall (mask : BitVec 64) (st : K1RtlState) (inBeat : AxiBeat) (tready : Bool) : K1RtlState :=
  if !tready then
    -- BUG: overwrites s1 with idleBeat instead of freezing s1!
    { st with s1Valid := inBeat.valid, s1Match := inBeat.valid && lut64Match mask inBeat.data,
              s1Last := inBeat.valid && inBeat.last }
  else
    stepK1 mask st inBeat true

/-- **Negative Control 3 (`neg_dropped_beat_under_backpressure_refuted`)**:
    A buggy RTL pipeline that fails to freeze Stage 1 under `tready = false` drops an in-flight
    beat and violates backpressure stall invariance on `bs = [0x0A, 0x24]` under `[true, false, true, true, true]`. -/
theorem neg_dropped_beat_under_backpressure_refuted :
    ¬ (∀ (bs : List UInt8) (_hne : bs ≠ []) (readys : List Bool),
        countReady readys = bs.length + 2 →
        (runStreamTrace (stepK1BuggyDropOnStall k1Mask64) k1OutBeat k1InitState (frameToBeats bs) readys).2 =
        [byteClassCountSpec bs]) := by
  intro hall
  have h := hall [0x0A, 0x24] (by decide) [true, false, true, true, true] (by decide)
  have hne : (runStreamTrace (stepK1BuggyDropOnStall k1Mask64) k1OutBeat k1InitState
      (frameToBeats [0x0A, 0x24]) [true, false, true, true, true]).2 ≠
      [byteClassCountSpec [0x0A, 0x24]] := by
    decide
  exact hne h

/-- Buggy FNV-1a transition that FORGETS to reset `hash := fnv1aOffsetBasis` on `s1Last = true`. -/
def stepFnv1aBuggyNoReset (prime : BitVec 64) (st : Fnv1aRtlState) (inBeat : AxiBeat) (tready : Bool) : Fnv1aRtlState :=
  if !tready then
    st
  else
    let nextS1Valid  := inBeat.valid
    let nextS1Data   := if inBeat.valid then inBeat.data else st.s1Data
    let nextS1Last   := inBeat.valid && inBeat.last
    let nextHashVal  := fnv1aStep prime st.hash st.s1Data
    -- BUG: missing `if st.s1Last then fnv1aOffsetBasis else nextHashVal` reset!
    let nextHash     := if st.s1Valid then nextHashVal else st.hash
    let nextOutValid := st.s1Valid && st.s1Last
    let nextOutData  := if st.s1Valid && st.s1Last then nextHashVal else st.outData
    let nextOutLast  := st.s1Valid && st.s1Last
    { s1Valid  := nextS1Valid,
      s1Data   := nextS1Data,
      s1Last   := nextS1Last,
      hash     := nextHash,
      outValid := nextOutValid,
      outData  := nextOutData,
      outLast  := nextOutLast }

/-- **Negative Control 4 (`neg_missing_fnv1a_tlast_reset_refuted`)**:
    Omitting FNV-1a `tlast` offset-basis reset breaks back-to-back frame isolation
    on `frames = [[0x41], [0x41]]`. -/
theorem neg_missing_fnv1a_tlast_reset_refuted :
    ¬ (∀ frames : List (List UInt8), (∀ f ∈ frames, f ≠ []) →
        (runStreamTrace (stepFnv1aBuggyNoReset fnv1aPrime) fnv1aOutBeat fnv1aInitState
          (framesToBeats frames) (List.replicate ((frames.map List.length).sum + 1) true)).2 =
        frames.map fnv1aSpec) := by
  intro hall
  have h := hall [[0x41], [0x41]] (by decide)
  have hne : (runStreamTrace (stepFnv1aBuggyNoReset fnv1aPrime) fnv1aOutBeat fnv1aInitState
      (framesToBeats [[0x41], [0x41]]) (List.replicate 3 true)).2 ≠
      [[0x41], [0x41]].map fnv1aSpec := by
    decide
  exact hne h

/-! ============================================================================
    SECTION 7: Master `T1_RTL_HARDWARE` Certificate Theorem
    ============================================================================ -/

/-- Master certificate theorem bundling all positive soundness, exact-latency, `II = 1`,
    backpressure-invariance, input-bubble-invariance, LUT6-equivalence, and fail-closed
    negative control theorems for single-root `leanexport` + `nanoda_bin` (8 MB stack) checking. -/
theorem fpga_rtl_pipeline_master_certificate :
    (∀ b : UInt8, lut64Match k1Mask64 b = isRespWireCtrlByte b) ∧
    (∀ bs : List UInt8, bs ≠ [] →
      (∀ k < bs.length + k1ResourceGrade.latencyCycles,
        (runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (frameToBeats bs)
          (List.replicate k true)).2 = []) ∧
      let r := runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (frameToBeats bs)
        (List.replicate (bs.length + k1ResourceGrade.latencyCycles) true)
      r.1.outValid = true ∧ r.1.outData = byteClassCountSpec bs ∧ r.1.outLast = true ∧
      r.2 = [byteClassCountSpec bs]) ∧
    (∀ frames : List (List UInt8), (∀ f ∈ frames, f ≠ []) →
      ∀ readys : List Bool, countReady readys = (frames.map List.length).sum + k1ResourceGrade.latencyCycles →
      (runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (framesToBeats frames) readys).2 =
        frames.map byteClassCountSpec) ∧
    (∀ bs : List UInt8, bs ≠ [] → ∀ bubbles : List AxiBeat, (∀ b ∈ bubbles, b.valid = false) →
      (runStreamTrace (stepK1 k1Mask64) k1OutBeat k1InitState (bubbles ++ frameToBeats bs)
        (List.replicate (bubbles.length + bs.length + 2) true)).2 = [byteClassCountSpec bs]) ∧
    (∀ bs : List UInt8, bs ≠ [] →
      (∀ k < bs.length + fnv1aResourceGrade.latencyCycles,
        (runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (frameToBeats bs)
          (List.replicate k true)).2 = []) ∧
      let r := runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (frameToBeats bs)
        (List.replicate (bs.length + fnv1aResourceGrade.latencyCycles) true)
      r.1.outValid = true ∧ r.1.outData = fnv1aSpec bs ∧ r.1.outLast = true ∧
      r.2 = [fnv1aSpec bs]) ∧
    (∀ frames : List (List UInt8), (∀ f ∈ frames, f ≠ []) →
      ∀ readys : List Bool, countReady readys = (frames.map List.length).sum + fnv1aResourceGrade.latencyCycles →
      (runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (framesToBeats frames) readys).2 =
        frames.map fnv1aSpec) ∧
    (∀ bs : List UInt8, bs ≠ [] → ∀ bubbles : List AxiBeat, (∀ b ∈ bubbles, b.valid = false) →
      (runStreamTrace (stepFnv1a fnv1aPrime) fnv1aOutBeat fnv1aInitState (bubbles ++ frameToBeats bs)
        (List.replicate (bubbles.length + bs.length + 1) true)).2 = [fnv1aSpec bs]) ∧
    (k1ResourceGrade.initiationInterval = 1 ∧ fnv1aResourceGrade.initiationInterval = 1) ∧
    (¬ (∀ bs : List UInt8, bs ≠ [] →
        (runStreamTrace (stepK1 k1CorruptedMask64) k1OutBeat k1InitState (frameToBeats bs)
          (List.replicate (bs.length + 2) true)).2 = [byteClassCountSpec bs])) ∧
    (¬ (∀ frames : List (List UInt8), (∀ f ∈ frames, f ≠ []) →
        (runStreamTrace (stepK1BuggyNoReset k1Mask64) k1OutBeat k1InitState (framesToBeats frames)
          (List.replicate ((frames.map List.length).sum + 2) true)).2 =
        frames.map byteClassCountSpec)) ∧
    (¬ (∀ (bs : List UInt8) (_hne : bs ≠ []) (readys : List Bool),
        countReady readys = bs.length + 2 →
        (runStreamTrace (stepK1BuggyDropOnStall k1Mask64) k1OutBeat k1InitState (frameToBeats bs) readys).2 =
        [byteClassCountSpec bs])) ∧
    (¬ (∀ frames : List (List UInt8), (∀ f ∈ frames, f ≠ []) →
        (runStreamTrace (stepFnv1aBuggyNoReset fnv1aPrime) fnv1aOutBeat fnv1aInitState
          (framesToBeats frames) (List.replicate ((frames.map List.length).sum + 1) true)).2 =
        frames.map fnv1aSpec)) :=
  ⟨lut64Match_k1Mask64_eq_isRespWireCtrlByte,
   rtl_k1_exact_latency,
   rtl_k1_backpressure_invariant,
   rtl_k1_input_bubble_invariant,
   rtl_fnv1a_exact_latency,
   rtl_fnv1a_backpressure_invariant,
   rtl_fnv1a_input_bubble_invariant,
   ⟨rfl, rfl⟩,
   neg_corrupted_k1_lut_mask_refuted,
   neg_missing_tlast_reset_breaks_back_to_back_frames,
   neg_dropped_beat_under_backpressure_refuted,
   neg_missing_fnv1a_tlast_reset_refuted⟩

end FpgaRtlPipelineSem
