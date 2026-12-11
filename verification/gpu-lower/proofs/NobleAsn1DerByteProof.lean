/-
  NobleAsn1DerByteProof.lean — Wave 26 Track 5 (`spec-synth-ux`)
  Pure Lean 4.35 Reflective Machine-Byte Proof for X.509 / ITU-T X.690 ASN.1 DER
  Structural TLV Security Gate (< 250 LOC, zero per-instruction decode/step lemmas).
  Imports ONLY `NobleBaseDefs` and `NobleReflectiveExecCertSem`; axioms ⊆ `[propext, Classical.choice, Quot.sound]`.
-/
import NobleBaseDefs
import NobleReflectiveExecCertSem

namespace NobleAsn1DerByteProof
open NobleBaseDefs NobleReflectiveExecCertSem

/-! ### 1. Branch-Free Unsigned Comparison & Non-Vacuity Witness (`56` B input `[rdi + 0..48]`) -/

def ult64Msb (x y : BitVec 64) : BitVec 64 :=
  let d := x - y; (d ^^^ ((d ^^^ y) &&& (x ^^^ y))) >>> 63

def ult64MsbSym (x y : SymExpr64) : SymExpr64 :=
  let d := .sub64 x y; .shr64 (.xor64 d (.and64 (.xor64 d y) (.xor64 x y))) 63

private def mkDerWitnessState (ptr : BitVec 64) (mem0 : Mem) : MachineState :=
  let z : XmmVal := { w0 := 0#32, w1 := 0#32, w2 := 0#32, w3 := 0#32 }
  { pc := 0, mem := mem0, readable := [(ptr, 56#64)], writable := [], stackUsed := 8, maxStack := 8, halted := false
    gprs := { rax := 0#64, rcx := 0#64, rdx := 0#64, rbx := 0#64, rsp := 0#64, rbp := 0#64,
              rsi := 0#64, rdi := ptr,  r8  := 0#64, r9  := 0#64, r10 := 0#64, r11 := 0#64,
              r12 := 0#64, r13 := 0#64, r14 := 0#64, r15 := 0#64 }
    xmms := { x0 := z, x1 := z, x2 := z, x3 := z, x4 := z, x5 := z, x6 := z, x7 := z } }

private theorem mkDerWitness_bounds (ptr : BitVec 64) (mem0 : Mem)
    (b : MemBoundSpec) (hb : b ∈ [{ baseReg := .rdi, byteLen := 56, isWritable := false }])
    (disp : Nat) (hd : disp + 8 ≤ b.byteLen) :
    let st0 := mkDerWitnessState ptr mem0
    let addr := if disp == 0 then st0.gprs.get b.baseReg else st0.gprs.get b.baseReg + BitVec.ofNat 64 disp
    inAnyRangeSpanB addr 8 st0.readable = true ∧
    (b.isWritable = true → inAnyRangeSpanB addr 8 st0.writable = true) := by
  cases hb with
  | head =>
    dsimp only at hd
    dsimp only [mkDerWitnessState, GprFile.get, inAnyRangeSpanB, inRangeSpanB, Bool.or_false]
    refine ⟨?_, fun h => nomatch h⟩
    have h8 : BitVec.ule 8#64 56#64 = true := rfl
    have hdisp : disp ≤ 48 := by omega
    by_cases hz : disp = 0
    · simp [hz, h8]
    · have hne : (disp == 0) = false := beq_false_of_ne hz
      have hsub : (ptr + BitVec.ofNat 64 disp) - ptr = BitVec.ofNat 64 disp := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have hule : BitVec.ule (BitVec.ofNat 64 disp) 48#64 = true := by
        rw [BitVec.ule_iff_toNat_le]; simp only [BitVec.toNat_ofNat]; change disp % 2 ^ 64 ≤ 48; omega
      simp [hne, h8, hsub, hule]
  | tail _ h => cases h

/-! ### 2. Constant-Time X.690 ASN.1 DER TLV Structural Gate (148 B, 46 Instrs) -/

/-- Exact 148-byte branch-free System V AMD64 machine code for `asn1_der_gate(const u64 in[7])`.
Reads `(hdr_flags, is_long_form, content_len, hdr_len, rem_buf_len, depth, trailing_bytes)` from
`[rdi + 0..48]`; returns `rax = 0` iff zero header flags (no indefinite `0x80`, no `0xFF`/len>4,
no high-tag overflow, no leading-zero length), minimal long-form (`is_long => content_len >= 128`),
no `u64` wrap on `hdr_len + content_len`, `hdr_len + content_len <= rem_buf_len`, `depth <= 31`,
and `trailing_bytes == 0`. -/
def asn1DerGateCodeBytes : List UInt8 :=
  [ 0x48, 0x8b, 0x07, 0x48, 0x8b, 0x4f, 0x28, 0x48, 0xc1, 0xe9, 0x05, 0x48, 0x09, 0xc8, 0x48, 0x8b,
    0x4f, 0x30, 0x48, 0x09, 0xc8, 0x48, 0x8b, 0x77, 0x08, 0x48, 0x8b, 0x57, 0x10, 0x4d, 0x31, 0xc0,
    0x49, 0x29, 0xf0, 0x49, 0x09, 0xf0, 0x49, 0xc1, 0xe8, 0x3f, 0x49, 0x89, 0xd2, 0x49, 0xc1, 0xea,
    0x07, 0x4d, 0x31, 0xc9, 0x4d, 0x29, 0xd1, 0x4d, 0x09, 0xd1, 0x49, 0xc1, 0xe9, 0x3f, 0x4d, 0x31,
    0xc1, 0x4d, 0x21, 0xc8, 0x4c, 0x09, 0xc0, 0x48, 0x8b, 0x4f, 0x18, 0x4c, 0x8b, 0x47, 0x20, 0x48,
    0x89, 0xce, 0x48, 0x01, 0xd6, 0x49, 0x89, 0xf1, 0x49, 0x29, 0xc9, 0x4d, 0x89, 0xca, 0x49, 0x31,
    0xca, 0x49, 0x89, 0xf3, 0x49, 0x31, 0xcb, 0x4d, 0x21, 0xda, 0x4d, 0x31, 0xd1, 0x49, 0xc1, 0xe9,
    0x3f, 0x4c, 0x09, 0xc8, 0x4d, 0x89, 0xc1, 0x49, 0x29, 0xf1, 0x4d, 0x89, 0xca, 0x49, 0x31, 0xf2,
    0x4d, 0x89, 0xc3, 0x49, 0x31, 0xf3, 0x4d, 0x21, 0xda, 0x4d, 0x31, 0xd1, 0x49, 0xc1, 0xe9, 0x3f,
    0x4c, 0x09, 0xc8, 0xc3 ]

def asn1DerGateSpec (hdrFlags isLong contentLen hdrLen remBuf depth trailing : BitVec 64) : BitVec 64 :=
  let nzLong := (((0#64 - isLong) ||| isLong) >>> 63)
  let c128   := contentLen >>> 7
  let ge128  := (((0#64 - c128) ||| c128) >>> 63)
  let nonMin := nzLong &&& (ge128 ^^^ nzLong)
  let total  := hdrLen + contentLen
  ((((hdrFlags ||| (depth >>> 5)) ||| trailing) ||| nonMin) ||| ult64Msb total hdrLen) ||| ult64Msb remBuf total

def asn1DerExpectedRetSym : SymExpr64 :=
  let hdrFlags   : SymExpr64 := .memLoad64 .rdi 0
  let isLong     : SymExpr64 := .memLoad64 .rdi 8
  let contentLen : SymExpr64 := .memLoad64 .rdi 16
  let hdrLen     : SymExpr64 := .memLoad64 .rdi 24
  let remBuf     : SymExpr64 := .memLoad64 .rdi 32
  let depth      : SymExpr64 := .memLoad64 .rdi 40
  let trailing   : SymExpr64 := .memLoad64 .rdi 48
  let z8         : SymExpr64 := .xor64 (.initGpr .r8) (.initGpr .r8)
  let nzLong     : SymExpr64 := .shr64 (.or64 (.sub64 z8 isLong) isLong) 63
  let c128       : SymExpr64 := .shr64 contentLen 7
  let z9         : SymExpr64 := .xor64 (.initGpr .r9) (.initGpr .r9)
  let ge128      : SymExpr64 := .shr64 (.or64 (.sub64 z9 c128) c128) 63
  let nonMin     : SymExpr64 := .and64 nzLong (.xor64 ge128 nzLong)
  let total      : SymExpr64 := .add64 hdrLen contentLen
  .or64 (.or64 (.or64 (.or64 (.or64 hdrFlags (.shr64 depth 5)) trailing) nonMin)
    (ult64MsbSym total hdrLen)) (ult64MsbSym remBuf total)

def asn1DerSymEvents : List SymCtEvent :=
  [ .fetchPc 0, .memLoad .rdi 0 8, .fetchPc 3, .memLoad .rdi 40 8, .fetchPc 7, .fetchPc 11,
    .fetchPc 14, .memLoad .rdi 48 8, .fetchPc 18, .fetchPc 21, .memLoad .rdi 8 8,
    .fetchPc 25, .memLoad .rdi 16 8, .fetchPc 29, .fetchPc 32, .fetchPc 35, .fetchPc 38,
    .fetchPc 42, .fetchPc 45, .fetchPc 49, .fetchPc 52, .fetchPc 55, .fetchPc 58, .fetchPc 62,
    .fetchPc 65, .fetchPc 68, .fetchPc 71, .memLoad .rdi 24 8, .fetchPc 75, .memLoad .rdi 32 8,
    .fetchPc 79, .fetchPc 82, .fetchPc 85, .fetchPc 88, .fetchPc 91, .fetchPc 94, .fetchPc 97,
    .fetchPc 100, .fetchPc 103, .fetchPc 106, .fetchPc 109, .fetchPc 113, .fetchPc 116,
    .fetchPc 119, .fetchPc 122, .fetchPc 125, .fetchPc 128, .fetchPc 131, .fetchPc 134,
    .fetchPc 137, .fetchPc 140, .fetchPc 144, .fetchPc 147 ]

def asn1DerCtTrace (base : BitVec 64) : CtTrace :=
  [ .fetchPc 0, .memLoad base 8, .fetchPc 3, .memLoad (base + BitVec.ofNat 64 40) 8, .fetchPc 7,
    .fetchPc 11, .fetchPc 14, .memLoad (base + BitVec.ofNat 64 48) 8, .fetchPc 18, .fetchPc 21,
    .memLoad (base + BitVec.ofNat 64 8) 8, .fetchPc 25, .memLoad (base + BitVec.ofNat 64 16) 8,
    .fetchPc 29, .fetchPc 32, .fetchPc 35, .fetchPc 38, .fetchPc 42, .fetchPc 45, .fetchPc 49,
    .fetchPc 52, .fetchPc 55, .fetchPc 58, .fetchPc 62, .fetchPc 65, .fetchPc 68, .fetchPc 71,
    .memLoad (base + BitVec.ofNat 64 24) 8, .fetchPc 75, .memLoad (base + BitVec.ofNat 64 32) 8,
    .fetchPc 79, .fetchPc 82, .fetchPc 85, .fetchPc 88, .fetchPc 91, .fetchPc 94, .fetchPc 97,
    .fetchPc 100, .fetchPc 103, .fetchPc 106, .fetchPc 109, .fetchPc 113, .fetchPc 116,
    .fetchPc 119, .fetchPc 122, .fetchPc 125, .fetchPc 128, .fetchPc 131, .fetchPc 134,
    .fetchPc 137, .fetchPc 140, .fetchPc 144, .fetchPc 147 ]

def asn1DerGateCert : ExecCert :=
  { codeBytes := asn1DerGateCodeBytes
    steps := mkStepsFromPc 0
      [ (.loadU64Disp0 .rax .rdi, 3), (.loadU64Disp8 .rcx .rdi 40, 4), (.shrImm64 .rcx 5, 4),
        (.orRR64 .rax .rcx, 3), (.loadU64Disp8 .rcx .rdi 48, 4), (.orRR64 .rax .rcx, 3),
        (.loadU64Disp8 .rsi .rdi 8, 4), (.loadU64Disp8 .rdx .rdi 16, 4), (.xorRR64 .r8 .r8, 3),
        (.subRR64 .r8 .rsi, 3), (.orRR64 .r8 .rsi, 3), (.shrImm64 .r8 63, 4),
        (.movRR64 .r10 .rdx, 3), (.shrImm64 .r10 7, 4), (.xorRR64 .r9 .r9, 3),
        (.subRR64 .r9 .r10, 3), (.orRR64 .r9 .r10, 3), (.shrImm64 .r9 63, 4),
        (.xorRR64 .r9 .r8, 3), (.andRR64 .r8 .r9, 3), (.orRR64 .rax .r8, 3),
        (.loadU64Disp8 .rcx .rdi 24, 4), (.loadU64Disp8 .r8 .rdi 32, 4), (.movRR64 .rsi .rcx, 3),
        (.addRR64 .rsi .rdx, 3), (.movRR64 .r9 .rsi, 3), (.subRR64 .r9 .rcx, 3),
        (.movRR64 .r10 .r9, 3), (.xorRR64 .r10 .rcx, 3), (.movRR64 .r11 .rsi, 3),
        (.xorRR64 .r11 .rcx, 3), (.andRR64 .r10 .r11, 3), (.xorRR64 .r9 .r10, 3),
        (.shrImm64 .r9 63, 4), (.orRR64 .rax .r9, 3), (.movRR64 .r9 .r8, 3),
        (.subRR64 .r9 .rsi, 3), (.movRR64 .r10 .r9, 3), (.xorRR64 .r10 .rsi, 3),
        (.movRR64 .r11 .r8, 3), (.xorRR64 .r11 .rsi, 3), (.andRR64 .r10 .r11, 3),
        (.xorRR64 .r9 .r10, 3), (.shrImm64 .r9 63, 4), (.orRR64 .rax .r9, 3), (.ret, 1) ]
    ctTraceCert := { publicRegs := [.rdi], events := asn1DerSymEvents, forbidBranch := true }
    memBounds := [{ baseReg := .rdi, byteLen := 56, isWritable := false }]
    staticStackBytes := 8, maxStackLimit := 64
    expectedRetExpr := asn1DerExpectedRetSym, expectedOutRegs := [(.rax, asn1DerExpectedRetSym)] }

/-! ### 3. Main Reflective Byte-Proof (`checkExecCert_sound ... rfl`), KATs & Negative Control -/

theorem asn1_der_gate_reflective_verified :
    (∀ st0 : MachineState, ValidEntryState asn1DerGateCert st0 →
      ∃ stF tr,
        execMachineBytes asn1DerGateCodeBytes 46 st0 = some (stF, tr) ∧
        stF.halted = true ∧
        stF.gprs.get .rax = asn1DerGateSpec
          (readU64 st0.mem st0.gprs.rdi) (readU64 st0.mem (st0.gprs.rdi + 8#64))
          (readU64 st0.mem (st0.gprs.rdi + 16#64)) (readU64 st0.mem (st0.gprs.rdi + 24#64))
          (readU64 st0.mem (st0.gprs.rdi + 32#64)) (readU64 st0.mem (st0.gprs.rdi + 40#64))
          (readU64 st0.mem (st0.gprs.rdi + 48#64)) ∧
        (∀ r : Gpr, r.isCalleeSaved = true → stF.gprs.get r = st0.gprs.get r) ∧
        stF.maxStack ≤ 64 ∧ tr = asn1DerCtTrace st0.gprs.rdi) ∧
    CtSecretIndependent
      (fun (x y : { st : MachineState // ValidEntryState asn1DerGateCert st }) =>
        publicGprsEq [.rdi] x.val y.val)
      (fun x => (execMachineBytes asn1DerGateCodeBytes 46 x.val).map Prod.snd) := by
  have hsound := checkExecCert_sound asn1DerGateCert rfl
  refine ⟨?_, hsound.2⟩
  intro st0 hv
  rcases hsound.1 st0 hv with ⟨stF, tr, hExec, hHalt, hRax, _, _, hCs, hStack, hTr⟩
  refine ⟨stF, tr, hExec, hHalt, ?_, hCs, hStack, ?_⟩
  · simpa [asn1DerGateCert, asn1DerExpectedRetSym, ult64MsbSym, asn1DerGateSpec,
           ult64Msb, evalSym64, BitVec.xor_self] using hRax
  · simpa [asn1DerGateCert, asn1DerSymEvents, asn1DerCtTrace,
           evalSymTrace, evalSymCtEvent] using hTr

theorem der_kat_valid_short_tlv : asn1DerGateSpec 0#64 0#64 32#64 2#64 34#64 3#64 0#64 = 0#64 := rfl
theorem der_kat_valid_long_128 : asn1DerGateSpec 0#64 1#64 128#64 3#64 131#64 31#64 0#64 = 0#64 := rfl
theorem der_kat_rejects_indefinite_0x80 : asn1DerGateSpec 1#64 0#64 0#64 2#64 4#64 0#64 0#64 ≠ 0#64 := by decide
theorem der_kat_rejects_non_minimal_long : asn1DerGateSpec 0#64 1#64 127#64 3#64 130#64 0#64 0#64 ≠ 0#64 := by decide
theorem der_kat_rejects_high_tag_overflow : asn1DerGateSpec 4#64 0#64 1#64 6#64 7#64 0#64 0#64 ≠ 0#64 := by decide
theorem der_kat_rejects_len_gt_remaining : asn1DerGateSpec 0#64 1#64 200#64 3#64 150#64 0#64 0#64 ≠ 0#64 := by decide
theorem der_kat_rejects_u64_wrap_overflow : asn1DerGateSpec 0#64 1#64 0xfffffffffffffffe#64 4#64 100#64 0#64 0#64 ≠ 0#64 := by decide
theorem der_kat_rejects_depth_overflow : asn1DerGateSpec 0#64 0#64 2#64 2#64 4#64 32#64 0#64 ≠ 0#64 := by decide
theorem der_kat_rejects_trailing_junk : asn1DerGateSpec 0#64 0#64 2#64 2#64 5#64 0#64 1#64 ≠ 0#64 := by decide

def asn1DerTamperedOpcodeCert : ExecCert :=
  { asn1DerGateCert with codeBytes := 0x48 :: 0x8a :: asn1DerGateCodeBytes.drop 2 }

theorem neg_control_asn1_der_opcode_bitflip : checkExecCert asn1DerTamperedOpcodeCert = false := rfl

private theorem mkDerWitness_valid (ptr : BitVec 64) (mem0 : Mem) :
    ValidEntryState asn1DerGateCert (mkDerWitnessState ptr mem0) :=
  ⟨rfl, rfl, (show 8 ≤ 8 by decide), mkDerWitness_bounds ptr mem0⟩

theorem asn1_der_non_vacuous : ∃ st0, ValidEntryState asn1DerGateCert st0 :=
  ⟨mkDerWitnessState 0x1000#64 (fun _ => 0), mkDerWitness_valid 0x1000#64 (fun _ => 0)⟩

theorem asn1_der_option_b_target :
    CtSecretIndependent (fun (x y : BitVec 64 × Mem) => x.1 = y.1)
      (fun x => some (asn1DerCtTrace x.1)) ∧
    asn1DerGateCodeBytes.length = 148 := by
  refine ⟨?_, rfl⟩
  intro x y hxy
  have h1 := asn1_der_gate_reflective_verified.1 (mkDerWitnessState x.1 x.2) (mkDerWitness_valid x.1 x.2)
  have h2 := asn1_der_gate_reflective_verified.1 (mkDerWitnessState y.1 y.2) (mkDerWitness_valid y.1 y.2)
  have hct := asn1_der_gate_reflective_verified.2
    ⟨mkDerWitnessState x.1 x.2, mkDerWitness_valid x.1 x.2⟩
    ⟨mkDerWitnessState y.1 y.2, mkDerWitness_valid y.1 y.2⟩
    (fun r hr => by cases hr with | head => exact hxy | tail _ h => cases h)
  rcases h1 with ⟨_, tr1, hExec1, _, _, _, _, hTr1⟩
  rcases h2 with ⟨_, tr2, hExec2, _, _, _, _, hTr2⟩
  have htr : some tr1 = some tr2 := by simpa [hExec1, hExec2] using hct
  exact Eq.trans (congrArg some hTr1.symm) (Eq.trans htr (congrArg some hTr2))

end NobleAsn1DerByteProof
