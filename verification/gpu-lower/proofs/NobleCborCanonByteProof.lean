/-
  NobleCborCanonByteProof.lean — Wave 26 Track 5 (`spec-synth-ux`)
  Pure Lean 4.35 Reflective Machine-Byte Proof for RFC 8949 §4.2 Deterministic/Canonical
  CBOR Structural Security Gate (< 250 LOC, zero per-instruction decode/step lemmas).
  Imports ONLY `NobleBaseDefs` and `NobleReflectiveExecCertSem`; axioms ⊆ `[propext, Classical.choice, Quot.sound]`.
-/
import NobleBaseDefs
import NobleReflectiveExecCertSem

namespace NobleCborCanonByteProof
open NobleBaseDefs NobleReflectiveExecCertSem

/-! ### 1. Branch-Free Unsigned Comparison & Non-Vacuity Witness (`56` B input `[rdi + 0..48]`) -/

def ult64Msb (x y : BitVec 64) : BitVec 64 :=
  let d := x - y; (d ^^^ ((d ^^^ y) &&& (x ^^^ y))) >>> 63

def ult64MsbSym (x y : SymExpr64) : SymExpr64 :=
  let d := .sub64 x y; .shr64 (.xor64 d (.and64 (.xor64 d y) (.xor64 x y))) 63

private def mkCborWitnessState (ptr : BitVec 64) (mem0 : Mem) : MachineState :=
  let z : XmmVal := { w0 := 0#32, w1 := 0#32, w2 := 0#32, w3 := 0#32 }
  { pc := 0, mem := mem0, readable := [(ptr, 56#64)], writable := [], stackUsed := 8, maxStack := 8, halted := false
    gprs := { rax := 0#64, rcx := 0#64, rdx := 0#64, rbx := 0#64, rsp := 0#64, rbp := 0#64,
              rsi := 0#64, rdi := ptr,  r8  := 0#64, r9  := 0#64, r10 := 0#64, r11 := 0#64,
              r12 := 0#64, r13 := 0#64, r14 := 0#64, r15 := 0#64 }
    xmms := { x0 := z, x1 := z, x2 := z, x3 := z, x4 := z, x5 := z, x6 := z, x7 := z } }

private theorem mkCborWitness_bounds (ptr : BitVec 64) (mem0 : Mem)
    (b : MemBoundSpec) (hb : b ∈ [{ baseReg := .rdi, byteLen := 56, isWritable := false }])
    (disp : Nat) (hd : disp + 8 ≤ b.byteLen) :
    let st0 := mkCborWitnessState ptr mem0
    let addr := if disp == 0 then st0.gprs.get b.baseReg else st0.gprs.get b.baseReg + BitVec.ofNat 64 disp
    inAnyRangeSpanB addr 8 st0.readable = true ∧
    (b.isWritable = true → inAnyRangeSpanB addr 8 st0.writable = true) := by
  cases hb with
  | head =>
    dsimp only at hd
    dsimp only [mkCborWitnessState, GprFile.get, inAnyRangeSpanB, inRangeSpanB, Bool.or_false]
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

/-! ### 2. Constant-Time RFC 8949 §4.2 Canonical CBOR Structural Gate (134 B, 42 Instrs) -/

/-- Exact 134-byte branch-free System V AMD64 machine code for `cbor_canon_gate(const u64 in[7])`.
Reads `(ai_flags, arg_val, min_canon_val, hdr_len, payload_len, rem_buf_len, depth)` from
`[rdi + 0..48]`; returns `rax = 0` iff zero AI flags (no indefinite `ai=31`, no reserved `ai=28..30`,
no non-canonical simple/trailing), canonical additional-info (`arg_val >= min_canon_val`),
no `u64` wrap on `hdr_len + payload_len`, `hdr_len + payload_len <= rem_buf_len`, and `depth <= 31`. -/
def cborCanonGateCodeBytes : List UInt8 :=
  [ 0x48, 0x8b, 0x07, 0x48, 0x8b, 0x4f, 0x30, 0x48, 0xc1, 0xe9, 0x05, 0x48, 0x09, 0xc8, 0x48, 0x8b,
    0x77, 0x08, 0x48, 0x8b, 0x57, 0x10, 0x49, 0x89, 0xf1, 0x49, 0x29, 0xd1, 0x4d, 0x89, 0xca, 0x49,
    0x31, 0xd2, 0x49, 0x89, 0xf3, 0x49, 0x31, 0xd3, 0x4d, 0x21, 0xda, 0x4d, 0x31, 0xd1, 0x49, 0xc1,
    0xe9, 0x3f, 0x4c, 0x09, 0xc8, 0x48, 0x8b, 0x4f, 0x18, 0x48, 0x8b, 0x57, 0x20, 0x4c, 0x8b, 0x47,
    0x28, 0x48, 0x89, 0xce, 0x48, 0x01, 0xd6, 0x49, 0x89, 0xf1, 0x49, 0x29, 0xc9, 0x4d, 0x89, 0xca,
    0x49, 0x31, 0xca, 0x49, 0x89, 0xf3, 0x49, 0x31, 0xcb, 0x4d, 0x21, 0xda, 0x4d, 0x31, 0xd1, 0x49,
    0xc1, 0xe9, 0x3f, 0x4c, 0x09, 0xc8, 0x4d, 0x89, 0xc1, 0x49, 0x29, 0xf1, 0x4d, 0x89, 0xca, 0x49,
    0x31, 0xf2, 0x4d, 0x89, 0xc3, 0x49, 0x31, 0xf3, 0x4d, 0x21, 0xda, 0x4d, 0x31, 0xd1, 0x49, 0xc1,
    0xe9, 0x3f, 0x4c, 0x09, 0xc8, 0xc3 ]

def cborCanonGateSpec (aiFlags argVal minCanon hdrLen payloadLen remBuf depth : BitVec 64) : BitVec 64 :=
  let total := hdrLen + payloadLen
  (((aiFlags ||| (depth >>> 5)) ||| ult64Msb argVal minCanon) ||| ult64Msb total hdrLen) ||| ult64Msb remBuf total

def cborCanonExpectedRetSym : SymExpr64 :=
  let aiFlags    : SymExpr64 := .memLoad64 .rdi 0
  let argVal     : SymExpr64 := .memLoad64 .rdi 8
  let minCanon   : SymExpr64 := .memLoad64 .rdi 16
  let hdrLen     : SymExpr64 := .memLoad64 .rdi 24
  let payloadLen : SymExpr64 := .memLoad64 .rdi 32
  let remBuf     : SymExpr64 := .memLoad64 .rdi 40
  let depth      : SymExpr64 := .memLoad64 .rdi 48
  let total      : SymExpr64 := .add64 hdrLen payloadLen
  .or64 (.or64 (.or64 (.or64 aiFlags (.shr64 depth 5)) (ult64MsbSym argVal minCanon))
    (ult64MsbSym total hdrLen)) (ult64MsbSym remBuf total)

def cborCanonSymEvents : List SymCtEvent :=
  [ .fetchPc 0, .memLoad .rdi 0 8, .fetchPc 3, .memLoad .rdi 48 8, .fetchPc 7, .fetchPc 11,
    .fetchPc 14, .memLoad .rdi 8 8, .fetchPc 18, .memLoad .rdi 16 8, .fetchPc 22, .fetchPc 25,
    .fetchPc 28, .fetchPc 31, .fetchPc 34, .fetchPc 37, .fetchPc 40, .fetchPc 43, .fetchPc 46,
    .fetchPc 50, .fetchPc 53, .memLoad .rdi 24 8, .fetchPc 57, .memLoad .rdi 32 8, .fetchPc 61,
    .memLoad .rdi 40 8, .fetchPc 65, .fetchPc 68, .fetchPc 71, .fetchPc 74, .fetchPc 77,
    .fetchPc 80, .fetchPc 83, .fetchPc 86, .fetchPc 89, .fetchPc 92, .fetchPc 95, .fetchPc 99,
    .fetchPc 102, .fetchPc 105, .fetchPc 108, .fetchPc 111, .fetchPc 114, .fetchPc 117,
    .fetchPc 120, .fetchPc 123, .fetchPc 126, .fetchPc 130, .fetchPc 133 ]

def cborCanonCtTrace (base : BitVec 64) : CtTrace :=
  [ .fetchPc 0, .memLoad base 8, .fetchPc 3, .memLoad (base + BitVec.ofNat 64 48) 8, .fetchPc 7,
    .fetchPc 11, .fetchPc 14, .memLoad (base + BitVec.ofNat 64 8) 8, .fetchPc 18,
    .memLoad (base + BitVec.ofNat 64 16) 8, .fetchPc 22, .fetchPc 25, .fetchPc 28, .fetchPc 31,
    .fetchPc 34, .fetchPc 37, .fetchPc 40, .fetchPc 43, .fetchPc 46, .fetchPc 50, .fetchPc 53,
    .memLoad (base + BitVec.ofNat 64 24) 8, .fetchPc 57, .memLoad (base + BitVec.ofNat 64 32) 8,
    .fetchPc 61, .memLoad (base + BitVec.ofNat 64 40) 8, .fetchPc 65, .fetchPc 68, .fetchPc 71,
    .fetchPc 74, .fetchPc 77, .fetchPc 80, .fetchPc 83, .fetchPc 86, .fetchPc 89, .fetchPc 92,
    .fetchPc 95, .fetchPc 99, .fetchPc 102, .fetchPc 105, .fetchPc 108, .fetchPc 111, .fetchPc 114,
    .fetchPc 117, .fetchPc 120, .fetchPc 123, .fetchPc 126, .fetchPc 130, .fetchPc 133 ]

def cborCanonGateCert : ExecCert :=
  { codeBytes := cborCanonGateCodeBytes
    steps := mkStepsFromPc 0
      [ (.loadU64Disp0 .rax .rdi, 3), (.loadU64Disp8 .rcx .rdi 48, 4), (.shrImm64 .rcx 5, 4),
        (.orRR64 .rax .rcx, 3), (.loadU64Disp8 .rsi .rdi 8, 4), (.loadU64Disp8 .rdx .rdi 16, 4),
        (.movRR64 .r9 .rsi, 3), (.subRR64 .r9 .rdx, 3), (.movRR64 .r10 .r9, 3),
        (.xorRR64 .r10 .rdx, 3), (.movRR64 .r11 .rsi, 3), (.xorRR64 .r11 .rdx, 3),
        (.andRR64 .r10 .r11, 3), (.xorRR64 .r9 .r10, 3), (.shrImm64 .r9 63, 4),
        (.orRR64 .rax .r9, 3), (.loadU64Disp8 .rcx .rdi 24, 4), (.loadU64Disp8 .rdx .rdi 32, 4),
        (.loadU64Disp8 .r8 .rdi 40, 4), (.movRR64 .rsi .rcx, 3), (.addRR64 .rsi .rdx, 3),
        (.movRR64 .r9 .rsi, 3), (.subRR64 .r9 .rcx, 3), (.movRR64 .r10 .r9, 3),
        (.xorRR64 .r10 .rcx, 3), (.movRR64 .r11 .rsi, 3), (.xorRR64 .r11 .rcx, 3),
        (.andRR64 .r10 .r11, 3), (.xorRR64 .r9 .r10, 3), (.shrImm64 .r9 63, 4),
        (.orRR64 .rax .r9, 3), (.movRR64 .r9 .r8, 3), (.subRR64 .r9 .rsi, 3),
        (.movRR64 .r10 .r9, 3), (.xorRR64 .r10 .rsi, 3), (.movRR64 .r11 .r8, 3),
        (.xorRR64 .r11 .rsi, 3), (.andRR64 .r10 .r11, 3), (.xorRR64 .r9 .r10, 3),
        (.shrImm64 .r9 63, 4), (.orRR64 .rax .r9, 3), (.ret, 1) ]
    ctTraceCert := { publicRegs := [.rdi], events := cborCanonSymEvents, forbidBranch := true }
    memBounds := [{ baseReg := .rdi, byteLen := 56, isWritable := false }]
    staticStackBytes := 8, maxStackLimit := 64
    expectedRetExpr := cborCanonExpectedRetSym, expectedOutRegs := [(.rax, cborCanonExpectedRetSym)] }

/-! ### 3. Main Reflective Byte-Proof (`checkExecCert_sound ... rfl`), KATs & Negative Control -/

theorem cbor_canon_gate_reflective_verified :
    (∀ st0 : MachineState, ValidEntryState cborCanonGateCert st0 →
      ∃ stF tr,
        execMachineBytes cborCanonGateCodeBytes 42 st0 = some (stF, tr) ∧
        stF.halted = true ∧
        stF.gprs.get .rax = cborCanonGateSpec
          (readU64 st0.mem st0.gprs.rdi) (readU64 st0.mem (st0.gprs.rdi + 8#64))
          (readU64 st0.mem (st0.gprs.rdi + 16#64)) (readU64 st0.mem (st0.gprs.rdi + 24#64))
          (readU64 st0.mem (st0.gprs.rdi + 32#64)) (readU64 st0.mem (st0.gprs.rdi + 40#64))
          (readU64 st0.mem (st0.gprs.rdi + 48#64)) ∧
        (∀ r : Gpr, r.isCalleeSaved = true → stF.gprs.get r = st0.gprs.get r) ∧
        stF.maxStack ≤ 64 ∧ tr = cborCanonCtTrace st0.gprs.rdi) ∧
    CtSecretIndependent
      (fun (x y : { st : MachineState // ValidEntryState cborCanonGateCert st }) =>
        publicGprsEq [.rdi] x.val y.val)
      (fun x => (execMachineBytes cborCanonGateCodeBytes 42 x.val).map Prod.snd) := by
  have hsound := checkExecCert_sound cborCanonGateCert rfl
  refine ⟨?_, hsound.2⟩
  intro st0 hv
  rcases hsound.1 st0 hv with ⟨stF, tr, hExec, hHalt, hRax, _, _, hCs, hStack, hTr⟩
  refine ⟨stF, tr, hExec, hHalt, ?_, hCs, hStack, ?_⟩
  · simpa [cborCanonGateCert, cborCanonExpectedRetSym, ult64MsbSym, cborCanonGateSpec,
           ult64Msb, evalSym64] using hRax
  · simpa [cborCanonGateCert, cborCanonSymEvents, cborCanonCtTrace,
           evalSymTrace, evalSymCtEvent] using hTr

theorem cbor_kat_valid_ai24 : cborCanonGateSpec 0#64 24#64 24#64 2#64 0#64 2#64 0#64 = 0#64 := rfl
theorem cbor_kat_valid_ai27_bstr : cborCanonGateSpec 0#64 4294967296#64 4294967296#64 9#64 0#64 9#64 31#64 = 0#64 := rfl
theorem cbor_kat_rejects_indefinite_ai31 : cborCanonGateSpec 1#64 0#64 0#64 1#64 0#64 1#64 0#64 ≠ 0#64 := by decide
theorem cbor_kat_rejects_reserved_ai28 : cborCanonGateSpec 2#64 0#64 0#64 1#64 0#64 1#64 0#64 ≠ 0#64 := by decide
theorem cbor_kat_rejects_non_canon_ai24 : cborCanonGateSpec 0#64 23#64 24#64 2#64 0#64 2#64 0#64 ≠ 0#64 := by decide
theorem cbor_kat_rejects_non_canon_ai25 : cborCanonGateSpec 0#64 255#64 256#64 3#64 0#64 3#64 0#64 ≠ 0#64 := by decide
theorem cbor_kat_rejects_non_canon_ai26 : cborCanonGateSpec 0#64 65535#64 65536#64 5#64 0#64 5#64 0#64 ≠ 0#64 := by decide
theorem cbor_kat_rejects_non_canon_ai27 : cborCanonGateSpec 0#64 4294967295#64 4294967296#64 9#64 0#64 9#64 0#64 ≠ 0#64 := by decide
theorem cbor_kat_rejects_truncated_payload : cborCanonGateSpec 0#64 8#64 0#64 1#64 8#64 6#64 0#64 ≠ 0#64 := by decide
theorem cbor_kat_rejects_depth_overflow : cborCanonGateSpec 0#64 0#64 0#64 1#64 0#64 1#64 32#64 ≠ 0#64 := by decide

def cborCanonTamperedOpcodeCert : ExecCert :=
  { cborCanonGateCert with codeBytes := 0x48 :: 0x8a :: cborCanonGateCodeBytes.drop 2 }

theorem neg_control_cbor_canon_opcode_bitflip : checkExecCert cborCanonTamperedOpcodeCert = false := rfl

private theorem mkCborWitness_valid (ptr : BitVec 64) (mem0 : Mem) :
    ValidEntryState cborCanonGateCert (mkCborWitnessState ptr mem0) :=
  ⟨rfl, rfl, (show 8 ≤ 8 by decide), mkCborWitness_bounds ptr mem0⟩

theorem cbor_canon_non_vacuous : ∃ st0, ValidEntryState cborCanonGateCert st0 :=
  ⟨mkCborWitnessState 0x1000#64 (fun _ => 0), mkCborWitness_valid 0x1000#64 (fun _ => 0)⟩

theorem cbor_canon_option_b_target :
    CtSecretIndependent (fun (x y : BitVec 64 × Mem) => x.1 = y.1)
      (fun x => some (cborCanonCtTrace x.1)) ∧
    cborCanonGateCodeBytes.length = 134 := by
  refine ⟨?_, rfl⟩
  intro x y hxy
  have h1 := cbor_canon_gate_reflective_verified.1 (mkCborWitnessState x.1 x.2) (mkCborWitness_valid x.1 x.2)
  have h2 := cbor_canon_gate_reflective_verified.1 (mkCborWitnessState y.1 y.2) (mkCborWitness_valid y.1 y.2)
  have hct := cbor_canon_gate_reflective_verified.2
    ⟨mkCborWitnessState x.1 x.2, mkCborWitness_valid x.1 x.2⟩
    ⟨mkCborWitnessState y.1 y.2, mkCborWitness_valid y.1 y.2⟩
    (fun r hr => by cases hr with | head => exact hxy | tail _ h => cases h)
  rcases h1 with ⟨_, tr1, hExec1, _, _, _, _, hTr1⟩
  rcases h2 with ⟨_, tr2, hExec2, _, _, _, _, hTr2⟩
  have htr : some tr1 = some tr2 := by simpa [hExec1, hExec2] using hct
  exact Eq.trans (congrArg some hTr1.symm) (Eq.trans htr (congrArg some hTr2))

end NobleCborCanonByteProof
