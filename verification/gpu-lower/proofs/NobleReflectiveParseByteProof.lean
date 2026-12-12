/-
  NobleReflectiveParseByteProof.lean — Wave 23 Track 4 (`w23-refl-parse-bytes`, closing F1-5)
  Pure Lean 4.35 Reflective Machine-Byte Proofs for RFC 9112 HTTP/1.1 Anti-Smuggling &
  RFC 1035 DNS Compression-Loop Security Gates (zero per-instruction decode/step lemmas).
  The Option B target is the exact `execMachineBytes` execution, spec result and
  instruction-derived `http1GateCtTrace`/`dnsGateCtTrace` equality for both gates — not a
  prescribed-trace or length fact.
  Imports ONLY `NobleBaseDefs` and `NobleReflectiveExecCertSem`; axioms ⊆ `[propext, Classical.choice, Quot.sound]`.
-/
import NobleBaseDefs
import NobleReflectiveExecCertSem

namespace NobleReflectiveParseByteProof
open NobleBaseDefs NobleReflectiveExecCertSem

/-! ### 1. Shared Branch-Free Unsigned Comparison & Non-Vacuity Witness -/
/-- Exact branch-free 64-bit unsigned comparison `ult64Msb x y = (if x <u y then 1 else 0)`. -/
def ult64Msb (x y : BitVec 64) : BitVec 64 :=
  let d := x - y; (d ^^^ ((d ^^^ y) &&& (x ^^^ y))) >>> 63
def ult64MsbSym (x y : SymExpr64) : SymExpr64 :=
  let d := .sub64 x y; .shr64 (.xor64 d (.and64 (.xor64 d y) (.xor64 x y))) 63

private def mkGateWitnessState (ptr : BitVec 64) (mem0 : Mem) : MachineState :=
  let z : XmmVal := { w0 := 0#32, w1 := 0#32, w2 := 0#32, w3 := 0#32 }
  { pc := 0, mem := mem0, readable := [(ptr, 40#64)], writable := [], stackUsed := 8, maxStack := 8, halted := false
    gprs := { rax := 0#64, rcx := 0#64, rdx := 0#64, rbx := 0#64, rsp := 0#64, rbp := 0#64,
              rsi := 0#64, rdi := ptr,  r8  := 0#64, r9  := 0#64, r10 := 0#64, r11 := 0#64,
              r12 := 0#64, r13 := 0#64, r14 := 0#64, r15 := 0#64 }
    xmms := { x0 := z, x1 := z, x2 := z, x3 := z, x4 := z, x5 := z, x6 := z, x7 := z } }

private theorem mkGateWitness_bounds (ptr : BitVec 64) (mem0 : Mem)
    (b : MemBoundSpec) (hb : b ∈ [{ baseReg := .rdi, byteLen := 40, isWritable := false }])
    (disp : Nat) (hd : disp + 8 ≤ b.byteLen) :
    let st0 := mkGateWitnessState ptr mem0
    let addr := if disp == 0 then st0.gprs.get b.baseReg else st0.gprs.get b.baseReg + BitVec.ofNat 64 disp
    inAnyRangeSpanB addr 8 st0.readable = true ∧
    (b.isWritable = true → inAnyRangeSpanB addr 8 st0.writable = true) := by
  cases hb with
  | head =>
    dsimp only at hd
    dsimp only [mkGateWitnessState, GprFile.get, inAnyRangeSpanB, inRangeSpanB, Bool.or_false]
    refine ⟨?_, fun h => nomatch h⟩
    have h8 : BitVec.ule 8#64 40#64 = true := rfl
    have hdisp : disp ≤ 32 := by omega
    by_cases hz : disp = 0
    · simp [hz, h8]
    · have hne : (disp == 0) = false := beq_false_of_ne hz
      have hsub : (ptr + BitVec.ofNat 64 disp) - ptr = BitVec.ofNat 64 disp := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have hule : BitVec.ule (BitVec.ofNat 64 disp) 32#64 = true := by
        rw [BitVec.ule_iff_toNat_le]; simp only [BitVec.toNat_ofNat]; change disp % 2 ^ 64 ≤ 32; omega
      simp [hne, h8, hsub, hule]
  | tail _ h => cases h

/-! ### 2. Kernel 1: RFC 9112 HTTP/1.1 Anti-Smuggling & Header-Flags Gate (89 B, 28 Instrs) -/

/-- Exact 89-byte branch-free System V AMD64 machine code for `http1_smuggling_gate(const u64 in[5])`.
Reads `(cl_count, te_count, bad_flags, payload_len, max_payload)` from `[rdi + 0..32]`; returns
`rax = 0` iff no `CL+TE`, no duplicate `CL`, no bare LF/CR/NUL/obs-fold, and `payload_len <= max_payload`. -/
def http1SmugglingGateCodeBytes : List UInt8 :=
  [ 0x48, 0x8b, 0x37, 0x48, 0x8b, 0x57, 0x08, 0x48, 0x8b, 0x47, 0x10, 0x48, 0x8b, 0x4f, 0x18,
    0x4c, 0x8b, 0x47, 0x20, 0x49, 0x89, 0xf2, 0x49, 0xc1, 0xea, 0x01, 0x4c, 0x09, 0xd0, 0x4d,
    0x31, 0xc9, 0x49, 0x29, 0xf1, 0x49, 0x09, 0xf1, 0x4d, 0x31, 0xd2, 0x49, 0x29, 0xd2, 0x49,
    0x09, 0xd2, 0x4d, 0x21, 0xd1, 0x49, 0xc1, 0xe9, 0x3f, 0x4c, 0x09, 0xc8, 0x4d, 0x89, 0xc1,
    0x49, 0x29, 0xc9, 0x4d, 0x89, 0xca, 0x49, 0x31, 0xca, 0x4d, 0x89, 0xc3, 0x49, 0x31, 0xcb,
    0x4d, 0x21, 0xda, 0x4d, 0x31, 0xd1, 0x49, 0xc1, 0xe9, 0x3f, 0x4c, 0x09, 0xc8, 0xc3 ]

def http1SmugglingGateSpec (cl te badFlags pay maxPay : BitVec 64) : BitVec 64 :=
  let dupCl := cl >>> 1
  let clTe  := (((0#64 - cl) ||| cl) &&& ((0#64 - te) ||| te)) >>> 63
  ((badFlags ||| dupCl) ||| clTe) ||| ult64Msb maxPay pay

def http1ExpectedRetSym : SymExpr64 :=
  let cl    : SymExpr64 := .memLoad64 .rdi 0;  let te   : SymExpr64 := .memLoad64 .rdi 8
  let flags : SymExpr64 := .memLoad64 .rdi 16; let pay  : SymExpr64 := .memLoad64 .rdi 24
  let maxP  : SymExpr64 := .memLoad64 .rdi 32; let dup  : SymExpr64 := .shr64 cl 1
  let z9    : SymExpr64 := .xor64 (.initGpr .r9) (.initGpr .r9); let z10 : SymExpr64 := .xor64 dup dup
  let clTe  : SymExpr64 := .shr64 (.and64 (.or64 (.sub64 z9 cl) cl) (.or64 (.sub64 z10 te) te)) 63
  .or64 (.or64 (.or64 flags dup) clTe) (ult64MsbSym maxP pay)

def http1GateSymEvents : List SymCtEvent :=
  [ .fetchPc 0, .memLoad .rdi 0 8, .fetchPc 3, .memLoad .rdi 8 8, .fetchPc 7, .memLoad .rdi 16 8,
    .fetchPc 11, .memLoad .rdi 24 8, .fetchPc 15, .memLoad .rdi 32 8, .fetchPc 19, .fetchPc 22,
    .fetchPc 26, .fetchPc 29, .fetchPc 32, .fetchPc 35, .fetchPc 38, .fetchPc 41, .fetchPc 44,
    .fetchPc 47, .fetchPc 50, .fetchPc 54, .fetchPc 57, .fetchPc 60, .fetchPc 63, .fetchPc 66,
    .fetchPc 69, .fetchPc 72, .fetchPc 75, .fetchPc 78, .fetchPc 81, .fetchPc 85, .fetchPc 88 ]

def http1GateCtTrace (base : BitVec 64) : CtTrace :=
  .fetchPc 0 :: .memLoad base 8 ::
  [ .fetchPc 3, .memLoad (base + BitVec.ofNat 64 8) 8,
    .fetchPc 7, .memLoad (base + BitVec.ofNat 64 16) 8, .fetchPc 11, .memLoad (base + BitVec.ofNat 64 24) 8,
    .fetchPc 15, .memLoad (base + BitVec.ofNat 64 32) 8, .fetchPc 19, .fetchPc 22,
    .fetchPc 26, .fetchPc 29, .fetchPc 32, .fetchPc 35, .fetchPc 38, .fetchPc 41, .fetchPc 44,
    .fetchPc 47, .fetchPc 50, .fetchPc 54, .fetchPc 57, .fetchPc 60, .fetchPc 63, .fetchPc 66,
    .fetchPc 69, .fetchPc 72, .fetchPc 75, .fetchPc 78, .fetchPc 81, .fetchPc 85, .fetchPc 88 ]

def http1SmugglingGateCert : ExecCert :=
  { codeBytes := http1SmugglingGateCodeBytes
    steps := mkStepsFromPc 0
      [ (.loadU64Disp0 .rsi .rdi, 3), (.loadU64Disp8 .rdx .rdi 8, 4), (.loadU64Disp8 .rax .rdi 16, 4),
        (.loadU64Disp8 .rcx .rdi 24, 4), (.loadU64Disp8 .r8 .rdi 32, 4), (.movRR64 .r10 .rsi, 3),
        (.shrImm64 .r10 1, 4), (.orRR64 .rax .r10, 3), (.xorRR64 .r9 .r9, 3), (.subRR64 .r9 .rsi, 3),
        (.orRR64 .r9 .rsi, 3), (.xorRR64 .r10 .r10, 3), (.subRR64 .r10 .rdx, 3), (.orRR64 .r10 .rdx, 3),
        (.andRR64 .r9 .r10, 3), (.shrImm64 .r9 63, 4), (.orRR64 .rax .r9, 3), (.movRR64 .r9 .r8, 3),
        (.subRR64 .r9 .rcx, 3), (.movRR64 .r10 .r9, 3), (.xorRR64 .r10 .rcx, 3), (.movRR64 .r11 .r8, 3),
        (.xorRR64 .r11 .rcx, 3), (.andRR64 .r10 .r11, 3), (.xorRR64 .r9 .r10, 3), (.shrImm64 .r9 63, 4),
        (.orRR64 .rax .r9, 3), (.ret, 1) ]
    ctTraceCert := { publicRegs := [.rdi], events := http1GateSymEvents, forbidBranch := true }
    memBounds := [{ baseReg := .rdi, byteLen := 40, isWritable := false }]
    staticStackBytes := 8, maxStackLimit := 64
    expectedRetExpr := http1ExpectedRetSym, expectedOutRegs := [(.rax, http1ExpectedRetSym)] }

/-- **Kernel 1 Main Reflective Byte-Proof (`checkExecCert_sound ... rfl`):**
Certifies all 28 x86-64 instructions (89 bytes) over arbitrary initial registers & memory,
callee-saved preservation, `maxStack ≤ 64`, and `NobleBaseDefs.CtSecretIndependent`. -/
theorem http1_smuggling_gate_reflective_verified :
    (∀ st0 : MachineState, ValidEntryState http1SmugglingGateCert st0 →
      ∃ stF tr,
        execMachineBytes http1SmugglingGateCodeBytes 28 st0 = some (stF, tr) ∧
        stF.halted = true ∧
        stF.gprs.get .rax = http1SmugglingGateSpec
          (readU64 st0.mem st0.gprs.rdi) (readU64 st0.mem (st0.gprs.rdi + 8#64))
          (readU64 st0.mem (st0.gprs.rdi + 16#64)) (readU64 st0.mem (st0.gprs.rdi + 24#64))
          (readU64 st0.mem (st0.gprs.rdi + 32#64)) ∧
        (∀ r : Gpr, r.isCalleeSaved = true → stF.gprs.get r = st0.gprs.get r) ∧
        stF.maxStack ≤ 64 ∧ tr = http1GateCtTrace st0.gprs.rdi) ∧
    CtSecretIndependent
      (fun (x y : { st : MachineState // ValidEntryState http1SmugglingGateCert st }) =>
        publicGprsEq [.rdi] x.val y.val)
      (fun x => (execMachineBytes http1SmugglingGateCodeBytes 28 x.val).map Prod.snd) := by
  have hsound := checkExecCert_sound http1SmugglingGateCert rfl
  refine ⟨?_, hsound.2⟩
  intro st0 hv
  rcases hsound.1 st0 hv with ⟨stF, tr, hExec, hHalt, hRax, _, _, hCs, hStack, hTr⟩
  refine ⟨stF, tr, hExec, hHalt, ?_, hCs, hStack, ?_⟩
  · simpa [http1SmugglingGateCert, http1ExpectedRetSym, ult64MsbSym, http1SmugglingGateSpec,
           ult64Msb, evalSym64, BitVec.xor_self] using hRax
  · simpa [http1SmugglingGateCert, http1GateSymEvents, http1GateCtTrace,
           evalSymTrace, evalSymCtEvent] using hTr

theorem http1_valid_request_accepted : http1SmugglingGateSpec 1#64 0#64 0#64 512#64 4096#64 = 0#64 := rfl
theorem http1_rejects_cl_te_smuggling : http1SmugglingGateSpec 1#64 1#64 0#64 64#64 4096#64 ≠ 0#64 := by decide
theorem http1_rejects_dup_cl : http1SmugglingGateSpec 2#64 0#64 0#64 64#64 4096#64 ≠ 0#64 := by decide
theorem http1_rejects_bare_lf : http1SmugglingGateSpec 0#64 0#64 0x01#64 0#64 4096#64 ≠ 0#64 := by decide
theorem http1_rejects_bare_cr : http1SmugglingGateSpec 0#64 0#64 0x02#64 0#64 4096#64 ≠ 0#64 := by decide
theorem http1_rejects_header_nul : http1SmugglingGateSpec 0#64 0#64 0x04#64 0#64 4096#64 ≠ 0#64 := by decide
theorem http1_rejects_obs_fold : http1SmugglingGateSpec 0#64 0#64 0x08#64 0#64 4096#64 ≠ 0#64 := by decide
theorem http1_rejects_oversized_payload : http1SmugglingGateSpec 1#64 0#64 0#64 4097#64 4096#64 ≠ 0#64 := by decide

/-! ### 3. Kernel 2: RFC 1035 DNS Compression-Pointer & Label-Bounds Gate (85 B, 26 Instrs) -/

/-- Exact 85-byte branch-free System V AMD64 machine code for `dns_ptr_loop_gate(const u64 in[5])`.
Reads `(target_ptr, cur_offset, label_len, name_len, hop_count)` from `[rdi + 0..32]`; returns
`rax = 1` iff strict backward pointer (`target_ptr <u cur_offset`), `label_len <= 63`,
`name_len <= 255`, and `hop_count <= 63` (else `rax = 0`, fail-closed). -/
def dnsPtrLoopGateCodeBytes : List UInt8 :=
  [ 0x48, 0x8b, 0x37, 0x48, 0x8b, 0x57, 0x08, 0x48, 0x8b, 0x4f, 0x10, 0x4c, 0x8b, 0x47, 0x18,
    0x4c, 0x8b, 0x4f, 0x20, 0x48, 0x89, 0xf0, 0x48, 0x29, 0xd0, 0x49, 0x89, 0xc2, 0x49, 0x31,
    0xd2, 0x49, 0x89, 0xf3, 0x49, 0x31, 0xd3, 0x4d, 0x21, 0xda, 0x4c, 0x31, 0xd0, 0x48, 0xc1,
    0xe8, 0x3f, 0x48, 0xc1, 0xe9, 0x06, 0x49, 0xc1, 0xe8, 0x08, 0x49, 0xc1, 0xe9, 0x06, 0x4c,
    0x09, 0xc1, 0x4c, 0x09, 0xc9, 0x4d, 0x31, 0xdb, 0x49, 0x29, 0xcb, 0x49, 0x09, 0xcb, 0x49,
    0xc1, 0xeb, 0x3f, 0x49, 0x31, 0xc3, 0x4c, 0x21, 0xd8, 0xc3 ]

def dnsPtrLoopGateSpec (target cur labelLen nameLen hopCount : BitVec 64) : BitVec 64 :=
  let isBack := ult64Msb target cur
  let badB   := ((labelLen >>> 6) ||| (nameLen >>> 8)) ||| (hopCount >>> 6)
  isBack &&& ((((0#64 - badB) ||| badB) >>> 63) ^^^ isBack)

def dnsExpectedRetSym : SymExpr64 :=
  let target : SymExpr64 := .memLoad64 .rdi 0;  let cur  : SymExpr64 := .memLoad64 .rdi 8
  let lbl    : SymExpr64 := .memLoad64 .rdi 16; let nm   : SymExpr64 := .memLoad64 .rdi 24
  let hops   : SymExpr64 := .memLoad64 .rdi 32; let back : SymExpr64 := ult64MsbSym target cur
  let badB   : SymExpr64 := .or64 (.or64 (.shr64 lbl 6) (.shr64 nm 8)) (.shr64 hops 6)
  let z11    : SymExpr64 := .xor64 (.xor64 target cur) (.xor64 target cur)
  .and64 back (.xor64 (.shr64 (.or64 (.sub64 z11 badB) badB) 63) back)

def dnsGateSymEvents : List SymCtEvent :=
  [ .fetchPc 0, .memLoad .rdi 0 8, .fetchPc 3, .memLoad .rdi 8 8, .fetchPc 7, .memLoad .rdi 16 8,
    .fetchPc 11, .memLoad .rdi 24 8, .fetchPc 15, .memLoad .rdi 32 8, .fetchPc 19, .fetchPc 22,
    .fetchPc 25, .fetchPc 28, .fetchPc 31, .fetchPc 34, .fetchPc 37, .fetchPc 40, .fetchPc 43,
    .fetchPc 47, .fetchPc 51, .fetchPc 55, .fetchPc 59, .fetchPc 62, .fetchPc 65, .fetchPc 68,
    .fetchPc 71, .fetchPc 74, .fetchPc 78, .fetchPc 81, .fetchPc 84 ]

def dnsGateCtTrace (base : BitVec 64) : CtTrace :=
  [ .fetchPc 0, .memLoad base 8, .fetchPc 3, .memLoad (base + BitVec.ofNat 64 8) 8,
    .fetchPc 7, .memLoad (base + BitVec.ofNat 64 16) 8, .fetchPc 11, .memLoad (base + BitVec.ofNat 64 24) 8,
    .fetchPc 15, .memLoad (base + BitVec.ofNat 64 32) 8, .fetchPc 19, .fetchPc 22,
    .fetchPc 25, .fetchPc 28, .fetchPc 31, .fetchPc 34, .fetchPc 37, .fetchPc 40, .fetchPc 43,
    .fetchPc 47, .fetchPc 51, .fetchPc 55, .fetchPc 59, .fetchPc 62, .fetchPc 65, .fetchPc 68,
    .fetchPc 71, .fetchPc 74, .fetchPc 78, .fetchPc 81, .fetchPc 84 ]

def dnsPtrLoopGateCert : ExecCert :=
  { codeBytes := dnsPtrLoopGateCodeBytes
    steps := mkStepsFromPc 0
      [ (.loadU64Disp0 .rsi .rdi, 3), (.loadU64Disp8 .rdx .rdi 8, 4), (.loadU64Disp8 .rcx .rdi 16, 4),
        (.loadU64Disp8 .r8 .rdi 24, 4), (.loadU64Disp8 .r9 .rdi 32, 4), (.movRR64 .rax .rsi, 3),
        (.subRR64 .rax .rdx, 3), (.movRR64 .r10 .rax, 3), (.xorRR64 .r10 .rdx, 3),
        (.movRR64 .r11 .rsi, 3), (.xorRR64 .r11 .rdx, 3), (.andRR64 .r10 .r11, 3),
        (.xorRR64 .rax .r10, 3), (.shrImm64 .rax 63, 4), (.shrImm64 .rcx 6, 4),
        (.shrImm64 .r8 8, 4), (.shrImm64 .r9 6, 4), (.orRR64 .rcx .r8, 3), (.orRR64 .rcx .r9, 3),
        (.xorRR64 .r11 .r11, 3), (.subRR64 .r11 .rcx, 3), (.orRR64 .r11 .rcx, 3),
        (.shrImm64 .r11 63, 4), (.xorRR64 .r11 .rax, 3), (.andRR64 .rax .r11, 3), (.ret, 1) ]
    ctTraceCert := { publicRegs := [.rdi], events := dnsGateSymEvents, forbidBranch := true }
    memBounds := [{ baseReg := .rdi, byteLen := 40, isWritable := false }]
    staticStackBytes := 8, maxStackLimit := 64
    expectedRetExpr := dnsExpectedRetSym, expectedOutRegs := [(.rax, dnsExpectedRetSym)] }

/-- **Kernel 2 Main Reflective Byte-Proof (`checkExecCert_sound ... rfl`):**
Certifies all 26 x86-64 instructions (85 bytes) over arbitrary initial registers & memory,
callee-saved preservation, `maxStack ≤ 64`, and `NobleBaseDefs.CtSecretIndependent`. -/
theorem dns_ptr_loop_gate_reflective_verified :
    (∀ st0 : MachineState, ValidEntryState dnsPtrLoopGateCert st0 →
      ∃ stF tr,
        execMachineBytes dnsPtrLoopGateCodeBytes 26 st0 = some (stF, tr) ∧
        stF.halted = true ∧
        stF.gprs.get .rax = dnsPtrLoopGateSpec
          (readU64 st0.mem st0.gprs.rdi) (readU64 st0.mem (st0.gprs.rdi + 8#64))
          (readU64 st0.mem (st0.gprs.rdi + 16#64)) (readU64 st0.mem (st0.gprs.rdi + 24#64))
          (readU64 st0.mem (st0.gprs.rdi + 32#64)) ∧
        (∀ r : Gpr, r.isCalleeSaved = true → stF.gprs.get r = st0.gprs.get r) ∧
        stF.maxStack ≤ 64 ∧ tr = dnsGateCtTrace st0.gprs.rdi) ∧
    CtSecretIndependent
      (fun (x y : { st : MachineState // ValidEntryState dnsPtrLoopGateCert st }) =>
        publicGprsEq [.rdi] x.val y.val)
      (fun x => (execMachineBytes dnsPtrLoopGateCodeBytes 26 x.val).map Prod.snd) := by
  have hsound := checkExecCert_sound dnsPtrLoopGateCert rfl
  refine ⟨?_, hsound.2⟩
  intro st0 hv
  rcases hsound.1 st0 hv with ⟨stF, tr, hExec, hHalt, hRax, _, _, hCs, hStack, hTr⟩
  refine ⟨stF, tr, hExec, hHalt, ?_, hCs, hStack, ?_⟩
  · simpa [dnsPtrLoopGateCert, dnsExpectedRetSym, ult64MsbSym, dnsPtrLoopGateSpec,
           ult64Msb, evalSym64, BitVec.xor_self] using hRax
  · simpa [dnsPtrLoopGateCert, dnsGateSymEvents, dnsGateCtTrace,
           evalSymTrace, evalSymCtEvent] using hTr

theorem dns_valid_backward_label_accepted : dnsPtrLoopGateSpec 12#64 20#64 63#64 255#64 63#64 = 1#64 := rfl
theorem dns_rejects_self_loop : dnsPtrLoopGateSpec 12#64 12#64 7#64 16#64 1#64 = 0#64 := rfl
theorem dns_rejects_forward_ptr : dnsPtrLoopGateSpec 28#64 12#64 7#64 16#64 1#64 = 0#64 := rfl
theorem dns_rejects_label_overflow : dnsPtrLoopGateSpec 12#64 20#64 64#64 80#64 1#64 = 0#64 := rfl
theorem dns_rejects_name_overflow : dnsPtrLoopGateSpec 12#64 20#64 10#64 256#64 1#64 = 0#64 := rfl
theorem dns_rejects_hop_overflow : dnsPtrLoopGateSpec 12#64 20#64 10#64 80#64 64#64 = 0#64 := rfl

/-! ### 4. Fail-Closed 1-Bit Opcode Tamper Negative Controls & Option B Target Theorem -/
def http1TamperedOpcodeCert : ExecCert :=
  { http1SmugglingGateCert with codeBytes := 0x48 :: 0x8a :: http1SmugglingGateCodeBytes.drop 2 }
def dnsTamperedOpcodeCert : ExecCert :=
  { dnsPtrLoopGateCert with codeBytes := 0x48 :: 0x8a :: dnsPtrLoopGateCodeBytes.drop 2 }
theorem neg_control_http1_opcode_bitflip : checkExecCert http1TamperedOpcodeCert = false := rfl
theorem neg_control_dns_opcode_bitflip : checkExecCert dnsTamperedOpcodeCert = false := rfl

private theorem mkHttp1Witness_valid (ptr : BitVec 64) (mem0 : Mem) :
    ValidEntryState http1SmugglingGateCert (mkGateWitnessState ptr mem0) :=
  ⟨rfl, rfl, (show 8 ≤ 8 by decide), mkGateWitness_bounds ptr mem0⟩
private theorem mkDnsWitness_valid (ptr : BitVec 64) (mem0 : Mem) :
    ValidEntryState dnsPtrLoopGateCert (mkGateWitnessState ptr mem0) :=
  ⟨rfl, rfl, (show 8 ≤ 8 by decide), mkGateWitness_bounds ptr mem0⟩
theorem parse_gates_non_vacuous :
    (∃ st0, ValidEntryState http1SmugglingGateCert st0) ∧
    (∃ st0, ValidEntryState dnsPtrLoopGateCert st0) :=
  ⟨⟨mkGateWitnessState 0x1000#64 (fun _ => 0), mkHttp1Witness_valid 0x1000#64 (fun _ => 0)⟩,
   ⟨mkGateWitnessState 0x1000#64 (fun _ => 0), mkDnsWitness_valid 0x1000#64 (fun _ => 0)⟩⟩

/-- Exact RFC 9112 anti-smuggling gate execution obligation: every `ValidEntryState` of the
89-byte `http1_smuggling_gate` runs all 28 instructions of the real machine, halts with
`rax = http1SmugglingGateSpec` of the five read words, preserves every callee-saved register,
keeps `maxStack ≤ 64`, and emits exactly `http1GateCtTrace` of the input pointer — the concrete
instruction-derived trace, not a prescribed list. -/
def parseGate1ExecObligation : Prop :=
  ∀ st0 : MachineState, ValidEntryState http1SmugglingGateCert st0 →
    ∃ stF tr,
      execMachineBytes http1SmugglingGateCodeBytes 28 st0 = some (stF, tr) ∧
      stF.halted = true ∧
      stF.gprs.get .rax = http1SmugglingGateSpec
        (readU64 st0.mem st0.gprs.rdi) (readU64 st0.mem (st0.gprs.rdi + 8#64))
        (readU64 st0.mem (st0.gprs.rdi + 16#64)) (readU64 st0.mem (st0.gprs.rdi + 24#64))
        (readU64 st0.mem (st0.gprs.rdi + 32#64)) ∧
      (∀ r : Gpr, r.isCalleeSaved = true → stF.gprs.get r = st0.gprs.get r) ∧
      stF.maxStack ≤ 64 ∧ tr = http1GateCtTrace st0.gprs.rdi

/-- Exact RFC 1035 DNS compression-pointer gate execution obligation: the same conclusion for the
85-byte `dns_ptr_loop_gate` (26 instructions) and its own instruction-derived trace. -/
def parseGate2ExecObligation : Prop :=
  ∀ st0 : MachineState, ValidEntryState dnsPtrLoopGateCert st0 →
    ∃ stF tr,
      execMachineBytes dnsPtrLoopGateCodeBytes 26 st0 = some (stF, tr) ∧
      stF.halted = true ∧
      stF.gprs.get .rax = dnsPtrLoopGateSpec
        (readU64 st0.mem st0.gprs.rdi) (readU64 st0.mem (st0.gprs.rdi + 8#64))
        (readU64 st0.mem (st0.gprs.rdi + 16#64)) (readU64 st0.mem (st0.gprs.rdi + 24#64))
        (readU64 st0.mem (st0.gprs.rdi + 32#64)) ∧
      (∀ r : Gpr, r.isCalleeSaved = true → stF.gprs.get r = st0.gprs.get r) ∧
      stF.maxStack ≤ 64 ∧ tr = dnsGateCtTrace st0.gprs.rdi

/-- Instruction-derived constant-time obligation over the real gate executions: equal public
`rdi` pointers force identical `execMachineBytes` traces. -/
def parseGatesCtObligation : Prop :=
  CtSecretIndependent
    (fun (x y : { st : MachineState // ValidEntryState http1SmugglingGateCert st }) =>
      publicGprsEq [.rdi] x.val y.val)
    (fun x => (execMachineBytes http1SmugglingGateCodeBytes 28 x.val).map Prod.snd) ∧
  CtSecretIndependent
    (fun (x y : { st : MachineState // ValidEntryState dnsPtrLoopGateCert st }) =>
      publicGprsEq [.rdi] x.val y.val)
    (fun x => (execMachineBytes dnsPtrLoopGateCodeBytes 26 x.val).map Prod.snd)

theorem parse_gate1_exec_obligation : parseGate1ExecObligation :=
  http1_smuggling_gate_reflective_verified.1

theorem parse_gate2_exec_obligation : parseGate2ExecObligation :=
  dns_ptr_loop_gate_reflective_verified.1

theorem parse_gates_ct_obligation : parseGatesCtObligation :=
  ⟨http1_smuggling_gate_reflective_verified.2, dns_ptr_loop_gate_reflective_verified.2⟩

/-- Option B target: both exact gate executions and their instruction-derived traces, the
instruction-derived constant-time obligation, and the exact 89/85-byte artifact lengths.
A prescribed-trace equality or a length fact alone cannot discharge it. -/
theorem parse_gates_option_b_target :
    parseGate1ExecObligation ∧ parseGate2ExecObligation ∧ parseGatesCtObligation ∧
    http1SmugglingGateCodeBytes.length = 89 ∧
    dnsPtrLoopGateCodeBytes.length = 85 :=
  ⟨parse_gate1_exec_obligation, parse_gate2_exec_obligation, parse_gates_ct_obligation, rfl, rfl⟩

end NobleReflectiveParseByteProof
