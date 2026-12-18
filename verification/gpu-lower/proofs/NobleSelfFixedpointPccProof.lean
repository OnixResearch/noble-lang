import X86_64PccTcbSem

/-!
# Self-Hosted Fixed-Point PCC Verification (`V(V) == V`) — Pure Lean 4.35

Standalone pure Lean 4.35 module (`0 sorryAx`, `0` native `bv_decide`/`native_decide`,
axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`), re-checked by `nanoda_bin`
(strict 8 MiB stack), `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`.

It imports the existing machine-code semantics `X86_64PccTcbSem` strictly **read-only** and adds:

## Part A — Exact 355-byte self-hosted `pcc_elf_audit` machine code
* `selfPccElfAuditBytes`: the exact 355 x86-64 bytes of `tools/noble-pcc-self/pcc_elf_audit.nssa`
  (pinned by `receipts/pcc-self-tcb-receipt.json` `code_blake3`), embedded verbatim and proved
  byte-identical to `X86_64PccTcbSem.elf64LoaderAuditBytes` (`selfPccElfAuditBytes_eq_lean_proved`).
* `selfPccElfAudit_decode_exact`: all 355 bytes decode to exactly 94 instructions that tile
  `[0, 355)` with no gaps/overlaps; no instruction touches `rsp`; the only two stores are
  `rdx`-relative (the 16-byte `out_range_ptr`).

## Part B — Universal ELF64 security soundness of the machine code
* `self_pcc_elf_audit_machine_contract`: halts, never faults, ABI callee-saved + `rsp` preserved,
  `rax = elf64AuditSpec.retCode`, zero writes outside `[outPtr, outPtr + 16)`, for ANY memory
  (in particular ANY `stackMem0` contents) and ANY initial registers.
* `self_pcc_elf_audit_accept_sound`: whenever the bytes return `0` on an ARBITRARY ELF buffer,
  `Elf64Secure` holds: magic/64-bit/LE/x86-64, zero `W+X` `PT_LOAD`, zero exec `PT_GNU_STACK`,
  zero `PT_DYNAMIC`/`PT_INTERP`/`PT_TLS`, in-file `PT_LOAD`s, and exactly one exec `PT_LOAD`.
* Fail-closed rejections `-2` (W^X), `-3` (exec stack), `-4` (`PT_DYNAMIC`), `-6` (zero exec)
  plus concrete ACCEPT/REJECT witnesses evaluated on the real machine-code semantics.

## Part C — Iterative zero-recursion CIC admission model (`admitter_cic_kernel.nssa`)
A faithful phase model of the admission control flow (forbidden-native scan → Kahn acyclicity
→ axiom allowlist → fuel-charged CIC machine with strict `Sort 0` theorem guard), proving
permitted-axiom closure, unconditional `102` rejection of `sorryAx`/`Lean.ofReduceBool`/
`Lean.ofReduceNat`/`Lean.trustCompiler`, fuel bounds (`117`), Kahn cycle rejection (`101`), and the
exact characterization `isPropZero l = true ↔ ∀ σ, l.eval σ = 0` (bare `Param` rejected, `106`).

## Part D — Trusting-Trust bootstrap composition (`self_fixedpoint_v_of_v_sound`)
If Stage-0 certifies `V` (byte-exact auditor + CIC kernel), `V` self-audits its own ELF with
`0` and admits a candidate `P`, then `V`'s ELF and `P`'s ELF are `Elf64Secure` and `P`'s proof
stream has axiom closure `⊆ ["propext", "Classical.choice", "Quot.sound"]`. A concrete ELF64
wrapping `V`'s own 355 bytes is accepted by `V`, and the certified executable range is exactly
`V`'s own bytes (the fixed point). Negative controls: tampered ELF, `sorryAx` stream, and
1-byte tampered auditors are all rejected / refuted.

## Honest residual assumptions (outside this module's Lean TCB)
* `X86_64PccTcbSem`'s x86-64 subset semantics (shared with the existing Option B proof).
* Part C is a model of `admitter_cic_kernel.nssa`'s phase structure: per-declaration
  `OP_INFER`/`OP_WHNF`/`OP_DEFEQ` verdicts (`typeChecks`), axiom signature digests
  (`axiomShapeOk`) and NLD1 wire decoding are abstract inputs; their agreement with Stage-0
  `stage0_cic.c`, Rust `NoStdLeanKernel`, x86-64 and wasm32 is covered by the 57-vector 4-way
  differential parity suite (`tests/self_fixedpoint_test.rs`), NOT by this proof.
* The 355 bytes were emitted by the original Option B template lowerer and are pinned by
  `code_blake3`; the binding test checks Lean ↔ receipt ↔ `X86_64PccTcbSem` byte equality.
-/

namespace NobleSelfFixedpointPccProof

open X86_64PccTcbSem

/-! ## Part A. Exact 355-Byte Self-Hosted `pcc_elf_audit` Machine Code -/

-- Verbatim `code_hex` of `pcc-self-tcb-receipt.json` (`code_blake3 =
-- 278120e392c3b76a35d8afe9c0a181d7824f7c56d7a41871092c027666c830fe`), split into 6 segments of
-- `<= 64` bytes so every byte lookup stays shallow under the strict 8 MiB `nanoda_bin` stack.
def selfAuditSeg0 : List UInt8 := [
  0x48, 0x83, 0xfe, 0x40, 0x0f, 0x82, 0x29, 0x01, 0x00, 0x00,
  0x8b, 0x07, 0x3d, 0x7f, 0x45, 0x4c, 0x46, 0x0f, 0x85, 0x1c, 0x01, 0x00, 0x00,
  0x0f, 0xb6, 0x47, 0x04, 0x83, 0xf8, 0x02, 0x0f, 0x85, 0x0f, 0x01, 0x00, 0x00,
  0x0f, 0xb6, 0x47, 0x05, 0x83, 0xf8, 0x01, 0x0f, 0x85, 0x02, 0x01, 0x00, 0x00,
  0x0f, 0xb7, 0x47, 0x12, 0x83, 0xf8, 0x3e, 0x0f, 0x85, 0xf5, 0x00, 0x00, 0x00
]

def selfAuditSeg1 : List UInt8 := [
  0x0f, 0xb7, 0x47, 0x36, 0x83, 0xf8, 0x38, 0x0f, 0x85, 0xe8, 0x00, 0x00, 0x00,
  0x0f, 0xb7, 0x4f, 0x38, 0x48, 0x85, 0xc9, 0x0f, 0x84, 0xdb, 0x00, 0x00, 0x00,
  0x48, 0x83, 0xf9, 0x10, 0x0f, 0x87, 0xd1, 0x00, 0x00, 0x00,
  0x4c, 0x8b, 0x47, 0x20, 0x4d, 0x85, 0xc0, 0x0f, 0x84, 0xc4, 0x00, 0x00, 0x00,
  0x49, 0x39, 0xf0, 0x0f, 0x87, 0xbb, 0x00, 0x00, 0x00
]

def selfAuditSeg2 : List UInt8 := [
  0x48, 0x89, 0xf0, 0x4c, 0x29, 0xc0, 0x4c, 0x6b, 0xc9, 0x38,
  0x49, 0x39, 0xc1, 0x0f, 0x87, 0xa8, 0x00, 0x00, 0x00,
  0x49, 0x01, 0xf8, 0x45, 0x31, 0xd2, 0x31, 0xff, 0x45, 0x31, 0xdb,
  0x41, 0x8b, 0x00, 0x83, 0xf8, 0x01, 0x74, 0x31,
  0x3d, 0x51, 0xe5, 0x74, 0x64, 0x74, 0x1d,
  0x83, 0xf8, 0x02, 0x0f, 0x84, 0x9d, 0x00, 0x00, 0x00,
  0x83, 0xf8, 0x03, 0x0f, 0x84, 0x94, 0x00, 0x00, 0x00
]

def selfAuditSeg3 : List UInt8 := [
  0x83, 0xf8, 0x07, 0x0f, 0x84, 0x8b, 0x00, 0x00, 0x00, 0xeb, 0x54,
  0x41, 0x8b, 0x40, 0x04, 0xa9, 0x01, 0x00, 0x00, 0x00, 0x75, 0x76, 0xeb, 0x47,
  0x41, 0x8b, 0x40, 0x04, 0x41, 0x89, 0xc1, 0x41, 0x83, 0xe1, 0x03,
  0x41, 0x83, 0xf9, 0x03, 0x74, 0x5b,
  0x4d, 0x8b, 0x48, 0x20, 0x4d, 0x3b, 0x48, 0x28, 0x77, 0x69,
  0x49, 0x8b, 0x40, 0x08, 0x48, 0x39, 0xf0, 0x77, 0x60
]

def selfAuditSeg4 : List UInt8 := [
  0x49, 0x89, 0xf1, 0x49, 0x29, 0xc1, 0x4d, 0x39, 0x48, 0x20, 0x77, 0x54,
  0x45, 0x8b, 0x48, 0x04, 0x41, 0xf7, 0xc1, 0x01, 0x00, 0x00, 0x00, 0x74, 0x0a,
  0x49, 0xff, 0xc2, 0x48, 0x89, 0xc7, 0x4d, 0x8b, 0x58, 0x20,
  0x49, 0x83, 0xc0, 0x38, 0x48, 0xff, 0xc9, 0x0f, 0x85, 0x73, 0xff, 0xff, 0xff,
  0x49, 0x83, 0xfa, 0x01, 0x75, 0x32, 0x48, 0x89, 0x3a, 0x4c, 0x89, 0x5a, 0x08,
  0x31, 0xc0, 0xc3
]

def selfAuditSeg5 : List UInt8 := [
  0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3,
  0x48, 0xc7, 0xc0, 0xfe, 0xff, 0xff, 0xff, 0xc3,
  0x48, 0xc7, 0xc0, 0xfd, 0xff, 0xff, 0xff, 0xc3,
  0x48, 0xc7, 0xc0, 0xfc, 0xff, 0xff, 0xff, 0xc3,
  0x48, 0xc7, 0xc0, 0xfb, 0xff, 0xff, 0xff, 0xc3,
  0x48, 0xc7, 0xc0, 0xfa, 0xff, 0xff, 0xff, 0xc3
]

/-- Exact 355-byte self-hosted `pcc_elf_audit` (`elf64_loader_audit`) x86-64 machine code. -/
def selfPccElfAuditBytes : List UInt8 :=
  selfAuditSeg0 ++ (selfAuditSeg1 ++ (selfAuditSeg2 ++ (selfAuditSeg3 ++ (selfAuditSeg4 ++ selfAuditSeg5))))

private theorem selfAuditSeg0_len : selfAuditSeg0.length = 62 := rfl
private theorem selfAuditSeg1_len : selfAuditSeg1.length = 58 := rfl
private theorem selfAuditSeg2_len : selfAuditSeg2.length = 63 := rfl
private theorem selfAuditSeg3_len : selfAuditSeg3.length = 60 := rfl
private theorem selfAuditSeg4_len : selfAuditSeg4.length = 64 := rfl
private theorem selfAuditSeg5_len : selfAuditSeg5.length = 48 := rfl

theorem selfPccElfAuditBytes_length : selfPccElfAuditBytes.length = 355 := by
  simp only [selfPccElfAuditBytes, List.length_append, selfAuditSeg0_len, selfAuditSeg1_len,
    selfAuditSeg2_len, selfAuditSeg3_len, selfAuditSeg4_len, selfAuditSeg5_len]

private theorem seg0_eq : selfAuditSeg0 = elfSeg0 := rfl
private theorem seg1_eq : selfAuditSeg1 = elfSeg1 := rfl
private theorem seg2_eq : selfAuditSeg2 = elfSeg2 := rfl
private theorem seg3_eq : selfAuditSeg3 = elfSeg3 := rfl
private theorem seg4_eq : selfAuditSeg4 = elfSeg4 := rfl
private theorem seg5_eq : selfAuditSeg5 = elfSeg5 := rfl

/-- The embedded self-hosted bytes are byte-for-byte the bytes certified by `X86_64PccTcbSem`. -/
theorem selfPccElfAuditBytes_eq_lean_proved : selfPccElfAuditBytes = elf64LoaderAuditBytes := by
  simp only [selfPccElfAuditBytes, elf64LoaderAuditBytes, seg0_eq, seg1_eq, seg2_eq, seg3_eq,
    seg4_eq, seg5_eq]

/-- Shallow segmented byte fetch (`<= 64`-deep list lookups). -/
def selfByte (i : Nat) : Option UInt8 :=
  if i < 62 then selfAuditSeg0[i]?
  else if i < 120 then selfAuditSeg1[i - 62]?
  else if i < 183 then selfAuditSeg2[i - 120]?
  else if i < 243 then selfAuditSeg3[i - 183]?
  else if i < 307 then selfAuditSeg4[i - 243]?
  else selfAuditSeg5[i - 307]?

theorem selfByte_eq : (fun i => selfPccElfAuditBytes[i]?) = selfByte := by
  funext i
  simp only [selfPccElfAuditBytes, selfByte]
  by_cases h0 : i < 62
  · simp only [h0, ↓reduceIte]
    exact List.getElem?_append_left (by rw [selfAuditSeg0_len]; exact h0)
  · simp only [h0, ↓reduceIte]
    rw [List.getElem?_append_right (by rw [selfAuditSeg0_len]; omega), selfAuditSeg0_len]
    by_cases h1 : i < 120
    · simp only [h1, ↓reduceIte]
      exact List.getElem?_append_left (by rw [selfAuditSeg1_len]; omega)
    · simp only [h1, ↓reduceIte]
      rw [List.getElem?_append_right (by rw [selfAuditSeg1_len]; omega), selfAuditSeg1_len,
          show i - 62 - 58 = i - 120 by omega]
      by_cases h2 : i < 183
      · simp only [h2, ↓reduceIte]
        exact List.getElem?_append_left (by rw [selfAuditSeg2_len]; omega)
      · simp only [h2, ↓reduceIte]
        rw [List.getElem?_append_right (by rw [selfAuditSeg2_len]; omega), selfAuditSeg2_len,
            show i - 120 - 63 = i - 183 by omega]
        by_cases h3 : i < 243
        · simp only [h3, ↓reduceIte]
          exact List.getElem?_append_left (by rw [selfAuditSeg3_len]; omega)
        · simp only [h3, ↓reduceIte]
          rw [List.getElem?_append_right (by rw [selfAuditSeg3_len]; omega), selfAuditSeg3_len,
              show i - 183 - 60 = i - 243 by omega]
          by_cases h4 : i < 307
          · simp only [h4, ↓reduceIte]
            exact List.getElem?_append_left (by rw [selfAuditSeg4_len]; omega)
          · simp only [h4, ↓reduceIte]
            rw [List.getElem?_append_right (by rw [selfAuditSeg4_len]; omega), selfAuditSeg4_len,
                show i - 243 - 64 = i - 307 by omega]

theorem decode_self_at_eq (pc : Nat) :
    decodeX86At selfPccElfAuditBytes pc = decodeX86From selfByte pc := by
  unfold decodeX86At
  rw [selfByte_eq]

/-- Exact instruction-by-instruction decode table `(pc, instr, nextPc)` of all 355 bytes,
split into 6 chunks so each kernel `decide` stays shallow. -/
def selfDecodeT0 : List (Nat × X86Instr × Nat) := [
  (0x000, .cmp64RI8 .rsi 0x40#8, 0x004),
  (0x004, .jcc .b 0x133, 0x00a),
  (0x00a, .mov32Mem .rax .rdi 0, 0x00c),
  (0x00c, .cmp32RI32 .rax 0x464c457f#32, 0x011),
  (0x011, .jcc .ne 0x133, 0x017),
  (0x017, .movzblMem .rax .rdi 4, 0x01b),
  (0x01b, .cmp32RI8 .rax 0x02#8, 0x01e),
  (0x01e, .jcc .ne 0x133, 0x024),
  (0x024, .movzblMem .rax .rdi 5, 0x028),
  (0x028, .cmp32RI8 .rax 0x01#8, 0x02b),
  (0x02b, .jcc .ne 0x133, 0x031),
  (0x031, .movzwlMem .rax .rdi 18, 0x035),
  (0x035, .cmp32RI8 .rax 0x3e#8, 0x038),
  (0x038, .jcc .ne 0x133, 0x03e),
  (0x03e, .movzwlMem .rax .rdi 54, 0x042),
  (0x042, .cmp32RI8 .rax 0x38#8, 0x045)]

def selfDecodeT1 : List (Nat × X86Instr × Nat) := [
  (0x045, .jcc .ne 0x133, 0x04b),
  (0x04b, .movzwlMem .rcx .rdi 56, 0x04f),
  (0x04f, .test64RR .rcx .rcx, 0x052),
  (0x052, .jcc .e 0x133, 0x058),
  (0x058, .cmp64RI8 .rcx 0x10#8, 0x05c),
  (0x05c, .jcc .a 0x133, 0x062),
  (0x062, .mov64Mem .r8 .rdi 32, 0x066),
  (0x066, .test64RR .r8 .r8, 0x069),
  (0x069, .jcc .e 0x133, 0x06f),
  (0x06f, .cmp64RR .r8 .rsi, 0x072),
  (0x072, .jcc .a 0x133, 0x078),
  (0x078, .mov64RR .rax .rsi, 0x07b),
  (0x07b, .sub64RR .rax .r8, 0x07e),
  (0x07e, .imul64RRI8 .r9 .rcx 0x38#8, 0x082),
  (0x082, .cmp64RR .r9 .rax, 0x085),
  (0x085, .jcc .a 0x133, 0x08b)]

def selfDecodeT2 : List (Nat × X86Instr × Nat) := [
  (0x08b, .add64RR .r8 .rdi, 0x08e),
  (0x08e, .xor32RR .r10 .r10, 0x091),
  (0x091, .xor32RR .rdi .rdi, 0x093),
  (0x093, .xor32RR .r11 .r11, 0x096),
  (0x096, .mov32Mem .rax .r8 0, 0x099),
  (0x099, .cmp32RI8 .rax 0x01#8, 0x09c),
  (0x09c, .jcc .e 0x0cf, 0x09e),
  (0x09e, .cmp32RI32 .rax 0x6474e551#32, 0x0a3),
  (0x0a3, .jcc .e 0x0c2, 0x0a5),
  (0x0a5, .cmp32RI8 .rax 0x02#8, 0x0a8),
  (0x0a8, .jcc .e 0x14b, 0x0ae),
  (0x0ae, .cmp32RI8 .rax 0x03#8, 0x0b1),
  (0x0b1, .jcc .e 0x14b, 0x0b7),
  (0x0b7, .cmp32RI8 .rax 0x07#8, 0x0ba),
  (0x0ba, .jcc .e 0x14b, 0x0c0),
  (0x0c0, .jmp 0x116, 0x0c2)]

def selfDecodeT3 : List (Nat × X86Instr × Nat) := [
  (0x0c2, .mov32Mem .rax .r8 4, 0x0c6),
  (0x0c6, .test32RI32 .rax 0x00000001#32, 0x0cb),
  (0x0cb, .jcc .ne 0x143, 0x0cd),
  (0x0cd, .jmp 0x116, 0x0cf),
  (0x0cf, .mov32Mem .rax .r8 4, 0x0d3),
  (0x0d3, .mov32RR .r9 .rax, 0x0d6),
  (0x0d6, .and32RI8 .r9 0x03#8, 0x0da),
  (0x0da, .cmp32RI8 .r9 0x03#8, 0x0de),
  (0x0de, .jcc .e 0x13b, 0x0e0),
  (0x0e0, .mov64Mem .r9 .r8 32, 0x0e4),
  (0x0e4, .cmp64RegMem .r9 .r8 40, 0x0e8),
  (0x0e8, .jcc .a 0x153, 0x0ea),
  (0x0ea, .mov64Mem .rax .r8 8, 0x0ee),
  (0x0ee, .cmp64RR .rax .rsi, 0x0f1),
  (0x0f1, .jcc .a 0x153, 0x0f3),
  (0x0f3, .mov64RR .r9 .rsi, 0x0f6)]

def selfDecodeT4 : List (Nat × X86Instr × Nat) := [
  (0x0f6, .sub64RR .r9 .rax, 0x0f9),
  (0x0f9, .cmp64MemReg .r8 .r9 32, 0x0fd),
  (0x0fd, .jcc .a 0x153, 0x0ff),
  (0x0ff, .mov32Mem .r9 .r8 4, 0x103),
  (0x103, .test32RI32 .r9 0x00000001#32, 0x10a),
  (0x10a, .jcc .e 0x116, 0x10c),
  (0x10c, .inc64R .r10, 0x10f),
  (0x10f, .mov64RR .rdi .rax, 0x112),
  (0x112, .mov64Mem .r11 .r8 32, 0x116),
  (0x116, .add64RI8 .r8 0x38#8, 0x11a),
  (0x11a, .dec64R .rcx, 0x11d),
  (0x11d, .jcc .ne 0x096, 0x123),
  (0x123, .cmp64RI8 .r10 0x01#8, 0x127),
  (0x127, .jcc .ne 0x15b, 0x129),
  (0x129, .mov64Store .rdx .rdi 0, 0x12c),
  (0x12c, .mov64Store .rdx .r11 8, 0x130)]

def selfDecodeT5 : List (Nat × X86Instr × Nat) := [
  (0x130, .xor32RR .rax .rax, 0x132),
  (0x132, .ret, 0x133),
  (0x133, .mov64Imm32 .rax 0xffffffff#32, 0x13a),
  (0x13a, .ret, 0x13b),
  (0x13b, .mov64Imm32 .rax 0xfffffffe#32, 0x142),
  (0x142, .ret, 0x143),
  (0x143, .mov64Imm32 .rax 0xfffffffd#32, 0x14a),
  (0x14a, .ret, 0x14b),
  (0x14b, .mov64Imm32 .rax 0xfffffffc#32, 0x152),
  (0x152, .ret, 0x153),
  (0x153, .mov64Imm32 .rax 0xfffffffb#32, 0x15a),
  (0x15a, .ret, 0x15b),
  (0x15b, .mov64Imm32 .rax 0xfffffffa#32, 0x162),
  (0x162, .ret, 0x163)]

/-- The complete 94-instruction decode table of `selfPccElfAuditBytes`. -/
def selfDecodeTable : List (Nat × X86Instr × Nat) :=
  selfDecodeT0 ++ selfDecodeT1 ++ selfDecodeT2 ++ selfDecodeT3 ++ selfDecodeT4 ++ selfDecodeT5

/-- Boolean decode check for one table chunk against the shallow byte fetch. -/
def decodeChunkOk (t : List (Nat × X86Instr × Nat)) : Bool :=
  t.all (fun e => decodeX86From selfByte e.1 == some (e.2.1, e.2.2))

private theorem decT0 : decodeChunkOk selfDecodeT0 = true := by decide
private theorem decT1 : decodeChunkOk selfDecodeT1 = true := by decide
private theorem decT2 : decodeChunkOk selfDecodeT2 = true := by decide
private theorem decT3 : decodeChunkOk selfDecodeT3 = true := by decide
private theorem decT4 : decodeChunkOk selfDecodeT4 = true := by decide
private theorem decT5 : decodeChunkOk selfDecodeT5 = true := by decide

/-- `tiles t pc endPc`: the decoded instructions are contiguous, each of positive length,
starting exactly at `pc` and ending exactly at `endPc` (no gaps, no overlaps). -/
def tiles : List (Nat × X86Instr × Nat) → Nat → Nat → Bool
  | [], pc, endPc => pc == endPc
  | e :: t, pc, endPc => e.1 == pc && decide (e.1 < e.2.2) && tiles t e.2.2 endPc

/-- Instruction-level `rsp` footprint (zero stack accesses ⇒ arbitrary `stackMem0` is irrelevant). -/
def instrTouchesRsp : X86Instr → Bool
  | .cmp64RI8 r _ => r == .rsp
  | .cmp64RR a b => a == .rsp || b == .rsp
  | .cmp32RI32 r _ => r == .rsp
  | .cmp32RI8 r _ => r == .rsp
  | .cmp64RegMem a b _ => a == .rsp || b == .rsp
  | .cmp64MemReg a b _ => a == .rsp || b == .rsp
  | .test64RR a b => a == .rsp || b == .rsp
  | .test32RI32 r _ => r == .rsp
  | .movzblMem a b _ => a == .rsp || b == .rsp
  | .movzwlMem a b _ => a == .rsp || b == .rsp
  | .mov32Mem a b _ => a == .rsp || b == .rsp
  | .mov64Mem a b _ => a == .rsp || b == .rsp
  | .mov64Store a b _ => a == .rsp || b == .rsp
  | .mov64RR a b => a == .rsp || b == .rsp
  | .mov32RR a b => a == .rsp || b == .rsp
  | .mov64Imm32 r _ => r == .rsp
  | .xor32RR a b => a == .rsp || b == .rsp
  | .and32RI8 r _ => r == .rsp
  | .sub64RR a b => a == .rsp || b == .rsp
  | .add64RR a b => a == .rsp || b == .rsp
  | .add64RI8 r _ => r == .rsp
  | .imul64RRI8 a b _ => a == .rsp || b == .rsp
  | .inc64R r => r == .rsp
  | .dec64R r => r == .rsp
  | .shr64RI8 r _ => r == .rsp
  | .mov32SibLoad a b c => a == .rsp || b == .rsp || c == .rsp
  | .mov32SibStore a b c => a == .rsp || b == .rsp || c == .rsp
  | .add32SibLoad a b c => a == .rsp || b == .rsp || c == .rsp
  | .add32RR a b => a == .rsp || b == .rsp
  | .ror32RI8 r _ => r == .rsp
  | .jcc _ _ => false
  | .jmp _ => false
  | .ret => false

/-- Memory-store footprint: `some base` for store instructions, `none` otherwise. -/
def instrStoreBase : X86Instr → Option TcbReg
  | .mov64Store base _ _ => some base
  | .mov32SibStore base _ _ => some base
  | _ => none

private theorem selfDecodeTable_tiles : tiles selfDecodeTable 0 355 = true := by decide
private theorem selfDecodeTable_len : selfDecodeTable.length = 94 := by decide
private theorem selfDecodeTable_no_rsp :
    selfDecodeTable.all (fun e => !instrTouchesRsp e.2.1) = true := by decide
private theorem selfDecodeTable_stores_rdx :
    selfDecodeTable.all (fun e => match instrStoreBase e.2.1 with
      | some b => b == .rdx
      | none => true) = true := by decide

/-- **Exact byte-for-byte decoding of all 355 bytes** into 94 instructions tiling `[0, 355)`,
with zero `rsp`/stack accesses and every store `rdx`-relative (the 16-byte output buffer). -/
theorem selfPccElfAudit_decode_exact :
    (∀ e ∈ selfDecodeTable, decodeX86At selfPccElfAuditBytes e.1 = some (e.2.1, e.2.2)) ∧
    tiles selfDecodeTable 0 selfPccElfAuditBytes.length = true ∧
    selfDecodeTable.length = 94 ∧
    (∀ e ∈ selfDecodeTable, instrTouchesRsp e.2.1 = false) ∧
    (∀ e ∈ selfDecodeTable, ∀ b, instrStoreBase e.2.1 = some b → b = .rdx) := by
  refine ⟨?_, by rw [selfPccElfAuditBytes_length]; exact selfDecodeTable_tiles,
    selfDecodeTable_len, ?_, ?_⟩
  · intro e he
    rw [decode_self_at_eq]
    have hall : decodeChunkOk selfDecodeTable = true := by
      simp only [decodeChunkOk, selfDecodeTable, List.all_append, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨decT0, decT1⟩, decT2⟩, decT3⟩, decT4⟩, decT5⟩
    simp only [decodeChunkOk, List.all_eq_true] at hall
    exact eq_of_beq (hall e he)
  · intro e he
    have h := List.all_eq_true.mp selfDecodeTable_no_rsp e he
    simpa using h
  · intro e he b hb
    have h := List.all_eq_true.mp selfDecodeTable_stores_rdx e he
    rw [hb] at h
    exact eq_of_beq h

/-! ## Part B. Universal ELF64 Security Soundness of the 355-Byte Machine Code -/

/-- `e_phnum` of the ELF at `p`. -/
def elfPhnum (mem : Mem) (p : BitVec 64) : Nat := (readU16 mem (p + 56#64)).toNat

/-- `e_phoff` of the ELF at `p`. -/
def elfPhoff (mem : Mem) (p : BitVec 64) : BitVec 64 := readU64 mem (p + 32#64)

/-- Address of program header `i`. -/
def phdrPtr (mem : Mem) (p : BitVec 64) (i : Nat) : BitVec 64 :=
  p + readU64 mem (p + 32#64) + BitVec.ofNat 64 (i * 56)

/-- `PT_LOAD` with `PF_X`. -/
def isExecLoad (mem : Mem) (ph : BitVec 64) : Bool :=
  readU32 mem ph == PT_LOAD_U32 && (readU32 mem (ph + 4#64) &&& 1#32) != 0#32

/-- Number of executable `PT_LOAD`s among `n` consecutive program headers. -/
def execLoadCount (mem : Mem) : Nat → BitVec 64 → Nat
  | 0, _ => 0
  | k + 1, cur => (if isExecLoad mem cur then 1 else 0) + execLoadCount mem k (cur + 56#64)

/-- Per-program-header loader-view security predicate. -/
structure PhdrSecure (mem : Mem) (elfLen ph : BitVec 64) : Prop where
  load_not_wx     : readU32 mem ph = PT_LOAD_U32 → (readU32 mem (ph + 4#64) &&& 3#32) ≠ 3#32
  load_fsz_le_msz : readU32 mem ph = PT_LOAD_U32 →
    (readU64 mem (ph + 32#64)).toNat ≤ (readU64 mem (ph + 40#64)).toNat
  load_in_file    : readU32 mem ph = PT_LOAD_U32 →
    (readU64 mem (ph + 8#64)).toNat + (readU64 mem (ph + 32#64)).toNat ≤ elfLen.toNat
  stack_not_exec  : readU32 mem ph = PT_GNU_STACK_U32 → (readU32 mem (ph + 4#64) &&& 1#32) = 0#32
  not_dynamic     : readU32 mem ph ≠ PT_DYNAMIC_U32
  not_interp      : readU32 mem ph ≠ PT_INTERP_U32
  not_tls         : readU32 mem ph ≠ PT_TLS_U32

/-- **Universal ELF64 loader-view security predicate** (what an ACCEPT certifies). -/
structure Elf64Secure (mem : Mem) (p elfLen : BitVec 64) : Prop where
  len_ge_ehdr       : 64 ≤ elfLen.toNat
  magic             : readU32 mem p = ELF_MAGIC_U32
  class64           : readU8 mem (p + 4#64) = 2
  little_endian     : readU8 mem (p + 5#64) = 1
  machine_x86_64    : readU16 mem (p + 18#64) = 62#16
  phentsize_56      : readU16 mem (p + 54#64) = 56#16
  phnum_pos         : 1 ≤ elfPhnum mem p
  phnum_le_16       : elfPhnum mem p ≤ 16
  phoff_nonzero     : elfPhoff mem p ≠ 0#64
  phtable_in_file   : (elfPhoff mem p).toNat + elfPhnum mem p * 56 ≤ elfLen.toNat
  phdrs_secure      : ∀ i < elfPhnum mem p, PhdrSecure mem elfLen (phdrPtr mem p i)
  one_exec_load     : execLoadCount mem (elfPhnum mem p) (p + elfPhoff mem p) = 1
  exists_exec_load  : ∃ i < elfPhnum mem p, isExecLoad mem (phdrPtr mem p i) = true

private theorem pt_consts_ne :
    PT_LOAD_U32 ≠ PT_GNU_STACK_U32 ∧ PT_LOAD_U32 ≠ PT_DYNAMIC_U32 ∧ PT_LOAD_U32 ≠ PT_INTERP_U32 ∧
    PT_LOAD_U32 ≠ PT_TLS_U32 ∧ PT_GNU_STACK_U32 ≠ PT_DYNAMIC_U32 ∧
    PT_GNU_STACK_U32 ≠ PT_INTERP_U32 ∧ PT_GNU_STACK_U32 ≠ PT_TLS_U32 := by decide

/-- One-phdr audit step: OK ⇒ `PhdrSecure`, exact exec-count increment, and the recorded
exec range is either unchanged or a fully in-file `PT_LOAD` range. -/
theorem auditPhdrAt_ok_spec {mem : Mem} {elfLen cur : BitVec 64} {c : Nat} {o f : BitVec 64}
    {c' : Nat} {o' f' : BitVec 64}
    (h : auditPhdrAt mem elfLen cur c o f = .ok c' o' f') :
    PhdrSecure mem elfLen cur ∧
    c' = c + (if isExecLoad mem cur then 1 else 0) ∧
    ((c' = c ∧ o' = o ∧ f' = f) ∨ o'.toNat + f'.toNat ≤ elfLen.toNat) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := pt_consts_ne
  unfold auditPhdrAt at h
  dsimp only at h
  by_cases hl : readU32 mem cur = PT_LOAD_U32
  · simp only [hl, beq_self_eq_true, ↓reduceIte] at h
    by_cases hwx : (readU32 mem (cur + 4#64) &&& 3#32) = 3#32
    · simp [hwx] at h
    · simp only [beq_false_of_ne hwx, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : (readU64 mem (cur + 32#64)).toNat > (readU64 mem (cur + 40#64)).toNat
      · simp [h1] at h
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : (readU64 mem (cur + 8#64)).toNat > elfLen.toNat
        · simp [h2] at h
        · simp only [h2, ↓reduceIte] at h
          by_cases h3 : (readU64 mem (cur + 32#64)).toNat >
              elfLen.toNat - (readU64 mem (cur + 8#64)).toNat
          · simp [h3] at h
          · simp only [h3, ↓reduceIte] at h
            have hsec : PhdrSecure mem elfLen cur :=
              { load_not_wx := fun _ => hwx
                load_fsz_le_msz := fun _ => by omega
                load_in_file := fun _ => by omega
                stack_not_exec := fun hs => absurd (hl.symm.trans hs) n1
                not_dynamic := by rw [hl]; exact n2
                not_interp := by rw [hl]; exact n3
                not_tls := by rw [hl]; exact n4 }
            by_cases hx : (readU32 mem (cur + 4#64) &&& 1#32) = 0#32
            · simp only [hx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                PhdrStepResult.ok.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              refine ⟨hsec, ?_, Or.inl ⟨rfl, rfl, rfl⟩⟩
              simp [isExecLoad, hl, hx]
            · have hx' : ((readU32 mem (cur + 4#64) &&& 1#32) != 0#32) = true := by
                simpa [bne_iff_ne] using hx
              simp only [hx', ↓reduceIte, PhdrStepResult.ok.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              refine ⟨hsec, ?_, Or.inr (by omega)⟩
              simp [isExecLoad, hl, hx']
  · simp only [beq_false_of_ne hl, Bool.false_eq_true, ↓reduceIte] at h
    have hnx : isExecLoad mem cur = false := by simp [isExecLoad, beq_false_of_ne hl]
    by_cases hg : readU32 mem cur = PT_GNU_STACK_U32
    · simp only [hg, beq_self_eq_true, ↓reduceIte] at h
      by_cases hx : (readU32 mem (cur + 4#64) &&& 1#32) = 0#32
      · simp only [hx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          PhdrStepResult.ok.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨{ load_not_wx := fun h' => absurd h' hl
                  load_fsz_le_msz := fun h' => absurd h' hl
                  load_in_file := fun h' => absurd h' hl
                  stack_not_exec := fun _ => hx
                  not_dynamic := by rw [hg]; exact n5
                  not_interp := by rw [hg]; exact n6
                  not_tls := by rw [hg]; exact n7 }, by simp [hnx], Or.inl ⟨rfl, rfl, rfl⟩⟩
      · have hx' : ((readU32 mem (cur + 4#64) &&& 1#32) != 0#32) = true := by
          simpa [bne_iff_ne] using hx
        simp [hx'] at h
    · simp only [beq_false_of_ne hg, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hf : (readU32 mem cur == PT_DYNAMIC_U32 || readU32 mem cur == PT_INTERP_U32 ||
          readU32 mem cur == PT_TLS_U32) = true
      · simp [hf] at h
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, PhdrStepResult.ok.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hf
        obtain ⟨⟨hd, hi⟩, ht⟩ := hf
        exact ⟨{ load_not_wx := fun h' => absurd h' hl
                 load_fsz_le_msz := fun h' => absurd h' hl
                 load_in_file := fun h' => absurd h' hl
                 stack_not_exec := fun h' => absurd h' hg
                 not_dynamic := hd
                 not_interp := hi
                 not_tls := ht }, by simp [hnx], Or.inl ⟨rfl, rfl, rfl⟩⟩

private theorem ptr_step (cur : BitVec 64) (j : Nat) :
    cur + 56#64 + BitVec.ofNat 64 (j * 56) = cur + BitVec.ofNat 64 ((j + 1) * 56) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1; congr 1; omega

/-- Whole-loop OK ⇒ every program header is secure, exact exec count, range invariant. -/
theorem auditPhdrsLoop_ok_spec (mem : Mem) (elfLen : BitVec 64) :
    ∀ n cur c o f c' o' f',
    auditPhdrsLoop mem elfLen n cur c o f = .ok c' o' f' →
    (∀ i < n, PhdrSecure mem elfLen (cur + BitVec.ofNat 64 (i * 56))) ∧
    c' = c + execLoadCount mem n cur ∧
    ((c = 0 ∨ o.toNat + f.toNat ≤ elfLen.toNat) → (c' = 0 ∨ o'.toNat + f'.toNat ≤ elfLen.toNat)) := by
  intro n
  induction n with
  | zero =>
      intro cur c o f c' o' f' h
      simp only [auditPhdrsLoop, PhdrStepResult.ok.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), by simp [execLoadCount], id⟩
  | succ k ih =>
      intro cur c o f c' o' f' h
      simp only [auditPhdrsLoop] at h
      cases h1 : auditPhdrAt mem elfLen cur c o f with
      | err e => rw [h1] at h; cases h
      | ok c1 o1 f1 =>
          rw [h1] at h
          obtain ⟨hsec, hc1, hr1⟩ := auditPhdrAt_ok_spec h1
          obtain ⟨hall, hc', hr'⟩ := ih (cur + 56#64) c1 o1 f1 c' o' f' h
          refine ⟨?_, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero => simpa using hsec
            | succ j =>
                have := hall j (by omega)
                rw [ptr_step] at this
                exact this
          · rw [hc', hc1]; simp only [execLoadCount]; omega
          · intro hinv
            apply hr'
            rcases hr1 with ⟨hc, ho, hf⟩ | hb
            · subst hc; subst ho; subst hf; exact hinv
            · exact Or.inr hb

/-- A positive exec count yields a concrete executable `PT_LOAD` index. -/
theorem execLoadCount_pos (mem : Mem) :
    ∀ n cur, 0 < execLoadCount mem n cur →
      ∃ i < n, isExecLoad mem (cur + BitVec.ofNat 64 (i * 56)) = true := by
  intro n
  induction n with
  | zero => intro cur h; simp [execLoadCount] at h
  | succ k ih =>
      intro cur h
      simp only [execLoadCount] at h
      by_cases hx : isExecLoad mem cur = true
      · exact ⟨0, by omega, by simpa using hx⟩
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
        obtain ⟨j, hj, hjx⟩ := ih (cur + 56#64) h
        exact ⟨j + 1, by omega, by rw [← ptr_step]; exact hjx⟩

/-- Decoded header facts of `elf64HeaderOk = true`. -/
theorem headerOk_facts {mem : Mem} {p l : BitVec 64} (h : elf64HeaderOk mem p l = true) :
    64 ≤ l.toNat ∧ readU32 mem p = ELF_MAGIC_U32 ∧ readU8 mem (p + 4#64) = 2 ∧
    readU8 mem (p + 5#64) = 1 ∧ readU16 mem (p + 18#64) = 62#16 ∧
    readU16 mem (p + 54#64) = 56#16 ∧ 1 ≤ elfPhnum mem p ∧ elfPhnum mem p ≤ 16 ∧
    elfPhoff mem p ≠ 0#64 ∧ (elfPhoff mem p).toNat + elfPhnum mem p * 56 ≤ l.toNat := by
  unfold elf64HeaderOk at h
  by_cases h1 : l.toNat < 64
  · simp [h1] at h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : (readU32 mem p != ELF_MAGIC_U32) = true
  · simp [h2] at h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (readU8 mem (p + 4#64) != 2) = true
  · simp [h3] at h
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h4 : (readU8 mem (p + 5#64) != 1) = true
  · simp [h4] at h
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h5 : (readU16 mem (p + 18#64) != 62#16) = true
  · simp [h5] at h
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h6 : (readU16 mem (p + 54#64) != 56#16) = true
  · simp [h6] at h
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h7 : ((readU16 mem (p + 56#64)).toNat == 0 ||
      decide ((readU16 mem (p + 56#64)).toNat > 16)) = true
  · simp [h7] at h
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h8 : (readU64 mem (p + 32#64) == 0#64) = true
  · simp [h8] at h
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h9 : (readU64 mem (p + 32#64)).toNat > l.toNat
  · simp [h9] at h
  simp only [h9, ↓reduceIte, decide_eq_true_eq] at h
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h2 h3 h4 h5 h6
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h7
  simp only [beq_iff_eq] at h8
  refine ⟨by omega, h2, h3, h4, h5, h6, ?_, ?_, h8, ?_⟩
  · unfold elfPhnum; omega
  · unfold elfPhnum; omega
  · unfold elfPhnum elfPhoff; omega

/-- Spec-level ACCEPT ⇒ `Elf64Secure` and the certified exec range lies inside the file. -/
theorem elf64AuditSpec_accept_secure {mem : Mem} {p l o f : BitVec 64}
    (h : elf64AuditSpec mem p l = .accept o f) :
    Elf64Secure mem p l ∧ o.toNat + f.toNat ≤ l.toNat := by
  unfold elf64AuditSpec at h
  cases hh : elf64HeaderOk mem p l with
  | false => simp [hh] at h
  | true =>
      simp only [hh, ↓reduceIte] at h
      obtain ⟨hl, hm, hc, hd, hmach, hpe, hn1, hn16, hoff, htab⟩ := headerOk_facts hh
      cases hloop : auditPhdrsLoop mem l (readU16 mem (p + 56#64)).toNat
          (p + readU64 mem (p + 32#64)) 0 0#64 0#64 with
      | err e => rw [hloop] at h; cases h
      | ok ec eo ef =>
          rw [hloop] at h
          dsimp only at h
          by_cases hec : ec = 1
          · simp only [hec, beq_self_eq_true, ↓reduceIte, ElfAuditResult.accept.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hall, hcnt, hinv⟩ := auditPhdrsLoop_ok_spec mem l _ _ _ _ _ _ _ _ hloop
            have hcnt1 : execLoadCount mem (elfPhnum mem p) (p + elfPhoff mem p) = 1 := by
              unfold elfPhnum elfPhoff; omega
            obtain ⟨i, hi, hix⟩ := execLoadCount_pos mem _ _ (by rw [hcnt1]; omega)
            refine ⟨{ len_ge_ehdr := hl, magic := hm, class64 := hc, little_endian := hd,
                      machine_x86_64 := hmach, phentsize_56 := hpe, phnum_pos := hn1,
                      phnum_le_16 := hn16, phoff_nonzero := hoff, phtable_in_file := htab,
                      phdrs_secure := fun i hi => hall i hi,
                      one_exec_load := hcnt1,
                      exists_exec_load := ⟨i, hi, hix⟩ }, ?_⟩
            rcases hinv (Or.inl rfl) with h0 | hb
            · omega
            · exact hb
          · simp [beq_false_of_ne hec] at h

/-- Every REJECT code of the spec is non-zero (fail-closed: `0` is reserved for ACCEPT). -/
private theorem auditPhdrAt_err_cases {mem : Mem} {elfLen cur : BitVec 64} {c : Nat}
    {o f e : BitVec 64} (h : auditPhdrAt mem elfLen cur c o f = .err e) : e ≠ 0#64 := by
  unfold auditPhdrAt at h
  dsimp only at h
  by_cases h1 : (readU32 mem cur == PT_LOAD_U32) = true
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : ((readU32 mem (cur + 4#64) &&& 3#32) == 3#32) = true
    · simp only [h2, ↓reduceIte] at h; cases h; decide
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (readU64 mem (cur + 32#64)).toNat > (readU64 mem (cur + 40#64)).toNat
      · simp only [h3, ↓reduceIte] at h; cases h; decide
      · simp only [h3, ↓reduceIte] at h
        by_cases h4 : (readU64 mem (cur + 8#64)).toNat > elfLen.toNat
        · simp only [h4, ↓reduceIte] at h; cases h; decide
        · simp only [h4, ↓reduceIte] at h
          by_cases h5 : (readU64 mem (cur + 32#64)).toNat >
              elfLen.toNat - (readU64 mem (cur + 8#64)).toNat
          · simp only [h5, ↓reduceIte] at h; cases h; decide
          · simp only [h5, ↓reduceIte] at h
            by_cases h6 : ((readU32 mem (cur + 4#64) &&& 1#32) != 0#32) = true
            · simp only [h6, ↓reduceIte] at h; cases h
            · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (readU32 mem cur == PT_GNU_STACK_U32) = true
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : ((readU32 mem (cur + 4#64) &&& 1#32) != 0#32) = true
      · simp only [h3, ↓reduceIte] at h; cases h; decide
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (readU32 mem cur == PT_DYNAMIC_U32 || readU32 mem cur == PT_INTERP_U32 ||
          readU32 mem cur == PT_TLS_U32) = true
      · simp only [h3, ↓reduceIte] at h; cases h; decide
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem auditPhdrsLoop_err_ne_zero (mem : Mem) (elfLen : BitVec 64) :
    ∀ n cur c o f e, auditPhdrsLoop mem elfLen n cur c o f = .err e → e ≠ 0#64 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; simp [auditPhdrsLoop] at h
  | succ k ih =>
      intro cur c o f e h
      simp only [auditPhdrsLoop] at h
      cases h1 : auditPhdrAt mem elfLen cur c o f with
      | err e1 =>
          rw [h1] at h
          cases h
          exact auditPhdrAt_err_cases h1
      | ok c1 o1 f1 => rw [h1] at h; exact ih _ _ _ _ _ h

theorem elf64AuditSpec_retCode_zero {mem : Mem} {p l : BitVec 64}
    (h : (elf64AuditSpec mem p l).retCode = 0#64) :
    ∃ o f, elf64AuditSpec mem p l = .accept o f := by
  cases hs : elf64AuditSpec mem p l with
  | accept o f => exact ⟨o, f, rfl⟩
  | reject e =>
      exfalso
      rw [hs] at h
      simp only [ElfAuditResult.retCode] at h
      subst h
      unfold elf64AuditSpec at hs
      cases hh : elf64HeaderOk mem p l with
      | false => simp [hh] at hs; exact absurd hs (by decide)
      | true =>
          simp only [hh, ↓reduceIte] at hs
          cases hloop : auditPhdrsLoop mem l (readU16 mem (p + 56#64)).toNat
              (p + readU64 mem (p + 32#64)) 0 0#64 0#64 with
          | err e' =>
              rw [hloop] at hs
              simp only [ElfAuditResult.reject.injEq] at hs
              exact auditPhdrsLoop_err_ne_zero mem l _ _ _ _ _ _ hloop hs
          | ok ec eo ef =>
              rw [hloop] at hs
              dsimp only at hs
              by_cases hec : ec = 1
              · simp [hec] at hs
              · simp only [beq_false_of_ne hec, Bool.false_eq_true, ↓reduceIte,
                  ElfAuditResult.reject.injEq] at hs
                exact absurd hs.symm (by decide)

/-- **Machine contract of the self-hosted 355-byte auditor** (ANY memory ⇒ ANY `stackMem0`). -/
theorem self_pcc_elf_audit_machine_contract
    (auth : MemAuth) (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (elfPtr elfLen outPtr : BitVec 64)
    (hrdi : initRegs .rdi = elfPtr) (hrsi : initRegs .rsi = elfLen) (hrdx : initRegs .rdx = outPtr)
    (helf : MemReadableRange auth elfPtr elfLen.toNat)
    (hout : MemWritableRange auth outPtr 16) :
    (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).halted = true ∧
    (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).faulted = false ∧
    (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax =
      (elf64AuditSpec initMem elfPtr elfLen).retCode ∧
    AbiPreserved initRegs (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs ∧
    (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rsp =
      initRegs .rsp ∧
    (∀ r, isCalleeSaved r = true →
      (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs r = initRegs r) ∧
    (∀ a : BitVec 64, (∀ i < 16, a ≠ outPtr + BitVec.ofNat 64 i) →
      (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).mem a = initMem a) := by
  have hs := elf64_audit_sound auth initRegs initMem elfPtr elfLen outPtr hrdi hrsi hrdx helf hout
  rw [← selfPccElfAuditBytes_eq_lean_proved] at hs
  generalize execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem = post at hs ⊢
  obtain ⟨hh, hf, hrax, habi, hm⟩ := hs
  refine ⟨hh, hf, hrax, habi, habi.2, habi.1, ?_⟩
  intro a ha
  cases hsp : elf64AuditSpec initMem elfPtr elfLen with
  | accept o f => rw [hsp] at hm; exact hm.2.2 a ha
  | reject e => rw [hsp] at hm; rw [hm]

/-- Zero writes to the input ELF buffer (whenever it is disjoint from the 16-byte out buffer). -/
theorem self_pcc_elf_audit_input_elf_unmodified
    (auth : MemAuth) (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (elfPtr elfLen outPtr : BitVec 64)
    (hrdi : initRegs .rdi = elfPtr) (hrsi : initRegs .rsi = elfLen) (hrdx : initRegs .rdx = outPtr)
    (helf : MemReadableRange auth elfPtr elfLen.toNat)
    (hout : MemWritableRange auth outPtr 16)
    (hdisj : ∀ i < elfLen.toNat, ∀ j < 16,
      elfPtr + BitVec.ofNat 64 i ≠ outPtr + BitVec.ofNat 64 j) :
    ∀ i < elfLen.toNat,
      (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).mem
        (elfPtr + BitVec.ofNat 64 i) = initMem (elfPtr + BitVec.ofNat 64 i) := by
  intro i hi
  have h := self_pcc_elf_audit_machine_contract auth initRegs initMem elfPtr elfLen outPtr
    hrdi hrsi hrdx helf hout
  exact h.2.2.2.2.2.2 _ (fun j hj => hdisj i hi j hj)

/-- **Universal ELF64 security soundness**: whenever the exact 355 bytes return `0` (ACCEPT)
on an ARBITRARY ELF buffer, the ELF is `Elf64Secure`, and the 16-byte output holds an exact
in-file `(p_offset, p_filesz)` range. -/
theorem self_pcc_elf_audit_accept_sound
    (auth : MemAuth) (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (elfPtr elfLen outPtr : BitVec 64)
    (hrdi : initRegs .rdi = elfPtr) (hrsi : initRegs .rsi = elfLen) (hrdx : initRegs .rdx = outPtr)
    (helf : MemReadableRange auth elfPtr elfLen.toNat)
    (hout : MemWritableRange auth outPtr 16)
    (hacc : (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax = 0#64) :
    Elf64Secure initMem elfPtr elfLen ∧
    ∃ off fsz : BitVec 64,
      elf64AuditSpec initMem elfPtr elfLen = .accept off fsz ∧
      readU64 (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).mem outPtr = off ∧
      readU64 (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).mem
        (outPtr + 8#64) = fsz ∧
      off.toNat + fsz.toNat ≤ elfLen.toNat := by
  have hs := elf64_audit_sound auth initRegs initMem elfPtr elfLen outPtr hrdi hrsi hrdx helf hout
  rw [← selfPccElfAuditBytes_eq_lean_proved] at hs
  obtain ⟨_, _, hrax, _, hm⟩ := hs
  rw [hacc] at hrax
  obtain ⟨o, f, hsp⟩ := elf64AuditSpec_retCode_zero hrax.symm
  obtain ⟨hsec, hb⟩ := elf64AuditSpec_accept_secure hsp
  rw [hsp] at hm
  exact ⟨hsec, o, f, hsp, hm.1, hm.2.1, hb⟩

/-- Generic fail-closed corollary: any ELF violating `Elf64Secure` is NEVER accepted. -/
theorem self_pcc_elf_audit_insecure_never_accepted
    (auth : MemAuth) (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (elfPtr elfLen outPtr : BitVec 64)
    (hrdi : initRegs .rdi = elfPtr) (hrsi : initRegs .rsi = elfLen) (hrdx : initRegs .rdx = outPtr)
    (helf : MemReadableRange auth elfPtr elfLen.toNat)
    (hout : MemWritableRange auth outPtr 16)
    (hbad : ¬ Elf64Secure initMem elfPtr elfLen) :
    (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax ≠ 0#64 :=
  fun h0 => hbad (self_pcc_elf_audit_accept_sound auth initRegs initMem elfPtr elfLen outPtr
    hrdi hrsi hrdx helf hout h0).1

/-- First-failing-phdr lemma: if all earlier phdrs pass and phdr `idx` fails with `e`, the
whole loop returns exactly `e`. -/
theorem auditPhdrsLoop_first_err (mem : Mem) (elfLen : BitVec 64) (e : BitVec 64) :
    ∀ idx n cur c o f, idx < n →
    (∀ j < idx, ∀ c o f, ∃ c' o' f',
      auditPhdrAt mem elfLen (cur + BitVec.ofNat 64 (j * 56)) c o f = .ok c' o' f') →
    (∀ c o f, auditPhdrAt mem elfLen (cur + BitVec.ofNat 64 (idx * 56)) c o f = .err e) →
    auditPhdrsLoop mem elfLen n cur c o f = .err e := by
  intro idx
  induction idx with
  | zero =>
      intro n cur c o f hn _ hbad
      cases n with
      | zero => omega
      | succ k =>
          simp only [auditPhdrsLoop]
          have := hbad c o f
          simp only [Nat.zero_mul, BitVec.add_zero] at this
          rw [this]
  | succ m ih =>
      intro n cur c o f hn hprev hbad
      cases n with
      | zero => omega
      | succ k =>
          simp only [auditPhdrsLoop]
          obtain ⟨c1, o1, f1, h1⟩ := hprev 0 (by omega) c o f
          simp only [Nat.zero_mul, BitVec.add_zero] at h1
          rw [h1]
          apply ih k (cur + 56#64) c1 o1 f1 (by omega)
          · intro j hj c o f
            rw [ptr_step]
            exact hprev (j + 1) (by omega) c o f
          · intro c o f
            rw [ptr_step]
            exact hbad c o f

/-- All program headers pass ⇒ the loop returns OK with the exact exec count. -/
theorem auditPhdrsLoop_all_ok (mem : Mem) (elfLen : BitVec 64) :
    ∀ n cur c o f,
    (∀ j < n, ∀ c o f, ∃ c' o' f',
      auditPhdrAt mem elfLen (cur + BitVec.ofNat 64 (j * 56)) c o f = .ok c' o' f') →
    ∃ c' o' f', auditPhdrsLoop mem elfLen n cur c o f = .ok c' o' f' := by
  intro n
  induction n with
  | zero => intro cur c o f _; exact ⟨c, o, f, rfl⟩
  | succ k ih =>
      intro cur c o f hall
      simp only [auditPhdrsLoop]
      obtain ⟨c1, o1, f1, h1⟩ := hall 0 (by omega) c o f
      simp only [Nat.zero_mul, BitVec.add_zero] at h1
      rw [h1]
      apply ih (cur + 56#64) c1 o1 f1
      intro j hj c o f
      rw [ptr_step]
      exact hall (j + 1) (by omega) c o f

/-- **Fail-closed rejection `-2` (W^X)**: re-proved on the self-hosted bytes. Any W+X `PT_LOAD`
⇒ never ACCEPT and memory untouched; exact `-2` when it is the first failing phdr. -/
theorem self_pcc_elf_audit_rejects_wx
    (auth : MemAuth) (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (elfPtr elfLen outPtr : BitVec 64) (idx : Nat)
    (hrdi : initRegs .rdi = elfPtr) (hrsi : initRegs .rsi = elfLen) (hrdx : initRegs .rdx = outPtr)
    (helf : MemReadableRange auth elfPtr elfLen.toNat)
    (hout : MemWritableRange auth outPtr 16)
    (hhdr : elf64HeaderOk initMem elfPtr elfLen = true)
    (hidx : idx < elfPhnum initMem elfPtr)
    (hload : readU32 initMem (phdrPtr initMem elfPtr idx) = PT_LOAD_U32)
    (hwx : (readU32 initMem (phdrPtr initMem elfPtr idx + 4#64) &&& 3#32) = 3#32) :
    (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax ≠ 0#64 ∧
    (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).mem = initMem ∧
    ((∀ j < idx, ∀ c o f, ∃ c' o' f',
        auditPhdrAt initMem elfLen (phdrPtr initMem elfPtr j) c o f = .ok c' o' f') →
      (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax =
        ERR_WX_SEGMENT) := by
  have h := elf64_audit_rejects_wx_always auth initRegs initMem elfPtr elfLen outPtr idx
    hrdi hrsi hrdx helf hout hhdr hidx hload hwx
  rw [← selfPccElfAuditBytes_eq_lean_proved] at h
  generalize execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem = post at h ⊢
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Fail-closed rejection `-3` (executable `PT_GNU_STACK`)** on the self-hosted bytes. -/
theorem self_pcc_elf_audit_rejects_exec_stack
    (auth : MemAuth) (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (elfPtr elfLen outPtr : BitVec 64) (idx : Nat)
    (hrdi : initRegs .rdi = elfPtr) (hrsi : initRegs .rsi = elfLen) (hrdx : initRegs .rdx = outPtr)
    (helf : MemReadableRange auth elfPtr elfLen.toNat)
    (hout : MemWritableRange auth outPtr 16)
    (hhdr : elf64HeaderOk initMem elfPtr elfLen = true)
    (hidx : idx < elfPhnum initMem elfPtr)
    (hgs : readU32 initMem (phdrPtr initMem elfPtr idx) = PT_GNU_STACK_U32)
    (hexec : (readU32 initMem (phdrPtr initMem elfPtr idx + 4#64) &&& 1#32) ≠ 0#32) :
    (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax ≠ 0#64 ∧
    (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).mem = initMem ∧
    ((∀ j < idx, ∀ c o f, ∃ c' o' f',
        auditPhdrAt initMem elfLen (phdrPtr initMem elfPtr j) c o f = .ok c' o' f') →
      (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax =
        ERR_EXEC_STACK) := by
  have h := elf64_audit_rejects_exec_stack_always auth initRegs initMem elfPtr elfLen outPtr idx
    hrdi hrsi hrdx helf hout hhdr hidx hgs hexec
  rw [← selfPccElfAuditBytes_eq_lean_proved] at h
  generalize execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem = post at h ⊢
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Fail-closed rejection `-4` (`PT_DYNAMIC`)**: ANY `PT_DYNAMIC` program header ⇒ never
ACCEPT (no header hypothesis needed) and memory untouched; exact `-4` when it is the first
failing phdr of a valid header. -/
theorem self_pcc_elf_audit_rejects_dynamic
    (auth : MemAuth) (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (elfPtr elfLen outPtr : BitVec 64) (idx : Nat)
    (hrdi : initRegs .rdi = elfPtr) (hrsi : initRegs .rsi = elfLen) (hrdx : initRegs .rdx = outPtr)
    (helf : MemReadableRange auth elfPtr elfLen.toNat)
    (hout : MemWritableRange auth outPtr 16)
    (hidx : idx < elfPhnum initMem elfPtr)
    (hdyn : readU32 initMem (phdrPtr initMem elfPtr idx) = PT_DYNAMIC_U32) :
    (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax ≠ 0#64 ∧
    (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).mem = initMem ∧
    (elf64HeaderOk initMem elfPtr elfLen = true →
      (∀ j < idx, ∀ c o f, ∃ c' o' f',
        auditPhdrAt initMem elfLen (phdrPtr initMem elfPtr j) c o f = .ok c' o' f') →
      (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax =
        ERR_FORBIDDEN_PHDR) := by
  have hne : (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax ≠
      0#64 := by
    intro h0
    have hsec := (self_pcc_elf_audit_accept_sound auth initRegs initMem elfPtr elfLen outPtr
      hrdi hrsi hrdx helf hout h0).1
    exact (hsec.phdrs_secure idx hidx).not_dynamic hdyn
  have hc := self_pcc_elf_audit_machine_contract auth initRegs initMem elfPtr elfLen outPtr
    hrdi hrsi hrdx helf hout
  have hs := elf64_audit_sound auth initRegs initMem elfPtr elfLen outPtr hrdi hrsi hrdx helf hout
  rw [← selfPccElfAuditBytes_eq_lean_proved] at hs
  generalize execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem = post at hne hc hs ⊢
  have hrej : ∃ e, elf64AuditSpec initMem elfPtr elfLen = .reject e := by
    cases hsp : elf64AuditSpec initMem elfPtr elfLen with
    | accept o f =>
        exfalso; apply hne
        rw [hc.2.2.1, hsp]; rfl
    | reject e => exact ⟨e, rfl⟩
  obtain ⟨e, he⟩ := hrej
  have hmem : post.mem = initMem := by
    have hm := hs.2.2.2.2
    rw [he] at hm
    exact hm
  refine ⟨hne, hmem, ?_⟩
  intro hhdr hprev
  have hbad : ∀ c o f, auditPhdrAt initMem elfLen (phdrPtr initMem elfPtr idx) c o f =
      .err ERR_FORBIDDEN_PHDR := by
    intro c o f
    obtain ⟨_, n2, _, _, n5, _, _⟩ := pt_consts_ne
    unfold auditPhdrAt
    simp only [hdyn, beq_self_eq_true, Bool.true_or, beq_false_of_ne n2.symm,
      beq_false_of_ne n5.symm, Bool.false_eq_true, ↓reduceIte]
  have hloop := auditPhdrsLoop_first_err initMem elfLen ERR_FORBIDDEN_PHDR idx
    (elfPhnum initMem elfPtr) (elfPtr + readU64 initMem (elfPtr + 32#64)) 0 0#64 0#64 hidx
    hprev hbad
  have hsp : elf64AuditSpec initMem elfPtr elfLen = .reject ERR_FORBIDDEN_PHDR := by
    unfold elfPhnum at hloop
    simp [elf64AuditSpec, hhdr, hloop]
  rw [hc.2.2.1, hsp]
  rfl

/-- **Fail-closed rejection `-6` (zero executable `PT_LOAD`)**: no exec `PT_LOAD` ⇒ never ACCEPT;
exact `-6` when the header is valid and every phdr individually passes. -/
theorem self_pcc_elf_audit_rejects_zero_exec
    (auth : MemAuth) (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (elfPtr elfLen outPtr : BitVec 64)
    (hrdi : initRegs .rdi = elfPtr) (hrsi : initRegs .rsi = elfLen) (hrdx : initRegs .rdx = outPtr)
    (helf : MemReadableRange auth elfPtr elfLen.toNat)
    (hout : MemWritableRange auth outPtr 16)
    (hnox : ∀ i < elfPhnum initMem elfPtr, isExecLoad initMem (phdrPtr initMem elfPtr i) = false) :
    (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax ≠ 0#64 ∧
    (elf64HeaderOk initMem elfPtr elfLen = true →
      (∀ j < elfPhnum initMem elfPtr, ∀ c o f, ∃ c' o' f',
        auditPhdrAt initMem elfLen (phdrPtr initMem elfPtr j) c o f = .ok c' o' f') →
      (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax =
        ERR_EXEC_COUNT) := by
  have hne : (execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax ≠
      0#64 := by
    intro h0
    have hsec := (self_pcc_elf_audit_accept_sound auth initRegs initMem elfPtr elfLen outPtr
      hrdi hrsi hrdx helf hout h0).1
    obtain ⟨i, hi, hix⟩ := hsec.exists_exec_load
    rw [hnox i hi] at hix
    cases hix
  have hc := self_pcc_elf_audit_machine_contract auth initRegs initMem elfPtr elfLen outPtr
    hrdi hrsi hrdx helf hout
  generalize execAbi selfPccElfAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem = post at hne hc ⊢
  refine ⟨hne, ?_⟩
  intro hhdr hall
  obtain ⟨c', o', f', hloop⟩ := auditPhdrsLoop_all_ok initMem elfLen (elfPhnum initMem elfPtr)
    (elfPtr + readU64 initMem (elfPtr + 32#64)) 0 0#64 0#64 hall
  obtain ⟨_, hcnt, _⟩ := auditPhdrsLoop_ok_spec initMem elfLen _ _ _ _ _ _ _ _ hloop
  have hzero : ∀ n cur, (∀ i < n, isExecLoad initMem (cur + BitVec.ofNat 64 (i * 56)) = false) →
      execLoadCount initMem n cur = 0 := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro cur h
        simp only [execLoadCount]
        have h0 := h 0 (by omega)
        simp only [Nat.zero_mul, BitVec.add_zero] at h0
        rw [h0, ih (cur + 56#64) (fun i hi => by rw [ptr_step]; exact h (i + 1) (by omega))]
        rfl
  have hc0 : c' = 0 := by
    rw [hcnt, hzero _ _ (fun i hi => hnox i hi)]
  have hsp : elf64AuditSpec initMem elfPtr elfLen = .reject ERR_EXEC_COUNT := by
    unfold elfPhnum at hloop
    simp [elf64AuditSpec, hhdr, hloop, hc0]
  rw [hc.2.2.1, hsp]
  rfl

/-! ### Concrete ELF64 witnesses (evaluated on the real machine-code semantics) -/

-- Flat `<= 64`-byte header/phdr chunks so every byte lookup stays shallow under `nanoda_bin` 8 MiB.

/-- 64-byte `Elf64_Ehdr` (`ET_EXEC`, `EM_X86_64`, `e_entry = 0x2000`, `e_phoff = 64`, `e_phnum = 2`). -/
def vEhdr2 : List UInt8 := [
  0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00, 0, 0, 0, 0, 0, 0, 0, 0,
  0x02, 0x00, 0x3e, 0x00, 0x01, 0x00, 0x00, 0x00,
  0x00, 0x20, 0, 0, 0, 0, 0, 0,
  0x40, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0x40, 0x00, 0x38, 0x00, 0x02, 0x00, 0, 0, 0, 0, 0, 0
]

/-- 56-byte `PT_LOAD` (`p_offset = 0x1000`, `p_vaddr = 0x2000`, `p_filesz = p_memsz = 355`) with given `p_flags`. -/
def vPhdrLoad (flags : UInt8) : List UInt8 := [
  0x01, 0, 0, 0, flags, 0, 0, 0,
  0x00, 0x10, 0, 0, 0, 0, 0, 0,
  0x00, 0x20, 0, 0, 0, 0, 0, 0,
  0x00, 0x20, 0, 0, 0, 0, 0, 0,
  0x63, 0x01, 0, 0, 0, 0, 0, 0,
  0x63, 0x01, 0, 0, 0, 0, 0, 0,
  0x00, 0x10, 0, 0, 0, 0, 0, 0
]

/-- 56-byte `PT_GNU_STACK` (`0x6474e551`) with given `p_flags`. -/
def vPhdrStack (flags : UInt8) : List UInt8 := [
  0x51, 0xe5, 0x74, 0x64, flags, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

/-- 56-byte `PT_DYNAMIC` (`p_type = 2`). -/
def vPhdrDynamic : List UInt8 := [
  0x02, 0, 0, 0, 0x06, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

/-- Memory holding an ELF64 image with 2 program headers (`ehdr`, `ph0`, `ph1`) at `base`,
zero padding, and `selfPccElfAuditBytes` at `base + 0x1000` (using shallow `selfByte` lookup). -/
def elfImageMem3 (base : BitVec 64) (ehdr ph0 ph1 : List UInt8) (rest : Mem) : Mem :=
  fun a =>
    let off := (a - base).toNat
    if off < 64 then ehdr[off]?.getD 0
    else if off < 120 then ph0[off - 64]?.getD 0
    else if off < 176 then ph1[off - 120]?.getD 0
    else if off < 0x1000 then 0
    else if off < 0x1000 + 355 then (selfByte (off - 0x1000)).getD 0
    else rest a

def vBase : BitVec 64 := 0x100000#64
def vOut : BitVec 64 := 0x200000#64
def vLen : BitVec 64 := 4451#64  -- 0x1000 + 355

/-- Concrete ELF64 image wrapping `V`'s own 355-byte auditor (`PT_LOAD R|X`, `PT_GNU_STACK R|W`). -/
def vSelfElfMem : Mem := elfImageMem3 vBase vEhdr2 (vPhdrLoad 5) (vPhdrStack 6) (fun _ => 0)
def vWxElfMem : Mem := elfImageMem3 vBase vEhdr2 (vPhdrLoad 7) (vPhdrStack 6) (fun _ => 0)
def vExecStackElfMem : Mem := elfImageMem3 vBase vEhdr2 (vPhdrLoad 5) (vPhdrStack 7) (fun _ => 0)
def vDynamicElfMem : Mem := elfImageMem3 vBase vEhdr2 (vPhdrLoad 5) vPhdrDynamic (fun _ => 0)
def vNoExecElfMem : Mem := elfImageMem3 vBase vEhdr2 (vPhdrLoad 4) (vPhdrStack 6) (fun _ => 0)

def vAuditRegs : TcbReg → BitVec 64
  | .rdi => vBase
  | .rsi => vLen
  | .rdx => vOut
  | _ => 0xA5A5A5A5DEADBEEF#64

def fullAuth : MemAuth := { canRead := fun _ => true, canWrite := fun _ => true }

theorem fullAuth_readable (p : BitVec 64) (n : Nat) (h : p.toNat + n < 2 ^ 64) :
    MemReadableRange fullAuth p n := ⟨h, fun _ _ => rfl⟩

theorem fullAuth_writable (p : BitVec 64) (n : Nat) (h : p.toNat + n < 2 ^ 64) :
    MemWritableRange fullAuth p n := ⟨h, fun _ _ => rfl⟩

private theorem vReadable : MemReadableRange fullAuth vBase vLen.toNat :=
  fullAuth_readable _ _ (by decide)
private theorem vWritable : MemWritableRange fullAuth vOut 16 :=
  fullAuth_writable _ _ (by decide)

private theorem spec_vSelf :
    elf64AuditSpec vSelfElfMem vBase vLen = .accept 0x1000#64 355#64 := by decide

private theorem run_vMem_rax (mem : Mem) :
    (execAbi selfPccElfAuditBytes fullAuth ELF64_AUDIT_FUEL vAuditRegs mem).regs .rax =
      (elf64AuditSpec mem vBase vLen).retCode :=
  (self_pcc_elf_audit_machine_contract fullAuth vAuditRegs mem vBase vLen vOut rfl rfl rfl
    vReadable vWritable).2.2.1

/-- **Concrete witnesses**: the ELF64 image wrapping `V`'s own 355 bytes is ACCEPTED (`0`) by
the machine code; W+X ⇒ `-2`, exec stack ⇒ `-3`, `PT_DYNAMIC` ⇒ `-4`, zero exec ⇒ `-6`. -/
theorem self_pcc_elf_audit_concrete_witnesses :
    (execAbi selfPccElfAuditBytes fullAuth ELF64_AUDIT_FUEL vAuditRegs vSelfElfMem).regs .rax = 0#64 ∧
    (execAbi selfPccElfAuditBytes fullAuth ELF64_AUDIT_FUEL vAuditRegs vWxElfMem).regs .rax = ERR_WX_SEGMENT ∧
    (execAbi selfPccElfAuditBytes fullAuth ELF64_AUDIT_FUEL vAuditRegs vExecStackElfMem).regs .rax = ERR_EXEC_STACK ∧
    (execAbi selfPccElfAuditBytes fullAuth ELF64_AUDIT_FUEL vAuditRegs vDynamicElfMem).regs .rax = ERR_FORBIDDEN_PHDR ∧
    (execAbi selfPccElfAuditBytes fullAuth ELF64_AUDIT_FUEL vAuditRegs vNoExecElfMem).regs .rax = ERR_EXEC_COUNT := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [run_vMem_rax] <;> decide

/-! ## Part C. Iterative Zero-Recursion CIC Admission Model (`admitter_cic_kernel.nssa`) -/

/-- Constant names distinguished by the kernel (everything else is a user name id). -/
inductive ConstName where
  | propext | classicalChoice | quotSound
  | sorryAx | ofReduceBool | ofReduceNat | trustCompiler
  | user (id : Nat)
  deriving DecidableEq, Repr

/-- Lean 4.35 spelling. -/
def ConstName.leanName : ConstName → String
  | .propext => "propext"
  | .classicalChoice => "Classical.choice"
  | .quotSound => "Quot.sound"
  | .sorryAx => "sorryAx"
  | .ofReduceBool => "Lean.ofReduceBool"
  | .ofReduceNat => "Lean.ofReduceNat"
  | .trustCompiler => "Lean.trustCompiler"
  | .user _ => "user"

/-- Canonical FNV-1a name hashes pinned verbatim in `admitter_cic_kernel.nssa`
(`%nh_propext`, `%nh_classical_choice`, `%nh_quot_sound`, `%nh_sorry_ax`,
`%nh_of_reduce_bool`, `%nh_of_reduce_nat`, `%nh_trust_compiler`). -/
def ConstName.kernelHash : ConstName → Option (BitVec 64)
  | .propext => some 0x3c3ffc9ade3384aa#64
  | .classicalChoice => some 0x2a463fd6c667c427#64
  | .quotSound => some 0x1184704faf27ac7f#64
  | .sorryAx => some 0x0b03afef88c351be#64
  | .ofReduceBool => some 0x085e04498e3064cf#64
  | .ofReduceNat => some 0xd1355b947fe1c587#64
  | .trustCompiler => some 0xe82d8e59e8f1630e#64
  | .user _ => none

def permittedAxioms : List ConstName := [.propext, .classicalChoice, .quotSound]
def forbiddenNative : List ConstName := [.sorryAx, .ofReduceBool, .ofReduceNat, .trustCompiler]

/-- The kernel's hash-based dispatch can never confuse a permitted axiom with a forbidden
native constant: the 7 pinned hashes are pairwise distinct. -/
theorem kernel_hashes_injective :
    ∀ a ∈ permittedAxioms ++ forbiddenNative, ∀ b ∈ permittedAxioms ++ forbiddenNative,
      a.kernelHash = b.kernelHash → a = b := by decide

theorem permitted_lean_names :
    permittedAxioms.map ConstName.leanName = ["propext", "Classical.choice", "Quot.sound"] := rfl

/-- Universe levels. -/
inductive Level where
  | zero
  | succ (l : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (n : Nat)
  deriving DecidableEq, Repr

/-- Semantics of a level under a universe-parameter assignment `σ`. -/
def Level.eval (σ : Nat → Nat) : Level → Nat
  | .zero => 0
  | .succ l => l.eval σ + 1
  | .max a b => Nat.max (a.eval σ) (b.eval σ)
  | .imax a b => if b.eval σ = 0 then 0 else Nat.max (a.eval σ) (b.eval σ)
  | .param n => σ n

/-- Strict `Sort 0` guard (`OP_LVL_EQ(l, 0)`): a bare `Param` is NEVER `Prop`. -/
def Level.isPropZero : Level → Bool
  | .zero => true
  | .succ _ => false
  | .max a b => a.isPropZero && b.isPropZero
  | .imax _ b => b.isPropZero
  | .param _ => false

theorem Level.isPropZero_sound : ∀ (l : Level), l.isPropZero = true → ∀ σ, l.eval σ = 0
  | .zero, _, _ => rfl
  | .succ _, h, _ => by simp [Level.isPropZero] at h
  | .max a b, h, σ => by
      simp only [Level.isPropZero, Bool.and_eq_true] at h
      simp [Level.eval, Level.isPropZero_sound a h.1 σ, Level.isPropZero_sound b h.2 σ]
  | .imax _ b, h, σ => by
      simp only [Level.isPropZero] at h
      simp [Level.eval, Level.isPropZero_sound b h σ]
  | .param _, h, _ => by simp [Level.isPropZero] at h

theorem Level.isPropZero_complete :
    ∀ (l : Level), (∀ σ, l.eval σ = 0) → l.isPropZero = true
  | .zero, _ => rfl
  | .succ l, h => by have := h (fun _ => 0); simp [Level.eval] at this
  | .max a b, h => by
      simp only [Level.isPropZero, Bool.and_eq_true]
      refine ⟨Level.isPropZero_complete a (fun σ => ?_), Level.isPropZero_complete b (fun σ => ?_)⟩
      · have := h σ; simp only [Level.eval, Nat.max_def] at this; split at this <;> omega
      · have := h σ; simp only [Level.eval, Nat.max_def] at this; split at this <;> omega
  | .imax a b, h => by
      simp only [Level.isPropZero]
      refine Level.isPropZero_complete b (fun σ => ?_)
      have := h σ
      simp only [Level.eval, Nat.max_def] at this
      by_cases hb : b.eval σ = 0
      · exact hb
      · simp only [hb, ↓reduceIte] at this; split at this <;> omega
  | .param n, h => by have := h (fun _ => 1); simp [Level.eval] at this

/-- **Exact characterization of the strict `Sort 0` guard.** -/
theorem Level.isPropZero_iff (l : Level) : l.isPropZero = true ↔ ∀ σ, l.eval σ = 0 :=
  ⟨Level.isPropZero_sound l, Level.isPropZero_complete l⟩

/-- A bare universe `Param` never satisfies `isPropZero` (it can be instantiated to `Sort 1`). -/
theorem Level.param_not_propZero (n : Nat) :
    (Level.param n).isPropZero = false ∧ ∃ σ, (Level.param n).eval σ ≠ 0 :=
  ⟨rfl, ⟨fun _ => 1, by simp [Level.eval]⟩⟩

inductive DeclKind where
  | axiomDecl | defn | thm | opaqueDecl | induct | ctor | recursor | quotDecl
  deriving DecidableEq, Repr

/-- A decoded NLD1 declaration. `typeChecks` / `axiomShapeOk` are the verdicts of the iterative
`OP_INFER`/`OP_WHNF`/`OP_DEFEQ` machine and of the structural FNV-1a signature digest. -/
structure CicDecl where
  name : ConstName
  kind : DeclKind
  typeSort : Level
  deps : List Nat
  refs : List ConstName
  axiomShapeOk : Bool
  typeChecks : Bool
  cost : Nat
  deriving Repr

structure CicStream where
  decls : List CicDecl
  deriving Repr

def CIC_OK : Nat := 0
def CIC_ERR_CYCLIC_DECL : Nat := 101
def CIC_ERR_FORBIDDEN_AXIOM : Nat := 102
def CIC_ERR_TYPE_MISMATCH : Nat := 105
def CIC_ERR_THEOREM_NOT_PROP : Nat := 106
def CIC_ERR_FUEL_EXHAUSTED : Nat := 117

/-- `%eff_max_steps`: `max_steps = 0` selects the default `200000`. -/
def effMaxSteps (m : Nat) : Nat := if m = 0 then 200000 else m

/-- Phase 1 forbidden-native scan (`name_flags` bit0). -/
def declForbidden (d : CicDecl) : Bool :=
  forbiddenNative.contains d.name || d.refs.any (fun c => forbiddenNative.contains c)

/-- Phase 2: one Kahn elimination round. -/
def kahnStep (deps : List (List Nat)) (done : List Nat) : List Nat :=
  (List.range deps.length).filter
    (fun i => done.contains i || (deps.getD i []).all (fun j => done.contains j))

def kahnIter (deps : List (List Nat)) : Nat → List Nat → List Nat
  | 0, d => d
  | k + 1, d => kahnIter deps k (kahnStep deps d)

def isAcyclic (deps : List (List Nat)) : Bool :=
  (kahnIter deps deps.length []).length == deps.length

/-- Phase 3a: strict Lean 4.35 axiom allowlist. -/
def axiomOk (d : CicDecl) : Bool :=
  match d.kind with
  | .axiomDecl => permittedAxioms.contains d.name && d.axiomShapeOk
  | _ => true

/-- Monotone fuel charge (`steps ≥ eff ⇒ 117`), one unit per machine frame step. -/
def chargeSteps (eff : Nat) : Nat → Nat → Option Nat
  | steps, 0 => some steps
  | steps, k + 1 => if eff ≤ steps then none else chargeSteps eff (steps + 1) k

def isChecked (d : CicDecl) : Bool :=
  match d.kind with
  | .defn | .thm | .opaqueDecl => true
  | _ => false

/-- Phase 3b: one `OP_CHECK_DECL` (returns `(rc, steps')`). -/
def checkDecl (eff steps : Nat) (d : CicDecl) : Nat × Nat :=
  if isChecked d then
    match chargeSteps eff steps d.cost with
    | none => (CIC_ERR_FUEL_EXHAUSTED, eff)
    | some st' =>
        if d.kind == .thm && !d.typeSort.isPropZero then (CIC_ERR_THEOREM_NOT_PROP, st')
        else if !d.typeChecks then (CIC_ERR_TYPE_MISMATCH, st')
        else (CIC_OK, st')
  else (CIC_OK, steps)

def runPhase3b (eff : Nat) : Nat → List CicDecl → Nat × Nat
  | steps, [] => (CIC_OK, steps)
  | steps, d :: ds =>
      let r := checkDecl eff steps d
      if r.1 = CIC_OK then runPhase3b eff r.2 ds else r

structure AdmitResult where
  rc : Nat
  steps : Nat
  deriving DecidableEq, Repr

/-- Iterative admission pipeline mirrored from `admitter_cic_kernel.nssa` / `stage0_cic.c`. -/
def admitCic (s : CicStream) (maxSteps : Nat) : AdmitResult :=
  if s.decls.any declForbidden then ⟨CIC_ERR_FORBIDDEN_AXIOM, 0⟩
  else if !isAcyclic (s.decls.map (·.deps)) then ⟨CIC_ERR_CYCLIC_DECL, 0⟩
  else if !s.decls.all axiomOk then ⟨CIC_ERR_FORBIDDEN_AXIOM, 0⟩
  else
    let r := runPhase3b (effMaxSteps maxSteps) 0 s.decls
    ⟨r.1, r.2⟩

/-- Every Lean-builtin axiom a stream relies on: its own axiom declarations plus every
referenced builtin (permitted or forbidden-native) constant. -/
def usedAxioms (s : CicStream) : List ConstName :=
  (s.decls.filter (fun d => d.kind == .axiomDecl)).map (·.name) ++
  (s.decls.flatMap (·.refs)).filter
    (fun c => permittedAxioms.contains c || forbiddenNative.contains c)

private theorem chargeSteps_le (eff : Nat) :
    ∀ k steps st', steps ≤ eff → chargeSteps eff steps k = some st' → st' ≤ eff ∧ st' = steps + k := by
  intro k
  induction k with
  | zero => intro steps st' hs h; simp [chargeSteps] at h; omega
  | succ k ih =>
      intro steps st' hs h
      simp only [chargeSteps] at h
      by_cases he : eff ≤ steps
      · simp [he] at h
      · simp only [he, ↓reduceIte] at h
        have := ih (steps + 1) st' (by omega) h
        omega

private theorem chargeSteps_none (eff : Nat) :
    ∀ k steps, steps ≤ eff → (chargeSteps eff steps k = none ↔ eff < steps + k) := by
  intro k
  induction k with
  | zero => intro steps hs; simp [chargeSteps]; omega
  | succ k ih =>
      intro steps hs
      simp only [chargeSteps]
      by_cases he : eff ≤ steps
      · simp only [he, ↓reduceIte, true_iff]; omega
      · simp only [he, ↓reduceIte]
        rw [ih (steps + 1) (by omega)]
        omega

private theorem checkDecl_steps_le {eff steps : Nat} {d : CicDecl} (hs : steps ≤ eff) :
    (checkDecl eff steps d).2 ≤ eff := by
  unfold checkDecl
  by_cases hc : isChecked d = true
  · simp only [hc, ↓reduceIte]
    cases h : chargeSteps eff steps d.cost with
    | none => simp
    | some st' =>
        have := (chargeSteps_le eff d.cost steps st' hs h).1
        simp only
        split <;> (try split) <;> simpa
  · simp [hc, hs]

private theorem runPhase3b_steps_le (eff : Nat) :
    ∀ ds steps, steps ≤ eff → (runPhase3b eff steps ds).2 ≤ eff := by
  intro ds
  induction ds with
  | nil => intro steps hs; simpa [runPhase3b]
  | cons d ds ih =>
      intro steps hs
      simp only [runPhase3b]
      split
      · exact ih _ (checkDecl_steps_le hs)
      · exact checkDecl_steps_le hs

/-- **Fuel termination bound**: the reported step count never exceeds the effective budget. -/
theorem admit_steps_le_budget (s : CicStream) (m : Nat) :
    (admitCic s m).steps ≤ effMaxSteps m := by
  unfold admitCic
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  exact runPhase3b_steps_le _ _ _ (Nat.zero_le _)

/-- Sum of machine costs of all `Def`/`Thm`/`Opaque` declarations. -/
def checkedCost : List CicDecl → Nat
  | [] => 0
  | d :: ds => (if isChecked d then d.cost else 0) + checkedCost ds

/-- Per-decl OK facts of phase 3b. -/
private theorem runPhase3b_ok (eff : Nat) :
    ∀ ds steps st', steps ≤ eff → runPhase3b eff steps ds = (CIC_OK, st') →
      st' = steps + checkedCost ds ∧ st' ≤ eff ∧
      ∀ d ∈ ds, isChecked d = true →
        (d.kind = .thm → d.typeSort.isPropZero = true) ∧ d.typeChecks = true := by
  intro ds
  induction ds with
  | nil => intro steps st' hs h; simp [runPhase3b] at h; subst h; simp [checkedCost]; exact hs
  | cons d ds ih =>
      intro steps st' hs h
      simp only [runPhase3b] at h
      by_cases hc : isChecked d = true
      · cases hch : chargeSteps eff steps d.cost with
        | none =>
            have hcd : checkDecl eff steps d = (CIC_ERR_FUEL_EXHAUSTED, eff) := by
              simp [checkDecl, hc, hch]
            rw [hcd] at h
            simp [CIC_ERR_FUEL_EXHAUSTED, CIC_OK] at h
        | some s1 =>
            obtain ⟨hs1, hs1eq⟩ := chargeSteps_le eff d.cost steps s1 hs hch
            by_cases hp : (d.kind == .thm && !d.typeSort.isPropZero) = true
            · have hcd : checkDecl eff steps d = (CIC_ERR_THEOREM_NOT_PROP, s1) := by
                simp [checkDecl, hc, hch, hp]
              rw [hcd] at h
              simp [CIC_ERR_THEOREM_NOT_PROP, CIC_OK] at h
            · by_cases ht : d.typeChecks = true
              · have hcd : checkDecl eff steps d = (CIC_OK, s1) := by
                  simp [checkDecl, hc, hch, hp, ht]
                rw [hcd] at h
                simp only [↓reduceIte] at h
                obtain ⟨hst, hle, hall⟩ := ih s1 st' hs1 h
                refine ⟨by rw [hst, hs1eq]; simp [checkedCost, hc]; omega, hle, ?_⟩
                intro d' hd' hc'
                rcases List.mem_cons.mp hd' with rfl | hmem
                · refine ⟨fun hk => ?_, ht⟩
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and,
                    Bool.not_eq_false] at hp
                  exact hp hk
                · exact hall d' hmem hc'
              · have hcd : checkDecl eff steps d = (CIC_ERR_TYPE_MISMATCH, s1) := by
                  simp [checkDecl, hc, hch, hp, ht]
                rw [hcd] at h
                simp [CIC_ERR_TYPE_MISMATCH, CIC_OK] at h
      · have hcd : checkDecl eff steps d = (CIC_OK, steps) := by
          simp [checkDecl, hc]
        rw [hcd] at h
        simp only [↓reduceIte] at h
        obtain ⟨hst, hle, hall⟩ := ih steps st' hs h
        refine ⟨by rw [hst]; simp [checkedCost, hc], hle, ?_⟩
        intro d' hd' hc'
        rcases List.mem_cons.mp hd' with rfl | hmem
        · exact absurd hc' hc
        · exact hall d' hmem hc'

/-- Structural facts of an accepted (`rc = 0`) stream. -/
theorem admit_ok_facts {s : CicStream} {m : Nat} (h : (admitCic s m).rc = CIC_OK) :
    (∀ d ∈ s.decls, declForbidden d = false) ∧
    isAcyclic (s.decls.map (·.deps)) = true ∧
    (∀ d ∈ s.decls, axiomOk d = true) ∧
    (admitCic s m).steps = checkedCost s.decls ∧
    checkedCost s.decls ≤ effMaxSteps m ∧
    (∀ d ∈ s.decls, isChecked d = true →
      (d.kind = .thm → d.typeSort.isPropZero = true) ∧ d.typeChecks = true) := by
  unfold admitCic at h ⊢
  by_cases h1 : s.decls.any declForbidden = true
  · simp [h1, CIC_ERR_FORBIDDEN_AXIOM, CIC_OK] at h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases h2 : (!isAcyclic (s.decls.map (·.deps))) = true
  · simp [h2, CIC_ERR_CYCLIC_DECL, CIC_OK] at h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases h3 : (!s.decls.all axiomOk) = true
  · simp [h3, CIC_ERR_FORBIDDEN_AXIOM, CIC_OK] at h
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have hr : runPhase3b (effMaxSteps m) 0 s.decls =
      (CIC_OK, (runPhase3b (effMaxSteps m) 0 s.decls).2) := by
    ext
    · exact h
    · rfl
  obtain ⟨hst, hle, hall⟩ := runPhase3b_ok _ _ 0 _ (Nat.zero_le _) hr
  simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at h1
  simp only [Bool.not_eq_true', Bool.not_eq_false] at h2 h3
  refine ⟨fun d hd => h1 d hd, h2, List.all_eq_true.mp h3, by simpa using hst,
    by omega, hall⟩

/-- **Permitted-axiom closure**: any stream accepted with `rc = 0` relies only on
`["propext", "Classical.choice", "Quot.sound"]`. -/
theorem admit_ok_axiom_closure {s : CicStream} {m : Nat} (h : (admitCic s m).rc = CIC_OK) :
    ∀ a ∈ usedAxioms s, a ∈ permittedAxioms := by
  obtain ⟨hforb, _, hax, _⟩ := admit_ok_facts h
  intro a ha
  simp only [usedAxioms, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap] at ha
  rcases ha with ⟨d, ⟨hd, hk⟩, rfl⟩ | ⟨⟨d, hd, hr⟩, hc⟩
  · have := hax d hd
    simp only [beq_iff_eq] at hk
    simp only [axiomOk, hk, Bool.and_eq_true, List.contains_iff_mem] at this
    exact this.1
  · have hf := hforb d hd
    simp only [declForbidden, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at hf
    have hnf : forbiddenNative.contains a = false := hf.2 a hr
    simp only [hnf, Bool.or_false, List.contains_iff_mem] at hc
    exact hc

/-- **Unconditional `102`**: any stream referencing (or declaring) a forbidden native constant
(`sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`) is rejected with
exactly `102`, for every fuel budget. -/
theorem admit_rejects_forbidden_native (s : CicStream) (m : Nat) (c : ConstName)
    (hc : c ∈ forbiddenNative) (d : CicDecl) (hd : d ∈ s.decls) (href : c ∈ d.refs ∨ d.name = c) :
    (admitCic s m).rc = CIC_ERR_FORBIDDEN_AXIOM := by
  have hf : declForbidden d = true := by
    simp only [declForbidden, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
    rcases href with hr | hn
    · exact Or.inr ⟨c, hr, hc⟩
    · exact Or.inl (hn ▸ hc)
  have hany : s.decls.any declForbidden = true := List.any_eq_true.mpr ⟨d, hd, hf⟩
  simp [admitCic, hany]

theorem admit_rejects_sorryAx (s : CicStream) (m : Nat) (d : CicDecl) (hd : d ∈ s.decls)
    (h : ConstName.sorryAx ∈ d.refs) : (admitCic s m).rc = CIC_ERR_FORBIDDEN_AXIOM :=
  admit_rejects_forbidden_native s m .sorryAx (by decide) d hd (Or.inl h)

theorem admit_rejects_ofReduceBool (s : CicStream) (m : Nat) (d : CicDecl) (hd : d ∈ s.decls)
    (h : ConstName.ofReduceBool ∈ d.refs) : (admitCic s m).rc = CIC_ERR_FORBIDDEN_AXIOM :=
  admit_rejects_forbidden_native s m .ofReduceBool (by decide) d hd (Or.inl h)

theorem admit_rejects_ofReduceNat (s : CicStream) (m : Nat) (d : CicDecl) (hd : d ∈ s.decls)
    (h : ConstName.ofReduceNat ∈ d.refs) : (admitCic s m).rc = CIC_ERR_FORBIDDEN_AXIOM :=
  admit_rejects_forbidden_native s m .ofReduceNat (by decide) d hd (Or.inl h)

theorem admit_rejects_trustCompiler (s : CicStream) (m : Nat) (d : CicDecl) (hd : d ∈ s.decls)
    (h : ConstName.trustCompiler ∈ d.refs) : (admitCic s m).rc = CIC_ERR_FORBIDDEN_AXIOM :=
  admit_rejects_forbidden_native s m .trustCompiler (by decide) d hd (Or.inl h)

/-- An axiom declaration outside the allowlist is never admitted. -/
theorem admit_rejects_unpermitted_axiom_decl (s : CicStream) (m : Nat) (d : CicDecl)
    (hd : d ∈ s.decls) (hk : d.kind = .axiomDecl) (hn : d.name ∉ permittedAxioms) :
    (admitCic s m).rc ≠ CIC_OK := by
  intro h
  have := (admit_ok_facts h).2.2.1 d hd
  simp only [axiomOk, hk, Bool.and_eq_true, List.contains_iff_mem] at this
  exact hn this.1

/-- **Fuel exhaustion**: an accepted stream's total machine cost fits in the budget; hence any
stream whose checked cost exceeds the budget is never admitted. -/
theorem admit_fuel_bound {s : CicStream} {m : Nat} (h : (admitCic s m).rc = CIC_OK) :
    (admitCic s m).steps = checkedCost s.decls ∧ checkedCost s.decls ≤ effMaxSteps m :=
  ⟨(admit_ok_facts h).2.2.2.1, (admit_ok_facts h).2.2.2.2.1⟩

theorem admit_rejects_over_budget (s : CicStream) (m : Nat)
    (hover : effMaxSteps m < checkedCost s.decls) : (admitCic s m).rc ≠ CIC_OK :=
  fun h => absurd (admit_fuel_bound h).2 (by omega)

/-- Exact `117` for streams whose phases 1–3a pass and whose every declaration is well typed. -/
private theorem runPhase3b_fuel (eff : Nat) :
    ∀ ds steps, steps ≤ eff →
      (∀ d ∈ ds, isChecked d = true →
        (d.kind = .thm → d.typeSort.isPropZero = true) ∧ d.typeChecks = true) →
      eff < steps + checkedCost ds →
      (runPhase3b eff steps ds).1 = CIC_ERR_FUEL_EXHAUSTED := by
  intro ds
  induction ds with
  | nil => intro steps hs _ hov; simp [checkedCost] at hov; omega
  | cons d ds ih =>
      intro steps hs hwt hov
      simp only [runPhase3b]
      by_cases hc : isChecked d = true
      · obtain ⟨hp, ht⟩ := hwt d (List.mem_cons_self) hc
        cases hch : chargeSteps eff steps d.cost with
        | none =>
            have hcd : checkDecl eff steps d = (CIC_ERR_FUEL_EXHAUSTED, eff) := by
              simp [checkDecl, hc, hch]
            rw [hcd]
            simp [CIC_ERR_FUEL_EXHAUSTED, CIC_OK]
        | some s1 =>
            obtain ⟨hs1, hs1eq⟩ := chargeSteps_le eff d.cost steps s1 hs hch
            have hp' : (d.kind == .thm && !d.typeSort.isPropZero) = false := by
              by_cases hk : d.kind = .thm
              · simp [hk, hp hk]
              · simp [hk]
            have hcd : checkDecl eff steps d = (CIC_OK, s1) := by
              simp [checkDecl, hc, hch, hp', ht]
            rw [hcd]
            simp only [↓reduceIte]
            apply ih s1 hs1 (fun d' hd' hc' => hwt d' (List.mem_cons_of_mem _ hd') hc')
            simp only [checkedCost, hc, ↓reduceIte] at hov
            omega
      · have hcd : checkDecl eff steps d = (CIC_OK, steps) := by
          simp [checkDecl, hc]
        rw [hcd]
        simp only [↓reduceIte]
        apply ih steps hs (fun d' hd' hc' => hwt d' (List.mem_cons_of_mem _ hd') hc')
        simp only [checkedCost, hc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hov
        exact hov

theorem admit_fuel_exhausted_exact (s : CicStream) (m : Nat)
    (h1 : s.decls.any declForbidden = false)
    (h2 : isAcyclic (s.decls.map (·.deps)) = true)
    (h3 : s.decls.all axiomOk = true)
    (hwt : ∀ d ∈ s.decls, isChecked d = true →
      (d.kind = .thm → d.typeSort.isPropZero = true) ∧ d.typeChecks = true)
    (hover : effMaxSteps m < checkedCost s.decls) :
    (admitCic s m).rc = CIC_ERR_FUEL_EXHAUSTED := by
  simp only [admitCic, h1, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact runPhase3b_fuel _ _ 0 (Nat.zero_le _) hwt (by omega)

/-- **Strict `Sort 0` theorem guard**: every theorem of an admitted stream lives in `Prop`
under EVERY universe instantiation; a theorem whose type sort is a bare `Param` is never
admitted. -/
theorem admit_ok_theorems_prop {s : CicStream} {m : Nat} (h : (admitCic s m).rc = CIC_OK) :
    ∀ d ∈ s.decls, d.kind = .thm → ∀ σ, d.typeSort.eval σ = 0 := by
  intro d hd hk σ
  have hc : isChecked d = true := by simp [isChecked, hk]
  exact Level.isPropZero_sound _ (((admit_ok_facts h).2.2.2.2.2 d hd hc).1 hk) σ

theorem admit_rejects_param_prop (s : CicStream) (m : Nat) (d : CicDecl) (hd : d ∈ s.decls)
    (hk : d.kind = .thm) (n : Nat) (hsort : d.typeSort = .param n) :
    (admitCic s m).rc ≠ CIC_OK := by
  intro h
  have := admit_ok_theorems_prop h d hd hk (fun _ => 1)
  rw [hsort] at this
  simp [Level.eval] at this

/-! ### Kahn acyclicity: closed dependency cycles are never eliminated -/

private theorem kahnStep_sub (deps : List (List Nat)) (done : List Nat) (i : Nat)
    (h : i ∈ kahnStep deps done) :
    i < deps.length ∧ (i ∈ done ∨ ∀ j ∈ deps.getD i [], j ∈ done) := by
  simp only [kahnStep, List.mem_filter, List.mem_range, Bool.or_eq_true, List.contains_iff_mem,
    List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

/-- A closed cycle set `S`: every member has a dependency inside `S`. -/
def ClosedCycle (deps : List (List Nat)) (S : List Nat) : Prop :=
  ∀ i ∈ S, ∃ j ∈ deps.getD i [], j ∈ S

private theorem kahnIter_avoids (deps : List (List Nat)) (S : List Nat) (hS : ClosedCycle deps S) :
    ∀ k done, (∀ i ∈ S, i ∉ done) → ∀ i ∈ S, i ∉ kahnIter deps k done := by
  intro k
  induction k with
  | zero => intro done h; exact h
  | succ k ih =>
      intro done h
      apply ih
      intro i hi hmem
      obtain ⟨_, hor⟩ := kahnStep_sub deps done i hmem
      rcases hor with hd | hall
      · exact h i hi hd
      · obtain ⟨j, hj, hjS⟩ := hS i hi
        exact h j hjS (hall j hj)

private theorem kahnIter_sub_range (deps : List (List Nat)) :
    ∀ k done, (∀ i ∈ done, i < deps.length) → done.Nodup →
      (∀ i ∈ kahnIter deps k done, i < deps.length) ∧ (kahnIter deps k done).Nodup := by
  intro k
  induction k with
  | zero => intro done h hn; exact ⟨h, hn⟩
  | succ k ih =>
      intro done _ _
      apply ih
      · intro i hi; exact (kahnStep_sub deps done i hi).1
      · exact (List.nodup_range).filter _

private theorem nodup_subset_length_le :
    ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      have ha : a ∈ l2 := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
        exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hx))
      have ih := nodup_subset_length_le t (l2.erase a) hnd.2 hsub'
      rw [List.length_erase_of_mem ha] at ih
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      simp only [List.length_cons]
      omega

/-- **Kahn acyclicity**: any stream containing a non-empty closed dependency cycle among its
in-range declarations is never admitted (`101`, or `102` if a forbidden name fires first). -/
theorem admit_rejects_cycle (s : CicStream) (m : Nat) (S : List Nat) (i0 : Nat) (hi0 : i0 ∈ S)
    (hrange : ∀ i ∈ S, i < s.decls.length)
    (hS : ClosedCycle (s.decls.map (·.deps)) S) :
    (admitCic s m).rc ≠ CIC_OK ∧
    (s.decls.any declForbidden = false → (admitCic s m).rc = CIC_ERR_CYCLIC_DECL) := by
  have hcyc : isAcyclic (s.decls.map (·.deps)) = false := by
    let deps := s.decls.map (·.deps)
    have hlen : deps.length = s.decls.length := List.length_map _
    have havoid := kahnIter_avoids deps S hS deps.length [] (fun _ _ h => by cases h) i0 hi0
    obtain ⟨hsub, hnd⟩ := kahnIter_sub_range deps deps.length [] (fun _ h => by cases h)
      List.nodup_nil
    have hi0r : i0 < deps.length := by rw [hlen]; exact hrange i0 hi0
    have hlt : (kahnIter deps deps.length []).length < deps.length := by
      have hsubset : ∀ x ∈ kahnIter deps deps.length [], x ∈ (List.range deps.length).erase i0 := by
        intro x hx
        rw [List.Nodup.mem_erase_iff List.nodup_range]
        refine ⟨fun hxe => havoid (hxe ▸ hx), List.mem_range.mpr (hsub x hx)⟩
      have hl := nodup_subset_length_le _ _ hnd hsubset
      rw [List.length_erase_of_mem (List.mem_range.mpr hi0r), List.length_range] at hl
      omega
    unfold isAcyclic
    exact beq_false_of_ne (Nat.ne_of_lt hlt)
  refine ⟨fun h => ?_, fun hf => ?_⟩
  · have := (admit_ok_facts h).2.1
    rw [hcyc] at this
    cases this
  · simp [admitCic, hf, hcyc]

/-! ### Concrete CIC admission vectors (labels mirror the 57-vector parity suite) -/

def mkDecl (name : ConstName) (kind : DeclKind) (sort : Level) (deps : List Nat)
    (refs : List ConstName) (cost : Nat) : CicDecl :=
  { name, kind, typeSort := sort, deps, refs, axiomShapeOk := true, typeChecks := true, cost }

/-- `axiom propext` + `theorem T : ... := propext ...` (well typed, cost 12). -/
def cicOkStream : CicStream :=
  ⟨[mkDecl .propext .axiomDecl (.succ .zero) [] [] 0,
    mkDecl (.user 1) .thm .zero [0] [.propext] 12]⟩

def cicSorryStream : CicStream :=
  ⟨[mkDecl (.user 1) .thm .zero [] [.sorryAx] 3]⟩

def cicOfReduceBoolStream : CicStream :=
  ⟨[mkDecl (.user 1) .thm .zero [] [.ofReduceBool] 3]⟩

def cicCyclicStream : CicStream :=
  ⟨[mkDecl (.user 1) .defn (.succ .zero) [1] [] 3, mkDecl (.user 2) .defn (.succ .zero) [0] [] 3]⟩

def cicParamPropStream : CicStream :=
  ⟨[mkDecl (.user 1) .thm (.param 0) [] [] 3]⟩

def cicUnpermittedAxiomStream : CicStream :=
  ⟨[mkDecl (.user 7) .axiomDecl .zero [] [] 0]⟩

theorem cic_concrete_vectors :
    admitCic cicOkStream 0 = ⟨CIC_OK, 12⟩ ∧
    (admitCic cicOkStream 5).rc = CIC_ERR_FUEL_EXHAUSTED ∧
    (admitCic cicSorryStream 0).rc = CIC_ERR_FORBIDDEN_AXIOM ∧
    (admitCic cicOfReduceBoolStream 0).rc = CIC_ERR_FORBIDDEN_AXIOM ∧
    (admitCic cicCyclicStream 0).rc = CIC_ERR_CYCLIC_DECL ∧
    (admitCic cicParamPropStream 0).rc = CIC_ERR_THEOREM_NOT_PROP ∧
    (admitCic cicUnpermittedAxiomStream 0).rc = CIC_ERR_FORBIDDEN_AXIOM := by decide

/-! ## Part D. Trusting-Trust Bootstrap Composition (`V(V) == V`) -/

/-- A self-hosted verifier binary: ELF auditor machine code + CIC admission kernel. -/
structure SelfHostedVerifier where
  elfAuditCode : List UInt8
  cicAdmit : CicStream → Nat → AdmitResult

/-- Trusted Stage-0 (`stage0_cic.c` / Lean 4.35) certification of `V`: byte-exact Lean-proved
auditor machine code and extensionally the certified admission kernel. -/
def Stage0Certifies (V : SelfHostedVerifier) : Prop :=
  V.elfAuditCode = elf64LoaderAuditBytes ∧ ∀ s m, V.cicAdmit s m = admitCic s m

/-- The self-hosted verifier `V` (`pcc_elf_audit` + `admitter_cic_kernel`). -/
def selfHostedV : SelfHostedVerifier := ⟨selfPccElfAuditBytes, admitCic⟩

theorem stage0_certifies_selfHostedV : Stage0Certifies selfHostedV :=
  ⟨selfPccElfAuditBytes_eq_lean_proved, fun _ _ => rfl⟩

/-- An ELF image loaded for auditing under the System V ABI. -/
structure LoadedElf where
  auth : MemAuth
  regs : TcbReg → BitVec 64
  mem : Mem
  elfPtr : BitVec 64
  elfLen : BitVec 64
  outPtr : BitVec 64

/-- Well-formed ABI call: argument registers and authorized readable/writable buffers. -/
structure LoadedElf.Wf (e : LoadedElf) : Prop where
  rdi : e.regs .rdi = e.elfPtr
  rsi : e.regs .rsi = e.elfLen
  rdx : e.regs .rdx = e.outPtr
  readable : MemReadableRange e.auth e.elfPtr e.elfLen.toNat
  writable : MemWritableRange e.auth e.outPtr 16

def runAudit (V : SelfHostedVerifier) (e : LoadedElf) : X86State :=
  execAbi V.elfAuditCode e.auth ELF64_AUDIT_FUEL e.regs e.mem

/-- A candidate artifact `P`: an ELF image plus its NLD1 proof stream and fuel budget. -/
structure Candidate where
  elf : LoadedElf
  proof : CicStream
  maxSteps : Nat

def Admits (V : SelfHostedVerifier) (P : Candidate) : Prop :=
  (runAudit V P.elf).regs .rax = 0#64 ∧ (V.cicAdmit P.proof P.maxSteps).rc = CIC_OK

/-- `V(x) == Stage0(x)` for every input `x`, in particular for `x = V`: a certified verifier's
verdict on ANY ELF (including its own) is exactly the Lean-proved spec verdict, and its CIC
verdict is exactly the certified admission verdict. -/
theorem self_fixedpoint_v_of_v_eq_stage0 (V : SelfHostedVerifier) (hcert : Stage0Certifies V)
    (e : LoadedElf) (he : e.Wf) (s : CicStream) (m : Nat) :
    (runAudit V e).regs .rax = (elf64AuditSpec e.mem e.elfPtr e.elfLen).retCode ∧
    (runAudit V e).halted = true ∧ (runAudit V e).faulted = false ∧
    AbiPreserved e.regs (runAudit V e).regs ∧
    V.cicAdmit s m = admitCic s m := by
  have hs := elf64_audit_sound e.auth e.regs e.mem e.elfPtr e.elfLen e.outPtr he.rdi he.rsi he.rdx
    he.readable he.writable
  unfold runAudit
  rw [hcert.1]
  generalize execAbi elf64LoaderAuditBytes e.auth ELF64_AUDIT_FUEL e.regs e.mem = post at hs ⊢
  exact ⟨hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.1, hcert.2 s m⟩

/-- **Fixed-Point Self-Hosting Composition Theorem (`self_fixedpoint_v_of_v_sound`)**:
if Stage-0 certifies `V`, `V` self-audits its own ELF (`pcc_elf_audit(V_elf) = 0`) and `V`
admits a candidate `P`, then `V_elf` is W^X-clean (`Elf64Secure`), `P`'s ELF is `Elf64Secure`,
and `P`'s proof stream has axiom closure `⊆ ["propext", "Classical.choice", "Quot.sound"]`,
every theorem in it lives in `Prop`, and its machine cost fits the fuel budget. -/
theorem self_fixedpoint_v_of_v_sound (V : SelfHostedVerifier) (hcert : Stage0Certifies V)
    (vElf : LoadedElf) (hv : vElf.Wf) (P : Candidate) (hp : P.elf.Wf)
    (hself : (runAudit V vElf).regs .rax = 0#64) (hadm : Admits V P) :
    Elf64Secure vElf.mem vElf.elfPtr vElf.elfLen ∧
    Elf64Secure P.elf.mem P.elf.elfPtr P.elf.elfLen ∧
    (∀ a ∈ usedAxioms P.proof, a ∈ permittedAxioms) ∧
    (∀ d ∈ P.proof.decls, d.kind = .thm → ∀ σ, d.typeSort.eval σ = 0) ∧
    checkedCost P.proof.decls ≤ effMaxSteps P.maxSteps ∧
    AbiPreserved vElf.regs (runAudit V vElf).regs ∧
    AbiPreserved P.elf.regs (runAudit V P.elf).regs := by
  have hV : V.elfAuditCode = selfPccElfAuditBytes := by
    rw [hcert.1, selfPccElfAuditBytes_eq_lean_proved]
  unfold runAudit at hself
  rw [hV] at hself
  have h1 := self_pcc_elf_audit_accept_sound vElf.auth vElf.regs vElf.mem vElf.elfPtr vElf.elfLen
    vElf.outPtr hv.rdi hv.rsi hv.rdx hv.readable hv.writable hself
  obtain ⟨hPelf, hPcic⟩ := hadm
  unfold runAudit at hPelf
  rw [hV] at hPelf
  have h2 := self_pcc_elf_audit_accept_sound P.elf.auth P.elf.regs P.elf.mem P.elf.elfPtr
    P.elf.elfLen P.elf.outPtr hp.rdi hp.rsi hp.rdx hp.readable hp.writable hPelf
  rw [hcert.2] at hPcic
  have hc1 := (self_fixedpoint_v_of_v_eq_stage0 V hcert vElf hv P.proof 0).2.2.2.1
  have hc2 := (self_fixedpoint_v_of_v_eq_stage0 V hcert P.elf hp P.proof 0).2.2.2.1
  exact ⟨h1.1, h2.1, admit_ok_axiom_closure hPcic, admit_ok_theorems_prop hPcic,
    (admit_fuel_bound hPcic).2, hc1, hc2⟩

/-- The concrete loaded ELF64 image wrapping `V`'s own 355-byte auditor. -/
def vSelfLoaded : LoadedElf :=
  { auth := fullAuth, regs := vAuditRegs, mem := vSelfElfMem,
    elfPtr := vBase, elfLen := vLen, outPtr := vOut }

theorem vSelfLoaded_wf : vSelfLoaded.Wf :=
  ⟨rfl, rfl, rfl, vReadable, vWritable⟩

private theorem vSelfElfMem_code (i : Nat) (hi : i < 355) :
    vSelfElfMem (vBase + BitVec.ofNat 64 (0x1000 + i)) = selfPccElfAuditBytes[i]?.getD 0 := by
  have hoff : (vBase + BitVec.ofNat 64 (0x1000 + i) - vBase).toNat = 0x1000 + i := by
    have hv : vBase.toNat = 0x100000 := rfl
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hv]
    omega
  simp only [vSelfElfMem, elfImageMem3, hoff]
  have h1 : ¬ (0x1000 + i < 64) := by omega
  have h2 : ¬ (0x1000 + i < 120) := by omega
  have h3 : ¬ (0x1000 + i < 176) := by omega
  have h4 : ¬ (0x1000 + i < 0x1000) := by omega
  have h5 : 0x1000 + i < 0x1000 + 355 := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [congrFun selfByte_eq i]

/-- **Concrete fixed point `V(V) == V`**: running the certified self-hosted verifier on the
ELF64 image of ITSELF returns `0` (ACCEPT), certifies `Elf64Secure`, and the certified
executable range `(p_offset, p_filesz) = (0x1000, 355)` written to the output buffer contains
exactly `V`'s own 355 auditor bytes. -/
theorem self_fixedpoint_concrete_v_of_v :
    (runAudit selfHostedV vSelfLoaded).regs .rax = 0#64 ∧
    Elf64Secure vSelfElfMem vBase vLen ∧
    readU64 (runAudit selfHostedV vSelfLoaded).mem vOut = 0x1000#64 ∧
    readU64 (runAudit selfHostedV vSelfLoaded).mem (vOut + 8#64) = 355#64 ∧
    (∀ i < 355, vSelfElfMem (vBase + BitVec.ofNat 64 (0x1000 + i)) =
      selfPccElfAuditBytes[i]?.getD 0) := by
  have hs := elf64_audit_sound fullAuth vAuditRegs vSelfElfMem vBase vLen vOut rfl rfl rfl
    vReadable vWritable
  rw [← selfPccElfAuditBytes_eq_lean_proved, spec_vSelf] at hs
  unfold runAudit selfHostedV vSelfLoaded
  dsimp only
  generalize execAbi selfPccElfAuditBytes fullAuth ELF64_AUDIT_FUEL vAuditRegs vSelfElfMem =
    post at hs ⊢
  obtain ⟨_, _, hrax, _, hm⟩ := hs
  refine ⟨hrax, (elf64AuditSpec_accept_secure spec_vSelf).1, hm.1, hm.2.1, vSelfElfMem_code⟩

/-! ### Fail-closed negative controls of the bootstrap chain -/

def tamperedWxLoaded : LoadedElf :=
  { vSelfLoaded with mem := vWxElfMem }

def sorryCandidate : Candidate := ⟨vSelfLoaded, cicSorryStream, 0⟩

/-- 1-byte tampered auditor: byte `0` (`0x48` REX.W of `cmpq $64, %rsi`) → `0x06` (undecodable). -/
def selfTamperedDecodeBytes : List UInt8 := patchByte selfPccElfAuditBytes 0 0x06

/-- 1-byte tampered auditor: the W+X `je` at `0xde` flipped to `jne` (decodable, wrong). -/
def selfTamperedWxBytes : List UInt8 := patchByte selfPccElfAuditBytes 0xde 0x75

private theorem tampered_decode_byte0 : selfTamperedDecodeBytes[0]? = some 0x06 := by
  unfold selfTamperedDecodeBytes patchByte
  exact List.getElem?_set_self (by rw [selfPccElfAuditBytes_length]; omega)

private theorem tampered_decode_none : decodeX86At selfTamperedDecodeBytes 0 = none := by
  unfold decodeX86At decodeX86From
  simp [tampered_decode_byte0]

theorem self_fixedpoint_negative_controls :
    -- (1) A W+X-tampered ELF is rejected with exactly `-2` by `V`, hence never admitted.
    (runAudit selfHostedV tamperedWxLoaded).regs .rax = ERR_WX_SEGMENT ∧
    (∀ s m, ¬ Admits selfHostedV ⟨tamperedWxLoaded, s, m⟩) ∧
    -- (2) A `sorryAx`-dependent proof stream is rejected with exactly `102`, never admitted.
    (selfHostedV.cicAdmit sorryCandidate.proof sorryCandidate.maxSteps).rc =
      CIC_ERR_FORBIDDEN_AXIOM ∧
    ¬ Admits selfHostedV sorryCandidate ∧
    -- (3) A 1-byte tampered auditor breaks decoding: it faults at `pc = 0` on EVERY input and
    --     is not Stage-0 certified.
    (∀ (auth : MemAuth) regs mem,
      (execAbi selfTamperedDecodeBytes auth ELF64_AUDIT_FUEL regs mem).faulted = true ∧
      (execAbi selfTamperedDecodeBytes auth ELF64_AUDIT_FUEL regs mem).halted = false) ∧
    (∀ c, ¬ Stage0Certifies ⟨selfTamperedDecodeBytes, c⟩) ∧
    -- (4) A decodable 1-byte tamper (`je` → `jne` at `0xde`) breaks the spec, not certified.
    selfTamperedWxBytes = elfTamperedWxBytes ∧
    (¬ (∀ (auth : MemAuth), (∀ a, auth.canRead a = true ∧ auth.canWrite a = true) →
        ∀ (mem : Mem) (elfPtr elfLen outPtr : BitVec 64) (regs : TcbReg → BitVec 64),
        regs .rdi = elfPtr → regs .rsi = elfLen → regs .rdx = outPtr →
        (execAbi elfTamperedWxBytes auth ELF64_AUDIT_FUEL regs mem).regs .rax =
          (elf64AuditSpec mem elfPtr elfLen).retCode)) ∧
    (∀ c, ¬ Stage0Certifies ⟨selfTamperedWxBytes, c⟩) := by
  have hwx_st : runAudit selfHostedV tamperedWxLoaded =
      execAbi selfPccElfAuditBytes fullAuth ELF64_AUDIT_FUEL vAuditRegs vWxElfMem := rfl
  have hwx : (runAudit selfHostedV tamperedWxLoaded).regs .rax = ERR_WX_SEGMENT := by
    rw [hwx_st]
    exact (self_pcc_elf_audit_concrete_witnesses).2.1
  have hsorry : (selfHostedV.cicAdmit sorryCandidate.proof sorryCandidate.maxSteps).rc =
      CIC_ERR_FORBIDDEN_AXIOM := (cic_concrete_vectors).2.2.1
  refine ⟨hwx, ?_, hsorry, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s m hadm
    have hcand : ({ elf := tamperedWxLoaded, proof := s, maxSteps := m } : Candidate).elf =
        tamperedWxLoaded := rfl
    have h1 := hadm.1
    rw [hcand, hwx] at h1
    exact absurd h1 (by decide)
  · intro hadm
    have := hadm.2
    rw [hsorry] at this
    exact absurd this (by decide)
  · intro auth regs mem
    have hstep : stepX86 selfTamperedDecodeBytes auth (initAbiState regs mem) =
        { initAbiState regs mem with faulted := true } := by
      simp [stepX86, initAbiState, tampered_decode_none]
    have h1 : runX86 selfTamperedDecodeBytes auth 1 (initAbiState regs mem) =
        { initAbiState regs mem with faulted := true } := by
      simp only [runX86, hstep]
    have hfuel : ELF64_AUDIT_FUEL = 1 + 489 := rfl
    have hfin : execAbi selfTamperedDecodeBytes auth ELF64_AUDIT_FUEL regs mem =
        { initAbiState regs mem with faulted := true } := by
      calc execAbi selfTamperedDecodeBytes auth ELF64_AUDIT_FUEL regs mem
          = runX86 selfTamperedDecodeBytes auth (1 + 489) (initAbiState regs mem) := by
              unfold execAbi; rw [hfuel]
        _ = runX86 selfTamperedDecodeBytes auth 489
              (runX86 selfTamperedDecodeBytes auth 1 (initAbiState regs mem)) :=
              runX86_add _ _ 1 489 _
        _ = runX86 selfTamperedDecodeBytes auth 489
              { initAbiState regs mem with faulted := true } := by rw [h1]
        _ = { initAbiState regs mem with faulted := true } :=
              runX86_faulted _ _ 489 _ rfl
    rw [hfin]
    exact ⟨rfl, rfl⟩
  · intro c hc
    have h := hc.1
    simp only at h
    rw [← selfPccElfAuditBytes_eq_lean_proved] at h
    have h0 := congrArg (fun l => l[0]?) h
    rw [tampered_decode_byte0, congrFun selfByte_eq 0] at h0
    exact absurd h0 (by decide)
  · simp only [selfTamperedWxBytes, elfTamperedWxBytes, selfPccElfAuditBytes_eq_lean_proved]
  · intro h
    exact elf64_audit_tampered_wx_opcode_refuted
      (fun m p l o r h1 h2 h3 => h _ (fun _ => ⟨rfl, rfl⟩) m p l o r h1 h2 h3)
  · intro c hc
    have h := hc.1
    simp only at h
    rw [← selfPccElfAuditBytes_eq_lean_proved] at h
    have hde := congrArg (fun l => l[0xde]?) h
    have hset : selfTamperedWxBytes[0xde]? = some 0x75 :=
      List.getElem?_set_self (by rw [selfPccElfAuditBytes_length]; omega)
    rw [hset, congrFun selfByte_eq 0xde] at hde
    exact absurd hde (by decide)

/-! ## Master certificate -/

/-- **Master certificate** bundling the self-hosted fixed-point chain. -/
theorem noble_self_fixedpoint_master_certificate :
    selfPccElfAuditBytes = elf64LoaderAuditBytes ∧
    selfPccElfAuditBytes.length = 355 ∧
    selfDecodeTable.length = 94 ∧
    Stage0Certifies selfHostedV ∧
    (runAudit selfHostedV vSelfLoaded).regs .rax = 0#64 ∧
    Elf64Secure vSelfElfMem vBase vLen ∧
    admitCic cicOkStream 0 = ⟨CIC_OK, 12⟩ ∧
    (admitCic cicSorryStream 0).rc = CIC_ERR_FORBIDDEN_AXIOM ∧
    (∀ l : Level, l.isPropZero = true ↔ ∀ σ, l.eval σ = 0) ∧
    (∀ n, (Level.param n).isPropZero = false) :=
  ⟨selfPccElfAuditBytes_eq_lean_proved, selfPccElfAuditBytes_length,
    selfPccElfAudit_decode_exact.2.2.1, stage0_certifies_selfHostedV,
    self_fixedpoint_concrete_v_of_v.1, self_fixedpoint_concrete_v_of_v.2.1,
    cic_concrete_vectors.1, cic_concrete_vectors.2.2.1, Level.isPropZero_iff,
    fun n => (Level.param_not_propZero n).1⟩

end NobleSelfFixedpointPccProof
