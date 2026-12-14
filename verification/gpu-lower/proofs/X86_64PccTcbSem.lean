/-!
# Pure Lean 4.35 Proof of Self-Hosted `noble-pcc` TCB Kernels (`Option B`)

Standalone pure Lean 4.35 formalization (`0 sorryAx`, `0` native `bv_decide` axioms —
strictly `["propext", "Classical.choice", "Quot.sound"]` or subset), independently re-checked
by `nanoda_bin` under strict 8 MB stack (`ulimit -s 8192`) and `leanchecker-paranoid --fresh`.

Certifies TWO standalone PIC x86_64 machine-code kernels lowered mechanically from canonical
Noble SSA sources (`tools/noble-pcc-self/pcc_elf_audit.nssa` and
`tools/noble-pcc-self/pcc_blake3_compress.nssa`):

1. **`elf64LoaderAuditBytes` (355 bytes, 94 instructions, 0 stack spills, 0 callee-saved clobbers)**:
   Loader-view ELF64 security auditor (`elf64_loader_audit(elf_ptr, elf_len, out_range_ptr)`):
   - Validates ELF64 header (`0x7F 'E' 'L' 'F'`, `EI_CLASS=2`, `EI_DATA=1`, `e_machine=62`,
     `e_phentsize=56`, `1 <= e_phnum <= 16`, `e_phoff > 0`, overflow-free
     `e_phoff + e_phnum * 56 <= elf_len`).
   - Audits all program headers in a single bounded loop:
     - Rejects W+X `PT_LOAD` (`PF_W | PF_X`) with `-2`,
     - Rejects executable `PT_GNU_STACK` (`0x6474e551`, `PF_X`) with `-3`,
     - Rejects `PT_DYNAMIC` (`2`), `PT_INTERP` (`3`), `PT_TLS` (`7`) with `-4`,
     - Rejects `p_filesz > p_memsz` or overflow-free `p_offset + p_filesz > elf_len` with `-5`,
     - Requires exact single executable `PT_LOAD` segment (`exec_count == 1`), else `-6`.
   - On ACCEPT (`0`), writes `(p_offset, p_filesz)` to `[out_range_ptr, out_range_ptr + 16)`.
   - On ANY REJECT (`-1..-6`), leaves memory 100% unmodified (`post.mem = initMem`).
   - Exported theorems:
     - `elf64_audit_sound`
     - `elf64_audit_rejects_wx_always` (never returns `0`; exact `-2` when first failing phdr)
     - `elf64_audit_rejects_exec_stack_always` (never returns `0`; exact `-3` when first failing phdr)
     - `elf64_audit_rejects_truncated_pt_load` (never returns `0`; exact `-5` when first failing phdr)

2. **`blake3GRoundBytes` (149 bytes, 43 instructions, 0 stack spills, 0 callee-saved clobbers)**:
   Exact BLAKE3 quarter-round `G(state, a, b, c, d, mxy)` (rotations `16, 12, 8, 7` mod `2^32`)
   in-place on a 16-word `u32` compression state buffer `[state, state + 64)`, with fail-closed
   bounds checks `a, b, c, d < 16` returning `-1` with zero memory accesses on OOB index.
   - Exported theorems:
     - `blake3_g_round_sound`
     - `blake3_g_round_distinct_spec` (agrees with pure 4-word `blake3GSpec` and preserves
       the other 12 state words + all outside memory)
     - `blake3_g_round_oob_rejected` (OOB index returns `-1` with zero memory accesses)

3. **Fail-Closed Negative Controls (`4` mathematical refutations)**:
   - `elf64_audit_tampered_wx_opcode_refuted` (tampered `je` -> `jne` at `0xde` accepts W+X ELF)
   - `elf64_audit_tampered_exec_stack_refuted` (tampered `testl $1` -> `testl $2` at `0xc7` accepts exec stack)
   - `blake3_g_round_tampered_rot15_refuted` (tampered `rorl $16` -> `rorl $15` at `0x32` diverges from BLAKE3)
   - `blake3_g_round_tampered_oob_guard_refuted` (tampered `cmpq $16` -> `cmpq $32` at `0x03` faults on OOB index 16)

4. **Honest Non-Self-Certification Disclosure**:
   A Noble-compiled checker NEVER certifies itself; these kernels are verified by pure Lean 4.35
   + `nanoda_bin` (8 MB) + `leanchecker-paranoid --fresh` and differentially cross-checked
   against Stage-0 Rust `noble-pcc`.
-/

namespace X86_64PccTcbSem

/-! ## 1. Byte Memory, Little-Endian Loads/Stores, Authorization & x86_64 Machine State -/

abbrev Mem := BitVec 64 → UInt8

@[simp] def byteAt (mem : Mem) (addr : BitVec 64) : UInt8 := mem addr

def readU8 (mem : Mem) (addr : BitVec 64) : UInt8 := mem addr

def readU16 (mem : Mem) (addr : BitVec 64) : BitVec 16 :=
  let b0 := BitVec.zeroExtend 16 (mem addr).toBitVec
  let b1 := BitVec.zeroExtend 16 (mem (addr + 1#64)).toBitVec
  b0 ||| (b1 <<< 8)

def readU32 (mem : Mem) (addr : BitVec 64) : BitVec 32 :=
  let b0 := BitVec.zeroExtend 32 (mem addr).toBitVec
  let b1 := BitVec.zeroExtend 32 (mem (addr + 1#64)).toBitVec
  let b2 := BitVec.zeroExtend 32 (mem (addr + 2#64)).toBitVec
  let b3 := BitVec.zeroExtend 32 (mem (addr + 3#64)).toBitVec
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

def readU64 (mem : Mem) (addr : BitVec 64) : BitVec 64 :=
  let lo := BitVec.zeroExtend 64 (readU32 mem addr)
  let hi := BitVec.zeroExtend 64 (readU32 mem (addr + 4#64))
  lo ||| (hi <<< 32)

def writeByte (mem : Mem) (addr : BitVec 64) (b : UInt8) : Mem :=
  fun a => if a == addr then b else mem a

def writeU32 (mem : Mem) (addr : BitVec 64) (v : BitVec 32) : Mem :=
  let b0 : UInt8 := UInt8.ofBitVec (BitVec.truncate 8 v)
  let b1 : UInt8 := UInt8.ofBitVec (BitVec.truncate 8 (v >>> 8))
  let b2 : UInt8 := UInt8.ofBitVec (BitVec.truncate 8 (v >>> 16))
  let b3 : UInt8 := UInt8.ofBitVec (BitVec.truncate 8 (v >>> 24))
  let m0 := writeByte mem addr b0
  let m1 := writeByte m0 (addr + 1#64) b1
  let m2 := writeByte m1 (addr + 2#64) b2
  writeByte m2 (addr + 3#64) b3

def writeU64 (mem : Mem) (addr : BitVec 64) (v : BitVec 64) : Mem :=
  let m0 := writeU32 mem addr (BitVec.truncate 32 v)
  writeU32 m0 (addr + 4#64) (BitVec.truncate 32 (v >>> 32))

/-- Standard 32-bit rotate-right (exact x86_64 `rorl $n, r32` semantics). -/
@[simp] def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  let s := n % 32
  if s == 0 then x else (x >>> s) ||| (x <<< (32 - s))

/-- 64-bit x86_64 GPRs. -/
inductive TcbReg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- System V AMD64 ABI callee-saved general-purpose registers. -/
@[simp] def isCalleeSaved : TcbReg → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- Flags needed by all conditional jumps (`jb`, `jae`, `ja`, `je`, `jne`). -/
structure TcbFlags where
  zf : Bool
  cf : Bool
  deriving DecidableEq, Repr

/-- Byte-level memory read/write authorization predicate (enforces `PROT_NONE` guard pages). -/
structure MemAuth where
  canRead  : BitVec 64 → Bool
  canWrite : BitVec 64 → Bool

def canReadRange (auth : MemAuth) (base : BitVec 64) : Nat → Bool
  | 0 => true
  | k + 1 => auth.canRead (base + BitVec.ofNat 64 k) && canReadRange auth base k

def canWriteRange (auth : MemAuth) (base : BitVec 64) : Nat → Bool
  | 0 => true
  | k + 1 => auth.canWrite (base + BitVec.ofNat 64 k) && canWriteRange auth base k

/-- Concrete x86_64 machine state. -/
structure X86State where
  regs    : TcbReg → BitVec 64
  flags   : TcbFlags
  mem     : Mem
  pc      : Nat
  halted  : Bool
  faulted : Bool

@[simp] def setReg (regs : TcbReg → BitVec 64) (r : TcbReg) (v : BitVec 64) : TcbReg → BitVec 64 :=
  fun r' => if r' = r then v else regs r'

@[simp] def setReg32 (regs : TcbReg → BitVec 64) (r : TcbReg) (v : BitVec 32) : TcbReg → BitVec 64 :=
  setReg regs r (BitVec.zeroExtend 64 v)

@[simp] def lo32 (v : BitVec 64) : BitVec 32 := BitVec.truncate 32 v

/-- Condition codes for x86_64 `jcc`. -/
inductive TcbCondCode where
  | b   -- CF = 1 (< unsigned)
  | ae  -- CF = 0 (>= unsigned)
  | e   -- ZF = 1 (==)
  | ne  -- ZF = 0 (!=)
  | a   -- CF = 0 && ZF = 0 (> unsigned)
  deriving DecidableEq, Repr

@[simp] def evalCond (cc : TcbCondCode) (fl : TcbFlags) : Bool :=
  match cc with
  | .b  => fl.cf
  | .ae => !fl.cf
  | .e  => fl.zf
  | .ne => !fl.zf
  | .a  => (!fl.cf) && (!fl.zf)

/-- Decoded x86_64 instruction subset covering both TCB kernels and all negative-control tampers. -/
inductive X86Instr where
  | cmp64RI8     (r : TcbReg) (imm8 : BitVec 8)
  | cmp64RR      (dst src : TcbReg)
  | cmp32RI32    (r : TcbReg) (imm32 : BitVec 32)
  | cmp32RI8     (r : TcbReg) (imm8 : BitVec 8)
  | cmp64RegMem  (reg base : TcbReg) (disp : Nat)
  | cmp64MemReg  (base reg : TcbReg) (disp : Nat)
  | test64RR     (a b : TcbReg)
  | test32RI32   (r : TcbReg) (imm32 : BitVec 32)
  | movzblMem    (dst base : TcbReg) (disp : Nat)
  | movzwlMem    (dst base : TcbReg) (disp : Nat)
  | mov32Mem     (dst base : TcbReg) (disp : Nat)
  | mov64Mem     (dst base : TcbReg) (disp : Nat)
  | mov64Store   (base src : TcbReg) (disp : Nat)
  | mov64RR      (dst src : TcbReg)
  | mov32RR      (dst src : TcbReg)
  | mov64Imm32   (dst : TcbReg) (imm32 : BitVec 32)
  | xor32RR      (dst src : TcbReg)
  | and32RI8     (dst : TcbReg) (imm8 : BitVec 8)
  | sub64RR      (dst src : TcbReg)
  | add64RR      (dst src : TcbReg)
  | add64RI8     (dst : TcbReg) (imm8 : BitVec 8)
  | imul64RRI8   (dst src : TcbReg) (imm8 : BitVec 8)
  | inc64R       (dst : TcbReg)
  | dec64R       (dst : TcbReg)
  | shr64RI8     (dst : TcbReg) (imm8 : BitVec 8)
  | mov32SibLoad  (dst base idx : TcbReg)
  | mov32SibStore (base idx src : TcbReg)
  | add32SibLoad  (dst base idx : TcbReg)
  | add32RR       (dst src : TcbReg)
  | ror32RI8      (dst : TcbReg) (imm8 : BitVec 8)
  | jcc           (cc : TcbCondCode) (target : Nat)
  | jmp           (target : Nat)
  | ret
  deriving DecidableEq, Repr

/-! ## 2. Exact Byte-Level x86_64 Instruction Decoder -/

def readLeU32From (getB : Nat → Option UInt8) (pc : Nat) : Option (BitVec 32) := do
  let b0 ← getB pc
  let b1 ← getB (pc + 1)
  let b2 ← getB (pc + 2)
  let b3 ← getB (pc + 3)
  let w0 := BitVec.zeroExtend 32 b0.toBitVec
  let w1 := BitVec.zeroExtend 32 b1.toBitVec
  let w2 := BitVec.zeroExtend 32 b2.toBitVec
  let w3 := BitVec.zeroExtend 32 b3.toBitVec
  pure (w0 ||| (w1 <<< 8) ||| (w2 <<< 16) ||| (w3 <<< 24))

def rel8Target (nextPc : Nat) (b : UInt8) : Option Nat :=
  let v := b.toNat
  if v < 128 then some (nextPc + v)
  else
    let back := 256 - v
    if back ≤ nextPc then some (nextPc - back) else none

def rel32Target (nextPc : Nat) (imm : BitVec 32) : Option Nat :=
  let v := imm.toNat
  if v < 0x80000000 then some (nextPc + v)
  else
    let back := 0x100000000 - v
    if back ≤ nextPc then some (nextPc - back) else none

def decodeCondByte : UInt8 → Option TcbCondCode
  | 0x72 => some .b
  | 0x73 => some .ae
  | 0x74 => some .e
  | 0x75 => some .ne
  | 0x77 => some .a
  | _    => none

def decodeCond0FByte : UInt8 → Option TcbCondCode
  | 0x82 => some .b
  | 0x83 => some .ae
  | 0x84 => some .e
  | 0x85 => some .ne
  | 0x87 => some .a
  | _    => none

/-- Exact byte-level x86_64 decoder parameterized by a byte-fetch function `getB`.
Every opcode, ModRM, SIB, displacement, and immediate byte is genuinely decoded from raw bytes. -/
def decodeX86From (getB : Nat → Option UInt8) (pc : Nat) : Option (X86Instr × Nat) := do
  let b0 ← getB pc
  match b0 with
  | 0xc3 => pure (.ret, pc + 1)
  | 0xeb =>
      let rel ← getB (pc + 1)
      let tgt ← rel8Target (pc + 2) rel
      pure (.jmp tgt, pc + 2)
  | 0x72 | 0x73 | 0x74 | 0x75 | 0x77 =>
      let cc ← decodeCondByte b0
      let rel ← getB (pc + 1)
      let tgt ← rel8Target (pc + 2) rel
      pure (.jcc cc tgt, pc + 2)
  | 0x3d =>
      let imm ← readLeU32From getB (pc + 1)
      pure (.cmp32RI32 .rax imm, pc + 5)
  | 0xa9 =>
      let imm ← readLeU32From getB (pc + 1)
      pure (.test32RI32 .rax imm, pc + 5)
  | 0x83 =>
      let b1 ← getB (pc + 1)
      let imm ← getB (pc + 2)
      match b1 with
      | 0xf8 => pure (.cmp32RI8 .rax imm.toBitVec, pc + 3)
      | _ => none
  | 0x31 =>
      let b1 ← getB (pc + 1)
      match b1 with
      | 0xc0 => pure (.xor32RR .rax .rax, pc + 2)
      | 0xff => pure (.xor32RR .rdi .rdi, pc + 2)
      | _ => none
  | 0x8b =>
      let b1 ← getB (pc + 1)
      match b1 with
      | 0x07 => pure (.mov32Mem .rax .rdi 0, pc + 2)
      | 0x04 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xb7 => pure (.mov32SibLoad .rax .rdi .rsi, pc + 3)
          | _ => none
      | _ => none
  | 0x89 =>
      let b1 ← getB (pc + 1)
      match b1 with
      | 0x04 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xb7 => pure (.mov32SibStore .rdi .rsi .rax, pc + 3)
          | _ => none
      | _ => none
  | 0x03 =>
      let b1 ← getB (pc + 1)
      match b1 with
      | 0x04 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0x97 => pure (.add32SibLoad .rax .rdi .rdx, pc + 3)
          | _ => none
      | _ => none
  | 0x0f =>
      let b1 ← getB (pc + 1)
      match b1 with
      | 0x82 | 0x83 | 0x84 | 0x85 | 0x87 =>
          let cc ← decodeCond0FByte b1
          let imm ← readLeU32From getB (pc + 2)
          let tgt ← rel32Target (pc + 6) imm
          pure (.jcc cc tgt, pc + 6)
      | 0xb6 =>
          let b2 ← getB (pc + 2)
          let d ← getB (pc + 3)
          match b2 with
          | 0x47 => pure (.movzblMem .rax .rdi d.toNat, pc + 4)
          | _ => none
      | 0xb7 =>
          let b2 ← getB (pc + 2)
          let d ← getB (pc + 3)
          match b2 with
          | 0x47 => pure (.movzwlMem .rax .rdi d.toNat, pc + 4)
          | 0x4f => pure (.movzwlMem .rcx .rdi d.toNat, pc + 4)
          | _ => none
      | _ => none
  | 0x41 =>
      let b1 ← getB (pc + 1)
      match b1 with
      | 0x8b =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0x00 => pure (.mov32Mem .rax .r8 0, pc + 3)
          | 0x40 =>
              let d ← getB (pc + 3)
              pure (.mov32Mem .rax .r8 d.toNat, pc + 4)
          | _ => none
      | 0x89 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xc1 => pure (.mov32RR .r9 .rax, pc + 3)
          | _ => none
      | 0x83 =>
          let b2 ← getB (pc + 2)
          let imm ← getB (pc + 3)
          match b2 with
          | 0xe1 => pure (.and32RI8 .r9 imm.toBitVec, pc + 4)
          | 0xf9 => pure (.cmp32RI8 .r9 imm.toBitVec, pc + 4)
          | _ => none
      | 0xf7 =>
          let b2 ← getB (pc + 2)
          let imm ← readLeU32From getB (pc + 3)
          match b2 with
          | 0xc1 => pure (.test32RI32 .r9 imm, pc + 7)
          | _ => none
      | 0x31 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xc2 => pure (.xor32RR .r10 .rax, pc + 3)
          | _ => none
      | 0xc1 =>
          let b2 ← getB (pc + 2)
          let imm ← getB (pc + 3)
          match b2 with
          | 0xca => pure (.ror32RI8 .r10 imm.toBitVec, pc + 4)
          | _ => none
      | _ => none
  | 0x44 =>
      let b1 ← getB (pc + 1)
      match b1 with
      | 0x01 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xc8 => pure (.add32RR .rax .r9, pc + 3)
          | 0xd0 => pure (.add32RR .rax .r10, pc + 3)
          | _ => none
      | 0x8b =>
          let b2 ← getB (pc + 2)
          let b3 ← getB (pc + 3)
          match b2, b3 with
          | 0x1c, 0x8f => pure (.mov32SibLoad .r11 .rdi .rcx, pc + 4)
          | 0x14, 0x97 => pure (.mov32SibLoad .r10 .rdi .rdx, pc + 4)
          | _, _ => none
      | 0x89 =>
          let b2 ← getB (pc + 2)
          let b3 ← getB (pc + 3)
          match b2, b3 with
          | 0x1c, 0x8f => pure (.mov32SibStore .rdi .rcx .r11, pc + 4)
          | 0x14, 0x97 => pure (.mov32SibStore .rdi .rdx .r10, pc + 4)
          | _, _ => none
      | _ => none
  | 0x45 =>
      let b1 ← getB (pc + 1)
      match b1 with
      | 0x31 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xd2 => pure (.xor32RR .r10 .r10, pc + 3)
          | 0xdb => pure (.xor32RR .r11 .r11, pc + 3)
          | 0xda => pure (.xor32RR .r10 .r11, pc + 3)
          | _ => none
      | 0x8b =>
          let b2 ← getB (pc + 2)
          let d ← getB (pc + 3)
          match b2 with
          | 0x48 => pure (.mov32Mem .r9 .r8 d.toNat, pc + 4)
          | _ => none
      | 0x01 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xd3 => pure (.add32RR .r11 .r10, pc + 3)
          | _ => none
      | _ => none
  | 0x46 =>
      let b1 ← getB (pc + 1)
      let b2 ← getB (pc + 2)
      let b3 ← getB (pc + 3)
      match b1, b2, b3 with
      | 0x8b, 0x14, 0x87 => pure (.mov32SibLoad .r10 .rdi .r8, pc + 4)
      | 0x89, 0x14, 0x87 => pure (.mov32SibStore .rdi .r8 .r10, pc + 4)
      | _, _, _ => none
  | 0x48 =>
      let b1 ← getB (pc + 1)
      match b1 with
      | 0x83 =>
          let b2 ← getB (pc + 2)
          let imm ← getB (pc + 3)
          match b2 with
          | 0xfe => pure (.cmp64RI8 .rsi imm.toBitVec, pc + 4)
          | 0xfa => pure (.cmp64RI8 .rdx imm.toBitVec, pc + 4)
          | 0xf9 => pure (.cmp64RI8 .rcx imm.toBitVec, pc + 4)
          | _ => none
      | 0x85 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xc9 => pure (.test64RR .rcx .rcx, pc + 3)
          | _ => none
      | 0x89 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xf0 => pure (.mov64RR .rax .rsi, pc + 3)
          | 0xc7 => pure (.mov64RR .rdi .rax, pc + 3)
          | 0x3a => pure (.mov64Store .rdx .rdi 0, pc + 3)
          | _ => none
      | 0x39 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xf0 => pure (.cmp64RR .rax .rsi, pc + 3)
          | _ => none
      | 0xff =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xc9 => pure (.dec64R .rcx, pc + 3)
          | _ => none
      | 0xc7 =>
          let b2 ← getB (pc + 2)
          let imm ← readLeU32From getB (pc + 3)
          match b2 with
          | 0xc0 => pure (.mov64Imm32 .rax imm, pc + 7)
          | _ => none
      | _ => none
  | 0x49 =>
      let b1 ← getB (pc + 1)
      match b1 with
      | 0x39 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xf0 => pure (.cmp64RR .r8 .rsi, pc + 3)
          | 0xc1 => pure (.cmp64RR .r9 .rax, pc + 3)
          | _ => none
      | 0x01 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xf8 => pure (.add64RR .r8 .rdi, pc + 3)
          | _ => none
      | 0x8b =>
          let b2 ← getB (pc + 2)
          let d ← getB (pc + 3)
          match b2 with
          | 0x40 => pure (.mov64Mem .rax .r8 d.toNat, pc + 4)
          | _ => none
      | 0x89 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xf1 => pure (.mov64RR .r9 .rsi, pc + 3)
          | _ => none
      | 0x29 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xc1 => pure (.sub64RR .r9 .rax, pc + 3)
          | _ => none
      | 0xff =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xc2 => pure (.inc64R .r10, pc + 3)
          | _ => none
      | 0x83 =>
          let b2 ← getB (pc + 2)
          let imm ← getB (pc + 3)
          match b2 with
          | 0xc0 => pure (.add64RI8 .r8 imm.toBitVec, pc + 4)
          | 0xfa => pure (.cmp64RI8 .r10 imm.toBitVec, pc + 4)
          | 0xf8 => pure (.cmp64RI8 .r8 imm.toBitVec, pc + 4)
          | _ => none
      | 0xc1 =>
          let b2 ← getB (pc + 2)
          let imm ← getB (pc + 3)
          match b2 with
          | 0xe9 => pure (.shr64RI8 .r9 imm.toBitVec, pc + 4)
          | _ => none
      | _ => none
  | 0x4c =>
      let b1 ← getB (pc + 1)
      match b1 with
      | 0x8b =>
          let b2 ← getB (pc + 2)
          let d ← getB (pc + 3)
          match b2 with
          | 0x47 => pure (.mov64Mem .r8 .rdi d.toNat, pc + 4)
          | _ => none
      | 0x29 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xc0 => pure (.sub64RR .rax .r8, pc + 3)
          | _ => none
      | 0x6b =>
          let b2 ← getB (pc + 2)
          let imm ← getB (pc + 3)
          match b2 with
          | 0xc9 => pure (.imul64RRI8 .r9 .rcx imm.toBitVec, pc + 4)
          | _ => none
      | 0x89 =>
          let b2 ← getB (pc + 2)
          let d ← getB (pc + 3)
          match b2 with
          | 0x5a => pure (.mov64Store .rdx .r11 d.toNat, pc + 4)
          | _ => none
      | _ => none
  | 0x4d =>
      let b1 ← getB (pc + 1)
      match b1 with
      | 0x85 =>
          let b2 ← getB (pc + 2)
          match b2 with
          | 0xc0 => pure (.test64RR .r8 .r8, pc + 3)
          | _ => none
      | 0x8b =>
          let b2 ← getB (pc + 2)
          let d ← getB (pc + 3)
          match b2 with
          | 0x48 => pure (.mov64Mem .r9 .r8 d.toNat, pc + 4)
          | 0x58 => pure (.mov64Mem .r11 .r8 d.toNat, pc + 4)
          | _ => none
      | 0x3b =>
          let b2 ← getB (pc + 2)
          let d ← getB (pc + 3)
          match b2 with
          | 0x48 => pure (.cmp64RegMem .r9 .r8 d.toNat, pc + 4)
          | _ => none
      | 0x39 =>
          let b2 ← getB (pc + 2)
          let d ← getB (pc + 3)
          match b2 with
          | 0x48 => pure (.cmp64MemReg .r8 .r9 d.toNat, pc + 4)
          | _ => none
      | _ => none
  | _ => none

def decodeX86At (code : List UInt8) (pc : Nat) : Option (X86Instr × Nat) :=
  decodeX86From (fun i => code[i]?) pc

/-! ## 3. Small-Step Operational Semantics & Reachability Algebra -/

def cmpFlags64 (a b : BitVec 64) : TcbFlags :=
  { zf := a == b, cf := BitVec.ult a b }

def cmpFlags32 (a b : BitVec 32) : TcbFlags :=
  { zf := a == b, cf := BitVec.ult a b }

def execInstr (auth : MemAuth) (ins : X86Instr) (nextPc : Nat) (st : X86State) : X86State :=
  match ins with
  | .cmp64RI8 r imm8 =>
      { st with flags := cmpFlags64 (st.regs r) (BitVec.signExtend 64 imm8), pc := nextPc }
  | .cmp64RR dst src =>
      { st with flags := cmpFlags64 (st.regs dst) (st.regs src), pc := nextPc }
  | .cmp32RI32 r imm32 =>
      { st with flags := cmpFlags32 (lo32 (st.regs r)) imm32, pc := nextPc }
  | .cmp32RI8 r imm8 =>
      { st with flags := cmpFlags32 (lo32 (st.regs r)) (BitVec.signExtend 32 imm8), pc := nextPc }
  | .cmp64RegMem reg base disp =>
      let addr := st.regs base + BitVec.ofNat 64 disp
      if canReadRange auth addr 8 then
        { st with flags := cmpFlags64 (st.regs reg) (readU64 st.mem addr), pc := nextPc }
      else { st with faulted := true }
  | .cmp64MemReg base reg disp =>
      let addr := st.regs base + BitVec.ofNat 64 disp
      if canReadRange auth addr 8 then
        { st with flags := cmpFlags64 (readU64 st.mem addr) (st.regs reg), pc := nextPc }
      else { st with faulted := true }
  | .test64RR a b =>
      { st with flags := { zf := (st.regs a &&& st.regs b) == 0#64, cf := false }, pc := nextPc }
  | .test32RI32 r imm32 =>
      { st with flags := { zf := (lo32 (st.regs r) &&& imm32) == 0#32, cf := false }, pc := nextPc }
  | .movzblMem dst base disp =>
      let addr := st.regs base + BitVec.ofNat 64 disp
      if canReadRange auth addr 1 then
        let v := BitVec.zeroExtend 64 (readU8 st.mem addr).toBitVec
        { st with regs := setReg st.regs dst v, pc := nextPc }
      else { st with faulted := true }
  | .movzwlMem dst base disp =>
      let addr := st.regs base + BitVec.ofNat 64 disp
      if canReadRange auth addr 2 then
        let v := BitVec.zeroExtend 64 (readU16 st.mem addr)
        { st with regs := setReg st.regs dst v, pc := nextPc }
      else { st with faulted := true }
  | .mov32Mem dst base disp =>
      let addr := st.regs base + BitVec.ofNat 64 disp
      if canReadRange auth addr 4 then
        { st with regs := setReg32 st.regs dst (readU32 st.mem addr), pc := nextPc }
      else { st with faulted := true }
  | .mov64Mem dst base disp =>
      let addr := st.regs base + BitVec.ofNat 64 disp
      if canReadRange auth addr 8 then
        { st with regs := setReg st.regs dst (readU64 st.mem addr), pc := nextPc }
      else { st with faulted := true }
  | .mov64Store base src disp =>
      let addr := st.regs base + BitVec.ofNat 64 disp
      if canWriteRange auth addr 8 then
        { st with mem := writeU64 st.mem addr (st.regs src), pc := nextPc }
      else { st with faulted := true }
  | .mov64RR dst src =>
      { st with regs := setReg st.regs dst (st.regs src), pc := nextPc }
  | .mov32RR dst src =>
      { st with regs := setReg32 st.regs dst (lo32 (st.regs src)), pc := nextPc }
  | .mov64Imm32 dst imm32 =>
      { st with regs := setReg st.regs dst (BitVec.signExtend 64 imm32), pc := nextPc }
  | .xor32RR dst src =>
      let v := lo32 (st.regs dst) ^^^ lo32 (st.regs src)
      { st with regs := setReg32 st.regs dst v, flags := { zf := v == 0#32, cf := false }, pc := nextPc }
  | .and32RI8 dst imm8 =>
      let v := lo32 (st.regs dst) &&& BitVec.signExtend 32 imm8
      { st with regs := setReg32 st.regs dst v, flags := { zf := v == 0#32, cf := false }, pc := nextPc }
  | .sub64RR dst src =>
      let a := st.regs dst
      let b := st.regs src
      { st with regs := setReg st.regs dst (a - b), flags := cmpFlags64 a b, pc := nextPc }
  | .add64RR dst src =>
      let v := st.regs dst + st.regs src
      { st with regs := setReg st.regs dst v, pc := nextPc }
  | .add64RI8 dst imm8 =>
      let v := st.regs dst + BitVec.signExtend 64 imm8
      { st with regs := setReg st.regs dst v, pc := nextPc }
  | .imul64RRI8 dst src imm8 =>
      let v := st.regs src * BitVec.signExtend 64 imm8
      { st with regs := setReg st.regs dst v, pc := nextPc }
  | .inc64R dst =>
      let v := st.regs dst + 1#64
      { st with regs := setReg st.regs dst v, flags := { st.flags with zf := v == 0#64 }, pc := nextPc }
  | .dec64R dst =>
      let v := st.regs dst - 1#64
      { st with regs := setReg st.regs dst v, flags := { st.flags with zf := v == 0#64 }, pc := nextPc }
  | .shr64RI8 dst imm8 =>
      let v := st.regs dst >>> (imm8.toNat % 64)
      { st with regs := setReg st.regs dst v, pc := nextPc }
  | .mov32SibLoad dst base idx =>
      let addr := st.regs base + (st.regs idx <<< 2)
      if canReadRange auth addr 4 then
        { st with regs := setReg32 st.regs dst (readU32 st.mem addr), pc := nextPc }
      else { st with faulted := true }
  | .mov32SibStore base idx src =>
      let addr := st.regs base + (st.regs idx <<< 2)
      if canWriteRange auth addr 4 then
        { st with mem := writeU32 st.mem addr (lo32 (st.regs src)), pc := nextPc }
      else { st with faulted := true }
  | .add32SibLoad dst base idx =>
      let addr := st.regs base + (st.regs idx <<< 2)
      if canReadRange auth addr 4 then
        let v := lo32 (st.regs dst) + readU32 st.mem addr
        { st with regs := setReg32 st.regs dst v, pc := nextPc }
      else { st with faulted := true }
  | .add32RR dst src =>
      let v := lo32 (st.regs dst) + lo32 (st.regs src)
      { st with regs := setReg32 st.regs dst v, pc := nextPc }
  | .ror32RI8 dst imm8 =>
      let v := rotr32 (lo32 (st.regs dst)) imm8.toNat
      { st with regs := setReg32 st.regs dst v, pc := nextPc }
  | .jcc cc target =>
      { st with pc := if evalCond cc st.flags then target else nextPc }
  | .jmp target =>
      { st with pc := target }
  | .ret =>
      { st with halted := true }

def stepX86 (code : List UInt8) (auth : MemAuth) (st : X86State) : X86State :=
  if st.halted || st.faulted then st
  else
    match decodeX86At code st.pc with
    | some (ins, nextPc) => execInstr auth ins nextPc st
    | none => { st with faulted := true }

def runX86 (code : List UInt8) (auth : MemAuth) : Nat → X86State → X86State
  | 0, st => st
  | n + 1, st => runX86 code auth n (stepX86 code auth st)

def initAbiState (initRegs : TcbReg → BitVec 64) (initMem : Mem) : X86State :=
  { regs := initRegs, flags := { zf := false, cf := false }, mem := initMem,
    pc := 0, halted := false, faulted := false }

def execAbi (code : List UInt8) (auth : MemAuth) (fuel : Nat)
    (initRegs : TcbReg → BitVec 64) (initMem : Mem) : X86State :=
  runX86 code auth fuel (initAbiState initRegs initMem)

theorem runX86_add (code : List UInt8) (auth : MemAuth) (a b : Nat) (st : X86State) :
    runX86 code auth (a + b) st = runX86 code auth b (runX86 code auth a st) := by
  induction a generalizing st with
  | zero => simp [runX86]
  | succ k ih =>
      rw [Nat.succ_add]
      simp only [runX86]
      exact ih (stepX86 code auth st)

theorem stepX86_halted (code : List UInt8) (auth : MemAuth) (st : X86State)
    (h : st.halted = true) : stepX86 code auth st = st := by
  simp [stepX86, h]

theorem runX86_halted (code : List UInt8) (auth : MemAuth) (n : Nat) (st : X86State)
    (h : st.halted = true) : runX86 code auth n st = st := by
  induction n with
  | zero => rfl
  | succ k ih => simp [runX86, stepX86_halted code auth st h, ih]

/-- Bounded-step reachability predicate making variable-length branch composition effortless. -/
def Reaches (code : List UInt8) (auth : MemAuth) (s1 s2 : X86State) (maxSteps : Nat) : Prop :=
  ∃ n, n ≤ maxSteps ∧ runX86 code auth n s1 = s2

theorem Reaches.refl {code auth s} : Reaches code auth s s 0 :=
  ⟨0, Nat.le_refl 0, rfl⟩

theorem Reaches.step {code auth s1 s2} (h : stepX86 code auth s1 = s2) :
    Reaches code auth s1 s2 1 :=
  ⟨1, Nat.le_refl 1, by simp [runX86, h]⟩

theorem Reaches.trans {code auth s1 s2 s3 m1 m2}
    (h1 : Reaches code auth s1 s2 m1) (h2 : Reaches code auth s2 s3 m2) :
    Reaches code auth s1 s3 (m1 + m2) := by
  rcases h1 with ⟨n1, hn1, hr1⟩
  rcases h2 with ⟨n2, hn2, hr2⟩
  exact ⟨n1 + n2, Nat.add_le_add hn1 hn2, by rw [runX86_add, hr1, hr2]⟩

theorem Reaches.weaken {code auth s1 s2 m1 m2}
    (h : Reaches code auth s1 s2 m1) (hle : m1 ≤ m2) :
    Reaches code auth s1 s2 m2 := by
  rcases h with ⟨n, hn, hr⟩
  exact ⟨n, Nat.le_trans hn hle, hr⟩

theorem Reaches.to_run_halted {code auth s1 s2 maxSteps fuel}
    (h : Reaches code auth s1 s2 maxSteps) (hh : s2.halted = true) (hf : maxSteps ≤ fuel) :
    runX86 code auth fuel s1 = s2 := by
  rcases h with ⟨n, hn, hr⟩
  have hle : n ≤ fuel := Nat.le_trans hn hf
  have hsplit : fuel = n + (fuel - n) := (Nat.add_sub_of_le hle).symm
  rw [hsplit, runX86_add, hr, runX86_halted code auth (fuel - n) s2 hh]

theorem stepX86_at {code auth st ins nextPc}
    (hh : st.halted = false) (hf : st.faulted = false)
    (hdec : decodeX86At code st.pc = some (ins, nextPc)) :
    stepX86 code auth st = execInstr auth ins nextPc st := by
  simp [stepX86, hh, hf, hdec]

/-! ## 4. Memory Roundtrip, Disjointness & Authorization Helper Lemmas -/

def MemReadableRange (auth : MemAuth) (base : BitVec 64) (len : Nat) : Prop :=
  base.toNat + len < 2 ^ 64 ∧ ∀ i, i < len → auth.canRead (base + BitVec.ofNat 64 i) = true

def MemWritableRange (auth : MemAuth) (base : BitVec 64) (len : Nat) : Prop :=
  base.toNat + len < 2 ^ 64 ∧ ∀ i, i < len → auth.canWrite (base + BitVec.ofNat 64 i) = true

theorem canReadRange_of_subrange {auth base len off k}
    (h : MemReadableRange auth base len) (hle : off + k ≤ len) :
    canReadRange auth (base + BitVec.ofNat 64 off) k = true := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [canReadRange, Bool.and_eq_true]
      refine ⟨?_, ih (by omega)⟩
      have hadd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 m =
          base + BitVec.ofNat 64 (off + m) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hadd]
      exact h.2 (off + m) (by omega)

theorem canWriteRange_of_subrange {auth base len off k}
    (h : MemWritableRange auth base len) (hle : off + k ≤ len) :
    canWriteRange auth (base + BitVec.ofNat 64 off) k = true := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [canWriteRange, Bool.and_eq_true]
      refine ⟨?_, ih (by omega)⟩
      have hadd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 m =
          base + BitVec.ofNat 64 (off + m) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hadd]
      exact h.2 (off + m) (by omega)

theorem canReadRange_base {auth base len k}
    (h : MemReadableRange auth base len) (hle : k ≤ len) :
    canReadRange auth base k = true := by
  have := canReadRange_of_subrange (off := 0) (k := k) h (by omega)
  simpa using this

theorem canWriteRange_base {auth base len k}
    (h : MemWritableRange auth base len) (hle : k ≤ len) :
    canWriteRange auth base k = true := by
  have := canWriteRange_of_subrange (off := 0) (k := k) h (by omega)
  simpa using this

theorem writeByte_eq (mem : Mem) (addr : BitVec 64) (b : UInt8) :
    writeByte mem addr b addr = b := by
  simp [writeByte]

theorem writeByte_ne (mem : Mem) (a1 a2 : BitVec 64) (b : UInt8) (h : a1 ≠ a2) :
    writeByte mem a2 b a1 = mem a1 := by
  simp [writeByte, beq_false_of_ne h]

theorem add_small_ne {addr : BitVec 64} {i j : Nat} (hi : i < 16) (hj : j < 16) (hne : i ≠ j) :
    addr + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := by
  intro heq
  have h1 : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
    have := congrArg (fun x => x - addr) heq
    simpa using this
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  omega

theorem readU32_writeU32_same (mem : Mem) (addr : BitVec 64) (v : BitVec 32) :
    readU32 (writeU32 mem addr v) addr = v := by
  have h01 : addr ≠ addr + 1#64 := by simp
  have h02 : addr ≠ addr + 2#64 := by simp
  have h03 : addr ≠ addr + 3#64 := by simp
  have h12 : addr + 1#64 ≠ addr + 2#64 := add_small_ne (by omega) (by omega) (by omega)
  have h13 : addr + 1#64 ≠ addr + 3#64 := add_small_ne (by omega) (by omega) (by omega)
  have h23 : addr + 2#64 ≠ addr + 3#64 := add_small_ne (by omega) (by omega) (by omega)
  simp only [readU32, writeU32, writeByte_ne _ _ _ _ h03, writeByte_ne _ _ _ _ h02,
    writeByte_ne _ _ _ _ h01, writeByte_ne _ _ _ _ h13, writeByte_ne _ _ _ _ h12,
    writeByte_ne _ _ _ _ h23, writeByte_eq]
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.zeroExtend, BitVec.truncate,
    BitVec.getElem_setWidth]
  by_cases h1 : i < 8
  · have h16 : i < 16 := by omega
    have h24 : i < 24 := by omega
    simp [h1, h16, h24, BitVec.getLsbD_eq_getElem, hi]
  · by_cases h2 : i < 16
    · have h24 : i < 24 := by omega
      have hsub : i - 8 < 8 := by omega
      have hadd : 8 + (i - 8) = i := by omega
      simp [h1, h2, h24, hsub, hadd, BitVec.getLsbD_eq_getElem, hi]
    · by_cases h3 : i < 24
      · have hsub1 : ¬ (i - 8 < 8) := by omega
        have hsub2 : i - 16 < 8 := by omega
        have hadd : 16 + (i - 16) = i := by omega
        simp [h1, h2, h3, hsub1, hsub2, hadd, BitVec.getLsbD_eq_getElem, hi]
      · have hsub1 : ¬ (i - 8 < 8) := by omega
        have hsub2 : ¬ (i - 16 < 8) := by omega
        have hsub3 : i - 24 < 8 := by omega
        have hadd : 24 + (i - 24) = i := by omega
        simp [h1, h2, h3, hsub1, hsub2, hsub3, hadd, BitVec.getLsbD_eq_getElem, hi]

theorem writeU32_outside (mem : Mem) (addr a : BitVec 64) (v : BitVec 32)
    (h0 : a ≠ addr) (h1 : a ≠ addr + 1#64) (h2 : a ≠ addr + 2#64) (h3 : a ≠ addr + 3#64) :
    writeU32 mem addr v a = mem a := by
  simp [writeU32, writeByte_ne _ _ _ _ h3, writeByte_ne _ _ _ _ h2,
    writeByte_ne _ _ _ _ h1, writeByte_ne _ _ _ _ h0]

theorem readU32_writeU32_disjoint (mem : Mem) (a1 a2 : BitVec 64) (v : BitVec 32)
    (h : ∀ i < 4, ∀ j < 4, a1 + BitVec.ofNat 64 i ≠ a2 + BitVec.ofNat 64 j) :
    readU32 (writeU32 mem a2 v) a1 = readU32 mem a1 := by
  have hb : ∀ i < 4, writeU32 mem a2 v (a1 + BitVec.ofNat 64 i) = mem (a1 + BitVec.ofNat 64 i) := by
    intro i hi
    exact writeU32_outside mem a2 (a1 + BitVec.ofNat 64 i) v
      (by simpa using h i hi 0 (by omega))
      (h i hi 1 (by omega)) (h i hi 2 (by omega)) (h i hi 3 (by omega))
  simp only [readU32]
  have e0 : writeU32 mem a2 v a1 = mem a1 := by simpa using hb 0 (by omega)
  have e1 := hb 1 (by omega)
  have e2 := hb 2 (by omega)
  have e3 := hb 3 (by omega)
  rw [e0, e1, e2, e3]

theorem readU64_writeU64_same (mem : Mem) (addr : BitVec 64) (v : BitVec 64) :
    readU64 (writeU64 mem addr v) addr = v := by
  have hdisj : ∀ i < 4, ∀ j < 4, addr + BitVec.ofNat 64 i ≠ (addr + 4#64) + BitVec.ofNat 64 j := by
    intro i hi j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact add_small_ne (by omega) (by omega) (by omega)
  simp only [readU64, writeU64, readU32_writeU32_same, readU32_writeU32_disjoint _ _ _ _ hdisj]
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.zeroExtend, BitVec.truncate,
    BitVec.getElem_setWidth]
  by_cases h1 : i < 32
  · simp [h1, BitVec.getLsbD_eq_getElem, hi]
  · have hsub : i - 32 < 32 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [h1, hsub, hadd, BitVec.getLsbD_eq_getElem, hi]

theorem writeU64_outside (mem : Mem) (addr a : BitVec 64) (v : BitVec 64)
    (h : ∀ j < 8, a ≠ addr + BitVec.ofNat 64 j) :
    writeU64 mem addr v a = mem a := by
  simp only [writeU64]
  rw [writeU32_outside _ (addr + 4#64) a _
    (by simpa using h 4 (by omega))
    (by rw [BitVec.add_assoc]; exact h 5 (by omega))
    (by rw [BitVec.add_assoc]; exact h 6 (by omega))
    (by rw [BitVec.add_assoc]; exact h 7 (by omega))]
  exact writeU32_outside mem addr a _
    (by simpa using h 0 (by omega))
    (h 1 (by omega)) (h 2 (by omega)) (h 3 (by omega))

theorem readU64_writeU64_disjoint (mem : Mem) (a1 a2 v : BitVec 64)
    (h : ∀ i < 8, ∀ j < 8, a1 + BitVec.ofNat 64 i ≠ a2 + BitVec.ofNat 64 j) :
    readU64 (writeU64 mem a2 v) a1 = readU64 mem a1 := by
  have hb : ∀ i < 8, writeU64 mem a2 v (a1 + BitVec.ofNat 64 i) = mem (a1 + BitVec.ofNat 64 i) :=
    fun i hi => writeU64_outside mem a2 (a1 + BitVec.ofNat 64 i) v (fun j hj => h i hi j hj)
  have hlo : readU32 (writeU64 mem a2 v) a1 = readU32 mem a1 := by
    simp only [readU32]
    have e0 : writeU64 mem a2 v a1 = mem a1 := by simpa using hb 0 (by omega)
    rw [e0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
  have hhi : readU32 (writeU64 mem a2 v) (a1 + 4#64) = readU32 mem (a1 + 4#64) := by
    simp only [readU32]
    have e4 : writeU64 mem a2 v (a1 + 4#64) = mem (a1 + 4#64) := hb 4 (by omega)
    have e5 : writeU64 mem a2 v (a1 + 4#64 + 1#64) = mem (a1 + 4#64 + 1#64) := by
      rw [BitVec.add_assoc]; exact hb 5 (by omega)
    have e6 : writeU64 mem a2 v (a1 + 4#64 + 2#64) = mem (a1 + 4#64 + 2#64) := by
      rw [BitVec.add_assoc]; exact hb 6 (by omega)
    have e7 : writeU64 mem a2 v (a1 + 4#64 + 3#64) = mem (a1 + 4#64 + 3#64) := by
      rw [BitVec.add_assoc]; exact hb 7 (by omega)
    rw [e4, e5, e6, e7]
  simp only [readU64, hlo, hhi]

/-! ## 5. Portable Mathematical Spec for ELF64 Loader-View Auditor (`elf64AuditSpec`) -/

def ELF_MAGIC_U32  : BitVec 32 := 0x464c457f#32
def PT_LOAD_U32    : BitVec 32 := 1#32
def PT_DYNAMIC_U32 : BitVec 32 := 2#32
def PT_INTERP_U32  : BitVec 32 := 3#32
def PT_TLS_U32     : BitVec 32 := 7#32
def PT_GNU_STACK_U32 : BitVec 32 := 0x6474e551#32

def ERR_BAD_HEADER     : BitVec 64 := BitVec.signExtend 64 0xffffffff#32  -- -1
def ERR_WX_SEGMENT     : BitVec 64 := BitVec.signExtend 64 0xfffffffe#32  -- -2
def ERR_EXEC_STACK     : BitVec 64 := BitVec.signExtend 64 0xfffffffd#32  -- -3
def ERR_FORBIDDEN_PHDR : BitVec 64 := BitVec.signExtend 64 0xfffffffc#32  -- -4
def ERR_TRUNCATED_LOAD : BitVec 64 := BitVec.signExtend 64 0xfffffffb#32  -- -5
def ERR_EXEC_COUNT     : BitVec 64 := BitVec.signExtend 64 0xfffffffa#32  -- -6

inductive ElfAuditResult where
  | accept (execOff execFsz : BitVec 64)
  | reject (errCode : BitVec 64)
  deriving DecidableEq, Repr

@[simp] def ElfAuditResult.retCode : ElfAuditResult → BitVec 64
  | .accept _ _ => 0#64
  | .reject c   => c

/-- Pure mathematical ELF64 header validator (zero 64-bit wraparound!). -/
def elf64HeaderOk (mem : Mem) (elfPtr elfLen : BitVec 64) : Bool :=
  if elfLen.toNat < 64 then false
  else if readU32 mem elfPtr != ELF_MAGIC_U32 then false
  else if readU8 mem (elfPtr + 4#64) != 2 then false
  else if readU8 mem (elfPtr + 5#64) != 1 then false
  else if readU16 mem (elfPtr + 18#64) != 62#16 then false
  else if readU16 mem (elfPtr + 54#64) != 56#16 then false
  else
    let phnum := (readU16 mem (elfPtr + 56#64)).toNat
    if phnum == 0 || phnum > 16 then false
    else
      let phoff := readU64 mem (elfPtr + 32#64)
      if phoff == 0#64 then false
      else if phoff.toNat > elfLen.toNat then false
      else
        let rem := elfLen.toNat - phoff.toNat
        phnum * 56 ≤ rem

inductive PhdrStepResult where
  | ok  (execCount : Nat) (execOff execFsz : BitVec 64)
  | err (code : BitVec 64)
  deriving DecidableEq, Repr

/-- Pure mathematical audit of a single 56-byte `Elf64_Phdr` at `curPtr`. -/
def auditPhdrAt (mem : Mem) (elfLen curPtr : BitVec 64)
    (execCount : Nat) (execOff execFsz : BitVec 64) : PhdrStepResult :=
  let pType := readU32 mem curPtr
  if pType == PT_LOAD_U32 then
    let pFlags := readU32 mem (curPtr + 4#64)
    if (pFlags &&& 3#32) == 3#32 then .err ERR_WX_SEGMENT
    else
      let pFsz := readU64 mem (curPtr + 32#64)
      let pMsz := readU64 mem (curPtr + 40#64)
      if pFsz.toNat > pMsz.toNat then .err ERR_TRUNCATED_LOAD
      else
        let pOff := readU64 mem (curPtr + 8#64)
        if pOff.toNat > elfLen.toNat then .err ERR_TRUNCATED_LOAD
        else if pFsz.toNat > elfLen.toNat - pOff.toNat then .err ERR_TRUNCATED_LOAD
        else if (pFlags &&& 1#32) != 0#32 then
          .ok (execCount + 1) pOff pFsz
        else
          .ok execCount execOff execFsz
  else if pType == PT_GNU_STACK_U32 then
    let pFlags := readU32 mem (curPtr + 4#64)
    if (pFlags &&& 1#32) != 0#32 then .err ERR_EXEC_STACK
    else .ok execCount execOff execFsz
  else if pType == PT_DYNAMIC_U32 || pType == PT_INTERP_U32 || pType == PT_TLS_U32 then
    .err ERR_FORBIDDEN_PHDR
  else
    .ok execCount execOff execFsz

/-- Tail-recursive audit over `rem` consecutive 56-byte program headers starting at `curPtr`. -/
def auditPhdrsLoop (mem : Mem) (elfLen : BitVec 64) :
    Nat → BitVec 64 → Nat → BitVec 64 → BitVec 64 → PhdrStepResult
  | 0, _, execCount, execOff, execFsz => .ok execCount execOff execFsz
  | k + 1, curPtr, execCount, execOff, execFsz =>
      match auditPhdrAt mem elfLen curPtr execCount execOff execFsz with
      | .err c => .err c
      | .ok ec eo ef => auditPhdrsLoop mem elfLen k (curPtr + 56#64) ec eo ef

/-- Complete portable mathematical specification of `elf64_loader_audit`. -/
def elf64AuditSpec (mem : Mem) (elfPtr elfLen : BitVec 64) : ElfAuditResult :=
  if elf64HeaderOk mem elfPtr elfLen then
    let phnum := (readU16 mem (elfPtr + 56#64)).toNat
    let phoff := readU64 mem (elfPtr + 32#64)
    match auditPhdrsLoop mem elfLen phnum (elfPtr + phoff) 0 0#64 0#64 with
    | .err c => .reject c
    | .ok ec eo ef =>
        if ec == 1 then .accept eo ef else .reject ERR_EXEC_COUNT
  else
    .reject ERR_BAD_HEADER

/-! ## 6. Exact 355-Byte PIC x86_64 Machine Code for `elf64_loader_audit` -/

-- Split into 6 segments (max length 64) so `getByteAt` lookup depth stays <= 64
-- and `nanoda_bin` stays well under strict 8 MB stack!
def elfSeg0 : List UInt8 := [
  0x48, 0x83, 0xfe, 0x40, 0x0f, 0x82, 0x29, 0x01, 0x00, 0x00,
  0x8b, 0x07, 0x3d, 0x7f, 0x45, 0x4c, 0x46, 0x0f, 0x85, 0x1c, 0x01, 0x00, 0x00,
  0x0f, 0xb6, 0x47, 0x04, 0x83, 0xf8, 0x02, 0x0f, 0x85, 0x0f, 0x01, 0x00, 0x00,
  0x0f, 0xb6, 0x47, 0x05, 0x83, 0xf8, 0x01, 0x0f, 0x85, 0x02, 0x01, 0x00, 0x00,
  0x0f, 0xb7, 0x47, 0x12, 0x83, 0xf8, 0x3e, 0x0f, 0x85, 0xf5, 0x00, 0x00, 0x00
] -- 62 bytes: [0x00 .. 0x3e)

def elfSeg1 : List UInt8 := [
  0x0f, 0xb7, 0x47, 0x36, 0x83, 0xf8, 0x38, 0x0f, 0x85, 0xe8, 0x00, 0x00, 0x00,
  0x0f, 0xb7, 0x4f, 0x38, 0x48, 0x85, 0xc9, 0x0f, 0x84, 0xdb, 0x00, 0x00, 0x00,
  0x48, 0x83, 0xf9, 0x10, 0x0f, 0x87, 0xd1, 0x00, 0x00, 0x00,
  0x4c, 0x8b, 0x47, 0x20, 0x4d, 0x85, 0xc0, 0x0f, 0x84, 0xc4, 0x00, 0x00, 0x00,
  0x49, 0x39, 0xf0, 0x0f, 0x87, 0xbb, 0x00, 0x00, 0x00
] -- 58 bytes: [0x3e .. 0x78)

def elfSeg2 : List UInt8 := [
  0x48, 0x89, 0xf0, 0x4c, 0x29, 0xc0, 0x4c, 0x6b, 0xc9, 0x38,
  0x49, 0x39, 0xc1, 0x0f, 0x87, 0xa8, 0x00, 0x00, 0x00,
  0x49, 0x01, 0xf8, 0x45, 0x31, 0xd2, 0x31, 0xff, 0x45, 0x31, 0xdb,
  0x41, 0x8b, 0x00, 0x83, 0xf8, 0x01, 0x74, 0x31,
  0x3d, 0x51, 0xe5, 0x74, 0x64, 0x74, 0x1d,
  0x83, 0xf8, 0x02, 0x0f, 0x84, 0x9d, 0x00, 0x00, 0x00,
  0x83, 0xf8, 0x03, 0x0f, 0x84, 0x94, 0x00, 0x00, 0x00
] -- 63 bytes: [0x78 .. 0xb7)

def elfSeg3 : List UInt8 := [
  0x83, 0xf8, 0x07, 0x0f, 0x84, 0x8b, 0x00, 0x00, 0x00, 0xeb, 0x54,
  0x41, 0x8b, 0x40, 0x04, 0xa9, 0x01, 0x00, 0x00, 0x00, 0x75, 0x76, 0xeb, 0x47,
  0x41, 0x8b, 0x40, 0x04, 0x41, 0x89, 0xc1, 0x41, 0x83, 0xe1, 0x03,
  0x41, 0x83, 0xf9, 0x03, 0x74, 0x5b,
  0x4d, 0x8b, 0x48, 0x20, 0x4d, 0x3b, 0x48, 0x28, 0x77, 0x69,
  0x49, 0x8b, 0x40, 0x08, 0x48, 0x39, 0xf0, 0x77, 0x60
] -- 60 bytes: [0xb7 .. 0xf3)

def elfSeg4 : List UInt8 := [
  0x49, 0x89, 0xf1, 0x49, 0x29, 0xc1, 0x4d, 0x39, 0x48, 0x20, 0x77, 0x54,
  0x45, 0x8b, 0x48, 0x04, 0x41, 0xf7, 0xc1, 0x01, 0x00, 0x00, 0x00, 0x74, 0x0a,
  0x49, 0xff, 0xc2, 0x48, 0x89, 0xc7, 0x4d, 0x8b, 0x58, 0x20,
  0x49, 0x83, 0xc0, 0x38, 0x48, 0xff, 0xc9, 0x0f, 0x85, 0x73, 0xff, 0xff, 0xff,
  0x49, 0x83, 0xfa, 0x01, 0x75, 0x32, 0x48, 0x89, 0x3a, 0x4c, 0x89, 0x5a, 0x08,
  0x31, 0xc0, 0xc3
] -- 64 bytes: [0xf3 .. 0x133)

def elfSeg5 : List UInt8 := [
  0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3,
  0x48, 0xc7, 0xc0, 0xfe, 0xff, 0xff, 0xff, 0xc3,
  0x48, 0xc7, 0xc0, 0xfd, 0xff, 0xff, 0xff, 0xc3,
  0x48, 0xc7, 0xc0, 0xfc, 0xff, 0xff, 0xff, 0xc3,
  0x48, 0xc7, 0xc0, 0xfb, 0xff, 0xff, 0xff, 0xc3,
  0x48, 0xc7, 0xc0, 0xfa, 0xff, 0xff, 0xff, 0xc3
] -- 48 bytes: [0x133 .. 0x163)

/-- Exact 355-byte standalone PIC x86_64 machine code for `elf64_loader_audit`. -/
def elf64LoaderAuditBytes : List UInt8 :=
  elfSeg0 ++ (elfSeg1 ++ (elfSeg2 ++ (elfSeg3 ++ (elfSeg4 ++ elfSeg5))))

private theorem elfSeg0_len : elfSeg0.length = 62 := rfl
private theorem elfSeg1_len : elfSeg1.length = 58 := rfl
private theorem elfSeg2_len : elfSeg2.length = 63 := rfl
private theorem elfSeg3_len : elfSeg3.length = 60 := rfl
private theorem elfSeg4_len : elfSeg4.length = 64 := rfl
private theorem elfSeg5_len : elfSeg5.length = 48 := rfl

theorem elf64LoaderAuditBytes_length : elf64LoaderAuditBytes.length = 355 := by
  simp only [elf64LoaderAuditBytes, List.length_append,
    elfSeg0_len, elfSeg1_len, elfSeg2_len, elfSeg3_len, elfSeg4_len, elfSeg5_len]

private def elfByte (i : Nat) : Option UInt8 :=
  if i < 62 then elfSeg0[i]?
  else if i < 120 then elfSeg1[i - 62]?
  else if i < 183 then elfSeg2[i - 120]?
  else if i < 243 then elfSeg3[i - 183]?
  else if i < 307 then elfSeg4[i - 243]?
  else elfSeg5[i - 307]?

private theorem elfByte_eq : (fun i => elf64LoaderAuditBytes[i]?) = elfByte := by
  funext i
  simp only [elf64LoaderAuditBytes, elfByte]
  by_cases h0 : i < 62
  · simp only [h0, ↓reduceIte]
    exact List.getElem?_append_left (by rw [elfSeg0_len]; exact h0)
  · simp only [h0, ↓reduceIte]
    rw [List.getElem?_append_right (by rw [elfSeg0_len]; omega), elfSeg0_len]
    by_cases h1 : i < 120
    · simp only [h1, ↓reduceIte]
      exact List.getElem?_append_left (by rw [elfSeg1_len]; omega)
    · simp only [h1, ↓reduceIte]
      rw [List.getElem?_append_right (by rw [elfSeg1_len]; omega), elfSeg1_len,
          show i - 62 - 58 = i - 120 by omega]
      by_cases h2 : i < 183
      · simp only [h2, ↓reduceIte]
        exact List.getElem?_append_left (by rw [elfSeg2_len]; omega)
      · simp only [h2, ↓reduceIte]
        rw [List.getElem?_append_right (by rw [elfSeg2_len]; omega), elfSeg2_len,
            show i - 120 - 63 = i - 183 by omega]
        by_cases h3 : i < 243
        · simp only [h3, ↓reduceIte]
          exact List.getElem?_append_left (by rw [elfSeg3_len]; omega)
        · simp only [h3, ↓reduceIte]
          rw [List.getElem?_append_right (by rw [elfSeg3_len]; omega), elfSeg3_len,
              show i - 183 - 60 = i - 243 by omega]
          by_cases h4 : i < 307
          · simp only [h4, ↓reduceIte]
            exact List.getElem?_append_left (by rw [elfSeg4_len]; omega)
          · simp only [h4, ↓reduceIte]
            rw [List.getElem?_append_right (by rw [elfSeg4_len]; omega), elfSeg4_len,
                show i - 243 - 64 = i - 307 by omega]

private theorem decode_elf_at_eq (pc : Nat) :
    decodeX86At elf64LoaderAuditBytes pc = decodeX86From elfByte pc := by
  unfold decodeX86At
  rw [elfByte_eq]

-- Factored per-PC decode lemmas (all <= 64-element list depth -> tiny nanoda_bin stack!)
private theorem dElf_000 : decodeX86At elf64LoaderAuditBytes 0x000 = some (.cmp64RI8 .rsi 0x40#8, 0x004) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_004 : decodeX86At elf64LoaderAuditBytes 0x004 = some (.jcc .b 0x133, 0x00a) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_00a : decodeX86At elf64LoaderAuditBytes 0x00a = some (.mov32Mem .rax .rdi 0, 0x00c) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_00c : decodeX86At elf64LoaderAuditBytes 0x00c = some (.cmp32RI32 .rax 0x464c457f#32, 0x011) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_011 : decodeX86At elf64LoaderAuditBytes 0x011 = some (.jcc .ne 0x133, 0x017) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_017 : decodeX86At elf64LoaderAuditBytes 0x017 = some (.movzblMem .rax .rdi 4, 0x01b) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_01b : decodeX86At elf64LoaderAuditBytes 0x01b = some (.cmp32RI8 .rax 0x02#8, 0x01e) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_01e : decodeX86At elf64LoaderAuditBytes 0x01e = some (.jcc .ne 0x133, 0x024) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_024 : decodeX86At elf64LoaderAuditBytes 0x024 = some (.movzblMem .rax .rdi 5, 0x028) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_028 : decodeX86At elf64LoaderAuditBytes 0x028 = some (.cmp32RI8 .rax 0x01#8, 0x02b) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_02b : decodeX86At elf64LoaderAuditBytes 0x02b = some (.jcc .ne 0x133, 0x031) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_031 : decodeX86At elf64LoaderAuditBytes 0x031 = some (.movzwlMem .rax .rdi 18, 0x035) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_035 : decodeX86At elf64LoaderAuditBytes 0x035 = some (.cmp32RI8 .rax 0x3e#8, 0x038) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_038 : decodeX86At elf64LoaderAuditBytes 0x038 = some (.jcc .ne 0x133, 0x03e) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_03e : decodeX86At elf64LoaderAuditBytes 0x03e = some (.movzwlMem .rax .rdi 54, 0x042) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_042 : decodeX86At elf64LoaderAuditBytes 0x042 = some (.cmp32RI8 .rax 0x38#8, 0x045) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_045 : decodeX86At elf64LoaderAuditBytes 0x045 = some (.jcc .ne 0x133, 0x04b) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_04b : decodeX86At elf64LoaderAuditBytes 0x04b = some (.movzwlMem .rcx .rdi 56, 0x04f) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_04f : decodeX86At elf64LoaderAuditBytes 0x04f = some (.test64RR .rcx .rcx, 0x052) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_052 : decodeX86At elf64LoaderAuditBytes 0x052 = some (.jcc .e 0x133, 0x058) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_058 : decodeX86At elf64LoaderAuditBytes 0x058 = some (.cmp64RI8 .rcx 0x10#8, 0x05c) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_05c : decodeX86At elf64LoaderAuditBytes 0x05c = some (.jcc .a 0x133, 0x062) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_062 : decodeX86At elf64LoaderAuditBytes 0x062 = some (.mov64Mem .r8 .rdi 32, 0x066) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_066 : decodeX86At elf64LoaderAuditBytes 0x066 = some (.test64RR .r8 .r8, 0x069) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_069 : decodeX86At elf64LoaderAuditBytes 0x069 = some (.jcc .e 0x133, 0x06f) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_06f : decodeX86At elf64LoaderAuditBytes 0x06f = some (.cmp64RR .r8 .rsi, 0x072) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_072 : decodeX86At elf64LoaderAuditBytes 0x072 = some (.jcc .a 0x133, 0x078) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_078 : decodeX86At elf64LoaderAuditBytes 0x078 = some (.mov64RR .rax .rsi, 0x07b) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_07b : decodeX86At elf64LoaderAuditBytes 0x07b = some (.sub64RR .rax .r8, 0x07e) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_07e : decodeX86At elf64LoaderAuditBytes 0x07e = some (.imul64RRI8 .r9 .rcx 0x38#8, 0x082) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_082 : decodeX86At elf64LoaderAuditBytes 0x082 = some (.cmp64RR .r9 .rax, 0x085) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_085 : decodeX86At elf64LoaderAuditBytes 0x085 = some (.jcc .a 0x133, 0x08b) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_08b : decodeX86At elf64LoaderAuditBytes 0x08b = some (.add64RR .r8 .rdi, 0x08e) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_08e : decodeX86At elf64LoaderAuditBytes 0x08e = some (.xor32RR .r10 .r10, 0x091) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_091 : decodeX86At elf64LoaderAuditBytes 0x091 = some (.xor32RR .rdi .rdi, 0x093) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_093 : decodeX86At elf64LoaderAuditBytes 0x093 = some (.xor32RR .r11 .r11, 0x096) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_096 : decodeX86At elf64LoaderAuditBytes 0x096 = some (.mov32Mem .rax .r8 0, 0x099) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_099 : decodeX86At elf64LoaderAuditBytes 0x099 = some (.cmp32RI8 .rax 0x01#8, 0x09c) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_09c : decodeX86At elf64LoaderAuditBytes 0x09c = some (.jcc .e 0x0cf, 0x09e) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_09e : decodeX86At elf64LoaderAuditBytes 0x09e = some (.cmp32RI32 .rax 0x6474e551#32, 0x0a3) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0a3 : decodeX86At elf64LoaderAuditBytes 0x0a3 = some (.jcc .e 0x0c2, 0x0a5) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0a5 : decodeX86At elf64LoaderAuditBytes 0x0a5 = some (.cmp32RI8 .rax 0x02#8, 0x0a8) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0a8 : decodeX86At elf64LoaderAuditBytes 0x0a8 = some (.jcc .e 0x14b, 0x0ae) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0ae : decodeX86At elf64LoaderAuditBytes 0x0ae = some (.cmp32RI8 .rax 0x03#8, 0x0b1) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0b1 : decodeX86At elf64LoaderAuditBytes 0x0b1 = some (.jcc .e 0x14b, 0x0b7) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0b7 : decodeX86At elf64LoaderAuditBytes 0x0b7 = some (.cmp32RI8 .rax 0x07#8, 0x0ba) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0ba : decodeX86At elf64LoaderAuditBytes 0x0ba = some (.jcc .e 0x14b, 0x0c0) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0c0 : decodeX86At elf64LoaderAuditBytes 0x0c0 = some (.jmp 0x116, 0x0c2) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0c2 : decodeX86At elf64LoaderAuditBytes 0x0c2 = some (.mov32Mem .rax .r8 4, 0x0c6) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0c6 : decodeX86At elf64LoaderAuditBytes 0x0c6 = some (.test32RI32 .rax 0x00000001#32, 0x0cb) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0cb : decodeX86At elf64LoaderAuditBytes 0x0cb = some (.jcc .ne 0x143, 0x0cd) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0cd : decodeX86At elf64LoaderAuditBytes 0x0cd = some (.jmp 0x116, 0x0cf) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0cf : decodeX86At elf64LoaderAuditBytes 0x0cf = some (.mov32Mem .rax .r8 4, 0x0d3) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0d3 : decodeX86At elf64LoaderAuditBytes 0x0d3 = some (.mov32RR .r9 .rax, 0x0d6) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0d6 : decodeX86At elf64LoaderAuditBytes 0x0d6 = some (.and32RI8 .r9 0x03#8, 0x0da) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0da : decodeX86At elf64LoaderAuditBytes 0x0da = some (.cmp32RI8 .r9 0x03#8, 0x0de) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0de : decodeX86At elf64LoaderAuditBytes 0x0de = some (.jcc .e 0x13b, 0x0e0) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0e0 : decodeX86At elf64LoaderAuditBytes 0x0e0 = some (.mov64Mem .r9 .r8 32, 0x0e4) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0e4 : decodeX86At elf64LoaderAuditBytes 0x0e4 = some (.cmp64RegMem .r9 .r8 40, 0x0e8) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0e8 : decodeX86At elf64LoaderAuditBytes 0x0e8 = some (.jcc .a 0x153, 0x0ea) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0ea : decodeX86At elf64LoaderAuditBytes 0x0ea = some (.mov64Mem .rax .r8 8, 0x0ee) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0ee : decodeX86At elf64LoaderAuditBytes 0x0ee = some (.cmp64RR .rax .rsi, 0x0f1) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0f1 : decodeX86At elf64LoaderAuditBytes 0x0f1 = some (.jcc .a 0x153, 0x0f3) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0f3 : decodeX86At elf64LoaderAuditBytes 0x0f3 = some (.mov64RR .r9 .rsi, 0x0f6) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0f6 : decodeX86At elf64LoaderAuditBytes 0x0f6 = some (.sub64RR .r9 .rax, 0x0f9) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0f9 : decodeX86At elf64LoaderAuditBytes 0x0f9 = some (.cmp64MemReg .r8 .r9 32, 0x0fd) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0fd : decodeX86At elf64LoaderAuditBytes 0x0fd = some (.jcc .a 0x153, 0x0ff) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_0ff : decodeX86At elf64LoaderAuditBytes 0x0ff = some (.mov32Mem .r9 .r8 4, 0x103) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_103 : decodeX86At elf64LoaderAuditBytes 0x103 = some (.test32RI32 .r9 0x00000001#32, 0x10a) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_10a : decodeX86At elf64LoaderAuditBytes 0x10a = some (.jcc .e 0x116, 0x10c) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_10c : decodeX86At elf64LoaderAuditBytes 0x10c = some (.inc64R .r10, 0x10f) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_10f : decodeX86At elf64LoaderAuditBytes 0x10f = some (.mov64RR .rdi .rax, 0x112) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_112 : decodeX86At elf64LoaderAuditBytes 0x112 = some (.mov64Mem .r11 .r8 32, 0x116) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_116 : decodeX86At elf64LoaderAuditBytes 0x116 = some (.add64RI8 .r8 0x38#8, 0x11a) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_11a : decodeX86At elf64LoaderAuditBytes 0x11a = some (.dec64R .rcx, 0x11d) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_11d : decodeX86At elf64LoaderAuditBytes 0x11d = some (.jcc .ne 0x096, 0x123) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_123 : decodeX86At elf64LoaderAuditBytes 0x123 = some (.cmp64RI8 .r10 0x01#8, 0x127) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_127 : decodeX86At elf64LoaderAuditBytes 0x127 = some (.jcc .ne 0x15b, 0x129) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_129 : decodeX86At elf64LoaderAuditBytes 0x129 = some (.mov64Store .rdx .rdi 0, 0x12c) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_12c : decodeX86At elf64LoaderAuditBytes 0x12c = some (.mov64Store .rdx .r11 8, 0x130) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_130 : decodeX86At elf64LoaderAuditBytes 0x130 = some (.xor32RR .rax .rax, 0x132) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_132 : decodeX86At elf64LoaderAuditBytes 0x132 = some (.ret, 0x133) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_133 : decodeX86At elf64LoaderAuditBytes 0x133 = some (.mov64Imm32 .rax 0xffffffff#32, 0x13a) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_13a : decodeX86At elf64LoaderAuditBytes 0x13a = some (.ret, 0x13b) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_13b : decodeX86At elf64LoaderAuditBytes 0x13b = some (.mov64Imm32 .rax 0xfffffffe#32, 0x142) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_142 : decodeX86At elf64LoaderAuditBytes 0x142 = some (.ret, 0x143) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_143 : decodeX86At elf64LoaderAuditBytes 0x143 = some (.mov64Imm32 .rax 0xfffffffd#32, 0x14a) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_14a : decodeX86At elf64LoaderAuditBytes 0x14a = some (.ret, 0x14b) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_14b : decodeX86At elf64LoaderAuditBytes 0x14b = some (.mov64Imm32 .rax 0xfffffffc#32, 0x152) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_152 : decodeX86At elf64LoaderAuditBytes 0x152 = some (.ret, 0x153) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_153 : decodeX86At elf64LoaderAuditBytes 0x153 = some (.mov64Imm32 .rax 0xfffffffb#32, 0x15a) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_15a : decodeX86At elf64LoaderAuditBytes 0x15a = some (.ret, 0x15b) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_15b : decodeX86At elf64LoaderAuditBytes 0x15b = some (.mov64Imm32 .rax 0xfffffffa#32, 0x162) := by rw [decode_elf_at_eq]; rfl
private theorem dElf_162 : decodeX86At elf64LoaderAuditBytes 0x162 = some (.ret, 0x163) := by rw [decode_elf_at_eq]; rfl

/-! ## 7. Factored Block-Stepping & Soundness Proofs for `elf64LoaderAuditBytes` -/

private theorem bv_ugt_iff {n} (a b : BitVec n) :
    ((!BitVec.ult a b) && (!(a == b))) = decide (a.toNat > b.toNat) := by
  cases h : decide (a.toNat > b.toNat)
  · simp only [decide_eq_false_iff_not] at h
    by_cases heq : a = b
    · subst heq; simp [BitVec.ult]
    · have hlt : a.toNat < b.toNat := by
        have hne : a.toNat ≠ b.toNat := fun hnat => heq (BitVec.eq_of_toNat_eq hnat)
        omega
      simp [BitVec.ult, hlt]
  · simp only [decide_eq_true_eq] at h
    have hnl : ¬ (a.toNat < b.toNat) := by omega
    have hne : a ≠ b := fun heq => by subst heq; omega
    simp [BitVec.ult, hnl, beq_false_of_ne hne]

private theorem lo32_zeroExtend64_u32 (v : BitVec 32) :
    lo32 (BitVec.zeroExtend 64 v) = v := by
  ext i hi; simp [lo32]

private theorem lo32_zeroExtend64_u16 (v : BitVec 16) :
    lo32 (BitVec.zeroExtend 64 v) = BitVec.zeroExtend 32 v := by
  ext i hi
  simp [lo32, BitVec.zeroExtend, BitVec.truncate]

private theorem lo32_zeroExtend64_u8 (v : BitVec 8) :
    lo32 (BitVec.zeroExtend 64 v) = BitVec.zeroExtend 32 v := by
  ext i hi
  simp [lo32, BitVec.zeroExtend, BitVec.truncate]

private theorem u8_zext32_eq_iff (b : UInt8) (k : UInt8) :
    (BitVec.zeroExtend 32 b.toBitVec == BitVec.zeroExtend 32 k.toBitVec) = (b == k) := by
  cases h : (b == k)
  · simp only [beq_eq_false_iff_ne] at h
    apply beq_false_of_ne
    intro heq
    apply h
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (show b.toBitVec.toNat < 2^32 by omega),
      Nat.mod_eq_of_lt (show k.toBitVec.toNat < 2^32 by omega)] at hnat
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)
  · simp only [beq_iff_eq] at h; subst h; simp

private theorem u16_zext32_eq_iff (x : BitVec 16) (k : BitVec 16) :
    (BitVec.zeroExtend 32 x == BitVec.zeroExtend 32 k) = (x == k) := by
  cases h : (x == k)
  · simp only [beq_eq_false_iff_ne] at h
    apply beq_false_of_ne
    intro heq
    apply h
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (show x.toNat < 2^32 by omega),
      Nat.mod_eq_of_lt (show k.toNat < 2^32 by omega)] at hnat
    exact BitVec.eq_of_toNat_eq hnat
  · simp only [beq_iff_eq] at h; subst h; simp

/-- ABI preservation predicate: callee-saved GPRs + `rsp` unchanged. -/
def AbiPreserved (initRegs postRegs : TcbReg → BitVec 64) : Prop :=
  (∀ r, isCalleeSaved r = true → postRegs r = initRegs r) ∧
  postRegs .rsp = initRegs .rsp

private theorem abiPreserved_setReg {initRegs regs r v}
    (h : AbiPreserved initRegs regs) (hnc : isCalleeSaved r = false) (hnrsp : r ≠ .rsp) :
    AbiPreserved initRegs (setReg regs r v) := by
  refine ⟨fun r' hr' => ?_, ?_⟩
  · have hne : r' ≠ r := by intro heq; subst heq; rw [hnc] at hr'; cases hr'
    simp [setReg, hne, h.1 r' hr']
  · simp [setReg, Ne.symm hnrsp, h.2]

private theorem abiPreserved_setReg32 {initRegs regs r v}
    (h : AbiPreserved initRegs regs) (hnc : isCalleeSaved r = false) (hnrsp : r ≠ .rsp) :
    AbiPreserved initRegs (setReg32 regs r v) :=
  abiPreserved_setReg h hnc hnrsp

-- Error-exit epilogue helpers (2 steps each)
private theorem elf_err_exit_1 {auth st} (hh : st.halted = false) (hf : st.faulted = false) (hpc : st.pc = 0x133) :
    Reaches elf64LoaderAuditBytes auth st
      { st with regs := setReg st.regs .rax ERR_BAD_HEADER, pc := 0x13a, halted := true } 2 :=
  Reaches.trans (Reaches.step (stepX86_at hh hf (by rw [hpc]; exact dElf_133)))
    (Reaches.step (stepX86_at (by simp [execInstr, hh]) (by simp [execInstr, hf]) dElf_13a))

private theorem elf_err_exit_2 {auth st} (hh : st.halted = false) (hf : st.faulted = false) (hpc : st.pc = 0x13b) :
    Reaches elf64LoaderAuditBytes auth st
      { st with regs := setReg st.regs .rax ERR_WX_SEGMENT, pc := 0x142, halted := true } 2 :=
  Reaches.trans (Reaches.step (stepX86_at hh hf (by rw [hpc]; exact dElf_13b)))
    (Reaches.step (stepX86_at (by simp [execInstr, hh]) (by simp [execInstr, hf]) dElf_142))

private theorem elf_err_exit_3 {auth st} (hh : st.halted = false) (hf : st.faulted = false) (hpc : st.pc = 0x143) :
    Reaches elf64LoaderAuditBytes auth st
      { st with regs := setReg st.regs .rax ERR_EXEC_STACK, pc := 0x14a, halted := true } 2 :=
  Reaches.trans (Reaches.step (stepX86_at hh hf (by rw [hpc]; exact dElf_143)))
    (Reaches.step (stepX86_at (by simp [execInstr, hh]) (by simp [execInstr, hf]) dElf_14a))

private theorem elf_err_exit_4 {auth st} (hh : st.halted = false) (hf : st.faulted = false) (hpc : st.pc = 0x14b) :
    Reaches elf64LoaderAuditBytes auth st
      { st with regs := setReg st.regs .rax ERR_FORBIDDEN_PHDR, pc := 0x152, halted := true } 2 :=
  Reaches.trans (Reaches.step (stepX86_at hh hf (by rw [hpc]; exact dElf_14b)))
    (Reaches.step (stepX86_at (by simp [execInstr, hh]) (by simp [execInstr, hf]) dElf_152))

private theorem elf_err_exit_5 {auth st} (hh : st.halted = false) (hf : st.faulted = false) (hpc : st.pc = 0x153) :
    Reaches elf64LoaderAuditBytes auth st
      { st with regs := setReg st.regs .rax ERR_TRUNCATED_LOAD, pc := 0x15a, halted := true } 2 :=
  Reaches.trans (Reaches.step (stepX86_at hh hf (by rw [hpc]; exact dElf_153)))
    (Reaches.step (stepX86_at (by simp [execInstr, hh]) (by simp [execInstr, hf]) dElf_15a))

private theorem elf_err_exit_6 {auth st} (hh : st.halted = false) (hf : st.faulted = false) (hpc : st.pc = 0x15b) :
    Reaches elf64LoaderAuditBytes auth st
      { st with regs := setReg st.regs .rax ERR_EXEC_COUNT, pc := 0x162, halted := true } 2 :=
  Reaches.trans (Reaches.step (stepX86_at hh hf (by rw [hpc]; exact dElf_15b)))
    (Reaches.step (stepX86_at (by simp [execInstr, hh]) (by simp [execInstr, hf]) dElf_162))

/-- Loop-entry / loop-invariant state bundle for `elf64LoaderAuditBytes` at `pc = 0x096`. -/
structure ElfLoopState (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (elfLen outPtr curPtr : BitVec 64) (rem execCount : Nat)
    (execOff execFsz : BitVec 64) (st : X86State) : Prop where
  halted_eq  : st.halted = false
  faulted_eq : st.faulted = false
  pc_eq      : st.pc = 0x096
  mem_eq     : st.mem = initMem
  abi_ok     : AbiPreserved initRegs st.regs
  rsi_eq     : st.regs .rsi = elfLen
  rdx_eq     : st.regs .rdx = outPtr
  r8_eq      : st.regs .r8 = curPtr
  rcx_eq     : st.regs .rcx = BitVec.ofNat 64 rem
  r10_eq     : st.regs .r10 = BitVec.ofNat 64 execCount
  rdi_eq     : st.regs .rdi = execOff
  r11_eq     : st.regs .r11 = execFsz

/-- Loop-exit state bundle at `pc = 0x123`. -/
structure ElfExitState (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (outPtr : BitVec 64) (execCount : Nat) (execOff execFsz : BitVec 64) (st : X86State) : Prop where
  halted_eq  : st.halted = false
  faulted_eq : st.faulted = false
  pc_eq      : st.pc = 0x123
  mem_eq     : st.mem = initMem
  abi_ok     : AbiPreserved initRegs st.regs
  rdx_eq     : st.regs .rdx = outPtr
  r10_eq     : st.regs .r10 = BitVec.ofNat 64 execCount
  rdi_eq     : st.regs .rdi = execOff
  r11_eq     : st.regs .r11 = execFsz

/-- Halted rejection state bundle: exact error code, zero memory writes, ABI preserved. -/
structure ElfHaltedReject (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (errCode : BitVec 64) (st : X86State) : Prop where
  halted_eq  : st.halted = true
  faulted_eq : st.faulted = false
  rax_eq     : st.regs .rax = errCode
  mem_eq     : st.mem = initMem
  abi_ok     : AbiPreserved initRegs st.regs

-- Helper: step from `.Lnext` (`pc = 0x116`) to either `0x096` (if `k > 0`) or `0x123` (if `k = 0`)
private theorem elf_lnext_step {auth initRegs initMem elfLen outPtr curPtr execOff execFsz st}
    {k execCount : Nat} (hkBound : k + 1 ≤ 16)
    (hh : st.halted = false) (hf : st.faulted = false) (hpc : st.pc = 0x116)
    (hmem : st.mem = initMem) (habi : AbiPreserved initRegs st.regs)
    (hrsi : st.regs .rsi = elfLen) (hrdx : st.regs .rdx = outPtr)
    (hr8 : st.regs .r8 = curPtr) (hrcx : st.regs .rcx = BitVec.ofNat 64 (k + 1))
    (hr10 : st.regs .r10 = BitVec.ofNat 64 execCount)
    (hrdi : st.regs .rdi = execOff) (hr11 : st.regs .r11 = execFsz) :
    match k with
    | 0 => ∃ s', Reaches elf64LoaderAuditBytes auth st s' 3 ∧
        ElfExitState initRegs initMem outPtr execCount execOff execFsz s'
    | m + 1 => ∃ s', Reaches elf64LoaderAuditBytes auth st s' 3 ∧
        ElfLoopState initRegs initMem elfLen outPtr (curPtr + 56#64) (m + 1) execCount execOff execFsz s' := by
  have hs1 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hh hf (by rw [hpc]; exact dElf_116)
  let s1 := execInstr auth (.add64RI8 .r8 0x38#8) 0x11a st
  have hs2 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s1)
    (by simp [s1, execInstr, hh]) (by simp [s1, execInstr, hf]) dElf_11a
  let s2 := execInstr auth (.dec64R .rcx) 0x11d s1
  have hs3 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s2)
    (by simp [s2, s1, execInstr, hh]) (by simp [s2, s1, execInstr, hf]) dElf_11d
  let s3 := execInstr auth (.jcc .ne 0x096) 0x123 s2
  have hreach : Reaches elf64LoaderAuditBytes auth st s3 3 :=
    Reaches.trans (Reaches.step hs1) (Reaches.trans (Reaches.step hs2) (Reaches.step hs3))
  have hsub : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have habi3 : AbiPreserved initRegs s3.regs := by
    simpa [s3, s2, s1, execInstr] using
      abiPreserved_setReg (abiPreserved_setReg habi (r := .r8) rfl (by decide)) (r := .rcx) rfl (by decide)
  cases k with
  | zero =>
      refine ⟨s3, hreach, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, habi3, ?_, ?_, ?_, ?_⟩
      · simp [s3, s2, s1, execInstr, hh]
      · simp [s3, s2, s1, execInstr, hf]
      · simp [s3, s2, s1, execInstr, hrcx, hsub]
      · simp [s3, s2, s1, execInstr, hmem]
      · simp [s3, s2, s1, execInstr, setReg, hrdx]
      · simp [s3, s2, s1, execInstr, setReg, hr10]
      · simp [s3, s2, s1, execInstr, setReg, hrdi]
      · simp [s3, s2, s1, execInstr, setReg, hr11]
  | succ m =>
      have hne0 : (BitVec.ofNat 64 (m + 1) == 0#64) = false := by
        apply beq_false_of_ne
        intro heq
        have hnat := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at hnat
        omega
      refine ⟨s3, hreach, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, habi3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [s3, s2, s1, execInstr, hh]
      · simp [s3, s2, s1, execInstr, hf]
      · simp [s3, s2, s1, execInstr, hrcx, hsub, hne0]
      · simp [s3, s2, s1, execInstr, hmem]
      · simp [s3, s2, s1, execInstr, setReg, hrsi]
      · simp [s3, s2, s1, execInstr, setReg, hrdx]
      · simp [s3, s2, s1, execInstr, setReg, hr8]
      · simp [s3, s2, s1, execInstr, setReg, hrcx, hsub]
      · simp [s3, s2, s1, execInstr, setReg, hr10]
      · simp [s3, s2, s1, execInstr, setReg, hrdi]
      · simp [s3, s2, s1, execInstr, setReg, hr11]

-- Helper: PT_LOAD body starting at `pc = 0x0cf`
private theorem elf_pt_load_step {auth initRegs initMem elfLen outPtr curPtr execOff execFsz st}
    {k execCount : Nat} (hkBound : k + 1 ≤ 16) (hecBound : execCount ≤ 16)
    (hphdr : MemReadableRange auth curPtr 56)
    (hh : st.halted = false) (hf : st.faulted = false) (hpc : st.pc = 0x0cf)
    (hmem : st.mem = initMem) (habi : AbiPreserved initRegs st.regs)
    (hrsi : st.regs .rsi = elfLen) (hrdx : st.regs .rdx = outPtr)
    (hr8 : st.regs .r8 = curPtr) (hrcx : st.regs .rcx = BitVec.ofNat 64 (k + 1))
    (hr10 : st.regs .r10 = BitVec.ofNat 64 execCount)
    (hrdi : st.regs .rdi = execOff) (hr11 : st.regs .r11 = execFsz)
    (htype : readU32 initMem curPtr = PT_LOAD_U32) :
    match auditPhdrAt initMem elfLen curPtr execCount execOff execFsz with
    | .err c => ∃ s', Reaches elf64LoaderAuditBytes auth st s' 22 ∧
        ElfHaltedReject initRegs initMem c s'
    | .ok ec eo ef =>
        match k with
        | 0 => ∃ s', Reaches elf64LoaderAuditBytes auth st s' 24 ∧
            ElfExitState initRegs initMem outPtr ec eo ef s'
        | m + 1 => ∃ s', Reaches elf64LoaderAuditBytes auth st s' 24 ∧
            ElfLoopState initRegs initMem elfLen outPtr (curPtr + 56#64) (m + 1) ec eo ef s' := by
  have hr4  : canReadRange auth (curPtr + 4#64) 4 = true := canReadRange_of_subrange hphdr (by omega)
  have hr8r : canReadRange auth (curPtr + 8#64) 8 = true := canReadRange_of_subrange hphdr (by omega)
  have hr32 : canReadRange auth (curPtr + 32#64) 8 = true := canReadRange_of_subrange hphdr (by omega)
  have hr40 : canReadRange auth (curPtr + 40#64) 8 = true := canReadRange_of_subrange hphdr (by omega)
  -- Step 1..5: load p_flags, mask & 3, cmp 3, je 0x13b
  have hs1 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hh hf (by rw [hpc]; exact dElf_0cf)
  let s1 := execInstr auth (.mov32Mem .rax .r8 4) 0x0d3 st
  have hs1_ok : s1.halted = false ∧ s1.faulted = false ∧ s1.pc = 0x0d3 := by
    simp [s1, execInstr, hr8, hr4, hh, hf]
  have hs2 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs1_ok.1 hs1_ok.2.1 (by rw [hs1_ok.2.2]; exact dElf_0d3)
  let s2 := execInstr auth (.mov32RR .r9 .rax) 0x0d6 s1
  have hs3 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s2)
    (by simp [s2, execInstr, hs1_ok.1]) (by simp [s2, execInstr, hs1_ok.2.1]) dElf_0d6
  let s3 := execInstr auth (.and32RI8 .r9 0x03#8) 0x0da s2
  have hs4 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s3)
    (by simp [s3, s2, execInstr, hs1_ok.1]) (by simp [s3, s2, execInstr, hs1_ok.2.1]) dElf_0da
  let s4 := execInstr auth (.cmp32RI8 .r9 0x03#8) 0x0de s3
  have hs5 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s4)
    (by simp [s4, s3, s2, execInstr, hs1_ok.1]) (by simp [s4, s3, s2, execInstr, hs1_ok.2.1]) dElf_0de
  let s5 := execInstr auth (.jcc .e 0x13b) 0x0e0 s4
  have hr_5 : Reaches elf64LoaderAuditBytes auth st s5 5 :=
    Reaches.trans (Reaches.step hs1)
      (Reaches.trans (Reaches.step hs2)
        (Reaches.trans (Reaches.step hs3)
          (Reaches.trans (Reaches.step hs4) (Reaches.step hs5))))
  have habi5 : AbiPreserved initRegs s5.regs := by
    have ha1 : AbiPreserved initRegs s1.regs := by
      simpa [s1, execInstr, hr8, hr4] using abiPreserved_setReg32 habi (r := .rax) rfl (by decide)
    have ha2 : AbiPreserved initRegs s2.regs := by
      simpa [s2, execInstr] using abiPreserved_setReg32 ha1 (r := .r9) rfl (by decide)
    have ha3 : AbiPreserved initRegs s3.regs := by
      simpa [s3, execInstr] using abiPreserved_setReg ha2 (r := .r9) rfl (by decide)
    simpa [s5, s4, execInstr] using ha3
  have hflags_val : lo32 (s3.regs .r9) = (readU32 initMem (curPtr + 4#64) &&& 3#32) := by
    simp [s3, s2, s1, execInstr, hr8, hr4, hmem, setReg32, setReg, lo32_zeroExtend64_u32]
  unfold auditPhdrAt
  simp only [htype, beq_self_eq_true, ↓reduceIte]
  by_cases hwx : (readU32 initMem (curPtr + 4#64) &&& 3#32) = 3#32
  · simp only [hwx, beq_self_eq_true, ↓reduceIte]
    have hpc5 : s5.pc = 0x13b := by
      simp only [s5, s4, execInstr, evalCond, cmpFlags32, hflags_val, hwx]; rfl
    have he := elf_err_exit_2 (auth := auth) (st := s5)
      (by simp [s5, s4, s3, s2, execInstr, hs1_ok.1])
      (by simp [s5, s4, s3, s2, execInstr, hs1_ok.2.1]) hpc5
    refine ⟨_, Reaches.weaken (Reaches.trans hr_5 he) (by omega), ?_⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simp [s5, s4, s3, s2, execInstr, hs1_ok.2.1]
    · simp [setReg]
    · simp [s5, s4, s3, s2, s1, execInstr, hr8, hr4, hmem]
    · exact abiPreserved_setReg habi5 (r := .rax) rfl (by decide)
  · have hwx_b : ((readU32 initMem (curPtr + 4#64) &&& 3#32) == 3#32) = false := beq_false_of_ne hwx
    simp only [hwx_b, Bool.false_eq_true, ↓reduceIte]
    have hpc5 : s5.pc = 0x0e0 := by
      have hse : BitVec.signExtend 32 0x03#8 = 3#32 := rfl
      simp only [s5, s4, execInstr, evalCond, cmpFlags32, hflags_val, hse, hwx_b, Bool.false_eq_true, ↓reduceIte]
    have hs5_ok : s5.halted = false ∧ s5.faulted = false ∧ s5.mem = initMem ∧ s5.regs .r8 = curPtr := by
      refine ⟨by simp [s5, s4, s3, s2, execInstr, hs1_ok.1],
              by simp [s5, s4, s3, s2, execInstr, hs1_ok.2.1],
              by simp [s5, s4, s3, s2, s1, execInstr, hr8, hr4, hmem],
              by simp [s5, s4, s3, s2, s1, execInstr, hr8, hr4, setReg32, setReg]⟩
    -- Step 6..8: p_filesz > p_memsz check (`0x0e0..0x0e8`)
    have hs6 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs5_ok.1 hs5_ok.2.1 (by rw [hpc5]; exact dElf_0e0)
    let s6 := execInstr auth (.mov64Mem .r9 .r8 32) 0x0e4 s5
    have hs6_ok : s6.halted = false ∧ s6.faulted = false ∧ s6.pc = 0x0e4 ∧
        s6.mem = initMem ∧ s6.regs .r8 = curPtr ∧ s6.regs .r9 = readU64 initMem (curPtr + 32#64) := by
      simp [s6, execInstr, hs5_ok.1, hs5_ok.2.1, hs5_ok.2.2.1, hs5_ok.2.2.2, hr32, setReg]
    have hs7 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs6_ok.1 hs6_ok.2.1 (by rw [hs6_ok.2.2.1]; exact dElf_0e4)
    let s7 := execInstr auth (.cmp64RegMem .r9 .r8 40) 0x0e8 s6
    have hs7_ok : s7.halted = false ∧ s7.faulted = false ∧ s7.pc = 0x0e8 := by
      simp [s7, execInstr, hs6_ok.1, hs6_ok.2.1, hs6_ok.2.2.2.2.1, hr40]
    have hs8 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs7_ok.1 hs7_ok.2.1 (by rw [hs7_ok.2.2]; exact dElf_0e8)
    let s8 := execInstr auth (.jcc .a 0x153) 0x0ea s7
    have hr_8 : Reaches elf64LoaderAuditBytes auth st s8 8 :=
      Reaches.trans hr_5 (Reaches.trans (Reaches.step hs6) (Reaches.trans (Reaches.step hs7) (Reaches.step hs8)))
    have habi8 : AbiPreserved initRegs s8.regs := by
      have ha6 : AbiPreserved initRegs s6.regs := by
        simpa [s6, execInstr, hs5_ok.2.2.2, hr32] using abiPreserved_setReg habi5 (r := .r9) rfl (by decide)
      simpa [s8, s7, execInstr, hs6_ok.2.2.2.2.1, hr40] using ha6
    have hfl7 : evalCond .a s7.flags = decide ((readU64 initMem (curPtr + 32#64)).toNat > (readU64 initMem (curPtr + 40#64)).toNat) := by
      simp only [s7, execInstr, hs6_ok.2.2.2.2.1, hr40, ↓reduceIte, evalCond, cmpFlags64,
        hs6_ok.2.2.2.1, hs6_ok.2.2.2.2.2]
      exact bv_ugt_iff _ _
    by_cases hfm : (readU64 initMem (curPtr + 32#64)).toNat > (readU64 initMem (curPtr + 40#64)).toNat
    · simp only [hfm, ↓reduceIte]
      have hpc8 : s8.pc = 0x153 := by simp only [s8, execInstr, hfl7, decide_eq_true hfm, ↓reduceIte]
      have he := elf_err_exit_5 (auth := auth) (st := s8)
        (by simp [s8, execInstr, hs7_ok.1]) (by simp [s8, execInstr, hs7_ok.2.1]) hpc8
      refine ⟨_, Reaches.weaken (Reaches.trans hr_8 he) (by omega), ?_⟩
      refine ⟨rfl, by simp [s8, execInstr, hs7_ok.2.1], by simp [setReg],
        by simp [s8, s7, execInstr, hs6_ok.2.2.2.1, hs6_ok.2.2.2.2.1, hr40],
        abiPreserved_setReg habi8 (r := .rax) rfl (by decide)⟩
    · simp only [hfm, ↓reduceIte]
      have hpc8 : s8.pc = 0x0ea := by simp only [s8, execInstr, hfl7, decide_eq_false hfm, Bool.false_eq_true, ↓reduceIte]
      have hs8_ok : s8.halted = false ∧ s8.faulted = false ∧ s8.mem = initMem ∧
          s8.regs .r8 = curPtr ∧ s8.regs .rsi = elfLen := by
        refine ⟨by simp [s8, execInstr, hs7_ok.1],
                by simp [s8, execInstr, hs7_ok.2.1],
                by simp [s8, s7, execInstr, hs6_ok.2.2.2.1, hs6_ok.2.2.2.2.1, hr40],
                by simp [s8, s7, execInstr, hs6_ok.2.2.2.2.1, hr40],
                by simp [s8, s7, s6, s5, s4, s3, s2, s1, execInstr, hs5_ok.2.2.2, hs6_ok.2.2.2.2.1,
                        hr8, hr4, hr32, hr40, setReg32, setReg, hrsi]⟩
      -- Step 9..11: p_offset > elf_len check (`0x0ea..0x0f1`)
      have hs9 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs8_ok.1 hs8_ok.2.1 (by rw [hpc8]; exact dElf_0ea)
      let s9 := execInstr auth (.mov64Mem .rax .r8 8) 0x0ee s8
      have hs9_ok : s9.halted = false ∧ s9.faulted = false ∧ s9.pc = 0x0ee ∧
          s9.regs .rax = readU64 initMem (curPtr + 8#64) ∧ s9.regs .rsi = elfLen := by
        simp [s9, execInstr, hs8_ok.1, hs8_ok.2.1, hs8_ok.2.2.1, hs8_ok.2.2.2.1, hs8_ok.2.2.2.2, hr8r, setReg]
      have hs10 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs9_ok.1 hs9_ok.2.1 (by rw [hs9_ok.2.2.1]; exact dElf_0ee)
      let s10 := execInstr auth (.cmp64RR .rax .rsi) 0x0f1 s9
      have hs11 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s10)
        (by simp [s10, execInstr, hs9_ok.1]) (by simp [s10, execInstr, hs9_ok.2.1]) dElf_0f1
      let s11 := execInstr auth (.jcc .a 0x153) 0x0f3 s10
      have hr_11 : Reaches elf64LoaderAuditBytes auth st s11 11 :=
        Reaches.trans hr_8 (Reaches.trans (Reaches.step hs9) (Reaches.trans (Reaches.step hs10) (Reaches.step hs11)))
      have habi11 : AbiPreserved initRegs s11.regs := by
        have ha9 : AbiPreserved initRegs s9.regs := by
          simpa [s9, execInstr, hs8_ok.2.2.2.1, hr8r] using abiPreserved_setReg habi8 (r := .rax) rfl (by decide)
        simpa [s11, s10, execInstr] using ha9
      have hfl10 : evalCond .a s10.flags = decide ((readU64 initMem (curPtr + 8#64)).toNat > elfLen.toNat) := by
        simp only [s10, execInstr, evalCond, cmpFlags64, hs9_ok.2.2.2.1, hs9_ok.2.2.2.2]
        exact bv_ugt_iff _ _
      by_cases hoff : (readU64 initMem (curPtr + 8#64)).toNat > elfLen.toNat
      · simp only [hoff, ↓reduceIte]
        have hpc11 : s11.pc = 0x153 := by simp only [s11, execInstr, hfl10, decide_eq_true hoff, ↓reduceIte]
        have he := elf_err_exit_5 (auth := auth) (st := s11)
          (by simp [s11, s10, execInstr, hs9_ok.1]) (by simp [s11, s10, execInstr, hs9_ok.2.1]) hpc11
        refine ⟨_, Reaches.weaken (Reaches.trans hr_11 he) (by omega), ?_⟩
        refine ⟨rfl, by simp [s11, s10, execInstr, hs9_ok.2.1], by simp [setReg],
          by simp [s11, s10, s9, execInstr, hs8_ok.2.2.1, hs8_ok.2.2.2.1, hr8r],
          abiPreserved_setReg habi11 (r := .rax) rfl (by decide)⟩
      · simp only [hoff, ↓reduceIte]
        have hpc11 : s11.pc = 0x0f3 := by simp only [s11, execInstr, hfl10, decide_eq_false hoff, Bool.false_eq_true, ↓reduceIte]
        have hs11_ok : s11.halted = false ∧ s11.faulted = false ∧ s11.mem = initMem ∧
            s11.regs .r8 = curPtr ∧ s11.regs .rsi = elfLen ∧
            s11.regs .rax = readU64 initMem (curPtr + 8#64) := by
          simp [s11, s10, s9, execInstr, hs8_ok.1, hs8_ok.2.1, hs8_ok.2.2.1, hs8_ok.2.2.2.1,
                hs8_ok.2.2.2.2, hr8r, setReg]
        -- Step 12..15: p_filesz > elf_len - p_offset (`0x0f3..0x0fd`)
        have hs12 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs11_ok.1 hs11_ok.2.1 (by rw [hpc11]; exact dElf_0f3)
        let s12 := execInstr auth (.mov64RR .r9 .rsi) 0x0f6 s11
        have hs13 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s12)
          (by simp [s12, execInstr, hs11_ok.1]) (by simp [s12, execInstr, hs11_ok.2.1]) dElf_0f6
        let s13 := execInstr auth (.sub64RR .r9 .rax) 0x0f9 s12
        have hs13_r9 : s13.regs .r9 = elfLen - readU64 initMem (curPtr + 8#64) := by
          simp [s13, s12, execInstr, setReg, hs11_ok.2.2.2.2.1, hs11_ok.2.2.2.2.2]
        have hs13_r8 : s13.regs .r8 = curPtr := by
          simp [s13, s12, execInstr, setReg, hs11_ok.2.2.2.1]
        have hs14 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s13)
          (by simp [s13, s12, execInstr, hs11_ok.1]) (by simp [s13, s12, execInstr, hs11_ok.2.1]) dElf_0f9
        let s14 := execInstr auth (.cmp64MemReg .r8 .r9 32) 0x0fd s13
        have hs14_ok : s14.halted = false ∧ s14.faulted = false ∧ s14.pc = 0x0fd := by
          simp only [s14, execInstr, hs13_r8, hr32, ↓reduceIte]
          simp [s13, s12, execInstr, hs11_ok.1, hs11_ok.2.1]
        have hs15 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs14_ok.1 hs14_ok.2.1 (by rw [hs14_ok.2.2]; exact dElf_0fd)
        let s15 := execInstr auth (.jcc .a 0x153) 0x0ff s14
        have hr_15 : Reaches elf64LoaderAuditBytes auth st s15 15 :=
          Reaches.trans hr_11 (Reaches.trans (Reaches.step hs12)
            (Reaches.trans (Reaches.step hs13) (Reaches.trans (Reaches.step hs14) (Reaches.step hs15))))
        have habi15 : AbiPreserved initRegs s15.regs := by
          have ha12 : AbiPreserved initRegs s12.regs := by
            simpa [s12, execInstr] using abiPreserved_setReg habi11 (r := .r9) rfl (by decide)
          have ha13 : AbiPreserved initRegs s13.regs := by
            simpa [s13, execInstr] using abiPreserved_setReg ha12 (r := .r9) rfl (by decide)
          simpa [s15, s14, execInstr, hs13_r8, hr32] using ha13
        have hrem_nat : (elfLen - readU64 initMem (curPtr + 8#64)).toNat = elfLen.toNat - (readU64 initMem (curPtr + 8#64)).toNat := by
          have hle : readU64 initMem (curPtr + 8#64) ≤ elfLen := by
            show (readU64 initMem (curPtr + 8#64)).toNat ≤ elfLen.toNat; omega
          exact BitVec.toNat_sub_of_le hle
        have hfl14 : evalCond .a s14.flags =
            decide ((readU64 initMem (curPtr + 32#64)).toNat > elfLen.toNat - (readU64 initMem (curPtr + 8#64)).toNat) := by
          simp only [s14, execInstr, hs13_r8, hr32, ↓reduceIte, evalCond, cmpFlags64,
            hs13_r9, show s13.mem = initMem by simp [s13, s12, execInstr, hs11_ok.2.2.1]]
          rw [bv_ugt_iff, hrem_nat]
        by_cases hseg : (readU64 initMem (curPtr + 32#64)).toNat > elfLen.toNat - (readU64 initMem (curPtr + 8#64)).toNat
        · simp only [hseg, ↓reduceIte]
          have hpc15 : s15.pc = 0x153 := by simp only [s15, execInstr, hfl14, decide_eq_true hseg, ↓reduceIte]
          have he := elf_err_exit_5 (auth := auth) (st := s15)
            (by simp [s15, execInstr, hs14_ok.1]) (by simp [s15, execInstr, hs14_ok.2.1]) hpc15
          refine ⟨_, Reaches.weaken (Reaches.trans hr_15 he) (by omega), ?_⟩
          refine ⟨rfl, by simp [s15, execInstr, hs14_ok.2.1], by simp [setReg],
            by simp only [s15, s14, execInstr, hs13_r8, hr32, ↓reduceIte]; simp [s13, s12, execInstr, hs11_ok.2.2.1],
            abiPreserved_setReg habi15 (r := .rax) rfl (by decide)⟩
        · simp only [hseg, ↓reduceIte]
          have hpc15 : s15.pc = 0x0ff := by simp only [s15, execInstr, hfl14, decide_eq_false hseg, Bool.false_eq_true, ↓reduceIte]
          have hs15_mem : s15.mem = initMem := by
            simp only [s15, s14, execInstr, hs13_r8, hr32, ↓reduceIte]; simp [s13, s12, execInstr, hs11_ok.2.2.1]
          have hs15_r8 : s15.regs .r8 = curPtr := by
            simp only [s15, s14, execInstr, hs13_r8, hr32, ↓reduceIte]
          -- Step 16..18: check PF_X (`0x0ff..0x10a`)
          have hs16 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s15)
            (by simp [s15, execInstr, hs14_ok.1]) (by simp [s15, execInstr, hs14_ok.2.1]) (by rw [hpc15]; exact dElf_0ff)
          let s16 := execInstr auth (.mov32Mem .r9 .r8 4) 0x103 s15
          have hs16_ok : s16.halted = false ∧ s16.faulted = false ∧ s16.pc = 0x103 := by
            simp only [s16, execInstr, hs15_r8, hr4, ↓reduceIte]
            simp [s15, execInstr, hs14_ok.1, hs14_ok.2.1]
          have hs17 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs16_ok.1 hs16_ok.2.1 (by rw [hs16_ok.2.2]; exact dElf_103)
          let s17 := execInstr auth (.test32RI32 .r9 0x00000001#32) 0x10a s16
          have hs18 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s17)
            (by simp [s17, execInstr, hs16_ok.1]) (by simp [s17, execInstr, hs16_ok.2.1]) dElf_10a
          let s18 := execInstr auth (.jcc .e 0x116) 0x10c s17
          have hr_18 : Reaches elf64LoaderAuditBytes auth st s18 18 :=
            Reaches.trans hr_15 (Reaches.trans (Reaches.step hs16) (Reaches.trans (Reaches.step hs17) (Reaches.step hs18)))
          have habi18 : AbiPreserved initRegs s18.regs := by
            have ha16 : AbiPreserved initRegs s16.regs := by
              simpa [s16, execInstr, hs15_r8, hr4] using abiPreserved_setReg32 habi15 (r := .r9) rfl (by decide)
            simpa [s18, s17, execInstr] using ha16
          have hfl17 : s17.flags.zf = ((readU32 initMem (curPtr + 4#64) &&& 1#32) == 0#32) := by
            simp [s17, s16, execInstr, hs15_r8, hr4, hs15_mem, setReg32, setReg, lo32_zeroExtend64_u32]
          have hregs18 :
              s18.regs .rsi = elfLen ∧ s18.regs .rdx = outPtr ∧ s18.regs .r8 = curPtr ∧
              s18.regs .rcx = BitVec.ofNat 64 (k + 1) ∧ s18.regs .r10 = BitVec.ofNat 64 execCount ∧
              s18.regs .rdi = execOff ∧ s18.regs .r11 = execFsz ∧
              s18.regs .rax = readU64 initMem (curPtr + 8#64) ∧ s18.mem = initMem := by
            simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
                  execInstr, hr8, hr4, hr8r, hr32, hr40, hs5_ok.2.2.2, hs6_ok.2.2.2.2.1,
                  hs8_ok.2.2.2.1, hs13_r8, hs15_r8, hs15_mem, hs11_ok.2.2.2.2.2,
                  setReg32, setReg, hrsi, hrdx, hrcx, hr10, hrdi, hr11, hmem]
          by_cases hpx : (readU32 initMem (curPtr + 4#64) &&& 1#32) == 0#32
          · simp only [bne, hpx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hpc18 : s18.pc = 0x116 := by simp [s18, execInstr, hfl17, hpx]
            have hnext := elf_lnext_step (auth := auth) (initRegs := initRegs) (initMem := initMem)
              (elfLen := elfLen) (outPtr := outPtr) (curPtr := curPtr)
              (execOff := execOff) (execFsz := execFsz) (st := s18) (k := k) (execCount := execCount)
              hkBound (by simp [s18, s17, execInstr, hs16_ok.1]) (by simp [s18, s17, execInstr, hs16_ok.2.1])
              hpc18 hregs18.2.2.2.2.2.2.2.2 habi18 hregs18.1 hregs18.2.1 hregs18.2.2.1
              hregs18.2.2.2.1 hregs18.2.2.2.2.1 hregs18.2.2.2.2.2.1 hregs18.2.2.2.2.2.2.1
            cases k with
            | zero =>
                rcases hnext with ⟨s', hr', hex⟩
                exact ⟨s', Reaches.weaken (Reaches.trans hr_18 hr') (by omega), hex⟩
            | succ m =>
                rcases hnext with ⟨s', hr', hlp⟩
                exact ⟨s', Reaches.weaken (Reaches.trans hr_18 hr') (by omega), hlp⟩
          · have hpx_f : ((readU32 initMem (curPtr + 4#64) &&& 1#32) == 0#32) = false := by
              cases hb : ((readU32 initMem (curPtr + 4#64) &&& 1#32) == 0#32)
              · rfl
              · exact absurd hb hpx
            simp only [bne, hpx_f, Bool.not_false, ↓reduceIte]
            have hpc18 : s18.pc = 0x10c := by simp [s18, execInstr, hfl17, hpx_f]
            -- Step 19..21: inc r10; mov rdi, rax; mov r11, [r8+32]
            have hs19 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s18)
              (by simp [s18, s17, execInstr, hs16_ok.1]) (by simp [s18, s17, execInstr, hs16_ok.2.1]) (by rw [hpc18]; exact dElf_10c)
            let s19 := execInstr auth (.inc64R .r10) 0x10f s18
            have hs20 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s19)
              (by simp [s19, s18, s17, execInstr, hs16_ok.1]) (by simp [s19, s18, s17, execInstr, hs16_ok.2.1]) dElf_10f
            let s20 := execInstr auth (.mov64RR .rdi .rax) 0x112 s19
            have hs21 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s20)
              (by simp [s20, s19, s18, s17, execInstr, hs16_ok.1]) (by simp [s20, s19, s18, s17, execInstr, hs16_ok.2.1]) dElf_112
            let s21 := execInstr auth (.mov64Mem .r11 .r8 32) 0x116 s20
            have hr_21 : Reaches elf64LoaderAuditBytes auth st s21 21 :=
              Reaches.trans hr_18 (Reaches.trans (Reaches.step hs19) (Reaches.trans (Reaches.step hs20) (Reaches.step hs21)))
            have hs20_r8 : s20.regs .r8 = curPtr := by simp [s20, s19, execInstr, setReg, hregs18.2.2.1]
            have habi21 : AbiPreserved initRegs s21.regs := by
              have ha19 : AbiPreserved initRegs s19.regs := by
                simpa [s19, execInstr] using abiPreserved_setReg habi18 (r := .r10) rfl (by decide)
              have ha20 : AbiPreserved initRegs s20.regs := by
                simpa [s20, execInstr] using abiPreserved_setReg ha19 (r := .rdi) rfl (by decide)
              simpa [s21, execInstr, hs20_r8, hr32] using abiPreserved_setReg ha20 (r := .r11) rfl (by decide)
            have hadd1 : BitVec.ofNat 64 execCount + 1#64 = BitVec.ofNat 64 (execCount + 1) := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
            have hnext := elf_lnext_step (auth := auth) (initRegs := initRegs) (initMem := initMem)
              (elfLen := elfLen) (outPtr := outPtr) (curPtr := curPtr)
              (execOff := readU64 initMem (curPtr + 8#64)) (execFsz := readU64 initMem (curPtr + 32#64))
              (st := s21) (k := k) (execCount := execCount + 1) hkBound
              (by simp only [s21, execInstr, hs20_r8, hr32, ↓reduceIte]; simp [s20, s19, s18, s17, execInstr, hs16_ok.1])
              (by simp only [s21, execInstr, hs20_r8, hr32, ↓reduceIte]; simp [s20, s19, s18, s17, execInstr, hs16_ok.2.1])
              (by simp only [s21, execInstr, hs20_r8, hr32, ↓reduceIte])
              (by simp only [s21, execInstr, hs20_r8, hr32, ↓reduceIte]; simp [s20, s19, execInstr, hregs18.2.2.2.2.2.2.2.2])
              habi21
              (by simp only [s21, execInstr, hs20_r8, hr32, ↓reduceIte, setReg]; simp [s20, s19, execInstr, setReg, hregs18.1])
              (by simp only [s21, execInstr, hs20_r8, hr32, ↓reduceIte, setReg]; simp [s20, s19, execInstr, setReg, hregs18.2.1])
              (by simp only [s21, execInstr, hs20_r8, hr32, ↓reduceIte, setReg]; simp [s20, s19, execInstr, setReg, hregs18.2.2.1])
              (by simp only [s21, execInstr, hs20_r8, hr32, ↓reduceIte, setReg]; simp [s20, s19, execInstr, setReg, hregs18.2.2.2.1])
              (by simp only [s21, execInstr, hs20_r8, hr32, ↓reduceIte, setReg]; simp [s20, s19, execInstr, setReg, hregs18.2.2.2.2.1, hadd1])
              (by simp only [s21, execInstr, hs20_r8, hr32, ↓reduceIte, setReg]; simp [s20, s19, execInstr, setReg, hregs18.2.2.2.2.2.2.2.1])
              (by simp only [s21, execInstr, hs20_r8, hr32, ↓reduceIte, setReg]; simp [s20, s19, execInstr, hregs18.2.2.2.2.2.2.2.2])
            cases k with
            | zero =>
                rcases hnext with ⟨s', hr', hex⟩
                exact ⟨s', Reaches.weaken (Reaches.trans hr_21 hr') (by omega), hex⟩
            | succ m =>
                rcases hnext with ⟨s', hr', hlp⟩
                exact ⟨s', Reaches.weaken (Reaches.trans hr_21 hr') (by omega), hlp⟩

-- Helper: One complete phdr iteration from `pc = 0x096`
private theorem elf_one_phdr_iter {auth initRegs initMem elfLen outPtr curPtr execOff execFsz st}
    {k execCount : Nat} (hkBound : k + 1 ≤ 16) (hecBound : execCount ≤ 16)
    (hphdr : MemReadableRange auth curPtr 56)
    (hinv : ElfLoopState initRegs initMem elfLen outPtr curPtr (k + 1) execCount execOff execFsz st) :
    match auditPhdrAt initMem elfLen curPtr execCount execOff execFsz with
    | .err c => ∃ s', Reaches elf64LoaderAuditBytes auth st s' 28 ∧
        ElfHaltedReject initRegs initMem c s'
    | .ok ec eo ef =>
        match k with
        | 0 => ∃ s', Reaches elf64LoaderAuditBytes auth st s' 28 ∧
            ElfExitState initRegs initMem outPtr ec eo ef s'
        | m + 1 => ∃ s', Reaches elf64LoaderAuditBytes auth st s' 28 ∧
            ElfLoopState initRegs initMem elfLen outPtr (curPtr + 56#64) (m + 1) ec eo ef s' := by
  have hr0 : canReadRange auth curPtr 4 = true := canReadRange_base hphdr (by omega)
  have hr4 : canReadRange auth (curPtr + 4#64) 4 = true := canReadRange_of_subrange hphdr (by omega)
  -- Load p_type at `0x096`, cmp 1 at `0x099`, je 0x0cf at `0x09c`
  have hs1 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hinv.halted_eq hinv.faulted_eq
    (by rw [hinv.pc_eq]; exact dElf_096)
  let s1 := execInstr auth (.mov32Mem .rax .r8 0) 0x099 st
  have hs1_ok : s1.halted = false ∧ s1.faulted = false ∧ s1.pc = 0x099 ∧
      s1.mem = initMem ∧ s1.regs .rax = BitVec.zeroExtend 64 (readU32 initMem curPtr) := by
    simp [s1, execInstr, hinv.halted_eq, hinv.faulted_eq, hinv.r8_eq, hinv.mem_eq, hr0, setReg32, setReg]
  have hs2 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs1_ok.1 hs1_ok.2.1 (by rw [hs1_ok.2.2.1]; exact dElf_099)
  let s2 := execInstr auth (.cmp32RI8 .rax 0x01#8) 0x09c s1
  have hs3 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s2)
    (by simp [s2, execInstr, hs1_ok.1]) (by simp [s2, execInstr, hs1_ok.2.1]) dElf_09c
  let s3 := execInstr auth (.jcc .e 0x0cf) 0x09e s2
  have hr_3 : Reaches elf64LoaderAuditBytes auth st s3 3 :=
    Reaches.trans (Reaches.step hs1) (Reaches.trans (Reaches.step hs2) (Reaches.step hs3))
  have habi3 : AbiPreserved initRegs s3.regs := by
    have ha1 : AbiPreserved initRegs s1.regs := by
      simpa [s1, execInstr, hinv.r8_eq, hr0] using abiPreserved_setReg32 hinv.abi_ok (r := .rax) rfl (by decide)
    simpa [s3, s2, execInstr] using ha1
  have hregs3 :
      s3.regs .rsi = elfLen ∧ s3.regs .rdx = outPtr ∧ s3.regs .r8 = curPtr ∧
      s3.regs .rcx = BitVec.ofNat 64 (k + 1) ∧ s3.regs .r10 = BitVec.ofNat 64 execCount ∧
      s3.regs .rdi = execOff ∧ s3.regs .r11 = execFsz ∧
      lo32 (s3.regs .rax) = readU32 initMem curPtr ∧ s3.mem = initMem := by
    simp [s3, s2, s1, execInstr, hinv.r8_eq, hr0, hinv.mem_eq, hinv.rsi_eq, hinv.rdx_eq,
          hinv.rcx_eq, hinv.r10_eq, hinv.rdi_eq, hinv.r11_eq, setReg32, setReg, lo32_zeroExtend64_u32]
  by_cases hload : readU32 initMem curPtr = PT_LOAD_U32
  · have hpc3 : s3.pc = 0x0cf := by
      simp [s3, s2, execInstr, cmpFlags32, hs1_ok.2.2.2.2, lo32_zeroExtend64_u32, hload]; rfl
    have hbody := elf_pt_load_step (auth := auth) hkBound hecBound hphdr
      (by simp [s3, s2, execInstr, hs1_ok.1]) (by simp [s3, s2, execInstr, hs1_ok.2.1]) hpc3
      hregs3.2.2.2.2.2.2.2.2 habi3 hregs3.1 hregs3.2.1 hregs3.2.2.1 hregs3.2.2.2.1
      hregs3.2.2.2.2.1 hregs3.2.2.2.2.2.1 hregs3.2.2.2.2.2.2.1 hload
    cases hres : auditPhdrAt initMem elfLen curPtr execCount execOff execFsz with
    | err c =>
        rw [hres] at hbody
        rcases hbody with ⟨s', hr', hrej⟩
        exact ⟨s', Reaches.weaken (Reaches.trans hr_3 hr') (by omega), hrej⟩
    | ok ec eo ef =>
        rw [hres] at hbody
        cases k with
        | zero =>
            rcases hbody with ⟨s', hr', hex⟩
            exact ⟨s', Reaches.weaken (Reaches.trans hr_3 hr') (by omega), hex⟩
        | succ m =>
            rcases hbody with ⟨s', hr', hlp⟩
            exact ⟨s', Reaches.weaken (Reaches.trans hr_3 hr') (by omega), hlp⟩
  · have hload_b : (readU32 initMem curPtr == PT_LOAD_U32) = false := beq_false_of_ne hload
    have hpc3 : s3.pc = 0x09e := by
      have h1 : BitVec.signExtend 32 0x01#8 = PT_LOAD_U32 := rfl
      simp [s3, s2, execInstr, cmpFlags32, hs1_ok.2.2.2.2, lo32_zeroExtend64_u32, h1, hload_b]
    -- Check PT_GNU_STACK (`0x09e`, `0x0a3`)
    have hs4 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s3)
      (by simp [s3, s2, execInstr, hs1_ok.1]) (by simp [s3, s2, execInstr, hs1_ok.2.1]) (by rw [hpc3]; exact dElf_09e)
    let s4 := execInstr auth (.cmp32RI32 .rax 0x6474e551#32) 0x0a3 s3
    have hs5 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s4)
      (by simp [s4, s3, s2, execInstr, hs1_ok.1]) (by simp [s4, s3, s2, execInstr, hs1_ok.2.1]) dElf_0a3
    let s5 := execInstr auth (.jcc .e 0x0c2) 0x0a5 s4
    have hr_5 : Reaches elf64LoaderAuditBytes auth st s5 5 :=
      Reaches.trans hr_3 (Reaches.trans (Reaches.step hs4) (Reaches.step hs5))
    by_cases hgs : readU32 initMem curPtr = PT_GNU_STACK_U32
    · unfold auditPhdrAt
      simp only [hload_b, Bool.false_eq_true, ↓reduceIte, hgs, beq_self_eq_true]
      have hpc5 : s5.pc = 0x0c2 := by
        simp only [s5, s4, execInstr, evalCond, cmpFlags32, hregs3.2.2.2.2.2.2.2.1, hgs]; rfl
      -- Load p_flags at `0x0c2`, test 1 at `0x0c6`, jne 0x143 at `0x0cb`
      have hs6 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s5)
        (by simp [s5, s4, s3, s2, execInstr, hs1_ok.1]) (by simp [s5, s4, s3, s2, execInstr, hs1_ok.2.1]) (by rw [hpc5]; exact dElf_0c2)
      let s6 := execInstr auth (.mov32Mem .rax .r8 4) 0x0c6 s5
      have hs6_ok : s6.halted = false ∧ s6.faulted = false ∧ s6.pc = 0x0c6 := by
        simp only [s6, execInstr, show s5.regs .r8 = curPtr by simp [s5, s4, execInstr, hregs3.2.2.1], hr4, ↓reduceIte]
        simp [s5, s4, s3, s2, execInstr, hs1_ok.1, hs1_ok.2.1]
      have hs7 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs6_ok.1 hs6_ok.2.1 (by rw [hs6_ok.2.2]; exact dElf_0c6)
      let s7 := execInstr auth (.test32RI32 .rax 0x00000001#32) 0x0cb s6
      have hs8 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s7)
        (by simp [s7, execInstr, hs6_ok.1]) (by simp [s7, execInstr, hs6_ok.2.1]) dElf_0cb
      let s8 := execInstr auth (.jcc .ne 0x143) 0x0cd s7
      have hr_8 : Reaches elf64LoaderAuditBytes auth st s8 8 :=
        Reaches.trans hr_5 (Reaches.trans (Reaches.step hs6) (Reaches.trans (Reaches.step hs7) (Reaches.step hs8)))
      have habi8 : AbiPreserved initRegs s8.regs := by
        have ha6 : AbiPreserved initRegs s6.regs := by
          simpa [s6, s5, s4, execInstr, hregs3.2.2.1, hr4] using abiPreserved_setReg32 habi3 (r := .rax) rfl (by decide)
        simpa [s8, s7, execInstr] using ha6
      have hfl7 : s7.flags.zf = ((readU32 initMem (curPtr + 4#64) &&& 1#32) == 0#32) := by
        simp [s7, s6, s5, s4, execInstr, hregs3.2.2.1, hregs3.2.2.2.2.2.2.2.2, hr4, setReg32, setReg, lo32_zeroExtend64_u32]
      by_cases hgx : (readU32 initMem (curPtr + 4#64) &&& 1#32) == 0#32
      · simp only [bne, hgx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hpc8 : s8.pc = 0x0cd := by simp [s8, execInstr, hfl7, hgx]
        have hs9 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s8)
          (by simp [s8, s7, execInstr, hs6_ok.1]) (by simp [s8, s7, execInstr, hs6_ok.2.1]) (by rw [hpc8]; exact dElf_0cd)
        let s9 := execInstr auth (.jmp 0x116) 0x0cf s8
        have hr_9 : Reaches elf64LoaderAuditBytes auth st s9 9 := Reaches.trans hr_8 (Reaches.step hs9)
        have hnext := elf_lnext_step (auth := auth) (initRegs := initRegs) (initMem := initMem)
          (elfLen := elfLen) (outPtr := outPtr) (curPtr := curPtr)
          (execOff := execOff) (execFsz := execFsz) (st := s9) (k := k) (execCount := execCount)
          hkBound (by simp [s9, s8, s7, execInstr, hs6_ok.1]) (by simp [s9, s8, s7, execInstr, hs6_ok.2.1])
          (by simp [s9, execInstr])
          (by simp [s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.1, hregs3.2.2.2.2.2.2.2.2, hr4])
          habi8
          (by simp [s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.1, hr4, setReg32, setReg, hregs3.1])
          (by simp [s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.1, hr4, setReg32, setReg, hregs3.2.1])
          (by simp [s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.1, hr4, setReg32, setReg])
          (by simp [s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.1, hr4, setReg32, setReg, hregs3.2.2.2.1])
          (by simp [s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.1, hr4, setReg32, setReg, hregs3.2.2.2.2.1])
          (by simp [s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.1, hr4, setReg32, setReg, hregs3.2.2.2.2.2.1])
          (by simp [s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.1, hr4, setReg32, setReg, hregs3.2.2.2.2.2.2.1])
        cases k with
        | zero =>
            rcases hnext with ⟨s', hr', hex⟩
            exact ⟨s', Reaches.weaken (Reaches.trans hr_9 hr') (by omega), hex⟩
        | succ m =>
            rcases hnext with ⟨s', hr', hlp⟩
            exact ⟨s', Reaches.weaken (Reaches.trans hr_9 hr') (by omega), hlp⟩
      · have hgx_f : ((readU32 initMem (curPtr + 4#64) &&& 1#32) == 0#32) = false := by
          cases hb : ((readU32 initMem (curPtr + 4#64) &&& 1#32) == 0#32)
          · rfl
          · exact absurd hb hgx
        simp only [bne, hgx_f, Bool.not_false, ↓reduceIte]
        have hpc8 : s8.pc = 0x143 := by simp [s8, execInstr, hfl7, hgx_f]
        have he := elf_err_exit_3 (auth := auth) (st := s8)
          (by simp [s8, s7, execInstr, hs6_ok.1]) (by simp [s8, s7, execInstr, hs6_ok.2.1]) hpc8
        refine ⟨_, Reaches.weaken (Reaches.trans hr_8 he) (by omega), ?_⟩
        refine ⟨rfl, by simp [s8, s7, execInstr, hs6_ok.2.1], by simp [setReg],
          by simp [s8, s7, s6, s5, s4, execInstr, hregs3.2.2.1, hregs3.2.2.2.2.2.2.2.2, hr4],
          abiPreserved_setReg habi8 (r := .rax) rfl (by decide)⟩
    · have hgs_b : (readU32 initMem curPtr == PT_GNU_STACK_U32) = false := beq_false_of_ne hgs
      have hgs_b' : (readU32 initMem curPtr == 0x6474e551#32) = false := hgs_b
      have hpc5 : s5.pc = 0x0a5 := by
        simp only [s5, s4, execInstr, evalCond, cmpFlags32, hregs3.2.2.2.2.2.2.2.1, hgs_b', Bool.false_eq_true, ↓reduceIte]
      -- Check PT_DYNAMIC (2), PT_INTERP (3), PT_TLS (7)
      have hs6 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s5)
        (by simp [s5, s4, s3, s2, execInstr, hs1_ok.1]) (by simp [s5, s4, s3, s2, execInstr, hs1_ok.2.1]) (by rw [hpc5]; exact dElf_0a5)
      let s6 := execInstr auth (.cmp32RI8 .rax 0x02#8) 0x0a8 s5
      have hs7 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s6)
        (by simp [s6, s5, s4, s3, s2, execInstr, hs1_ok.1]) (by simp [s6, s5, s4, s3, s2, execInstr, hs1_ok.2.1]) dElf_0a8
      let s7 := execInstr auth (.jcc .e 0x14b) 0x0ae s6
      have hr_7 : Reaches elf64LoaderAuditBytes auth st s7 7 :=
        Reaches.trans hr_5 (Reaches.trans (Reaches.step hs6) (Reaches.step hs7))
      by_cases hdyn : readU32 initMem curPtr = PT_DYNAMIC_U32
      · unfold auditPhdrAt
        simp only [hload_b, hgs_b, hdyn, beq_self_eq_true, Bool.false_eq_true, Bool.true_or, ↓reduceIte]
        have hpc7 : s7.pc = 0x14b := by
          simp only [s7, s6, s5, s4, execInstr, evalCond, cmpFlags32, hregs3.2.2.2.2.2.2.2.1, hdyn]; rfl
        have he := elf_err_exit_4 (auth := auth) (st := s7)
          (by simp [s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.1])
          (by simp [s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.2.1]) hpc7
        refine ⟨_, Reaches.weaken (Reaches.trans hr_7 he) (by omega), ?_⟩
        refine ⟨rfl, by simp [s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.2.1], by simp [setReg],
          by simp [s7, s6, s5, s4, execInstr, hregs3.2.2.2.2.2.2.2.2],
          abiPreserved_setReg habi3 (r := .rax) rfl (by decide)⟩
      · have hdyn_b : (readU32 initMem curPtr == PT_DYNAMIC_U32) = false := beq_false_of_ne hdyn
        have hpc7 : s7.pc = 0x0ae := by
          have h2 : BitVec.signExtend 32 0x02#8 = PT_DYNAMIC_U32 := rfl
          simp only [s7, s6, s5, s4, execInstr, evalCond, cmpFlags32, hregs3.2.2.2.2.2.2.2.1, h2, hdyn_b, Bool.false_eq_true, ↓reduceIte]
        have hs8 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s7)
          (by simp [s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.1]) (by simp [s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.2.1]) (by rw [hpc7]; exact dElf_0ae)
        let s8 := execInstr auth (.cmp32RI8 .rax 0x03#8) 0x0b1 s7
        have hs9 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s8)
          (by simp [s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.1]) (by simp [s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.2.1]) dElf_0b1
        let s9 := execInstr auth (.jcc .e 0x14b) 0x0b7 s8
        have hr_9 : Reaches elf64LoaderAuditBytes auth st s9 9 :=
          Reaches.trans hr_7 (Reaches.trans (Reaches.step hs8) (Reaches.step hs9))
        by_cases hint : readU32 initMem curPtr = PT_INTERP_U32
        · unfold auditPhdrAt
          simp only [hload_b, hgs_b, hdyn_b, hint, beq_self_eq_true, Bool.false_eq_true,
                     Bool.false_or, Bool.true_or, ↓reduceIte]
          have hpc9 : s9.pc = 0x14b := by
            simp only [s9, s8, s7, s6, s5, s4, execInstr, evalCond, cmpFlags32, hregs3.2.2.2.2.2.2.2.1, hint]; rfl
          have he := elf_err_exit_4 (auth := auth) (st := s9)
            (by simp [s9, s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.1])
            (by simp [s9, s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.2.1]) hpc9
          refine ⟨_, Reaches.weaken (Reaches.trans hr_9 he) (by omega), ?_⟩
          refine ⟨rfl, by simp [s9, s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.2.1], by simp [setReg],
            by simp [s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.2.2.2.2.2.2],
            abiPreserved_setReg habi3 (r := .rax) rfl (by decide)⟩
        · have hint_b : (readU32 initMem curPtr == PT_INTERP_U32) = false := beq_false_of_ne hint
          have hpc9 : s9.pc = 0x0b7 := by
            have h3 : BitVec.signExtend 32 0x03#8 = PT_INTERP_U32 := rfl
            simp only [s9, s8, s7, s6, s5, s4, execInstr, evalCond, cmpFlags32, hregs3.2.2.2.2.2.2.2.1, h3, hint_b, Bool.false_eq_true, ↓reduceIte]
          have hs10 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s9)
            (by simp [s9, s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.1])
            (by simp [s9, s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.2.1]) (by rw [hpc9]; exact dElf_0b7)
          let s10 := execInstr auth (.cmp32RI8 .rax 0x07#8) 0x0ba s9
          have hs11 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s10)
            (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.1])
            (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.2.1]) dElf_0ba
          let s11 := execInstr auth (.jcc .e 0x14b) 0x0c0 s10
          have hr_11 : Reaches elf64LoaderAuditBytes auth st s11 11 :=
            Reaches.trans hr_9 (Reaches.trans (Reaches.step hs10) (Reaches.step hs11))
          by_cases htls : readU32 initMem curPtr = PT_TLS_U32
          · unfold auditPhdrAt
            simp only [hload_b, hgs_b, hdyn_b, hint_b, htls, beq_self_eq_true,
                       Bool.false_eq_true, Bool.false_or, ↓reduceIte]
            have hpc11 : s11.pc = 0x14b := by
              simp only [s11, s10, s9, s8, s7, s6, s5, s4, execInstr, evalCond, cmpFlags32, hregs3.2.2.2.2.2.2.2.1, htls]; rfl
            have he := elf_err_exit_4 (auth := auth) (st := s11)
              (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.1])
              (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.2.1]) hpc11
            refine ⟨_, Reaches.weaken (Reaches.trans hr_11 he) (by omega), ?_⟩
            refine ⟨rfl, by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.2.1], by simp [setReg],
              by simp [s11, s10, s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.2.2.2.2.2.2],
              abiPreserved_setReg habi3 (r := .rax) rfl (by decide)⟩
          · have htls_b : (readU32 initMem curPtr == PT_TLS_U32) = false := beq_false_of_ne htls
            unfold auditPhdrAt
            simp only [hload_b, hgs_b, hdyn_b, hint_b, htls_b, Bool.false_eq_true, Bool.false_or, ↓reduceIte]
            have hpc11 : s11.pc = 0x0c0 := by
              have h7 : BitVec.signExtend 32 0x07#8 = PT_TLS_U32 := rfl
              simp only [s11, s10, s9, s8, s7, s6, s5, s4, execInstr, evalCond, cmpFlags32, hregs3.2.2.2.2.2.2.2.1, h7, htls_b, Bool.false_eq_true, ↓reduceIte]
            have hs12 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s11)
              (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.1])
              (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.2.1]) (by rw [hpc11]; exact dElf_0c0)
            let s12 := execInstr auth (.jmp 0x116) 0x0c2 s11
            have hr_12 : Reaches elf64LoaderAuditBytes auth st s12 12 := Reaches.trans hr_11 (Reaches.step hs12)
            have hnext := elf_lnext_step (auth := auth) (initRegs := initRegs) (initMem := initMem)
              (elfLen := elfLen) (outPtr := outPtr) (curPtr := curPtr)
              (execOff := execOff) (execFsz := execFsz) (st := s12) (k := k) (execCount := execCount)
              hkBound
              (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.1])
              (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstr, hs1_ok.2.1])
              (by simp [s12, execInstr])
              (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.2.2.2.2.2.2])
              habi3
              (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstr, hregs3.1])
              (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.1])
              (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.1])
              (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.2.1])
              (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.2.2.1])
              (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.2.2.2.1])
              (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstr, hregs3.2.2.2.2.2.2.1])
            cases k with
            | zero =>
                rcases hnext with ⟨s', hr', hex⟩
                exact ⟨s', Reaches.weaken (Reaches.trans hr_12 hr') (by omega), hex⟩
            | succ m =>
                rcases hnext with ⟨s', hr', hlp⟩
                exact ⟨s', Reaches.weaken (Reaches.trans hr_12 hr') (by omega), hlp⟩

private theorem auditPhdrAt_execCount_le (mem : Mem) (elfLen curPtr : BitVec 64)
    (ec0 ec1 : Nat) (eo0 ef0 eo1 ef1 : BitVec 64)
    (h : auditPhdrAt mem elfLen curPtr ec0 eo0 ef0 = .ok ec1 eo1 ef1) : ec1 ≤ ec0 + 1 := by
  unfold auditPhdrAt at h
  dsimp only at h
  by_cases h1 : readU32 mem curPtr == PT_LOAD_U32
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : (readU32 mem (curPtr + 4#64) &&& 3#32) == 3#32
    · simp only [h2, ↓reduceIte] at h; cases h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (readU64 mem (curPtr + 32#64)).toNat > (readU64 mem (curPtr + 40#64)).toNat
      · simp only [h3, ↓reduceIte] at h; cases h
      · simp only [h3, ↓reduceIte] at h
        by_cases h4 : (readU64 mem (curPtr + 8#64)).toNat > elfLen.toNat
        · simp only [h4, ↓reduceIte] at h; cases h
        · simp only [h4, ↓reduceIte] at h
          by_cases h5 : (readU64 mem (curPtr + 32#64)).toNat > elfLen.toNat - (readU64 mem (curPtr + 8#64)).toNat
          · simp only [h5, ↓reduceIte] at h; cases h
          · simp only [h5, ↓reduceIte] at h
            by_cases h6 : (readU32 mem (curPtr + 4#64) &&& 1#32) != 0#32
            · simp only [h6, ↓reduceIte] at h; cases h; omega
            · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h; cases h; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : readU32 mem curPtr == PT_GNU_STACK_U32
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : (readU32 mem (curPtr + 4#64) &&& 1#32) != 0#32
      · simp only [h3, ↓reduceIte] at h; cases h
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (readU32 mem curPtr == PT_DYNAMIC_U32 || readU32 mem curPtr == PT_INTERP_U32 || readU32 mem curPtr == PT_TLS_U32) = true
      · simp only [h3, ↓reduceIte] at h; cases h
      · simp only [h3, ↓reduceIte] at h; cases h; omega

-- Full program-header loop soundness by clean induction on `rem` (`1 <= rem <= 16`).
private theorem elf_phdrs_loop_sound {auth initRegs initMem elfLen outPtr}
    (rem : Nat) :
    ∀ (curPtr : BitVec 64) (execCount : Nat) (execOff execFsz : BitVec 64) (st : X86State),
    1 ≤ rem → rem + execCount ≤ 16 →
    MemReadableRange auth curPtr (rem * 56) →
    ElfLoopState initRegs initMem elfLen outPtr curPtr rem execCount execOff execFsz st →
    match auditPhdrsLoop initMem elfLen rem curPtr execCount execOff execFsz with
    | .err c => ∃ s', Reaches elf64LoaderAuditBytes auth st s' (28 * rem) ∧
        ElfHaltedReject initRegs initMem c s'
    | .ok ec eo ef => ∃ s', Reaches elf64LoaderAuditBytes auth st s' (28 * rem) ∧
        ElfExitState initRegs initMem outPtr ec eo ef s' := by
  induction rem with
  | zero => intro _ _ _ _ _ h1; omega
  | succ k ih =>
      intro curPtr execCount execOff execFsz st _ hsum hmem hinv
      have hcur56 : MemReadableRange auth curPtr 56 := by
        refine ⟨by have := hmem.1; omega, fun i hi => hmem.2 i (by omega)⟩
      have hstep := elf_one_phdr_iter (auth := auth) (by omega) (by omega) hcur56 hinv
      simp only [auditPhdrsLoop]
      cases hph : auditPhdrAt initMem elfLen curPtr execCount execOff execFsz with
      | err c =>
          rw [hph] at hstep
          rcases hstep with ⟨s', hr', hrej⟩
          exact ⟨s', Reaches.weaken hr' (by omega), hrej⟩
      | ok ec eo ef =>
          rw [hph] at hstep
          have hec_le : ec ≤ execCount + 1 :=
            auditPhdrAt_execCount_le initMem elfLen curPtr execCount ec execOff execFsz eo ef hph
          cases k with
          | zero =>
              rcases hstep with ⟨s', hr', hex⟩
              simpa [auditPhdrsLoop] using ⟨s', Reaches.weaken hr' (by omega), hex⟩
          | succ m =>
              rcases hstep with ⟨sMid, hrMid, hinvMid⟩
              have hnextMem : MemReadableRange auth (curPtr + 56#64) ((m + 1) * 56) := by
                have hlt : curPtr.toNat + 56 < 2 ^ 64 := by have := hmem.1; omega
                have hadd : (curPtr + 56#64).toNat = curPtr.toNat + 56 := by
                  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
                refine ⟨by have := hmem.1; omega, fun i hi => ?_⟩
                have ha : curPtr + 56#64 + BitVec.ofNat 64 i = curPtr + BitVec.ofNat 64 (56 + i) := by
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                rw [ha]
                exact hmem.2 (56 + i) (by omega)
              have hrec := ih (curPtr + 56#64) ec eo ef sMid (by omega) (by omega) hnextMem hinvMid
              dsimp only
              cases hrest : auditPhdrsLoop initMem elfLen (m + 1) (curPtr + 56#64) ec eo ef with
              | err c =>
                  rw [hrest] at hrec
                  rcases hrec with ⟨sFin, hrFin, hrej⟩
                  exact ⟨sFin, Reaches.weaken (Reaches.trans hrMid hrFin) (by omega), hrej⟩
              | ok ec' eo' ef' =>
                  rw [hrest] at hrec
                  rcases hrec with ⟨sFin, hrFin, hex⟩
                  exact ⟨sFin, Reaches.weaken (Reaches.trans hrMid hrFin) (by omega), hex⟩

-- Epilogue from `pc = 0x123` (`cmp r10, 1` -> `-6` or write `[rdx]`, `[rdx+8]`, return `0`).
private theorem elf_epilogue_step {auth initRegs initMem outPtr execCount execOff execFsz st}
    (hecBound : execCount ≤ 16)
    (hout : MemWritableRange auth outPtr 16)
    (hex : ElfExitState initRegs initMem outPtr execCount execOff execFsz st) :
    if execCount == 1 then
      ∃ s', Reaches elf64LoaderAuditBytes auth st s' 6 ∧
        s'.halted = true ∧ s'.faulted = false ∧ s'.regs .rax = 0#64 ∧
        s'.mem = writeU64 (writeU64 initMem outPtr execOff) (outPtr + 8#64) execFsz ∧
        AbiPreserved initRegs s'.regs
    else
      ∃ s', Reaches elf64LoaderAuditBytes auth st s' 4 ∧
        ElfHaltedReject initRegs initMem ERR_EXEC_COUNT s' := by
  have hs1 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hex.halted_eq hex.faulted_eq
    (by rw [hex.pc_eq]; exact dElf_123)
  let s1 := execInstr auth (.cmp64RI8 .r10 0x01#8) 0x127 st
  have hs2 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s1)
    (by simp [s1, execInstr, hex.halted_eq]) (by simp [s1, execInstr, hex.faulted_eq]) dElf_127
  let s2 := execInstr auth (.jcc .ne 0x15b) 0x129 s1
  have hr_2 : Reaches elf64LoaderAuditBytes auth st s2 2 :=
    Reaches.trans (Reaches.step hs1) (Reaches.step hs2)
  have hzf : s1.flags.zf = (execCount == 1) := by
    simp only [s1, execInstr, cmpFlags64, hex.r10_eq]
    have hse : BitVec.signExtend 64 0x01#8 = 1#64 := rfl
    rw [hse]
    cases hc : (execCount == 1)
    · simp only [beq_eq_false_iff_ne] at hc
      apply beq_false_of_ne
      intro heq
      have hnat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at hnat
      omega
    · simp only [beq_iff_eq] at hc; subst hc; rfl
  by_cases h1 : execCount = 1
  · simp only [h1, beq_self_eq_true, ↓reduceIte]
    have hpc2 : s2.pc = 0x129 := by simp [s2, execInstr, hzf, h1]
    have hw0 : canWriteRange auth outPtr 8 = true := canWriteRange_base hout (by omega)
    have hw8 : canWriteRange auth (outPtr + 8#64) 8 = true := canWriteRange_of_subrange hout (by omega)
    have hs3 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s2)
      (by simp [s2, s1, execInstr, hex.halted_eq]) (by simp [s2, s1, execInstr, hex.faulted_eq]) (by rw [hpc2]; exact dElf_129)
    let s3 := execInstr auth (.mov64Store .rdx .rdi 0) 0x12c s2
    have hs3_ok : s3.halted = false ∧ s3.faulted = false ∧ s3.pc = 0x12c ∧
        s3.mem = writeU64 initMem outPtr execOff ∧ s3.regs .rdx = outPtr ∧ s3.regs .r11 = execFsz := by
      simp [s3, s2, s1, execInstr, hex.halted_eq, hex.faulted_eq, hex.rdx_eq, hex.rdi_eq, hex.r11_eq, hex.mem_eq, hw0]
    have hs4 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs3_ok.1 hs3_ok.2.1 (by rw [hs3_ok.2.2.1]; exact dElf_12c)
    let s4 := execInstr auth (.mov64Store .rdx .r11 8) 0x130 s3
    have hs4_ok : s4.halted = false ∧ s4.faulted = false ∧ s4.pc = 0x130 ∧
        s4.mem = writeU64 (writeU64 initMem outPtr execOff) (outPtr + 8#64) execFsz := by
      simp [s4, execInstr, hs3_ok.1, hs3_ok.2.1, hs3_ok.2.2.2.1, hs3_ok.2.2.2.2.1, hs3_ok.2.2.2.2.2, hw8]
    have hs5 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs4_ok.1 hs4_ok.2.1 (by rw [hs4_ok.2.2.1]; exact dElf_130)
    let s5 := execInstr auth (.xor32RR .rax .rax) 0x132 s4
    have hs6 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s5)
      (by simp [s5, execInstr, hs4_ok.1]) (by simp [s5, execInstr, hs4_ok.2.1]) dElf_132
    let s6 := execInstr auth .ret 0x133 s5
    have hr_6 : Reaches elf64LoaderAuditBytes auth st s6 6 :=
      Reaches.trans hr_2 (Reaches.trans (Reaches.step hs3)
        (Reaches.trans (Reaches.step hs4) (Reaches.trans (Reaches.step hs5) (Reaches.step hs6))))
    refine ⟨s6, hr_6, rfl, by simp [s6, s5, execInstr, hs4_ok.2.1], ?_,
      by simp [s6, s5, execInstr, hs4_ok.2.2.2], ?_⟩
    · simp [s6, s5, execInstr, setReg32, setReg]
    · have ha4 : AbiPreserved initRegs s4.regs := by
        simpa [s4, s3, s2, s1, execInstr, hex.rdx_eq, hs3_ok.2.2.2.2.1, hw0, hw8] using hex.abi_ok
      simpa [s6, s5, execInstr] using abiPreserved_setReg ha4 (r := .rax) rfl (by decide)
  · have h1b : (execCount == 1) = false := beq_false_of_ne h1
    simp only [h1b, Bool.false_eq_true, ↓reduceIte]
    have hpc2 : s2.pc = 0x15b := by simp [s2, execInstr, hzf, h1b]
    have he := elf_err_exit_6 (auth := auth) (st := s2)
      (by simp [s2, s1, execInstr, hex.halted_eq]) (by simp [s2, s1, execInstr, hex.faulted_eq]) hpc2
    refine ⟨_, Reaches.trans hr_2 he, rfl, by simp [s2, s1, execInstr, hex.faulted_eq],
      by simp [setReg], by simp [s2, s1, execInstr, hex.mem_eq],
      abiPreserved_setReg hex.abi_ok (r := .rax) rfl (by decide)⟩

-- Header validation block (`pc = 0x000` -> either halted `-1` or `ElfLoopState` at `pc = 0x096`).
private theorem elf_header_phase {auth initRegs initMem elfPtr elfLen outPtr}
    (hrdi : initRegs .rdi = elfPtr) (hrsi : initRegs .rsi = elfLen) (hrdx : initRegs .rdx = outPtr)
    (helf : MemReadableRange auth elfPtr elfLen.toNat) :
    if elf64HeaderOk initMem elfPtr elfLen then
      ∃ s', Reaches elf64LoaderAuditBytes auth (initAbiState initRegs initMem) s' 36 ∧
        ElfLoopState initRegs initMem elfLen outPtr
          (elfPtr + readU64 initMem (elfPtr + 32#64))
          (readU16 initMem (elfPtr + 56#64)).toNat 0 0#64 0#64 s'
    else
      ∃ s', Reaches elf64LoaderAuditBytes auth (initAbiState initRegs initMem) s' 34 ∧
        ElfHaltedReject initRegs initMem ERR_BAD_HEADER s' := by
  let s0 := initAbiState initRegs initMem
  have habi0 : AbiPreserved initRegs s0.regs := ⟨fun _ _ => rfl, rfl⟩
  -- Check 1: elf_len < 64 (`0x000`, `0x004`)
  have hs1 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s0) rfl rfl dElf_000
  let s1 := execInstr auth (.cmp64RI8 .rsi 0x40#8) 0x004 s0
  have hs2 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s1) rfl rfl dElf_004
  let s2 := execInstr auth (.jcc .b 0x133) 0x00a s1
  have hr_2 : Reaches elf64LoaderAuditBytes auth s0 s2 2 := Reaches.trans (Reaches.step hs1) (Reaches.step hs2)
  have hcf1 : s1.flags.cf = decide (elfLen.toNat < 64) := by
    simp [s1, s0, initAbiState, execInstr, cmpFlags64, hrsi, BitVec.ult]
  unfold elf64HeaderOk
  by_cases hlen : elfLen.toNat < 64
  · simp only [hlen, ↓reduceIte]
    have hpc2 : s2.pc = 0x133 := by simp [s2, execInstr, hcf1, hlen]
    have he := elf_err_exit_1 (auth := auth) (st := s2) rfl rfl hpc2
    refine ⟨_, Reaches.weaken (Reaches.trans hr_2 he) (by omega),
      rfl, rfl, by simp [setReg], rfl, abiPreserved_setReg habi0 (r := .rax) rfl (by decide)⟩
  · simp only [hlen, ↓reduceIte]
    have hpc2 : s2.pc = 0x00a := by simp [s2, execInstr, hcf1, hlen]
    -- Now elfLen >= 64, so ALL header byte reads `[0..64)` are authorized!
    have hrm0  : canReadRange auth elfPtr 4 = true := canReadRange_base helf (by omega)
    have hrm4  : canReadRange auth (elfPtr + 4#64) 1 = true := canReadRange_of_subrange helf (by omega)
    have hrm5  : canReadRange auth (elfPtr + 5#64) 1 = true := canReadRange_of_subrange helf (by omega)
    have hrm18 : canReadRange auth (elfPtr + 18#64) 2 = true := canReadRange_of_subrange helf (by omega)
    have hrm32 : canReadRange auth (elfPtr + 32#64) 8 = true := canReadRange_of_subrange helf (by omega)
    have hrm54 : canReadRange auth (elfPtr + 54#64) 2 = true := canReadRange_of_subrange helf (by omega)
    have hrm56 : canReadRange auth (elfPtr + 56#64) 2 = true := canReadRange_of_subrange helf (by omega)
    -- Check 2: magic == 0x464c457f (`0x00a..0x011`)
    have hs3 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s2) rfl rfl (by rw [hpc2]; exact dElf_00a)
    let s3 := execInstr auth (.mov32Mem .rax .rdi 0) 0x00c s2
    have hs3_ok : s3.halted = false ∧ s3.faulted = false ∧ s3.pc = 0x00c := by
      simp [s3, s2, s1, s0, initAbiState, execInstr, hrdi, hrm0]
    have hs4 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs3_ok.1 hs3_ok.2.1 (by rw [hs3_ok.2.2]; exact dElf_00c)
    let s4 := execInstr auth (.cmp32RI32 .rax 0x464c457f#32) 0x011 s3
    have hs5 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s4)
      (by simp [s4, execInstr, hs3_ok.1]) (by simp [s4, execInstr, hs3_ok.2.1]) dElf_011
    let s5 := execInstr auth (.jcc .ne 0x133) 0x017 s4
    have hr_5 : Reaches elf64LoaderAuditBytes auth s0 s5 5 :=
      Reaches.trans hr_2 (Reaches.trans (Reaches.step hs3) (Reaches.trans (Reaches.step hs4) (Reaches.step hs5)))
    have habi5 : AbiPreserved initRegs s5.regs := by
      simpa [s5, s4, s3, s2, s1, s0, initAbiState, execInstr, hrdi, hrm0] using
        abiPreserved_setReg32 habi0 (r := .rax) rfl (by decide)
    have hzf4 : s4.flags.zf = (readU32 initMem elfPtr == ELF_MAGIC_U32) := by
      simp [s4, s3, s2, s1, s0, initAbiState, execInstr, cmpFlags32, hrdi, hrm0, setReg32, setReg,
            lo32_zeroExtend64_u32, ELF_MAGIC_U32]
    by_cases hmag : readU32 initMem elfPtr = ELF_MAGIC_U32
    · simp only [hmag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hpc5 : s5.pc = 0x017 := by simp [s5, execInstr, hzf4, hmag]
      -- Check 3: class == 2 (`0x017..0x01e`)
      have hs6 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s5)
        (by simp [s5, s4, execInstr, hs3_ok.1]) (by simp [s5, s4, execInstr, hs3_ok.2.1]) (by rw [hpc5]; exact dElf_017)
      let s6 := execInstr auth (.movzblMem .rax .rdi 4) 0x01b s5
      have hs5_rdi : s5.regs .rdi = elfPtr := by simp [s5, s4, s3, s2, s1, s0, initAbiState, execInstr, hrdi, hrm0, setReg32, setReg]
      have hs5_mem : s5.mem = initMem := by simp [s5, s4, s3, s2, s1, s0, initAbiState, execInstr, hrdi, hrm0]
      have hs6_ok : s6.halted = false ∧ s6.faulted = false ∧ s6.pc = 0x01b := by
        simp only [s6, execInstr, hs5_rdi, hrm4, ↓reduceIte]; simp [s5, s4, execInstr, hs3_ok.1, hs3_ok.2.1]
      have hs7 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs6_ok.1 hs6_ok.2.1 (by rw [hs6_ok.2.2]; exact dElf_01b)
      let s7 := execInstr auth (.cmp32RI8 .rax 0x02#8) 0x01e s6
      have hs8 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s7)
        (by simp [s7, execInstr, hs6_ok.1]) (by simp [s7, execInstr, hs6_ok.2.1]) dElf_01e
      let s8 := execInstr auth (.jcc .ne 0x133) 0x024 s7
      have hr_8 : Reaches elf64LoaderAuditBytes auth s0 s8 8 :=
        Reaches.trans hr_5 (Reaches.trans (Reaches.step hs6) (Reaches.trans (Reaches.step hs7) (Reaches.step hs8)))
      have habi8 : AbiPreserved initRegs s8.regs := by
        simpa [s8, s7, s6, execInstr, hs5_rdi, hrm4] using abiPreserved_setReg habi5 (r := .rax) rfl (by decide)
      have hzf7 : s7.flags.zf = (readU8 initMem (elfPtr + 4#64) == 2) := by
        simp only [s7, s6, execInstr, cmpFlags32, hs5_rdi, hrm4, ↓reduceIte, hs5_mem, setReg,
          lo32_zeroExtend64_u8]
        exact u8_zext32_eq_iff _ 2
      by_cases hcls : readU8 initMem (elfPtr + 4#64) = 2
      · simp only [hcls, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hpc8 : s8.pc = 0x024 := by simp [s8, execInstr, hzf7, hcls]
        have hs8_rdi : s8.regs .rdi = elfPtr := by simp [s8, s7, s6, execInstr, hs5_rdi, hrm4, setReg]
        have hs8_mem : s8.mem = initMem := by simp [s8, s7, s6, execInstr, hs5_rdi, hs5_mem, hrm4]
        -- Check 4: data == 1 (`0x024..0x02b`)
        have hs9 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s8)
          (by simp [s8, s7, execInstr, hs6_ok.1]) (by simp [s8, s7, execInstr, hs6_ok.2.1]) (by rw [hpc8]; exact dElf_024)
        let s9 := execInstr auth (.movzblMem .rax .rdi 5) 0x028 s8
        have hs9_ok : s9.halted = false ∧ s9.faulted = false ∧ s9.pc = 0x028 := by
          simp only [s9, execInstr, hs8_rdi, hrm5, ↓reduceIte]; simp [s8, s7, execInstr, hs6_ok.1, hs6_ok.2.1]
        have hs10 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs9_ok.1 hs9_ok.2.1 (by rw [hs9_ok.2.2]; exact dElf_028)
        let s10 := execInstr auth (.cmp32RI8 .rax 0x01#8) 0x02b s9
        have hs11 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s10)
          (by simp [s10, execInstr, hs9_ok.1]) (by simp [s10, execInstr, hs9_ok.2.1]) dElf_02b
        let s11 := execInstr auth (.jcc .ne 0x133) 0x031 s10
        have hr_11 : Reaches elf64LoaderAuditBytes auth s0 s11 11 :=
          Reaches.trans hr_8 (Reaches.trans (Reaches.step hs9) (Reaches.trans (Reaches.step hs10) (Reaches.step hs11)))
        have habi11 : AbiPreserved initRegs s11.regs := by
          simpa [s11, s10, s9, execInstr, hs8_rdi, hrm5] using abiPreserved_setReg habi8 (r := .rax) rfl (by decide)
        have hzf10 : s10.flags.zf = (readU8 initMem (elfPtr + 5#64) == 1) := by
          simp only [s10, s9, execInstr, cmpFlags32, hs8_rdi, hrm5, ↓reduceIte, hs8_mem, setReg,
            lo32_zeroExtend64_u8]
          exact u8_zext32_eq_iff _ 1
        by_cases hdat : readU8 initMem (elfPtr + 5#64) = 1
        · simp only [hdat, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have hpc11 : s11.pc = 0x031 := by simp [s11, execInstr, hzf10, hdat]
          have hs11_rdi : s11.regs .rdi = elfPtr := by simp [s11, s10, s9, execInstr, hs8_rdi, hrm5, setReg]
          have hs11_mem : s11.mem = initMem := by simp [s11, s10, s9, execInstr, hs8_rdi, hs8_mem, hrm5]
          -- Check 5: e_machine == 62 (`0x031..0x038`)
          have hs12 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s11)
            (by simp [s11, s10, execInstr, hs9_ok.1]) (by simp [s11, s10, execInstr, hs9_ok.2.1]) (by rw [hpc11]; exact dElf_031)
          let s12 := execInstr auth (.movzwlMem .rax .rdi 18) 0x035 s11
          have hs12_ok : s12.halted = false ∧ s12.faulted = false ∧ s12.pc = 0x035 := by
            simp only [s12, execInstr, hs11_rdi, hrm18, ↓reduceIte]; simp [s11, s10, execInstr, hs9_ok.1, hs9_ok.2.1]
          have hs13 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs12_ok.1 hs12_ok.2.1 (by rw [hs12_ok.2.2]; exact dElf_035)
          let s13 := execInstr auth (.cmp32RI8 .rax 0x3e#8) 0x038 s12
          have hs14 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s13)
            (by simp [s13, execInstr, hs12_ok.1]) (by simp [s13, execInstr, hs12_ok.2.1]) dElf_038
          let s14 := execInstr auth (.jcc .ne 0x133) 0x03e s13
          have hr_14 : Reaches elf64LoaderAuditBytes auth s0 s14 14 :=
            Reaches.trans hr_11 (Reaches.trans (Reaches.step hs12) (Reaches.trans (Reaches.step hs13) (Reaches.step hs14)))
          have habi14 : AbiPreserved initRegs s14.regs := by
            simpa [s14, s13, s12, execInstr, hs11_rdi, hrm18] using abiPreserved_setReg habi11 (r := .rax) rfl (by decide)
          have hzf13 : s13.flags.zf = (readU16 initMem (elfPtr + 18#64) == 62#16) := by
            simp only [s13, s12, execInstr, cmpFlags32, hs11_rdi, hrm18, ↓reduceIte, hs11_mem, setReg,
              lo32_zeroExtend64_u16]
            exact u16_zext32_eq_iff _ 62#16
          by_cases hmach : readU16 initMem (elfPtr + 18#64) = 62#16
          · simp only [hmach, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have hpc14 : s14.pc = 0x03e := by simp [s14, execInstr, hzf13, hmach]
            have hs14_rdi : s14.regs .rdi = elfPtr := by simp [s14, s13, s12, execInstr, hs11_rdi, hrm18, setReg]
            have hs14_mem : s14.mem = initMem := by simp [s14, s13, s12, execInstr, hs11_rdi, hs11_mem, hrm18]
            -- Check 6: e_phentsize == 56 (`0x03e..0x045`)
            have hs15 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s14)
              (by simp [s14, s13, execInstr, hs12_ok.1]) (by simp [s14, s13, execInstr, hs12_ok.2.1]) (by rw [hpc14]; exact dElf_03e)
            let s15 := execInstr auth (.movzwlMem .rax .rdi 54) 0x042 s14
            have hs15_ok : s15.halted = false ∧ s15.faulted = false ∧ s15.pc = 0x042 := by
              simp only [s15, execInstr, hs14_rdi, hrm54, ↓reduceIte]; simp [s14, s13, execInstr, hs12_ok.1, hs12_ok.2.1]
            have hs16 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs15_ok.1 hs15_ok.2.1 (by rw [hs15_ok.2.2]; exact dElf_042)
            let s16 := execInstr auth (.cmp32RI8 .rax 0x38#8) 0x045 s15
            have hs17 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s16)
              (by simp [s16, execInstr, hs15_ok.1]) (by simp [s16, execInstr, hs15_ok.2.1]) dElf_045
            let s17 := execInstr auth (.jcc .ne 0x133) 0x04b s16
            have hr_17 : Reaches elf64LoaderAuditBytes auth s0 s17 17 :=
              Reaches.trans hr_14 (Reaches.trans (Reaches.step hs15) (Reaches.trans (Reaches.step hs16) (Reaches.step hs17)))
            have habi17 : AbiPreserved initRegs s17.regs := by
              simpa [s17, s16, s15, execInstr, hs14_rdi, hrm54] using abiPreserved_setReg habi14 (r := .rax) rfl (by decide)
            have hzf16 : s16.flags.zf = (readU16 initMem (elfPtr + 54#64) == 56#16) := by
              simp only [s16, s15, execInstr, cmpFlags32, hs14_rdi, hrm54, ↓reduceIte, hs14_mem, setReg,
                lo32_zeroExtend64_u16]
              exact u16_zext32_eq_iff _ 56#16
            by_cases hphes : readU16 initMem (elfPtr + 54#64) = 56#16
            · simp only [hphes, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              have hpc17 : s17.pc = 0x04b := by simp [s17, execInstr, hzf16, hphes]
              have hs17_rdi : s17.regs .rdi = elfPtr := by simp [s17, s16, s15, execInstr, hs14_rdi, hrm54, setReg]
              have hs17_mem : s17.mem = initMem := by simp [s17, s16, s15, execInstr, hs14_rdi, hs14_mem, hrm54]
              -- Check 7: e_phnum != 0 && e_phnum <= 16 (`0x04b..0x05c`)
              have hs18 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s17)
                (by simp [s17, s16, execInstr, hs15_ok.1]) (by simp [s17, s16, execInstr, hs15_ok.2.1]) (by rw [hpc17]; exact dElf_04b)
              let s18 := execInstr auth (.movzwlMem .rcx .rdi 56) 0x04f s17
              have hs18_ok : s18.halted = false ∧ s18.faulted = false ∧ s18.pc = 0x04f := by
                simp only [s18, execInstr, hs17_rdi, hrm56, ↓reduceIte]; simp [s17, s16, execInstr, hs15_ok.1, hs15_ok.2.1]
              have hs19 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs18_ok.1 hs18_ok.2.1 (by rw [hs18_ok.2.2]; exact dElf_04f)
              let s19 := execInstr auth (.test64RR .rcx .rcx) 0x052 s18
              have hs20 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s19)
                (by simp [s19, execInstr, hs18_ok.1]) (by simp [s19, execInstr, hs18_ok.2.1]) dElf_052
              let s20 := execInstr auth (.jcc .e 0x133) 0x058 s19
              have hr_20 : Reaches elf64LoaderAuditBytes auth s0 s20 20 :=
                Reaches.trans hr_17 (Reaches.trans (Reaches.step hs18) (Reaches.trans (Reaches.step hs19) (Reaches.step hs20)))
              have habi20 : AbiPreserved initRegs s20.regs := by
                simpa [s20, s19, s18, execInstr, hs17_rdi, hrm56] using abiPreserved_setReg habi17 (r := .rcx) rfl (by decide)
              let phnum := (readU16 initMem (elfPtr + 56#64)).toNat
              have hrcx18 : s18.regs .rcx = BitVec.ofNat 64 phnum := by
                simp only [s18, execInstr, hs17_rdi, hrm56, ↓reduceIte, hs17_mem, setReg]
                apply BitVec.eq_of_toNat_eq
                simp [phnum, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show (readU16 initMem (elfPtr + 56#64)).toNat < 2^64 by omega)]
              have hzf19 : s19.flags.zf = (phnum == 0) := by
                simp only [s19, execInstr, hrcx18, BitVec.and_self]
                cases hp0 : (phnum == 0)
                · simp only [beq_eq_false_iff_ne] at hp0
                  apply beq_false_of_ne
                  intro heq
                  have hnat := congrArg BitVec.toNat heq
                  simp only [BitVec.toNat_ofNat] at hnat
                  have hlt : phnum < 2 ^ 64 := by
                    have := (readU16 initMem (elfPtr + 56#64)).isLt; omega
                  omega
                · simp only [beq_iff_eq] at hp0; rw [hp0]; rfl
              by_cases hph0 : phnum = 0
              · simp only [phnum] at hph0
                simp only [hph0, beq_self_eq_true, Bool.true_or, ↓reduceIte]
                have hpc20 : s20.pc = 0x133 := by simp [s20, execInstr, hzf19, phnum, hph0]
                have he := elf_err_exit_1 (auth := auth) (st := s20)
                  (by simp [s20, s19, execInstr, hs18_ok.1]) (by simp [s20, s19, execInstr, hs18_ok.2.1]) hpc20
                refine ⟨_, Reaches.weaken (Reaches.trans hr_20 he) (by omega), rfl,
                  by simp [s20, s19, execInstr, hs18_ok.2.1], by simp [setReg],
                  by simp [s20, s19, s18, execInstr, hs17_rdi, hs17_mem, hrm56],
                  abiPreserved_setReg habi20 (r := .rax) rfl (by decide)⟩
              · have hph0_b : (phnum == 0) = false := beq_false_of_ne hph0
                have hpc20 : s20.pc = 0x058 := by simp [s20, execInstr, hzf19, hph0_b]
                have hs21 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s20)
                  (by simp [s20, s19, execInstr, hs18_ok.1]) (by simp [s20, s19, execInstr, hs18_ok.2.1]) (by rw [hpc20]; exact dElf_058)
                let s21 := execInstr auth (.cmp64RI8 .rcx 0x10#8) 0x05c s20
                have hs22 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s21)
                  (by simp [s21, s20, s19, execInstr, hs18_ok.1]) (by simp [s21, s20, s19, execInstr, hs18_ok.2.1]) dElf_05c
                let s22 := execInstr auth (.jcc .a 0x133) 0x062 s21
                have hr_22 : Reaches elf64LoaderAuditBytes auth s0 s22 22 :=
                  Reaches.trans hr_20 (Reaches.trans (Reaches.step hs21) (Reaches.step hs22))
                have hfl21 : evalCond .a s21.flags = decide (phnum > 16) := by
                  simp only [s21, s20, s19, execInstr, evalCond, cmpFlags64, hrcx18]
                  rw [bv_ugt_iff]
                  have hlt : phnum < 2 ^ 64 := by
                    have := (readU16 initMem (elfPtr + 56#64)).isLt; omega
                  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
                by_cases hph16 : phnum > 16
                · have hph0_b' : ((readU16 initMem (elfPtr + 56#64)).toNat == 0) = false := hph0_b
                  have hph16' : (readU16 initMem (elfPtr + 56#64)).toNat > 16 := hph16
                  simp only [hph0_b', Bool.false_or, decide_eq_true hph16', ↓reduceIte]
                  have hpc22 : s22.pc = 0x133 := by simp only [s22, execInstr, hfl21, decide_eq_true hph16, ↓reduceIte]
                  have he := elf_err_exit_1 (auth := auth) (st := s22)
                    (by simp [s22, s21, s20, s19, execInstr, hs18_ok.1])
                    (by simp [s22, s21, s20, s19, execInstr, hs18_ok.2.1]) hpc22
                  refine ⟨_, Reaches.weaken (Reaches.trans hr_22 he) (by omega), rfl,
                    by simp [s22, s21, s20, s19, execInstr, hs18_ok.2.1], by simp [setReg],
                    by simp [s22, s21, s20, s19, s18, execInstr, hs17_rdi, hs17_mem, hrm56],
                    abiPreserved_setReg habi20 (r := .rax) rfl (by decide)⟩
                · have hph0_b' : ((readU16 initMem (elfPtr + 56#64)).toNat == 0) = false := hph0_b
                  have hph16' : ¬ ((readU16 initMem (elfPtr + 56#64)).toNat > 16) := hph16
                  simp only [hph0_b', Bool.false_or, decide_eq_false hph16', Bool.false_eq_true, ↓reduceIte]
                  have hpc22 : s22.pc = 0x062 := by simp only [s22, execInstr, hfl21, decide_eq_false hph16, Bool.false_eq_true, ↓reduceIte]
                  have hs22_rdi : s22.regs .rdi = elfPtr := by simp [s22, s21, s20, s19, s18, execInstr, hs17_rdi, hrm56, setReg]
                  have hs22_mem : s22.mem = initMem := by simp [s22, s21, s20, s19, s18, execInstr, hs17_rdi, hs17_mem, hrm56]
                  -- Check 8: e_phoff != 0 && e_phoff <= elf_len (`0x062..0x072`)
                  have hs23 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s22)
                    (by simp [s22, s21, s20, s19, execInstr, hs18_ok.1])
                    (by simp [s22, s21, s20, s19, execInstr, hs18_ok.2.1]) (by rw [hpc22]; exact dElf_062)
                  let s23 := execInstr auth (.mov64Mem .r8 .rdi 32) 0x066 s22
                  have hs23_ok : s23.halted = false ∧ s23.faulted = false ∧ s23.pc = 0x066 := by
                    simp only [s23, execInstr, hs22_rdi, hrm32, ↓reduceIte]; simp [s22, s21, s20, s19, execInstr, hs18_ok.1, hs18_ok.2.1]
                  have hs24 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) hs23_ok.1 hs23_ok.2.1 (by rw [hs23_ok.2.2]; exact dElf_066)
                  let s24 := execInstr auth (.test64RR .r8 .r8) 0x069 s23
                  have hs25 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s24)
                    (by simp [s24, execInstr, hs23_ok.1]) (by simp [s24, execInstr, hs23_ok.2.1]) dElf_069
                  let s25 := execInstr auth (.jcc .e 0x133) 0x06f s24
                  have hr_25 : Reaches elf64LoaderAuditBytes auth s0 s25 25 :=
                    Reaches.trans hr_22 (Reaches.trans (Reaches.step hs23) (Reaches.trans (Reaches.step hs24) (Reaches.step hs25)))
                  have habi22 : AbiPreserved initRegs s22.regs := by
                    simpa [s22, s21, execInstr] using habi20
                  have habi25 : AbiPreserved initRegs s25.regs := by
                    simpa [s25, s24, s23, execInstr, hs22_rdi, hrm32] using abiPreserved_setReg habi22 (r := .r8) rfl (by decide)
                  let phoff := readU64 initMem (elfPtr + 32#64)
                  have hr8_23 : s23.regs .r8 = phoff := by
                    simp [s23, execInstr, hs22_rdi, hrm32, hs22_mem, setReg, phoff]
                  have hzf24 : s24.flags.zf = (phoff == 0#64) := by
                    simp [s24, execInstr, hr8_23, BitVec.and_self]
                  by_cases hpo0 : phoff = 0#64
                  · simp only [phoff] at hpo0
                    simp only [hpo0, beq_self_eq_true, ↓reduceIte]
                    have hpc25 : s25.pc = 0x133 := by simp [s25, execInstr, hzf24, phoff, hpo0]
                    have he := elf_err_exit_1 (auth := auth) (st := s25)
                      (by simp [s25, s24, execInstr, hs23_ok.1]) (by simp [s25, s24, execInstr, hs23_ok.2.1]) hpc25
                    refine ⟨_, Reaches.weaken (Reaches.trans hr_25 he) (by omega), rfl,
                      by simp [s25, s24, execInstr, hs23_ok.2.1], by simp [setReg],
                      by simp [s25, s24, s23, execInstr, hs22_rdi, hs22_mem, hrm32],
                      abiPreserved_setReg habi25 (r := .rax) rfl (by decide)⟩
                  · have hpo0_b : (phoff == 0#64) = false := beq_false_of_ne hpo0
                    have hpo0_b' : (readU64 initMem (elfPtr + 32#64) == 0#64) = false := hpo0_b
                    simp only [hpo0_b', Bool.false_eq_true, ↓reduceIte]
                    have hpc25 : s25.pc = 0x06f := by simp [s25, execInstr, hzf24, hpo0_b]
                    have hs25_rsi : s25.regs .rsi = elfLen := by
                      simp [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11,
                            s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, initAbiState, execInstr,
                            hrdi, hrsi, hs5_rdi, hs8_rdi, hs11_rdi, hs14_rdi, hs17_rdi, hs22_rdi,
                            hrm0, hrm4, hrm5, hrm18, hrm54, hrm56, hrm32, setReg32, setReg]
                    have hs26 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s25)
                      (by simp [s25, s24, execInstr, hs23_ok.1]) (by simp [s25, s24, execInstr, hs23_ok.2.1]) (by rw [hpc25]; exact dElf_06f)
                    let s26 := execInstr auth (.cmp64RR .r8 .rsi) 0x072 s25
                    have hs27 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s26)
                      (by simp [s26, s25, s24, execInstr, hs23_ok.1]) (by simp [s26, s25, s24, execInstr, hs23_ok.2.1]) dElf_072
                    let s27 := execInstr auth (.jcc .a 0x133) 0x078 s26
                    have hr_27 : Reaches elf64LoaderAuditBytes auth s0 s27 27 :=
                      Reaches.trans hr_25 (Reaches.trans (Reaches.step hs26) (Reaches.step hs27))
                    have hfl26 : evalCond .a s26.flags = decide (phoff.toNat > elfLen.toNat) := by
                      simp only [s26, s25, s24, execInstr, evalCond, cmpFlags64, hr8_23,
                        show s23.regs .rsi = elfLen by simpa [s25, s24, execInstr] using hs25_rsi]
                      exact bv_ugt_iff _ _
                    by_cases hpoo : phoff.toNat > elfLen.toNat
                    · have hpoo' : (readU64 initMem (elfPtr + 32#64)).toNat > elfLen.toNat := hpoo
                      simp only [hpoo', ↓reduceIte]
                      have hpc27 : s27.pc = 0x133 := by simp only [s27, execInstr, hfl26, decide_eq_true hpoo, ↓reduceIte]
                      have he := elf_err_exit_1 (auth := auth) (st := s27)
                        (by simp [s27, s26, s25, s24, execInstr, hs23_ok.1])
                        (by simp [s27, s26, s25, s24, execInstr, hs23_ok.2.1]) hpc27
                      refine ⟨_, Reaches.weaken (Reaches.trans hr_27 he) (by omega), rfl,
                        by simp [s27, s26, s25, s24, execInstr, hs23_ok.2.1], by simp [setReg],
                        by simp [s27, s26, s25, s24, s23, execInstr, hs22_rdi, hs22_mem, hrm32],
                        abiPreserved_setReg habi25 (r := .rax) rfl (by decide)⟩
                    · have hpoo' : ¬ ((readU64 initMem (elfPtr + 32#64)).toNat > elfLen.toNat) := hpoo
                      simp only [hpoo', ↓reduceIte]
                      have hpc27 : s27.pc = 0x078 := by simp only [s27, execInstr, hfl26, decide_eq_false hpoo, Bool.false_eq_true, ↓reduceIte]
                      -- Check 9: phnum * 56 <= elfLen - phoff (`0x078..0x085`)
                      have hs28 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s27)
                        (by simp [s27, s26, s25, s24, execInstr, hs23_ok.1])
                        (by simp [s27, s26, s25, s24, execInstr, hs23_ok.2.1]) (by rw [hpc27]; exact dElf_078)
                      let s28 := execInstr auth (.mov64RR .rax .rsi) 0x07b s27
                      have hs29 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s28)
                        (by simp [s28, s27, s26, s25, s24, execInstr, hs23_ok.1])
                        (by simp [s28, s27, s26, s25, s24, execInstr, hs23_ok.2.1]) dElf_07b
                      let s29 := execInstr auth (.sub64RR .rax .r8) 0x07e s28
                      have hs30 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s29)
                        (by simp [s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.1])
                        (by simp [s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.2.1]) dElf_07e
                      let s30 := execInstr auth (.imul64RRI8 .r9 .rcx 0x38#8) 0x082 s29
                      have hs31 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s30)
                        (by simp [s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.1])
                        (by simp [s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.2.1]) dElf_082
                      let s31 := execInstr auth (.cmp64RR .r9 .rax) 0x085 s30
                      have hs32 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s31)
                        (by simp [s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.1])
                        (by simp [s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.2.1]) dElf_085
                      let s32 := execInstr auth (.jcc .a 0x133) 0x08b s31
                      have hr_32 : Reaches elf64LoaderAuditBytes auth s0 s32 32 :=
                        Reaches.trans hr_27 (Reaches.trans (Reaches.step hs28)
                          (Reaches.trans (Reaches.step hs29)
                            (Reaches.trans (Reaches.step hs30)
                              (Reaches.trans (Reaches.step hs31) (Reaches.step hs32)))))
                      have habi32 : AbiPreserved initRegs s32.regs := by
                        have ha27 : AbiPreserved initRegs s27.regs := by
                          simpa [s27, s26, execInstr] using habi25
                        have ha28 : AbiPreserved initRegs s28.regs := by
                          simpa [s28, execInstr] using abiPreserved_setReg ha27 (r := .rax) rfl (by decide)
                        have ha29 : AbiPreserved initRegs s29.regs := by
                          simpa [s29, execInstr] using abiPreserved_setReg ha28 (r := .rax) rfl (by decide)
                        have ha30 : AbiPreserved initRegs s30.regs := by
                          simpa [s30, execInstr] using abiPreserved_setReg ha29 (r := .r9) rfl (by decide)
                        simpa [s32, s31, execInstr] using ha30
                      have hrax29 : s29.regs .rax = elfLen - phoff := by
                        simp [s29, s28, s27, s26, execInstr, setReg, hs25_rsi,
                              show s25.regs .r8 = phoff by simpa [s25, s24, execInstr] using hr8_23]
                      have hrcx29 : s29.regs .rcx = BitVec.ofNat 64 phnum := by
                        have hrcx23 : s23.regs .rcx = BitVec.ofNat 64 phnum := by
                          simp only [s23, execInstr, hs22_rdi, hrm32, ↓reduceIte, setReg, reduceCtorEq]
                          simp [s22, s21, s20, s19, execInstr, hrcx18]
                        simp [s29, s28, s27, s26, s25, s24, execInstr, setReg, hrcx23]
                      have hr9_30 : s30.regs .r9 = BitVec.ofNat 64 (phnum * 56) := by
                        simp only [s30, execInstr, setReg, ↓reduceIte, hrcx29]
                        apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
                        have h56 : (BitVec.signExtend 64 0x38#8).toNat = 56 := rfl
                        rw [h56]; omega
                      have hrem_nat : (elfLen - phoff).toNat = elfLen.toNat - phoff.toNat := by
                        have hle : phoff ≤ elfLen := by show phoff.toNat ≤ elfLen.toNat; omega
                        exact BitVec.toNat_sub_of_le hle
                      have hfl31 : evalCond .a s31.flags = decide (phnum * 56 > elfLen.toNat - phoff.toNat) := by
                        simp only [s31, execInstr, evalCond, cmpFlags64, hr9_30,
                          show s30.regs .rax = elfLen - phoff by simpa [s30, execInstr, setReg] using hrax29]
                        rw [bv_ugt_iff, hrem_nat]
                        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show phnum * 56 < 2^64 by omega)]
                      by_cases hfit : phnum * 56 ≤ elfLen.toNat - phoff.toNat
                      · have hfit' : (readU16 initMem (elfPtr + 56#64)).toNat * 56 ≤
                            elfLen.toNat - (readU64 initMem (elfPtr + 32#64)).toNat := hfit
                        simp only [decide_eq_true hfit', ↓reduceIte]
                        have hnotgt : ¬ (phnum * 56 > elfLen.toNat - phoff.toNat) := by omega
                        have hpc32 : s32.pc = 0x08b := by simp only [s32, execInstr, hfl31, decide_eq_false hnotgt, Bool.false_eq_true, ↓reduceIte]
                        -- Loop setup (`0x08b..0x093`): add r8, rdi; xor r10d; xor edi; xor r11d
                        have hs33 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s32)
                          (by simp [s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.1])
                          (by simp [s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.2.1])
                          (by rw [hpc32]; exact dElf_08b)
                        let s33 := execInstr auth (.add64RR .r8 .rdi) 0x08e s32
                        have hs34 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s33)
                          (by simp [s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.1])
                          (by simp [s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.2.1])
                          dElf_08e
                        let s34 := execInstr auth (.xor32RR .r10 .r10) 0x091 s33
                        have hs35 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s34)
                          (by simp [s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.1])
                          (by simp [s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.2.1])
                          dElf_091
                        let s35 := execInstr auth (.xor32RR .rdi .rdi) 0x093 s34
                        have hs36 := stepX86_at (code := elf64LoaderAuditBytes) (auth := auth) (st := s35)
                          (by simp [s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.1])
                          (by simp [s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.2.1])
                          dElf_093
                        let s36 := execInstr auth (.xor32RR .r11 .r11) 0x096 s35
                        have hr_36 : Reaches elf64LoaderAuditBytes auth s0 s36 36 :=
                          Reaches.trans hr_32 (Reaches.trans (Reaches.step hs33)
                            (Reaches.trans (Reaches.step hs34) (Reaches.trans (Reaches.step hs35) (Reaches.step hs36))))
                        have habi36 : AbiPreserved initRegs s36.regs := by
                          have ha33 : AbiPreserved initRegs s33.regs := by
                            simpa [s33, execInstr] using abiPreserved_setReg habi32 (r := .r8) rfl (by decide)
                          have ha34 : AbiPreserved initRegs s34.regs := by
                            simpa [s34, execInstr] using abiPreserved_setReg ha33 (r := .r10) rfl (by decide)
                          have ha35 : AbiPreserved initRegs s35.regs := by
                            simpa [s35, execInstr] using abiPreserved_setReg ha34 (r := .rdi) rfl (by decide)
                          simpa [s36, execInstr] using abiPreserved_setReg ha35 (r := .r11) rfl (by decide)
                        refine ⟨s36, hr_36, ?_⟩
                        refine ⟨?_, ?_, ?_, ?_, habi36, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                        · simp [s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.1]
                        · simp [s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.2.1]
                        · simp [s36, execInstr]
                        · simp only [s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr]
                          simp only [s23, execInstr, hs22_rdi, hrm32, ↓reduceIte, hs22_mem]
                        · simp [s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, execInstr, setReg32, setReg, hs25_rsi]
                        · have hrdx22 : s22.regs .rdx = outPtr := by
                            simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9,
                                  s8, s7, s6, s5, s4, s3, s2, s1, s0, initAbiState, execInstr,
                                  hrdi, hrdx, hs5_rdi, hs8_rdi, hs11_rdi, hs14_rdi, hs17_rdi,
                                  hrm0, hrm4, hrm5, hrm18, hrm54, hrm56, setReg32, setReg]
                          have hrdx23 : s23.regs .rdx = outPtr := by
                            simp only [s23, execInstr, hs22_rdi, hrm32, ↓reduceIte, setReg, reduceCtorEq, hrdx22]
                          simp [s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, setReg32, setReg, hrdx23]
                        · have hcomm : phoff + elfPtr = elfPtr + phoff := BitVec.add_comm phoff elfPtr
                          have hs32_r8 : s32.regs .r8 = phoff := by
                            simp [s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, setReg, hr8_23]
                          have hs32_rdi : s32.regs .rdi = elfPtr := by
                            have hrdi23 : s23.regs .rdi = elfPtr := by
                              simp only [s23, execInstr, hs22_rdi, hrm32, ↓reduceIte, setReg, reduceCtorEq]
                            simp [s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, setReg, hrdi23]
                          simp [s36, s35, s34, s33, execInstr, setReg32, setReg, hs32_r8, hs32_rdi, hcomm, phoff]
                        · simp [s36, s35, s34, s33, s32, s31, s30, execInstr, setReg32, setReg, hrcx29, phnum]
                        · simp [s36, s35, s34, execInstr, setReg32, setReg]
                        · simp [s36, s35, execInstr, setReg32, setReg]
                        · simp [s36, execInstr, setReg32, setReg]
                      · have hfit' : ¬ ((readU16 initMem (elfPtr + 56#64)).toNat * 56 ≤
                            elfLen.toNat - (readU64 initMem (elfPtr + 32#64)).toNat) := hfit
                        simp only [decide_eq_false hfit', Bool.false_eq_true, ↓reduceIte]
                        have hgt : phnum * 56 > elfLen.toNat - phoff.toNat := by omega
                        have hpc32 : s32.pc = 0x133 := by simp only [s32, execInstr, hfl31, decide_eq_true hgt, ↓reduceIte]
                        have he := elf_err_exit_1 (auth := auth) (st := s32)
                          (by simp [s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.1])
                          (by simp [s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.2.1]) hpc32
                        refine ⟨_, Reaches.weaken (Reaches.trans hr_32 he) (by omega), rfl,
                          by simp [s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr, hs23_ok.2.1],
                          by simp [setReg],
                          by simp only [s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstr]; simp only [s23, execInstr, hs22_rdi, hrm32, ↓reduceIte, hs22_mem],
                          abiPreserved_setReg habi32 (r := .rax) rfl (by decide)⟩
            · have hphes_b : (readU16 initMem (elfPtr + 54#64) != 56#16) = true := by
                simp [bne, beq_false_of_ne hphes]
              simp only [hphes_b, ↓reduceIte]
              have hpc17 : s17.pc = 0x133 := by simp [s17, execInstr, hzf16, beq_false_of_ne hphes]
              have he := elf_err_exit_1 (auth := auth) (st := s17)
                (by simp [s17, s16, execInstr, hs15_ok.1]) (by simp [s17, s16, execInstr, hs15_ok.2.1]) hpc17
              refine ⟨_, Reaches.weaken (Reaches.trans hr_17 he) (by omega), rfl,
                by simp [s17, s16, execInstr, hs15_ok.2.1], by simp [setReg],
                by simp [s17, s16, s15, execInstr, hs14_rdi, hs14_mem, hrm54],
                abiPreserved_setReg habi17 (r := .rax) rfl (by decide)⟩
          · have hmach_b : (readU16 initMem (elfPtr + 18#64) != 62#16) = true := by
              simp [bne, beq_false_of_ne hmach]
            simp only [hmach_b, ↓reduceIte]
            have hpc14 : s14.pc = 0x133 := by simp [s14, execInstr, hzf13, beq_false_of_ne hmach]
            have he := elf_err_exit_1 (auth := auth) (st := s14)
              (by simp [s14, s13, execInstr, hs12_ok.1]) (by simp [s14, s13, execInstr, hs12_ok.2.1]) hpc14
            refine ⟨_, Reaches.weaken (Reaches.trans hr_14 he) (by omega), rfl,
              by simp [s14, s13, execInstr, hs12_ok.2.1], by simp [setReg],
              by simp [s14, s13, s12, execInstr, hs11_rdi, hs11_mem, hrm18],
              abiPreserved_setReg habi14 (r := .rax) rfl (by decide)⟩
        · have hdat_b : (readU8 initMem (elfPtr + 5#64) != 1) = true := by
            simp [bne, beq_false_of_ne hdat]
          simp only [hdat_b, ↓reduceIte]
          have hpc11 : s11.pc = 0x133 := by simp [s11, execInstr, hzf10, beq_false_of_ne hdat]
          have he := elf_err_exit_1 (auth := auth) (st := s11)
            (by simp [s11, s10, execInstr, hs9_ok.1]) (by simp [s11, s10, execInstr, hs9_ok.2.1]) hpc11
          refine ⟨_, Reaches.weaken (Reaches.trans hr_11 he) (by omega), rfl,
            by simp [s11, s10, execInstr, hs9_ok.2.1], by simp [setReg],
            by simp [s11, s10, s9, execInstr, hs8_rdi, hs8_mem, hrm5],
            abiPreserved_setReg habi11 (r := .rax) rfl (by decide)⟩
      · have hcls_b : (readU8 initMem (elfPtr + 4#64) != 2) = true := by
          simp [bne, beq_false_of_ne hcls]
        simp only [hcls_b, ↓reduceIte]
        have hpc8 : s8.pc = 0x133 := by simp [s8, execInstr, hzf7, beq_false_of_ne hcls]
        have he := elf_err_exit_1 (auth := auth) (st := s8)
          (by simp [s8, s7, execInstr, hs6_ok.1]) (by simp [s8, s7, execInstr, hs6_ok.2.1]) hpc8
        refine ⟨_, Reaches.weaken (Reaches.trans hr_8 he) (by omega), rfl,
          by simp [s8, s7, execInstr, hs6_ok.2.1], by simp [setReg],
          by simp [s8, s7, s6, execInstr, hs5_rdi, hs5_mem, hrm4],
          abiPreserved_setReg habi8 (r := .rax) rfl (by decide)⟩
    · have hmag_b : (readU32 initMem elfPtr != ELF_MAGIC_U32) = true := by
        simp [bne, beq_false_of_ne hmag]
      simp only [hmag_b, ↓reduceIte]
      have hpc5 : s5.pc = 0x133 := by simp [s5, execInstr, hzf4, beq_false_of_ne hmag]
      have he := elf_err_exit_1 (auth := auth) (st := s5)
        (by simp [s5, s4, execInstr, hs3_ok.1]) (by simp [s5, s4, execInstr, hs3_ok.2.1]) hpc5
      refine ⟨_, Reaches.weaken (Reaches.trans hr_5 he) (by omega), rfl,
        by simp [s5, s4, execInstr, hs3_ok.2.1], by simp [setReg],
        by simp [s5, s4, s3, s2, s1, s0, initAbiState, execInstr, hrdi, hrm0],
        abiPreserved_setReg habi5 (r := .rax) rfl (by decide)⟩

/-- Uniform constant step fuel sufficient for ALL valid and invalid ELF64 inputs (`36 + 28 * 16 + 6 = 490`). -/
def ELF64_AUDIT_FUEL : Nat := 490

/-- **Main Soundness Theorem for `elf64LoaderAuditBytes` (355B standalone PIC x86_64)**:
For ANY memory, ANY ELF buffer `[elfPtr, elfPtr + elfLen)`, ANY 16-byte output buffer
`[outPtr, outPtr + 16)`, and ANY initial register values:
- Executes in `<= 490` steps with ZERO faults and ZERO stack spills,
- Preserves ALL 6 System V AMD64 callee-saved GPRs (`rbx, rbp, r12..r15`) and `rsp`,
- Returns exact `elf64AuditSpec.retCode` (`0` or `-1..-6`) in `rax`,
- On ACCEPT (`0`): writes exact `(execOff, execFsz)` to `[outPtr, outPtr + 16)` and leaves
  ALL memory outside `[outPtr, outPtr + 16)` completely unchanged,
- On REJECT (`-1..-6`): leaves ALL memory 100% unchanged (`post.mem = initMem`)! -/
theorem elf64_audit_sound
    (auth : MemAuth) (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (elfPtr elfLen outPtr : BitVec 64)
    (hrdi : initRegs .rdi = elfPtr) (hrsi : initRegs .rsi = elfLen) (hrdx : initRegs .rdx = outPtr)
    (helf : MemReadableRange auth elfPtr elfLen.toNat)
    (hout : MemWritableRange auth outPtr 16) :
    let post := execAbi elf64LoaderAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem
    let spec := elf64AuditSpec initMem elfPtr elfLen
    post.halted = true ∧
    post.faulted = false ∧
    post.regs .rax = spec.retCode ∧
    AbiPreserved initRegs post.regs ∧
    (match spec with
     | .accept off fsz =>
         readU64 post.mem outPtr = off ∧
         readU64 post.mem (outPtr + 8#64) = fsz ∧
         (∀ a : BitVec 64, (∀ i < 16, a ≠ outPtr + BitVec.ofNat 64 i) → post.mem a = initMem a)
     | .reject _ =>
         post.mem = initMem) := by
  dsimp only [execAbi, elf64AuditSpec]
  have hhdr := elf_header_phase (auth := auth) (initMem := initMem) hrdi hrsi hrdx helf
  cases hhok : elf64HeaderOk initMem elfPtr elfLen
  · rw [hhok] at hhdr
    simp only [Bool.false_eq_true, ↓reduceIte] at hhdr ⊢
    rcases hhdr with ⟨sFin, hreach, hrej⟩
    have hrun := Reaches.to_run_halted (fuel := ELF64_AUDIT_FUEL) hreach hrej.halted_eq (by unfold ELF64_AUDIT_FUEL; omega)
    rw [hrun]
    exact ⟨hrej.halted_eq, hrej.faulted_eq, hrej.rax_eq, hrej.abi_ok, hrej.mem_eq⟩
  · rw [hhok] at hhdr
    simp only [↓reduceIte] at hhdr ⊢
    rcases hhdr with ⟨sLoop, hrLoop, hinv⟩
    -- Extract phnum/phoff bounds directly from `elf64HeaderOk = true`
    have hbounds : 1 ≤ (readU16 initMem (elfPtr + 56#64)).toNat ∧
        (readU16 initMem (elfPtr + 56#64)).toNat ≤ 16 ∧
        (readU64 initMem (elfPtr + 32#64)).toNat ≤ elfLen.toNat ∧
        (readU16 initMem (elfPtr + 56#64)).toNat * 56 ≤
          elfLen.toNat - (readU64 initMem (elfPtr + 32#64)).toNat := by
      unfold elf64HeaderOk at hhok
      dsimp only at hhok
      by_cases h1 : elfLen.toNat < 64
      · simp [h1] at hhok
      · simp only [h1, ↓reduceIte] at hhok
        by_cases h2 : (readU32 initMem elfPtr != ELF_MAGIC_U32) = true
        · simp [h2] at hhok
        · simp only [h2, ↓reduceIte] at hhok
          by_cases h3 : (readU8 initMem (elfPtr + 4#64) != 2) = true
          · simp [h3] at hhok
          · simp only [h3, ↓reduceIte] at hhok
            by_cases h4 : (readU8 initMem (elfPtr + 5#64) != 1) = true
            · simp [h4] at hhok
            · simp only [h4, ↓reduceIte] at hhok
              by_cases h5 : (readU16 initMem (elfPtr + 18#64) != 62#16) = true
              · simp [h5] at hhok
              · simp only [h5, ↓reduceIte] at hhok
                by_cases h6 : (readU16 initMem (elfPtr + 54#64) != 56#16) = true
                · simp [h6] at hhok
                · simp only [h6, ↓reduceIte] at hhok
                  by_cases h7 : ((readU16 initMem (elfPtr + 56#64)).toNat == 0 ||
                      decide ((readU16 initMem (elfPtr + 56#64)).toNat > 16)) = true
                  · simp [h7] at hhok
                  · simp only [h7, ↓reduceIte] at hhok
                    by_cases h8 : (readU64 initMem (elfPtr + 32#64) == 0#64) = true
                    · simp [h8] at hhok
                    · simp only [h8, ↓reduceIte] at hhok
                      by_cases h9 : (readU64 initMem (elfPtr + 32#64)).toNat > elfLen.toNat
                      · simp [h9] at hhok
                      · simp only [h9, ↓reduceIte] at hhok
                        simp at hhok
                        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h7
                        refine ⟨by omega, by omega, by omega, hhok⟩
    let phnum := (readU16 initMem (elfPtr + 56#64)).toNat
    let phoff := readU64 initMem (elfPtr + 32#64)
    have hphMem : MemReadableRange auth (elfPtr + phoff) (phnum * 56) := by
      have hpo_le : phoff.toNat ≤ elfLen.toNat := hbounds.2.2.1
      have hfit_le : phnum * 56 ≤ elfLen.toNat - phoff.toNat := hbounds.2.2.2
      have hadd : (elfPtr + phoff).toNat = elfPtr.toNat + phoff.toNat := by
        rw [BitVec.toNat_add]; have := helf.1; omega
      refine ⟨by have := helf.1; omega, fun i hi => ?_⟩
      have hpo : BitVec.ofNat 64 phoff.toNat = phoff := by
        simpa using BitVec.ofNat_toNat 64 phoff
      have ha : elfPtr + phoff + BitVec.ofNat 64 i = elfPtr + BitVec.ofNat 64 (phoff.toNat + i) := by
        calc elfPtr + phoff + BitVec.ofNat 64 i
            = elfPtr + BitVec.ofNat 64 phoff.toNat + BitVec.ofNat 64 i := by rw [hpo]
          _ = elfPtr + (BitVec.ofNat 64 phoff.toNat + BitVec.ofNat 64 i) := BitVec.add_assoc _ _ _
          _ = elfPtr + BitVec.ofNat 64 (phoff.toNat + i) := by rw [← BitVec.ofNat_add]
      rw [ha]
      exact helf.2 (phoff.toNat + i) (by omega)
    have hloop := elf_phdrs_loop_sound (auth := auth) phnum (elfPtr + phoff) 0 0#64 0#64 sLoop
      hbounds.1 (by omega) hphMem hinv
    cases hlres : auditPhdrsLoop initMem elfLen phnum (elfPtr + phoff) 0 0#64 0#64 with
    | err c =>
        rw [hlres] at hloop
        rcases hloop with ⟨sFin, hrFin, hrej⟩
        have hrun := Reaches.to_run_halted (fuel := ELF64_AUDIT_FUEL) (Reaches.trans hrLoop hrFin) hrej.halted_eq (by unfold ELF64_AUDIT_FUEL; omega)
        rw [hrun]
        exact ⟨hrej.halted_eq, hrej.faulted_eq, hrej.rax_eq, hrej.abi_ok, hrej.mem_eq⟩
    | ok ec eo ef =>
        rw [hlres] at hloop
        rcases hloop with ⟨sExit, hrExit, hex⟩
        have hec_le : ec ≤ phnum := by
          -- Count of exec PT_LOADs cannot exceed number of iterations
          have hgen : ∀ n cp c0 o0 f0 c1 o1 f1,
              auditPhdrsLoop initMem elfLen n cp c0 o0 f0 = .ok c1 o1 f1 → c1 ≤ c0 + n := by
            intro n; induction n with
            | zero => intro _ _ _ _ _ _ _ h; simp [auditPhdrsLoop] at h; omega
            | succ m ihm =>
                intro cp c0 o0 f0 c1 o1 f1 h
                simp only [auditPhdrsLoop] at h
                cases h1 : auditPhdrAt initMem elfLen cp c0 o0 f0 with
                | err _ => rw [h1] at h; cases h
                | ok cm om fm =>
                    rw [h1] at h
                    have hm := ihm (cp + 56#64) cm om fm c1 o1 f1 h
                    have hinc : cm ≤ c0 + 1 :=
                      auditPhdrAt_execCount_le initMem elfLen cp c0 cm o0 f0 om fm h1
                    omega
          simpa using hgen phnum (elfPtr + phoff) 0 0#64 0#64 ec eo ef hlres
        have hepi := elf_epilogue_step (auth := auth) (by omega) hout hex
        cases hec1 : (ec == 1)
        · rw [hec1] at hepi
          simp only [hec1, Bool.false_eq_true, ↓reduceIte] at hepi ⊢
          rcases hepi with ⟨sFin, hrFin, hrej⟩
          have hrun := Reaches.to_run_halted (fuel := ELF64_AUDIT_FUEL)
            (Reaches.trans (Reaches.trans hrLoop hrExit) hrFin) hrej.halted_eq (by unfold ELF64_AUDIT_FUEL; omega)
          rw [hrun]
          exact ⟨hrej.halted_eq, hrej.faulted_eq, hrej.rax_eq, hrej.abi_ok, hrej.mem_eq⟩
        · rw [hec1] at hepi
          simp only [hec1, ↓reduceIte] at hepi ⊢
          rcases hepi with ⟨sFin, hrFin, hhFin, hfFin, hraxFin, hmemFin, habiFin⟩
          have hrun := Reaches.to_run_halted (fuel := ELF64_AUDIT_FUEL)
            (Reaches.trans (Reaches.trans hrLoop hrExit) hrFin) hhFin (by unfold ELF64_AUDIT_FUEL; omega)
          rw [hrun]
          refine ⟨hhFin, hfFin, hraxFin, habiFin, ?_, ?_, ?_⟩
          · rw [hmemFin]
            have hdisj : ∀ i < 8, ∀ j < 8,
                outPtr + BitVec.ofNat 64 i ≠ (outPtr + 8#64) + BitVec.ofNat 64 j := by
              intro i hi j hj
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              exact add_small_ne (by omega) (by omega) (by omega)
            rw [readU64_writeU64_disjoint _ _ _ _ hdisj, readU64_writeU64_same]
          · rw [hmemFin, readU64_writeU64_same]
          · intro a ha
            rw [hmemFin]
            rw [writeU64_outside _ (outPtr + 8#64) a ef (fun j hj => by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ha (8 + j) (by omega))]
            exact writeU64_outside initMem outPtr a eo (fun j hj => ha j (by omega))

/-! ## 8. Key Security Theorems Directly on the x86_64 Machine Bytes -/

private theorem auditPhdrsLoop_rejects_bad_index
    (mem : Mem) (elfLen : BitVec 64) :
    ∀ (rem : Nat) (curPtr : BitVec 64) (ec : Nat) (eo ef : BitVec 64) (idx : Nat) (errCode : BitVec 64),
    idx < rem →
    (∀ c o f, auditPhdrAt mem elfLen (curPtr + BitVec.ofNat 64 (idx * 56)) c o f = .err errCode) →
    ∃ c, auditPhdrsLoop mem elfLen rem curPtr ec eo ef = .err c := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ m ih =>
      intro curPtr ec eo ef idx errCode hlt hbad
      simp only [auditPhdrsLoop]
      cases idx with
      | zero =>
          have h0 : auditPhdrAt mem elfLen curPtr ec eo ef = .err errCode := by
            simpa using hbad ec eo ef
          rw [h0]; exact ⟨errCode, rfl⟩
      | succ k =>
          cases hcur : auditPhdrAt mem elfLen curPtr ec eo ef with
          | err c => exact ⟨c, rfl⟩
          | ok ec' eo' ef' =>
              apply ih (curPtr + 56#64) ec' eo' ef' k errCode (by omega)
              intro c o f
              have ha : curPtr + 56#64 + BitVec.ofNat 64 (k * 56) =
                  curPtr + BitVec.ofNat 64 ((k + 1) * 56) := by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                congr 1; congr 1; omega
              rw [ha]
              exact hbad c o f

private theorem auditPhdrsLoop_exact_first_err
    (mem : Mem) (elfLen : BitVec 64) :
    ∀ (rem : Nat) (curPtr : BitVec 64) (ec : Nat) (eo ef : BitVec 64) (idx : Nat) (errCode : BitVec 64),
    idx < rem →
    (∀ j < idx, ∀ c o f, ∃ c' o' f', auditPhdrAt mem elfLen (curPtr + BitVec.ofNat 64 (j * 56)) c o f = .ok c' o' f') →
    (∀ c o f, auditPhdrAt mem elfLen (curPtr + BitVec.ofNat 64 (idx * 56)) c o f = .err errCode) →
    auditPhdrsLoop mem elfLen rem curPtr ec eo ef = .err errCode := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ m ih =>
      intro curPtr ec eo ef idx errCode hlt hprev hbad
      simp only [auditPhdrsLoop]
      cases idx with
      | zero =>
          have h0 : auditPhdrAt mem elfLen curPtr ec eo ef = .err errCode := by
            simpa using hbad ec eo ef
          rw [h0]
      | succ k =>
          have ⟨ec', eo', ef', hok0⟩ := hprev 0 (by omega) ec eo ef
          simp only [Nat.zero_mul, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hok0
          rw [hok0]
          apply ih (curPtr + 56#64) ec' eo' ef' k errCode (by omega)
          · intro j hj c o f
            have ha : curPtr + 56#64 + BitVec.ofNat 64 (j * 56) =
                curPtr + BitVec.ofNat 64 ((j + 1) * 56) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              congr 1; congr 1; omega
            rw [ha]
            exact hprev (j + 1) (by omega) c o f
          · intro c o f
            have ha : curPtr + 56#64 + BitVec.ofNat 64 (k * 56) =
                curPtr + BitVec.ofNat 64 ((k + 1) * 56) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              congr 1; congr 1; omega
            rw [ha]
            exact hbad c o f

private theorem err_codes_ne_zero :
    ERR_BAD_HEADER ≠ 0#64 ∧ ERR_WX_SEGMENT ≠ 0#64 ∧ ERR_EXEC_STACK ≠ 0#64 ∧
    ERR_FORBIDDEN_PHDR ≠ 0#64 ∧ ERR_TRUNCATED_LOAD ≠ 0#64 ∧ ERR_EXEC_COUNT ≠ 0#64 := by
  decide

private theorem auditPhdrAt_err_ne_zero (mem : Mem) (elfLen curPtr : BitVec 64)
    (ec : Nat) (eo ef c : BitVec 64)
    (h : auditPhdrAt mem elfLen curPtr ec eo ef = .err c) : c ≠ 0#64 := by
  unfold auditPhdrAt at h
  dsimp only at h
  by_cases h1 : readU32 mem curPtr == PT_LOAD_U32
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : (readU32 mem (curPtr + 4#64) &&& 3#32) == 3#32
    · simp only [h2, ↓reduceIte] at h; cases h; decide
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (readU64 mem (curPtr + 32#64)).toNat > (readU64 mem (curPtr + 40#64)).toNat
      · simp only [h3, ↓reduceIte] at h; cases h; decide
      · simp only [h3, ↓reduceIte] at h
        by_cases h4 : (readU64 mem (curPtr + 8#64)).toNat > elfLen.toNat
        · simp only [h4, ↓reduceIte] at h; cases h; decide
        · simp only [h4, ↓reduceIte] at h
          by_cases h5 : (readU64 mem (curPtr + 32#64)).toNat > elfLen.toNat - (readU64 mem (curPtr + 8#64)).toNat
          · simp only [h5, ↓reduceIte] at h; cases h; decide
          · simp only [h5, ↓reduceIte] at h
            by_cases h6 : (readU32 mem (curPtr + 4#64) &&& 1#32) != 0#32
            · simp only [h6, ↓reduceIte] at h; cases h
            · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : readU32 mem curPtr == PT_GNU_STACK_U32
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : (readU32 mem (curPtr + 4#64) &&& 1#32) != 0#32
      · simp only [h3, ↓reduceIte] at h; cases h; decide
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (readU32 mem curPtr == PT_DYNAMIC_U32 || readU32 mem curPtr == PT_INTERP_U32 || readU32 mem curPtr == PT_TLS_U32) = true
      · simp only [h3, ↓reduceIte] at h; cases h; decide
      · simp only [h3, ↓reduceIte] at h; cases h

private theorem auditPhdrsLoop_err_ne_zero (mem : Mem) (elfLen : BitVec 64) :
    ∀ rem curPtr ec eo ef c,
    auditPhdrsLoop mem elfLen rem curPtr ec eo ef = .err c → c ≠ 0#64 := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ h; simp [auditPhdrsLoop] at h
  | succ m ih =>
      intro curPtr ec eo ef c h
      simp only [auditPhdrsLoop] at h
      cases h1 : auditPhdrAt mem elfLen curPtr ec eo ef with
      | err c1 =>
          rw [h1] at h
          have hc : c1 = c := by injection h
          rw [← hc]
          exact auditPhdrAt_err_ne_zero mem elfLen curPtr ec eo ef c1 h1
      | ok ec' eo' ef' =>
          rw [h1] at h
          exact ih (curPtr + 56#64) ec' eo' ef' c h

/-- **Security Theorem 1 (`elf64_audit_rejects_wx_always`)**:
For ANY ELF64 image with a valid header containing ANY `PT_LOAD` program header at index
`idx < e_phnum` with both `PF_W` and `PF_X` set (`(p_flags &&& 3) = 3`):
1. `elf64LoaderAuditBytes` **NEVER returns `0`** and **NEVER modifies memory** (`post.mem = initMem`).
2. Whenever all earlier phdrs `j < idx` pass, `elf64LoaderAuditBytes` returns **exact `-2`** (`ERR_WX_SEGMENT`). -/
theorem elf64_audit_rejects_wx_always
    (auth : MemAuth) (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (elfPtr elfLen outPtr : BitVec 64) (idx : Nat)
    (hrdi : initRegs .rdi = elfPtr) (hrsi : initRegs .rsi = elfLen) (hrdx : initRegs .rdx = outPtr)
    (helf : MemReadableRange auth elfPtr elfLen.toNat)
    (hout : MemWritableRange auth outPtr 16)
    (hhdr : elf64HeaderOk initMem elfPtr elfLen = true)
    (hidx : idx < (readU16 initMem (elfPtr + 56#64)).toNat)
    (hload : readU32 initMem (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56)) = PT_LOAD_U32)
    (hwx : (readU32 initMem (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56) + 4#64) &&& 3#32) = 3#32) :
    let post := execAbi elf64LoaderAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem
    post.halted = true ∧
    post.faulted = false ∧
    post.regs .rax ≠ 0#64 ∧
    post.mem = initMem ∧
    ((∀ j < idx, ∀ c o f, ∃ c' o' f',
        auditPhdrAt initMem elfLen (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (j * 56)) c o f = .ok c' o' f') →
      post.regs .rax = ERR_WX_SEGMENT) := by
  have hsound := elf64_audit_sound auth initRegs initMem elfPtr elfLen outPtr hrdi hrsi hrdx helf hout
  have hbad : ∀ c o f,
      auditPhdrAt initMem elfLen (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56)) c o f =
        .err ERR_WX_SEGMENT := by
    intro c o f; unfold auditPhdrAt; simp [hload, hwx]
  rcases auditPhdrsLoop_rejects_bad_index initMem elfLen
    (readU16 initMem (elfPtr + 56#64)).toNat (elfPtr + readU64 initMem (elfPtr + 32#64))
    0 0#64 0#64 idx ERR_WX_SEGMENT hidx hbad with ⟨cerr, hcerr⟩
  have hne0 := auditPhdrsLoop_err_ne_zero initMem elfLen _ _ _ _ _ _ hcerr
  have hspec : elf64AuditSpec initMem elfPtr elfLen = .reject cerr := by
    simp [elf64AuditSpec, hhdr, hcerr]
  rw [hspec] at hsound
  refine ⟨hsound.1, hsound.2.1, by rw [hsound.2.2.1]; exact hne0, hsound.2.2.2.2, ?_⟩
  intro hprev
  have hexact := auditPhdrsLoop_exact_first_err initMem elfLen
    (readU16 initMem (elfPtr + 56#64)).toNat (elfPtr + readU64 initMem (elfPtr + 32#64))
    0 0#64 0#64 idx ERR_WX_SEGMENT hidx hprev hbad
  rw [hexact] at hcerr
  cases hcerr
  exact hsound.2.2.1

/-- **Security Theorem 2 (`elf64_audit_rejects_exec_stack_always`)**:
For ANY ELF64 image with a valid header containing ANY executable `PT_GNU_STACK` (`0x6474e551`
with `(p_flags &&& 1) ≠ 0`) at index `idx < e_phnum`:
1. `elf64LoaderAuditBytes` **NEVER returns `0`** and **NEVER modifies memory**.
2. Whenever all earlier phdrs `j < idx` pass, `elf64LoaderAuditBytes` returns **exact `-3`** (`ERR_EXEC_STACK`). -/
theorem elf64_audit_rejects_exec_stack_always
    (auth : MemAuth) (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (elfPtr elfLen outPtr : BitVec 64) (idx : Nat)
    (hrdi : initRegs .rdi = elfPtr) (hrsi : initRegs .rsi = elfLen) (hrdx : initRegs .rdx = outPtr)
    (helf : MemReadableRange auth elfPtr elfLen.toNat)
    (hout : MemWritableRange auth outPtr 16)
    (hhdr : elf64HeaderOk initMem elfPtr elfLen = true)
    (hidx : idx < (readU16 initMem (elfPtr + 56#64)).toNat)
    (hgs : readU32 initMem (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56)) = PT_GNU_STACK_U32)
    (hexec : (readU32 initMem (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56) + 4#64) &&& 1#32) ≠ 0#32) :
    let post := execAbi elf64LoaderAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem
    post.halted = true ∧
    post.faulted = false ∧
    post.regs .rax ≠ 0#64 ∧
    post.mem = initMem ∧
    ((∀ j < idx, ∀ c o f, ∃ c' o' f',
        auditPhdrAt initMem elfLen (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (j * 56)) c o f = .ok c' o' f') →
      post.regs .rax = ERR_EXEC_STACK) := by
  have hsound := elf64_audit_sound auth initRegs initMem elfPtr elfLen outPtr hrdi hrsi hrdx helf hout
  have hbad : ∀ c o f,
      auditPhdrAt initMem elfLen (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56)) c o f =
        .err ERR_EXEC_STACK := by
    intro c o f; unfold auditPhdrAt
    have hne : (PT_GNU_STACK_U32 == PT_LOAD_U32) = false := rfl
    simp [hgs, hne, bne, beq_false_of_ne hexec]
  rcases auditPhdrsLoop_rejects_bad_index initMem elfLen
    (readU16 initMem (elfPtr + 56#64)).toNat (elfPtr + readU64 initMem (elfPtr + 32#64))
    0 0#64 0#64 idx ERR_EXEC_STACK hidx hbad with ⟨cerr, hcerr⟩
  have hne0 := auditPhdrsLoop_err_ne_zero initMem elfLen _ _ _ _ _ _ hcerr
  have hspec : elf64AuditSpec initMem elfPtr elfLen = .reject cerr := by
    simp [elf64AuditSpec, hhdr, hcerr]
  rw [hspec] at hsound
  refine ⟨hsound.1, hsound.2.1, by rw [hsound.2.2.1]; exact hne0, hsound.2.2.2.2, ?_⟩
  intro hprev
  have hexact := auditPhdrsLoop_exact_first_err initMem elfLen
    (readU16 initMem (elfPtr + 56#64)).toNat (elfPtr + readU64 initMem (elfPtr + 32#64))
    0 0#64 0#64 idx ERR_EXEC_STACK hidx hprev hbad
  rw [hexact] at hcerr
  cases hcerr
  exact hsound.2.2.1

/-- **Security Theorem 3 (`elf64_audit_rejects_truncated_pt_load`)**:
For ANY ELF64 image with a valid header containing ANY `PT_LOAD` segment at index `idx < e_phnum`
that is truncated OR overflows 64-bit file bounds in unbounded mathematical `ℕ`
(`p_filesz > p_memsz ∨ p_offset.toNat + p_filesz.toNat > elfLen.toNat`):
1. `elf64LoaderAuditBytes` **NEVER returns `0`** and **NEVER modifies memory**.
2. Whenever all earlier phdrs `j < idx` pass and phdr `idx` is not W+X, `elf64LoaderAuditBytes`
   returns **exact `-5`** (`ERR_TRUNCATED_LOAD`)! -/
theorem elf64_audit_rejects_truncated_pt_load
    (auth : MemAuth) (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (elfPtr elfLen outPtr : BitVec 64) (idx : Nat)
    (hrdi : initRegs .rdi = elfPtr) (hrsi : initRegs .rsi = elfLen) (hrdx : initRegs .rdx = outPtr)
    (helf : MemReadableRange auth elfPtr elfLen.toNat)
    (hout : MemWritableRange auth outPtr 16)
    (hhdr : elf64HeaderOk initMem elfPtr elfLen = true)
    (hidx : idx < (readU16 initMem (elfPtr + 56#64)).toNat)
    (hload : readU32 initMem (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56)) = PT_LOAD_U32)
    (htrunc :
      let ph := elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56)
      (readU64 initMem (ph + 32#64)).toNat > (readU64 initMem (ph + 40#64)).toNat ∨
      (readU64 initMem (ph + 8#64)).toNat + (readU64 initMem (ph + 32#64)).toNat > elfLen.toNat) :
    let post := execAbi elf64LoaderAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem
    let ph := elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56)
    post.halted = true ∧
    post.faulted = false ∧
    post.regs .rax ≠ 0#64 ∧
    post.mem = initMem ∧
    ((readU32 initMem (ph + 4#64) &&& 3#32) ≠ 3#32 →
      (∀ j < idx, ∀ c o f, ∃ c' o' f',
        auditPhdrAt initMem elfLen (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (j * 56)) c o f = .ok c' o' f') →
      post.regs .rax = ERR_TRUNCATED_LOAD) := by
  have hsound := elf64_audit_sound auth initRegs initMem elfPtr elfLen outPtr hrdi hrsi hrdx helf hout
  let ph := elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56)
  by_cases hwx : (readU32 initMem (ph + 4#64) &&& 3#32) = 3#32
  · have hbad : ∀ c o f, auditPhdrAt initMem elfLen ph c o f = .err ERR_WX_SEGMENT := by
      intro c o f; unfold auditPhdrAt; simp [ph, hload, hwx]
    rcases auditPhdrsLoop_rejects_bad_index initMem elfLen
      (readU16 initMem (elfPtr + 56#64)).toNat (elfPtr + readU64 initMem (elfPtr + 32#64))
      0 0#64 0#64 idx ERR_WX_SEGMENT hidx hbad with ⟨cerr, hcerr⟩
    have hne0 := auditPhdrsLoop_err_ne_zero initMem elfLen _ _ _ _ _ _ hcerr
    have hspec : elf64AuditSpec initMem elfPtr elfLen = .reject cerr := by
      simp [elf64AuditSpec, hhdr, hcerr]
    rw [hspec] at hsound
    exact ⟨hsound.1, hsound.2.1, by rw [hsound.2.2.1]; exact hne0, hsound.2.2.2.2,
      fun hnotwx _ => absurd hwx hnotwx⟩
  · have hbad : ∀ c o f, auditPhdrAt initMem elfLen ph c o f = .err ERR_TRUNCATED_LOAD := by
      intro c o f; unfold auditPhdrAt
      dsimp only
      have hload' : readU32 initMem ph = PT_LOAD_U32 := hload
      simp only [hload', beq_self_eq_true, ↓reduceIte, beq_false_of_ne hwx, Bool.false_eq_true]
      dsimp only at htrunc
      rcases htrunc with hfm | hsum
      · have hfm' : (readU64 initMem (ph + 32#64)).toNat > (readU64 initMem (ph + 40#64)).toNat := hfm
        simp [hfm']
      · have hsum' : (readU64 initMem (ph + 8#64)).toNat + (readU64 initMem (ph + 32#64)).toNat > elfLen.toNat := hsum
        by_cases hfm2 : (readU64 initMem (ph + 32#64)).toNat > (readU64 initMem (ph + 40#64)).toNat
        · simp [hfm2]
        · simp only [hfm2, ↓reduceIte]
          by_cases hoff : (readU64 initMem (ph + 8#64)).toNat > elfLen.toNat
          · simp [hoff]
          · have hrem : (readU64 initMem (ph + 32#64)).toNat >
                elfLen.toNat - (readU64 initMem (ph + 8#64)).toNat := by omega
            simp [hoff, hrem]
    rcases auditPhdrsLoop_rejects_bad_index initMem elfLen
      (readU16 initMem (elfPtr + 56#64)).toNat (elfPtr + readU64 initMem (elfPtr + 32#64))
      0 0#64 0#64 idx ERR_TRUNCATED_LOAD hidx hbad with ⟨cerr, hcerr⟩
    have hne0 := auditPhdrsLoop_err_ne_zero initMem elfLen _ _ _ _ _ _ hcerr
    have hspec : elf64AuditSpec initMem elfPtr elfLen = .reject cerr := by
      simp [elf64AuditSpec, hhdr, hcerr]
    rw [hspec] at hsound
    refine ⟨hsound.1, hsound.2.1, by rw [hsound.2.2.1]; exact hne0, hsound.2.2.2.2, ?_⟩
    intro _ hprev
    have hexact := auditPhdrsLoop_exact_first_err initMem elfLen
      (readU16 initMem (elfPtr + 56#64)).toNat (elfPtr + readU64 initMem (elfPtr + 32#64))
      0 0#64 0#64 idx ERR_TRUNCATED_LOAD hidx hprev hbad
    rw [hexact] at hcerr
    cases hcerr
    exact hsound.2.2.1

/-! ## 9. Portable Mathematical Spec & Exact 149-Byte Machine Code for BLAKE3 `G` -/

/-- Pure functional BLAKE3 quarter-round `G(va, vb, vc, vd, mx, my)` (BLAKE3 spec §2.2,
rotations `16, 12, 8, 7` mod `2^32`). -/
def blake3GSpec (va vb vc vd mx my : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let va1 := va + vb + mx
  let vd1 := rotr32 (vd ^^^ va1) 16
  let vc1 := vc + vd1
  let vb1 := rotr32 (vb ^^^ vc1) 12
  let va2 := va1 + vb1 + my
  let vd2 := rotr32 (vd1 ^^^ va2) 8
  let vc2 := vc1 + vd2
  let vb2 := rotr32 (vb1 ^^^ vc2) 7
  (va2, vb2, vc2, vd2)

/-- Word-address helper `statePtr + idx * 4`. -/
@[simp] def wordAddr (statePtr : BitVec 64) (idx : BitVec 64) : BitVec 64 :=
  statePtr + (idx <<< 2)

/-- Exact in-place memory specification matching BLAKE3 `reference_impl.rs::g()`. -/
def blake3GMemSpec (mem : Mem) (statePtr a b c d : BitVec 64) (mx my : BitVec 32) : Mem :=
  let aa := wordAddr statePtr a
  let ab := wordAddr statePtr b
  let ac := wordAddr statePtr c
  let ad := wordAddr statePtr d
  let va1 := readU32 mem aa + readU32 mem ab + mx
  let m1  := writeU32 mem aa va1
  let vd1 := rotr32 (readU32 m1 ad ^^^ va1) 16
  let m2  := writeU32 m1 ad vd1
  let vc1 := readU32 m2 ac + vd1
  let m3  := writeU32 m2 ac vc1
  let vb1 := rotr32 (readU32 m3 ab ^^^ vc1) 12
  let m4  := writeU32 m3 ab vb1
  let va2 := readU32 m4 aa + vb1 + my
  let m5  := writeU32 m4 aa va2
  let vd2 := rotr32 (readU32 m5 ad ^^^ va2) 8
  let m6  := writeU32 m5 ad vd2
  let vc2 := readU32 m6 ac + vd2
  let m7  := writeU32 m6 ac vc2
  let vb2 := rotr32 (readU32 m7 ab ^^^ vc2) 7
  writeU32 m7 ab vb2

-- Exact 149-byte standalone PIC x86_64 machine code for `blake3_g_round`, split into 3 <= 52B segments
def b3Seg0 : List UInt8 := [
  0x48, 0x83, 0xfe, 0x10, 0x0f, 0x83, 0x83, 0x00, 0x00, 0x00,
  0x48, 0x83, 0xfa, 0x10, 0x73, 0x7d,
  0x48, 0x83, 0xf9, 0x10, 0x73, 0x77,
  0x49, 0x83, 0xf8, 0x10, 0x73, 0x71,
  0x8b, 0x04, 0xb7, 0x03, 0x04, 0x97, 0x44, 0x01, 0xc8, 0x89, 0x04, 0xb7,
  0x46, 0x8b, 0x14, 0x87, 0x41, 0x31, 0xc2, 0x41, 0xc1, 0xca, 0x10
] -- 51 bytes: [0x00 .. 0x33)

def b3Seg1 : List UInt8 := [
  0x46, 0x89, 0x14, 0x87,
  0x44, 0x8b, 0x1c, 0x8f, 0x45, 0x01, 0xd3, 0x44, 0x89, 0x1c, 0x8f,
  0x44, 0x8b, 0x14, 0x97, 0x45, 0x31, 0xda, 0x41, 0xc1, 0xca, 0x0c, 0x44, 0x89, 0x14, 0x97,
  0x49, 0xc1, 0xe9, 0x20,
  0x8b, 0x04, 0xb7, 0x44, 0x01, 0xd0, 0x44, 0x01, 0xc8, 0x89, 0x04, 0xb7,
  0x46, 0x8b, 0x14, 0x87
] -- 50 bytes: [0x33 .. 0x65)

def b3Seg2 : List UInt8 := [
  0x41, 0x31, 0xc2, 0x41, 0xc1, 0xca, 0x08, 0x46, 0x89, 0x14, 0x87,
  0x44, 0x8b, 0x1c, 0x8f, 0x45, 0x01, 0xd3, 0x44, 0x89, 0x1c, 0x8f,
  0x44, 0x8b, 0x14, 0x97, 0x45, 0x31, 0xda, 0x41, 0xc1, 0xca, 0x07, 0x44, 0x89, 0x14, 0x97,
  0x31, 0xc0, 0xc3,
  0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3
] -- 48 bytes: [0x65 .. 0x95)

/-- Exact 149-byte standalone PIC x86_64 machine code for `blake3_g_round`. -/
def blake3GRoundBytes : List UInt8 := b3Seg0 ++ (b3Seg1 ++ b3Seg2)

private theorem b3Seg0_len : b3Seg0.length = 51 := rfl
private theorem b3Seg1_len : b3Seg1.length = 50 := rfl
private theorem b3Seg2_len : b3Seg2.length = 48 := rfl

theorem blake3GRoundBytes_length : blake3GRoundBytes.length = 149 := by
  simp only [blake3GRoundBytes, List.length_append, b3Seg0_len, b3Seg1_len, b3Seg2_len]

private def b3Byte (i : Nat) : Option UInt8 :=
  if i < 51 then b3Seg0[i]?
  else if i < 101 then b3Seg1[i - 51]?
  else b3Seg2[i - 101]?

private theorem b3Byte_eq : (fun i => blake3GRoundBytes[i]?) = b3Byte := by
  funext i
  simp only [blake3GRoundBytes, b3Byte]
  by_cases h0 : i < 51
  · simp only [h0, ↓reduceIte]
    exact List.getElem?_append_left (by rw [b3Seg0_len]; exact h0)
  · simp only [h0, ↓reduceIte]
    rw [List.getElem?_append_right (by rw [b3Seg0_len]; omega), b3Seg0_len]
    by_cases h1 : i < 101
    · simp only [h1, ↓reduceIte]
      exact List.getElem?_append_left (by rw [b3Seg1_len]; omega)
    · simp only [h1, ↓reduceIte]
      rw [List.getElem?_append_right (by rw [b3Seg1_len]; omega), b3Seg1_len,
          show i - 51 - 50 = i - 101 by omega]

private theorem decode_b3_at_eq (pc : Nat) :
    decodeX86At blake3GRoundBytes pc = decodeX86From b3Byte pc := by
  unfold decodeX86At
  rw [b3Byte_eq]

-- Factored per-PC decode lemmas for `blake3GRoundBytes`
private theorem dB3_00 : decodeX86At blake3GRoundBytes 0x00 = some (.cmp64RI8 .rsi 0x10#8, 0x04) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_04 : decodeX86At blake3GRoundBytes 0x04 = some (.jcc .ae 0x8d, 0x0a) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_0a : decodeX86At blake3GRoundBytes 0x0a = some (.cmp64RI8 .rdx 0x10#8, 0x0e) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_0e : decodeX86At blake3GRoundBytes 0x0e = some (.jcc .ae 0x8d, 0x10) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_10 : decodeX86At blake3GRoundBytes 0x10 = some (.cmp64RI8 .rcx 0x10#8, 0x14) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_14 : decodeX86At blake3GRoundBytes 0x14 = some (.jcc .ae 0x8d, 0x16) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_16 : decodeX86At blake3GRoundBytes 0x16 = some (.cmp64RI8 .r8 0x10#8, 0x1a) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_1a : decodeX86At blake3GRoundBytes 0x1a = some (.jcc .ae 0x8d, 0x1c) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_1c : decodeX86At blake3GRoundBytes 0x1c = some (.mov32SibLoad .rax .rdi .rsi, 0x1f) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_1f : decodeX86At blake3GRoundBytes 0x1f = some (.add32SibLoad .rax .rdi .rdx, 0x22) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_22 : decodeX86At blake3GRoundBytes 0x22 = some (.add32RR .rax .r9, 0x25) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_25 : decodeX86At blake3GRoundBytes 0x25 = some (.mov32SibStore .rdi .rsi .rax, 0x28) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_28 : decodeX86At blake3GRoundBytes 0x28 = some (.mov32SibLoad .r10 .rdi .r8, 0x2c) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_2c : decodeX86At blake3GRoundBytes 0x2c = some (.xor32RR .r10 .rax, 0x2f) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_2f : decodeX86At blake3GRoundBytes 0x2f = some (.ror32RI8 .r10 0x10#8, 0x33) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_33 : decodeX86At blake3GRoundBytes 0x33 = some (.mov32SibStore .rdi .r8 .r10, 0x37) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_37 : decodeX86At blake3GRoundBytes 0x37 = some (.mov32SibLoad .r11 .rdi .rcx, 0x3b) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_3b : decodeX86At blake3GRoundBytes 0x3b = some (.add32RR .r11 .r10, 0x3e) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_3e : decodeX86At blake3GRoundBytes 0x3e = some (.mov32SibStore .rdi .rcx .r11, 0x42) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_42 : decodeX86At blake3GRoundBytes 0x42 = some (.mov32SibLoad .r10 .rdi .rdx, 0x46) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_46 : decodeX86At blake3GRoundBytes 0x46 = some (.xor32RR .r10 .r11, 0x49) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_49 : decodeX86At blake3GRoundBytes 0x49 = some (.ror32RI8 .r10 0x0c#8, 0x4d) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_4d : decodeX86At blake3GRoundBytes 0x4d = some (.mov32SibStore .rdi .rdx .r10, 0x51) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_51 : decodeX86At blake3GRoundBytes 0x51 = some (.shr64RI8 .r9 0x20#8, 0x55) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_55 : decodeX86At blake3GRoundBytes 0x55 = some (.mov32SibLoad .rax .rdi .rsi, 0x58) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_58 : decodeX86At blake3GRoundBytes 0x58 = some (.add32RR .rax .r10, 0x5b) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_5b : decodeX86At blake3GRoundBytes 0x5b = some (.add32RR .rax .r9, 0x5e) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_5e : decodeX86At blake3GRoundBytes 0x5e = some (.mov32SibStore .rdi .rsi .rax, 0x61) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_61 : decodeX86At blake3GRoundBytes 0x61 = some (.mov32SibLoad .r10 .rdi .r8, 0x65) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_65 : decodeX86At blake3GRoundBytes 0x65 = some (.xor32RR .r10 .rax, 0x68) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_68 : decodeX86At blake3GRoundBytes 0x68 = some (.ror32RI8 .r10 0x08#8, 0x6c) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_6c : decodeX86At blake3GRoundBytes 0x6c = some (.mov32SibStore .rdi .r8 .r10, 0x70) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_70 : decodeX86At blake3GRoundBytes 0x70 = some (.mov32SibLoad .r11 .rdi .rcx, 0x74) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_74 : decodeX86At blake3GRoundBytes 0x74 = some (.add32RR .r11 .r10, 0x77) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_77 : decodeX86At blake3GRoundBytes 0x77 = some (.mov32SibStore .rdi .rcx .r11, 0x7b) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_7b : decodeX86At blake3GRoundBytes 0x7b = some (.mov32SibLoad .r10 .rdi .rdx, 0x7f) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_7f : decodeX86At blake3GRoundBytes 0x7f = some (.xor32RR .r10 .r11, 0x82) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_82 : decodeX86At blake3GRoundBytes 0x82 = some (.ror32RI8 .r10 0x07#8, 0x86) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_86 : decodeX86At blake3GRoundBytes 0x86 = some (.mov32SibStore .rdi .rdx .r10, 0x8a) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_8a : decodeX86At blake3GRoundBytes 0x8a = some (.xor32RR .rax .rax, 0x8c) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_8c : decodeX86At blake3GRoundBytes 0x8c = some (.ret, 0x8d) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_8d : decodeX86At blake3GRoundBytes 0x8d = some (.mov64Imm32 .rax 0xffffffff#32, 0x94) := by rw [decode_b3_at_eq]; rfl
private theorem dB3_94 : decodeX86At blake3GRoundBytes 0x94 = some (.ret, 0x95) := by rw [decode_b3_at_eq]; rfl

private theorem wordAddr_eq_ofNat (statePtr idx : BitVec 64) (h : idx.toNat < 16) :
    wordAddr statePtr idx = statePtr + BitVec.ofNat 64 (idx.toNat * 4) := by
  simp only [wordAddr]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

private theorem canReadWord_of_64 {auth statePtr idx}
    (hr : MemReadableRange auth statePtr 64) (h : idx.toNat < 16) :
    canReadRange auth (wordAddr statePtr idx) 4 = true := by
  rw [wordAddr_eq_ofNat statePtr idx h]
  exact canReadRange_of_subrange hr (by omega)

private theorem canWriteWord_of_64 {auth statePtr idx}
    (hw : MemWritableRange auth statePtr 64) (h : idx.toNat < 16) :
    canWriteRange auth (wordAddr statePtr idx) 4 = true := by
  rw [wordAddr_eq_ofNat statePtr idx h]
  exact canWriteRange_of_subrange hw (by omega)

private theorem b3_oob_exit {auth st} (hh : st.halted = false) (hf : st.faulted = false) (hpc : st.pc = 0x8d) :
    Reaches blake3GRoundBytes auth st
      { st with regs := setReg st.regs .rax ERR_BAD_HEADER, pc := 0x94, halted := true } 2 :=
  Reaches.trans (Reaches.step (stepX86_at hh hf (by rw [hpc]; exact dB3_8d)))
    (Reaches.step (stepX86_at (by simp [execInstr, hh]) (by simp [execInstr, hf]) dB3_94))

/-- Uniform constant step fuel sufficient for `blake3GRoundBytes` (`43` instructions max). -/
def BLAKE3_G_FUEL : Nat := 48

-- Half-round 1 (`pc = 0x1c` -> `pc = 0x51`, 15 instructions)
private theorem b3_half_round_1 {auth initRegs initMem statePtr a b c d mxy st}
    (ha : a.toNat < 16) (hb : b.toNat < 16) (hc : c.toNat < 16) (hd : d.toNat < 16)
    (hr : MemReadableRange auth statePtr 64) (hw : MemWritableRange auth statePtr 64)
    (hh : st.halted = false) (hf : st.faulted = false) (hpc : st.pc = 0x1c)
    (hmem : st.mem = initMem) (habi : AbiPreserved initRegs st.regs)
    (hrdi : st.regs .rdi = statePtr) (hrsi : st.regs .rsi = a) (hrdx : st.regs .rdx = b)
    (hrcx : st.regs .rcx = c) (hr8 : st.regs .r8 = d) (hr9 : st.regs .r9 = mxy) :
    let aa := wordAddr statePtr a
    let ab := wordAddr statePtr b
    let ac := wordAddr statePtr c
    let ad := wordAddr statePtr d
    let va1 := readU32 initMem aa + readU32 initMem ab + lo32 mxy
    let m1  := writeU32 initMem aa va1
    let vd1 := rotr32 (readU32 m1 ad ^^^ va1) 16
    let m2  := writeU32 m1 ad vd1
    let vc1 := readU32 m2 ac + vd1
    let m3  := writeU32 m2 ac vc1
    let vb1 := rotr32 (readU32 m3 ab ^^^ vc1) 12
    let m4  := writeU32 m3 ab vb1
    ∃ s', Reaches blake3GRoundBytes auth st s' 15 ∧
      s'.halted = false ∧ s'.faulted = false ∧ s'.pc = 0x51 ∧ s'.mem = m4 ∧
      AbiPreserved initRegs s'.regs ∧
      s'.regs .rdi = statePtr ∧ s'.regs .rsi = a ∧ s'.regs .rdx = b ∧
      s'.regs .rcx = c ∧ s'.regs .r8 = d ∧ s'.regs .r9 = mxy ∧
      lo32 (s'.regs .r10) = vb1 := by
  have hra := canReadWord_of_64 hr ha; have hrb := canReadWord_of_64 hr hb
  have hrc := canReadWord_of_64 hr hc; have hrd := canReadWord_of_64 hr hd
  have hwa := canWriteWord_of_64 hw ha; have hwb := canWriteWord_of_64 hw hb
  have hwc := canWriteWord_of_64 hw hc; have hwd := canWriteWord_of_64 hw hd
  dsimp only [wordAddr] at hra hrb hrc hrd hwa hwb hwc hwd
  have hs1 := stepX86_at (code := blake3GRoundBytes) (auth := auth) hh hf (by rw [hpc]; exact dB3_1c)
  let s1 := execInstr auth (.mov32SibLoad .rax .rdi .rsi) 0x1f st
  have h1 : s1.halted = false ∧ s1.faulted = false ∧ s1.pc = 0x1f ∧ s1.mem = initMem ∧
      s1.regs .rdi = statePtr ∧ s1.regs .rdx = b := by
    simp [s1, execInstr, hh, hf, hrdi, hrsi, hrdx, hmem, wordAddr, hra, setReg32, setReg]
  have hs2 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h1.1 h1.2.1 (by rw [h1.2.2.1]; exact dB3_1f)
  let s2 := execInstr auth (.add32SibLoad .rax .rdi .rdx) 0x22 s1
  have h2 : s2.halted = false ∧ s2.faulted = false ∧ s2.pc = 0x22 := by
    simp [s2, execInstr, h1.1, h1.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, wordAddr, hrb]
  have hs3 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h2.1 h2.2.1 (by rw [h2.2.2]; exact dB3_22)
  let s3 := execInstr auth (.add32RR .rax .r9) 0x25 s2
  have h3_ok : s3.halted = false ∧ s3.faulted = false ∧ s3.pc = 0x25 ∧
      s3.regs .rdi = statePtr ∧ s3.regs .rsi = a ∧ s3.mem = initMem ∧
      lo32 (s3.regs .rax) = readU32 initMem (wordAddr statePtr a) + readU32 initMem (wordAddr statePtr b) + lo32 mxy := by
    simp [s3, s2, s1, execInstr, hh, hf, hrdi, hrsi, hrdx, hr9, hmem, wordAddr, hra, hrb,
          setReg32, setReg, lo32_zeroExtend64_u32]
  have hs4 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h3_ok.1 h3_ok.2.1 (by rw [h3_ok.2.2.1]; exact dB3_25)
  let s4 := execInstr auth (.mov32SibStore .rdi .rsi .rax) 0x28 s3
  have h4_ok : s4.halted = false ∧ s4.faulted = false ∧ s4.pc = 0x28 ∧
      s4.regs .rdi = statePtr ∧ s4.regs .r8 = d ∧
      lo32 (s4.regs .rax) = readU32 initMem (wordAddr statePtr a) + readU32 initMem (wordAddr statePtr b) + lo32 mxy ∧
      s4.mem = writeU32 initMem (wordAddr statePtr a) (readU32 initMem (wordAddr statePtr a) + readU32 initMem (wordAddr statePtr b) + lo32 mxy) := by
    have hr8_s3 : s3.regs .r8 = d := by
      simp [s3, s2, s1, execInstr, hrdi, hrsi, hrdx, hr8, hra, hrb, setReg32, setReg]
    simp only [s4, execInstr, h3_ok.1, h3_ok.2.1, h3_ok.2.2.2.1, h3_ok.2.2.2.2.1, hwa, ↓reduceIte,
      hr8_s3, h3_ok.2.2.2.2.2.1, h3_ok.2.2.2.2.2.2, wordAddr, and_self]
  -- Step 5..8: vd1
  have hs5 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h4_ok.1 h4_ok.2.1 (by rw [h4_ok.2.2.1]; exact dB3_28)
  let s5 := execInstr auth (.mov32SibLoad .r10 .rdi .r8) 0x2c s4
  have h5_ok : s5.halted = false ∧ s5.faulted = false ∧ s5.pc = 0x2c := by
    simp [s5, execInstr, h4_ok.1, h4_ok.2.1, h4_ok.2.2.2.1, h4_ok.2.2.2.2.1, hrd]
  have hs6 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h5_ok.1 h5_ok.2.1 (by rw [h5_ok.2.2]; exact dB3_2c)
  let s6 := execInstr auth (.xor32RR .r10 .rax) 0x2f s5
  have hs7 := stepX86_at (code := blake3GRoundBytes) (auth := auth) (st := s6)
    (by simp [s6, execInstr, h5_ok.1]) (by simp [s6, execInstr, h5_ok.2.1]) dB3_2f
  let s7 := execInstr auth (.ror32RI8 .r10 0x10#8) 0x33 s6
  have h7_ok : s7.halted = false ∧ s7.faulted = false ∧ s7.pc = 0x33 ∧
      s7.regs .rdi = statePtr ∧ s7.regs .r8 = d ∧ s7.mem = s4.mem ∧
      lo32 (s7.regs .r10) = rotr32 (readU32 s4.mem (wordAddr statePtr d) ^^^ lo32 (s4.regs .rax)) 16 := by
    have h16 : (0x10#8).toNat = 16 := rfl
    simp only [s7, s6, s5, execInstr, h4_ok.1, h4_ok.2.1, h4_ok.2.2.2.1, h4_ok.2.2.2.2.1, hrd, ↓reduceIte,
      setReg32, setReg, lo32_zeroExtend64_u32, wordAddr, h16, reduceCtorEq, and_self]
  have hs8 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h7_ok.1 h7_ok.2.1 (by rw [h7_ok.2.2.1]; exact dB3_33)
  let s8 := execInstr auth (.mov32SibStore .rdi .r8 .r10) 0x37 s7
  have h8_ok : s8.halted = false ∧ s8.faulted = false ∧ s8.pc = 0x37 ∧
      s8.regs .rdi = statePtr ∧ s8.regs .rcx = c ∧
      lo32 (s8.regs .r10) = rotr32 (readU32 s4.mem (wordAddr statePtr d) ^^^ lo32 (s4.regs .rax)) 16 ∧
      s8.mem = writeU32 s4.mem (wordAddr statePtr d) (lo32 (s7.regs .r10)) := by
    have hrcx_s7 : s7.regs .rcx = c := by
      simp [s7, s6, s5, s4, s3, s2, s1, execInstr, hrdi, hrsi, hrdx, hrcx, hr8,
            h3_ok.2.2.2.1, h3_ok.2.2.2.2.1, h4_ok.2.2.2.1, h4_ok.2.2.2.2.1,
            hra, hrb, hwa, hrd, setReg32, setReg]
    simp only [s8, execInstr, h7_ok.1, h7_ok.2.1, h7_ok.2.2.2.1, h7_ok.2.2.2.2.1, hwd, ↓reduceIte,
      hrcx_s7, h7_ok.2.2.2.2.2.1, h7_ok.2.2.2.2.2.2, wordAddr, and_self]
  -- Step 9..11: vc1
  have hs9 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h8_ok.1 h8_ok.2.1 (by rw [h8_ok.2.2.1]; exact dB3_37)
  let s9 := execInstr auth (.mov32SibLoad .r11 .rdi .rcx) 0x3b s8
  have h9_ok : s9.halted = false ∧ s9.faulted = false ∧ s9.pc = 0x3b := by
    simp [s9, execInstr, h8_ok.1, h8_ok.2.1, h8_ok.2.2.2.1, h8_ok.2.2.2.2.1, hrc]
  have hs10 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h9_ok.1 h9_ok.2.1 (by rw [h9_ok.2.2]; exact dB3_3b)
  let s10 := execInstr auth (.add32RR .r11 .r10) 0x3e s9
  have h10_ok : s10.halted = false ∧ s10.faulted = false ∧ s10.pc = 0x3e ∧
      s10.regs .rdi = statePtr ∧ s10.regs .rcx = c ∧ s10.mem = s8.mem ∧
      lo32 (s10.regs .r11) = readU32 s8.mem (wordAddr statePtr c) + lo32 (s8.regs .r10) := by
    simp only [s10, s9, execInstr, h8_ok.1, h8_ok.2.1, h8_ok.2.2.2.1, h8_ok.2.2.2.2.1, hrc, ↓reduceIte,
      setReg32, setReg, lo32_zeroExtend64_u32, wordAddr, reduceCtorEq, and_self]
  have hs11 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h10_ok.1 h10_ok.2.1 (by rw [h10_ok.2.2.1]; exact dB3_3e)
  let s11 := execInstr auth (.mov32SibStore .rdi .rcx .r11) 0x42 s10
  have h11_ok : s11.halted = false ∧ s11.faulted = false ∧ s11.pc = 0x42 ∧
      s11.regs .rdi = statePtr ∧ s11.regs .rdx = b ∧
      lo32 (s11.regs .r11) = readU32 s8.mem (wordAddr statePtr c) + lo32 (s8.regs .r10) ∧
      s11.mem = writeU32 s8.mem (wordAddr statePtr c) (lo32 (s10.regs .r11)) := by
    have hrdx_s10 : s10.regs .rdx = b := by
      simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstr, hrdi, hrsi, hrdx, hrcx, hr8,
            h3_ok.2.2.2.1, h3_ok.2.2.2.2.1, h4_ok.2.2.2.1, h4_ok.2.2.2.2.1,
            h7_ok.2.2.2.1, h7_ok.2.2.2.2.1, h8_ok.2.2.2.1, h8_ok.2.2.2.2.1,
            hra, hrb, hwa, hrd, hwd, hrc, setReg32, setReg]
    simp only [s11, execInstr, h10_ok.1, h10_ok.2.1, h10_ok.2.2.2.1, h10_ok.2.2.2.2.1, hwc, ↓reduceIte,
      hrdx_s10, h10_ok.2.2.2.2.2.1, h10_ok.2.2.2.2.2.2, wordAddr, and_self]
  -- Step 12..15: vb1
  have hs12 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h11_ok.1 h11_ok.2.1 (by rw [h11_ok.2.2.1]; exact dB3_42)
  let s12 := execInstr auth (.mov32SibLoad .r10 .rdi .rdx) 0x46 s11
  have h12_ok : s12.halted = false ∧ s12.faulted = false ∧ s12.pc = 0x46 := by
    simp [s12, execInstr, h11_ok.1, h11_ok.2.1, h11_ok.2.2.2.1, h11_ok.2.2.2.2.1, hrb]
  have hs13 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h12_ok.1 h12_ok.2.1 (by rw [h12_ok.2.2]; exact dB3_46)
  let s13 := execInstr auth (.xor32RR .r10 .r11) 0x49 s12
  have hs14 := stepX86_at (code := blake3GRoundBytes) (auth := auth) (st := s13)
    (by simp [s13, execInstr, h12_ok.1]) (by simp [s13, execInstr, h12_ok.2.1]) dB3_49
  let s14 := execInstr auth (.ror32RI8 .r10 0x0c#8) 0x4d s13
  have h14_ok : s14.halted = false ∧ s14.faulted = false ∧ s14.pc = 0x4d ∧
      s14.regs .rdi = statePtr ∧ s14.regs .rdx = b ∧ s14.mem = s11.mem ∧
      lo32 (s14.regs .r10) = rotr32 (readU32 s11.mem (wordAddr statePtr b) ^^^ lo32 (s11.regs .r11)) 12 := by
    have h12c : (0x0c#8).toNat = 12 := rfl
    simp only [s14, s13, s12, execInstr, h11_ok.1, h11_ok.2.1, h11_ok.2.2.2.1, h11_ok.2.2.2.2.1, hrb, ↓reduceIte,
      setReg32, setReg, lo32_zeroExtend64_u32, wordAddr, h12c, reduceCtorEq, and_self]
  have hs15 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h14_ok.1 h14_ok.2.1 (by rw [h14_ok.2.2.1]; exact dB3_4d)
  let s15 := execInstr auth (.mov32SibStore .rdi .rdx .r10) 0x51 s14
  have hr15 : Reaches blake3GRoundBytes auth st s15 15 :=
    Reaches.trans (Reaches.step hs1) (Reaches.trans (Reaches.step hs2) (Reaches.trans (Reaches.step hs3)
    (Reaches.trans (Reaches.step hs4) (Reaches.trans (Reaches.step hs5) (Reaches.trans (Reaches.step hs6)
    (Reaches.trans (Reaches.step hs7) (Reaches.trans (Reaches.step hs8) (Reaches.trans (Reaches.step hs9)
    (Reaches.trans (Reaches.step hs10) (Reaches.trans (Reaches.step hs11) (Reaches.trans (Reaches.step hs12)
    (Reaches.trans (Reaches.step hs13) (Reaches.trans (Reaches.step hs14) (Reaches.step hs15))))))))))))))
  have habi15 : AbiPreserved initRegs s15.regs := by
    have ha1 : AbiPreserved initRegs s1.regs := by
      simpa [s1, execInstr, hrdi, hrsi, wordAddr, hra] using abiPreserved_setReg habi (r := .rax) rfl (by decide)
    have ha2 : AbiPreserved initRegs s2.regs := by
      simpa [s2, execInstr, h1.2.2.2.2.1, h1.2.2.2.2.2, wordAddr, hrb] using abiPreserved_setReg ha1 (r := .rax) rfl (by decide)
    have ha3 : AbiPreserved initRegs s3.regs := by
      simpa [s3, execInstr] using abiPreserved_setReg ha2 (r := .rax) rfl (by decide)
    have ha4 : AbiPreserved initRegs s4.regs := by
      simpa [s4, execInstr, h3_ok.2.2.2.1, h3_ok.2.2.2.2.1, wordAddr, hwa] using ha3
    have ha5 : AbiPreserved initRegs s5.regs := by
      simpa [s5, execInstr, h4_ok.2.2.2.1, h4_ok.2.2.2.2.1, wordAddr, hrd] using abiPreserved_setReg ha4 (r := .r10) rfl (by decide)
    have ha7 : AbiPreserved initRegs s7.regs := by
      simpa [s7, s6, execInstr] using abiPreserved_setReg (abiPreserved_setReg ha5 (r := .r10) rfl (by decide)) (r := .r10) rfl (by decide)
    have ha8 : AbiPreserved initRegs s8.regs := by
      simpa [s8, execInstr, h7_ok.2.2.2.1, h7_ok.2.2.2.2.1, wordAddr, hwd] using ha7
    have ha10 : AbiPreserved initRegs s10.regs := by
      have ha9 : AbiPreserved initRegs s9.regs := by
        simpa [s9, execInstr, h8_ok.2.2.2.1, h8_ok.2.2.2.2.1, wordAddr, hrc] using abiPreserved_setReg ha8 (r := .r11) rfl (by decide)
      simpa [s10, execInstr] using abiPreserved_setReg ha9 (r := .r11) rfl (by decide)
    have ha11 : AbiPreserved initRegs s11.regs := by
      simpa [s11, execInstr, h10_ok.2.2.2.1, h10_ok.2.2.2.2.1, wordAddr, hwc] using ha10
    have ha14 : AbiPreserved initRegs s14.regs := by
      have ha12 : AbiPreserved initRegs s12.regs := by
        simpa [s12, execInstr, h11_ok.2.2.2.1, h11_ok.2.2.2.2.1, wordAddr, hrb] using abiPreserved_setReg ha11 (r := .r10) rfl (by decide)
      simpa [s14, s13, execInstr] using abiPreserved_setReg (abiPreserved_setReg ha12 (r := .r10) rfl (by decide)) (r := .r10) rfl (by decide)
    simpa [s15, execInstr, h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, wordAddr, hwb] using ha14
  refine ⟨s15, hr15, ?_, ?_, ?_, ?_, habi15, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s15, execInstr, h14_ok.1, h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, wordAddr, hwb]
  · simp [s15, execInstr, h14_ok.2.1, h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, wordAddr, hwb]
  · simp [s15, execInstr, h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, wordAddr, hwb]
  · simp only [s15, execInstr, h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, wordAddr, hwb, ↓reduceIte,
      h14_ok.2.2.2.2.2.1, h14_ok.2.2.2.2.2.2, h11_ok.2.2.2.2.2.1, h11_ok.2.2.2.2.2.2,
      h10_ok.2.2.2.2.2.2, h8_ok.2.2.2.2.2.1, h8_ok.2.2.2.2.2.2, h7_ok.2.2.2.2.2.2,
      h4_ok.2.2.2.2.2.1, h4_ok.2.2.2.2.2.2]
  · simp [s15, execInstr, h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, wordAddr, hwb]
  · simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstr,
          hrdi, hrsi, hrdx, hrcx, hr8, h3_ok.2.2.2.1, h3_ok.2.2.2.2.1, h4_ok.2.2.2.1, h4_ok.2.2.2.2.1,
          h7_ok.2.2.2.1, h7_ok.2.2.2.2.1, h8_ok.2.2.2.1, h8_ok.2.2.2.2.1,
          h10_ok.2.2.2.1, h10_ok.2.2.2.2.1, h11_ok.2.2.2.1, h11_ok.2.2.2.2.1,
          h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, hra, hrb, hwa, hrd, hwd, hrc, hwc, hwb, wordAddr, setReg32, setReg]
  · simp [s15, execInstr, h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, wordAddr, hwb]
  · simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstr,
          hrdi, hrsi, hrdx, hrcx, hr8, h3_ok.2.2.2.1, h3_ok.2.2.2.2.1, h4_ok.2.2.2.1, h4_ok.2.2.2.2.1,
          h7_ok.2.2.2.1, h7_ok.2.2.2.2.1, h8_ok.2.2.2.1, h8_ok.2.2.2.2.1,
          h10_ok.2.2.2.1, h10_ok.2.2.2.2.1, h11_ok.2.2.2.1, h11_ok.2.2.2.2.1,
          h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, hra, hrb, hwa, hrd, hwd, hrc, hwc, hwb, wordAddr, setReg32, setReg]
  · simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstr,
          hrdi, hrsi, hrdx, hrcx, hr8, h3_ok.2.2.2.1, h3_ok.2.2.2.2.1, h4_ok.2.2.2.1, h4_ok.2.2.2.2.1,
          h7_ok.2.2.2.1, h7_ok.2.2.2.2.1, h8_ok.2.2.2.1, h8_ok.2.2.2.2.1,
          h10_ok.2.2.2.1, h10_ok.2.2.2.2.1, h11_ok.2.2.2.1, h11_ok.2.2.2.2.1,
          h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, hra, hrb, hwa, hrd, hwd, hrc, hwc, hwb, wordAddr, setReg32, setReg]
  · simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstr,
          hrdi, hrsi, hrdx, hrcx, hr8, hr9, h3_ok.2.2.2.1, h3_ok.2.2.2.2.1, h4_ok.2.2.2.1, h4_ok.2.2.2.2.1,
          h7_ok.2.2.2.1, h7_ok.2.2.2.2.1, h8_ok.2.2.2.1, h8_ok.2.2.2.2.1,
          h10_ok.2.2.2.1, h10_ok.2.2.2.2.1, h11_ok.2.2.2.1, h11_ok.2.2.2.2.1,
          h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, hra, hrb, hwa, hrd, hwd, hrc, hwc, hwb, wordAddr, setReg32, setReg]
  · simp only [s15, execInstr, h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, wordAddr, hwb, ↓reduceIte,
      h14_ok.2.2.2.2.2.2, h11_ok.2.2.2.2.2.1, h11_ok.2.2.2.2.2.2, h10_ok.2.2.2.2.2.2,
      h8_ok.2.2.2.2.2.1, h8_ok.2.2.2.2.2.2, h7_ok.2.2.2.2.2.2, h4_ok.2.2.2.2.2.1, h4_ok.2.2.2.2.2.2]

-- Half-round 2 + return (`pc = 0x51` -> halted with `rax = 0`, 18 instructions)
private theorem b3_half_round_2 {auth initRegs m4} {statePtr a b c d mxy : BitVec 64} {vb1 st}
    (ha : a.toNat < 16) (hb : b.toNat < 16) (hc : c.toNat < 16) (hd : d.toNat < 16)
    (hr : MemReadableRange auth statePtr 64) (hw : MemWritableRange auth statePtr 64)
    (hh : st.halted = false) (hf : st.faulted = false) (hpc : st.pc = 0x51)
    (hmem : st.mem = m4) (habi : AbiPreserved initRegs st.regs)
    (hrdi : st.regs .rdi = statePtr) (hrsi : st.regs .rsi = a) (hrdx : st.regs .rdx = b)
    (hrcx : st.regs .rcx = c) (hr8 : st.regs .r8 = d) (hr9 : st.regs .r9 = mxy)
    (hr10 : lo32 (st.regs .r10) = vb1) :
    let aa := wordAddr statePtr a
    let ab := wordAddr statePtr b
    let ac := wordAddr statePtr c
    let ad := wordAddr statePtr d
    let my  := lo32 (mxy >>> 32)
    let va2 := readU32 m4 aa + vb1 + my
    let m5  := writeU32 m4 aa va2
    let vd2 := rotr32 (readU32 m5 ad ^^^ va2) 8
    let m6  := writeU32 m5 ad vd2
    let vc2 := readU32 m6 ac + vd2
    let m7  := writeU32 m6 ac vc2
    let vb2 := rotr32 (readU32 m7 ab ^^^ vc2) 7
    let m8  := writeU32 m7 ab vb2
    ∃ s', Reaches blake3GRoundBytes auth st s' 18 ∧
      s'.halted = true ∧ s'.faulted = false ∧ s'.regs .rax = 0#64 ∧
      s'.mem = m8 ∧ AbiPreserved initRegs s'.regs := by
  have hra := canReadWord_of_64 hr ha; have hrb := canReadWord_of_64 hr hb
  have hrc := canReadWord_of_64 hr hc; have hrd := canReadWord_of_64 hr hd
  have hwa := canWriteWord_of_64 hw ha; have hwb := canWriteWord_of_64 hw hb
  have hwc := canWriteWord_of_64 hw hc; have hwd := canWriteWord_of_64 hw hd
  dsimp only [wordAddr] at hra hrb hrc hrd hwa hwb hwc hwd
  dsimp only [lo32] at hr10
  have hs0 := stepX86_at (code := blake3GRoundBytes) (auth := auth) hh hf (by rw [hpc]; exact dB3_51)
  let s0 := execInstr auth (.shr64RI8 .r9 0x20#8) 0x55 st
  have h0_ok : s0.halted = false ∧ s0.faulted = false ∧ s0.pc = 0x55 ∧
      s0.regs .rdi = statePtr ∧ s0.regs .rsi = a ∧ s0.regs .r9 = mxy >>> 32 ∧
      lo32 (s0.regs .r10) = vb1 ∧ s0.mem = m4 := by
    simp [s0, execInstr, hh, hf, hrdi, hrsi, hr9, hr10, hmem, setReg, lo32]
  have hs1 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h0_ok.1 h0_ok.2.1 (by rw [h0_ok.2.2.1]; exact dB3_55)
  let s1 := execInstr auth (.mov32SibLoad .rax .rdi .rsi) 0x58 s0
  have h1_ok : s1.halted = false ∧ s1.faulted = false ∧ s1.pc = 0x58 := by
    simp [s1, execInstr, h0_ok.1, h0_ok.2.1, h0_ok.2.2.2.1, h0_ok.2.2.2.2.1, wordAddr, hra]
  have hs2 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h1_ok.1 h1_ok.2.1 (by rw [h1_ok.2.2]; exact dB3_58)
  let s2 := execInstr auth (.add32RR .rax .r10) 0x5b s1
  have hs3 := stepX86_at (code := blake3GRoundBytes) (auth := auth) (st := s2)
    (by simp [s2, execInstr, h1_ok.1]) (by simp [s2, execInstr, h1_ok.2.1]) dB3_5b
  let s3 := execInstr auth (.add32RR .rax .r9) 0x5e s2
  have h3_ok : s3.halted = false ∧ s3.faulted = false ∧ s3.pc = 0x5e ∧
      s3.regs .rdi = statePtr ∧ s3.regs .rsi = a ∧ s3.mem = m4 ∧
      lo32 (s3.regs .rax) = readU32 m4 (wordAddr statePtr a) + vb1 + lo32 (mxy >>> 32) := by
    simp only [s3, s2, s1, execInstr, h0_ok.1, h0_ok.2.1, h0_ok.2.2.2.1, h0_ok.2.2.2.2.1,
          h0_ok.2.2.2.2.2.1, h0_ok.2.2.2.2.2.2.1, h0_ok.2.2.2.2.2.2.2, hra, ↓reduceIte,
          setReg32, setReg, lo32_zeroExtend64_u32, wordAddr, reduceCtorEq, and_self]
  have hs4 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h3_ok.1 h3_ok.2.1 (by rw [h3_ok.2.2.1]; exact dB3_5e)
  let s4 := execInstr auth (.mov32SibStore .rdi .rsi .rax) 0x61 s3
  have h4_ok : s4.halted = false ∧ s4.faulted = false ∧ s4.pc = 0x61 ∧
      s4.regs .rdi = statePtr ∧ s4.regs .r8 = d ∧
      lo32 (s4.regs .rax) = readU32 m4 (wordAddr statePtr a) + vb1 + lo32 (mxy >>> 32) ∧
      s4.mem = writeU32 m4 (wordAddr statePtr a) (lo32 (s3.regs .rax)) := by
    have hr8_s3 : s3.regs .r8 = d := by
      simp [s3, s2, s1, s0, execInstr, hrdi, hrsi, hr8, h0_ok.2.2.2.1, h0_ok.2.2.2.2.1, hra, setReg32, setReg]
    simp only [s4, execInstr, h3_ok.1, h3_ok.2.1, h3_ok.2.2.2.1, h3_ok.2.2.2.2.1, hwa, ↓reduceIte,
      hr8_s3, h3_ok.2.2.2.2.2.1, h3_ok.2.2.2.2.2.2, wordAddr, and_self]
  -- vd2 (`0x61..0x6c`)
  have hs5 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h4_ok.1 h4_ok.2.1 (by rw [h4_ok.2.2.1]; exact dB3_61)
  let s5 := execInstr auth (.mov32SibLoad .r10 .rdi .r8) 0x65 s4
  have h5_ok : s5.halted = false ∧ s5.faulted = false ∧ s5.pc = 0x65 := by
    simp [s5, execInstr, h4_ok.1, h4_ok.2.1, h4_ok.2.2.2.1, h4_ok.2.2.2.2.1, hrd]
  have hs6 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h5_ok.1 h5_ok.2.1 (by rw [h5_ok.2.2]; exact dB3_65)
  let s6 := execInstr auth (.xor32RR .r10 .rax) 0x68 s5
  have hs7 := stepX86_at (code := blake3GRoundBytes) (auth := auth) (st := s6)
    (by simp [s6, execInstr, h5_ok.1]) (by simp [s6, execInstr, h5_ok.2.1]) dB3_68
  let s7 := execInstr auth (.ror32RI8 .r10 0x08#8) 0x6c s6
  have h7_ok : s7.halted = false ∧ s7.faulted = false ∧ s7.pc = 0x6c ∧
      s7.regs .rdi = statePtr ∧ s7.regs .r8 = d ∧ s7.mem = s4.mem ∧
      lo32 (s7.regs .r10) = rotr32 (readU32 s4.mem (wordAddr statePtr d) ^^^ lo32 (s4.regs .rax)) 8 := by
    have h8c : (0x08#8).toNat = 8 := rfl
    simp only [s7, s6, s5, execInstr, h4_ok.1, h4_ok.2.1, h4_ok.2.2.2.1, h4_ok.2.2.2.2.1, hrd, ↓reduceIte,
      setReg32, setReg, lo32_zeroExtend64_u32, wordAddr, h8c, reduceCtorEq, and_self]
  have hs8 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h7_ok.1 h7_ok.2.1 (by rw [h7_ok.2.2.1]; exact dB3_6c)
  let s8 := execInstr auth (.mov32SibStore .rdi .r8 .r10) 0x70 s7
  have h8_ok : s8.halted = false ∧ s8.faulted = false ∧ s8.pc = 0x70 ∧
      s8.regs .rdi = statePtr ∧ s8.regs .rcx = c ∧
      lo32 (s8.regs .r10) = rotr32 (readU32 s4.mem (wordAddr statePtr d) ^^^ lo32 (s4.regs .rax)) 8 ∧
      s8.mem = writeU32 s4.mem (wordAddr statePtr d) (lo32 (s7.regs .r10)) := by
    have hrcx_s7 : s7.regs .rcx = c := by
      simp [s7, s6, s5, s4, s3, s2, s1, s0, execInstr, hrdi, hrsi, hrcx, hr8,
            h0_ok.2.2.2.1, h0_ok.2.2.2.2.1, h3_ok.2.2.2.1, h3_ok.2.2.2.2.1,
            h4_ok.2.2.2.1, h4_ok.2.2.2.2.1, hra, hwa, hrd, setReg32, setReg]
    simp only [s8, execInstr, h7_ok.1, h7_ok.2.1, h7_ok.2.2.2.1, h7_ok.2.2.2.2.1, hwd, ↓reduceIte,
      hrcx_s7, h7_ok.2.2.2.2.2.1, h7_ok.2.2.2.2.2.2, wordAddr, and_self]
  -- vc2 (`0x70..0x77`)
  have hs9 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h8_ok.1 h8_ok.2.1 (by rw [h8_ok.2.2.1]; exact dB3_70)
  let s9 := execInstr auth (.mov32SibLoad .r11 .rdi .rcx) 0x74 s8
  have h9_ok : s9.halted = false ∧ s9.faulted = false ∧ s9.pc = 0x74 := by
    simp [s9, execInstr, h8_ok.1, h8_ok.2.1, h8_ok.2.2.2.1, h8_ok.2.2.2.2.1, hrc]
  have hs10 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h9_ok.1 h9_ok.2.1 (by rw [h9_ok.2.2]; exact dB3_74)
  let s10 := execInstr auth (.add32RR .r11 .r10) 0x77 s9
  have h10_ok : s10.halted = false ∧ s10.faulted = false ∧ s10.pc = 0x77 ∧
      s10.regs .rdi = statePtr ∧ s10.regs .rcx = c ∧ s10.mem = s8.mem ∧
      lo32 (s10.regs .r11) = readU32 s8.mem (wordAddr statePtr c) + lo32 (s8.regs .r10) := by
    simp only [s10, s9, execInstr, h8_ok.1, h8_ok.2.1, h8_ok.2.2.2.1, h8_ok.2.2.2.2.1, hrc, ↓reduceIte,
      setReg32, setReg, lo32_zeroExtend64_u32, wordAddr, reduceCtorEq, and_self]
  have hs11 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h10_ok.1 h10_ok.2.1 (by rw [h10_ok.2.2.1]; exact dB3_77)
  let s11 := execInstr auth (.mov32SibStore .rdi .rcx .r11) 0x7b s10
  have h11_ok : s11.halted = false ∧ s11.faulted = false ∧ s11.pc = 0x7b ∧
      s11.regs .rdi = statePtr ∧ s11.regs .rdx = b ∧
      lo32 (s11.regs .r11) = readU32 s8.mem (wordAddr statePtr c) + lo32 (s8.regs .r10) ∧
      s11.mem = writeU32 s8.mem (wordAddr statePtr c) (lo32 (s10.regs .r11)) := by
    have hrdx_s10 : s10.regs .rdx = b := by
      simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, execInstr, hrdi, hrsi, hrdx, hrcx, hr8,
            h0_ok.2.2.2.1, h0_ok.2.2.2.2.1, h3_ok.2.2.2.1, h3_ok.2.2.2.2.1,
            h4_ok.2.2.2.1, h4_ok.2.2.2.2.1, h7_ok.2.2.2.1, h7_ok.2.2.2.2.1,
            h8_ok.2.2.2.1, h8_ok.2.2.2.2.1, hra, hwa, hrd, hwd, hrc, setReg32, setReg]
    simp only [s11, execInstr, h10_ok.1, h10_ok.2.1, h10_ok.2.2.2.1, h10_ok.2.2.2.2.1, hwc, ↓reduceIte,
      hrdx_s10, h10_ok.2.2.2.2.2.1, h10_ok.2.2.2.2.2.2, wordAddr, and_self]
  -- vb2 (`0x7b..0x86`) + xor eax, eax + ret (`0x8a..0x8c`)
  have hs12 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h11_ok.1 h11_ok.2.1 (by rw [h11_ok.2.2.1]; exact dB3_7b)
  let s12 := execInstr auth (.mov32SibLoad .r10 .rdi .rdx) 0x7f s11
  have h12_ok : s12.halted = false ∧ s12.faulted = false ∧ s12.pc = 0x7f := by
    simp [s12, execInstr, h11_ok.1, h11_ok.2.1, h11_ok.2.2.2.1, h11_ok.2.2.2.2.1, hrb]
  have hs13 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h12_ok.1 h12_ok.2.1 (by rw [h12_ok.2.2]; exact dB3_7f)
  let s13 := execInstr auth (.xor32RR .r10 .r11) 0x82 s12
  have hs14 := stepX86_at (code := blake3GRoundBytes) (auth := auth) (st := s13)
    (by simp [s13, execInstr, h12_ok.1]) (by simp [s13, execInstr, h12_ok.2.1]) dB3_82
  let s14 := execInstr auth (.ror32RI8 .r10 0x07#8) 0x86 s13
  have h14_ok : s14.halted = false ∧ s14.faulted = false ∧ s14.pc = 0x86 ∧
      s14.regs .rdi = statePtr ∧ s14.regs .rdx = b ∧ s14.mem = s11.mem ∧
      lo32 (s14.regs .r10) = rotr32 (readU32 s11.mem (wordAddr statePtr b) ^^^ lo32 (s11.regs .r11)) 7 := by
    have h7c : (0x07#8).toNat = 7 := rfl
    simp only [s14, s13, s12, execInstr, h11_ok.1, h11_ok.2.1, h11_ok.2.2.2.1, h11_ok.2.2.2.2.1, hrb, ↓reduceIte,
      setReg32, setReg, lo32_zeroExtend64_u32, wordAddr, h7c, reduceCtorEq, and_self]
  have hs15 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h14_ok.1 h14_ok.2.1 (by rw [h14_ok.2.2.1]; exact dB3_86)
  let s15 := execInstr auth (.mov32SibStore .rdi .rdx .r10) 0x8a s14
  have h15_ok : s15.halted = false ∧ s15.faulted = false ∧ s15.pc = 0x8a := by
    simp [s15, execInstr, h14_ok.1, h14_ok.2.1, h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, wordAddr, hwb]
  have hs16 := stepX86_at (code := blake3GRoundBytes) (auth := auth) h15_ok.1 h15_ok.2.1 (by rw [h15_ok.2.2]; exact dB3_8a)
  let s16 := execInstr auth (.xor32RR .rax .rax) 0x8c s15
  have hs17 := stepX86_at (code := blake3GRoundBytes) (auth := auth) (st := s16)
    (by simp [s16, execInstr, h15_ok.1]) (by simp [s16, execInstr, h15_ok.2.1]) dB3_8c
  let s17 := execInstr auth .ret 0x8d s16
  have hr18 : Reaches blake3GRoundBytes auth st s17 18 :=
    Reaches.trans (Reaches.step hs0) (Reaches.trans (Reaches.step hs1) (Reaches.trans (Reaches.step hs2)
    (Reaches.trans (Reaches.step hs3) (Reaches.trans (Reaches.step hs4) (Reaches.trans (Reaches.step hs5)
    (Reaches.trans (Reaches.step hs6) (Reaches.trans (Reaches.step hs7) (Reaches.trans (Reaches.step hs8)
    (Reaches.trans (Reaches.step hs9) (Reaches.trans (Reaches.step hs10) (Reaches.trans (Reaches.step hs11)
    (Reaches.trans (Reaches.step hs12) (Reaches.trans (Reaches.step hs13) (Reaches.trans (Reaches.step hs14)
    (Reaches.trans (Reaches.step hs15) (Reaches.trans (Reaches.step hs16) (Reaches.step hs17)))))))))))))))))
  have habi17 : AbiPreserved initRegs s17.regs := by
    have ha0 : AbiPreserved initRegs s0.regs := by
      simpa [s0, execInstr] using abiPreserved_setReg habi (r := .r9) rfl (by decide)
    have ha1 : AbiPreserved initRegs s1.regs := by
      simpa [s1, execInstr, h0_ok.2.2.2.1, h0_ok.2.2.2.2.1, wordAddr, hra] using abiPreserved_setReg ha0 (r := .rax) rfl (by decide)
    have ha3 : AbiPreserved initRegs s3.regs := by
      simpa [s3, s2, execInstr] using abiPreserved_setReg (abiPreserved_setReg ha1 (r := .rax) rfl (by decide)) (r := .rax) rfl (by decide)
    have ha4 : AbiPreserved initRegs s4.regs := by
      simpa [s4, execInstr, h3_ok.2.2.2.1, h3_ok.2.2.2.2.1, wordAddr, hwa] using ha3
    have ha7 : AbiPreserved initRegs s7.regs := by
      have ha5 : AbiPreserved initRegs s5.regs := by
        simpa [s5, execInstr, h4_ok.2.2.2.1, h4_ok.2.2.2.2.1, wordAddr, hrd] using abiPreserved_setReg ha4 (r := .r10) rfl (by decide)
      simpa [s7, s6, execInstr] using abiPreserved_setReg (abiPreserved_setReg ha5 (r := .r10) rfl (by decide)) (r := .r10) rfl (by decide)
    have ha8 : AbiPreserved initRegs s8.regs := by
      simpa [s8, execInstr, h7_ok.2.2.2.1, h7_ok.2.2.2.2.1, wordAddr, hwd] using ha7
    have ha10 : AbiPreserved initRegs s10.regs := by
      have ha9 : AbiPreserved initRegs s9.regs := by
        simpa [s9, execInstr, h8_ok.2.2.2.1, h8_ok.2.2.2.2.1, wordAddr, hrc] using abiPreserved_setReg ha8 (r := .r11) rfl (by decide)
      simpa [s10, execInstr] using abiPreserved_setReg ha9 (r := .r11) rfl (by decide)
    have ha11 : AbiPreserved initRegs s11.regs := by
      simpa [s11, execInstr, h10_ok.2.2.2.1, h10_ok.2.2.2.2.1, wordAddr, hwc] using ha10
    have ha15 : AbiPreserved initRegs s15.regs := by
      have ha12 : AbiPreserved initRegs s12.regs := by
        simpa [s12, execInstr, h11_ok.2.2.2.1, h11_ok.2.2.2.2.1, wordAddr, hrb] using abiPreserved_setReg ha11 (r := .r10) rfl (by decide)
      have ha14 : AbiPreserved initRegs s14.regs := by
        simpa [s14, s13, execInstr] using abiPreserved_setReg (abiPreserved_setReg ha12 (r := .r10) rfl (by decide)) (r := .r10) rfl (by decide)
      simpa [s15, execInstr, h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, wordAddr, hwb] using ha14
    simpa [s17, s16, execInstr] using abiPreserved_setReg ha15 (r := .rax) rfl (by decide)
  refine ⟨s17, hr18, rfl, by simp [s17, s16, execInstr, h15_ok.2.1], ?_, ?_, habi17⟩
  · simp [s17, s16, execInstr, setReg32, setReg]
  · simp only [s17, s16, s15, execInstr, h14_ok.2.2.2.1, h14_ok.2.2.2.2.1, wordAddr, hwb, ↓reduceIte,
      h14_ok.2.2.2.2.2.1, h14_ok.2.2.2.2.2.2, h11_ok.2.2.2.2.2.1, h11_ok.2.2.2.2.2.2,
      h10_ok.2.2.2.2.2.2, h8_ok.2.2.2.2.2.1, h8_ok.2.2.2.2.2.2, h7_ok.2.2.2.2.2.2,
      h4_ok.2.2.2.2.2.1, h4_ok.2.2.2.2.2.2, h3_ok.2.2.2.2.2.2]

/-- **Main Soundness Theorem for `blake3GRoundBytes` (149B standalone PIC x86_64)**:
For ANY 64-byte state buffer `[statePtr, statePtr + 64)`, ANY indices `a, b, c, d`, and ANY
packed message pair `mxy = mx | (my << 32)`:
- Terminates in `<= 48` steps with ZERO faults and ZERO stack spills,
- Preserves ALL 6 System V AMD64 callee-saved GPRs (`rbx, rbp, r12..r15`) and `rsp`,
- If `a, b, c, d < 16`: returns `rax = 0` and transforms memory identically to `blake3GMemSpec`
  (exact BLAKE3 `G` quarter-round with rotations `16, 12, 8, 7` mod `2^32`),
- If ANY index `a, b, c, d >= 16`: returns `rax = -1` and leaves memory 100% untouched! -/
theorem blake3_g_round_sound
    (auth : MemAuth) (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (statePtr a b c d mxy : BitVec 64)
    (hrdi : initRegs .rdi = statePtr) (hrsi : initRegs .rsi = a) (hrdx : initRegs .rdx = b)
    (hrcx : initRegs .rcx = c) (hr8 : initRegs .r8 = d) (hr9 : initRegs .r9 = mxy)
    (hr : MemReadableRange auth statePtr 64) (hw : MemWritableRange auth statePtr 64) :
    let post := execAbi blake3GRoundBytes auth BLAKE3_G_FUEL initRegs initMem
    post.halted = true ∧
    post.faulted = false ∧
    AbiPreserved initRegs post.regs ∧
    (if a.toNat < 16 ∧ b.toNat < 16 ∧ c.toNat < 16 ∧ d.toNat < 16 then
       post.regs .rax = 0#64 ∧
       post.mem = blake3GMemSpec initMem statePtr a b c d (lo32 mxy) (lo32 (mxy >>> 32))
     else
       post.regs .rax = ERR_BAD_HEADER ∧
       post.mem = initMem) := by
  dsimp only [execAbi]
  let s0 := initAbiState initRegs initMem
  have habi0 : AbiPreserved initRegs s0.regs := ⟨fun _ _ => rfl, rfl⟩
  -- Bounds check a < 16 (`0x00`, `0x04`)
  have hs1 := stepX86_at (code := blake3GRoundBytes) (auth := auth) (st := s0) rfl rfl dB3_00
  let s1 := execInstr auth (.cmp64RI8 .rsi 0x10#8) 0x04 s0
  have hs2 := stepX86_at (code := blake3GRoundBytes) (auth := auth) (st := s1) rfl rfl dB3_04
  let s2 := execInstr auth (.jcc .ae 0x8d) 0x0a s1
  have hr_2 : Reaches blake3GRoundBytes auth s0 s2 2 := Reaches.trans (Reaches.step hs1) (Reaches.step hs2)
  have hcf1 : s1.flags.cf = decide (a.toNat < 16) := by
    simp [s1, s0, initAbiState, execInstr, cmpFlags64, hrsi, BitVec.ult]
  by_cases ha : a.toNat < 16
  · have hpc2 : s2.pc = 0x0a := by simp [s2, execInstr, hcf1, ha]
    -- Bounds check b < 16 (`0x0a`, `0x0e`)
    have hs3 := stepX86_at (code := blake3GRoundBytes) (auth := auth) (st := s2) rfl rfl (by rw [hpc2]; exact dB3_0a)
    let s3 := execInstr auth (.cmp64RI8 .rdx 0x10#8) 0x0e s2
    have hs4 := stepX86_at (code := blake3GRoundBytes) (auth := auth) (st := s3) rfl rfl dB3_0e
    let s4 := execInstr auth (.jcc .ae 0x8d) 0x10 s3
    have hr_4 : Reaches blake3GRoundBytes auth s0 s4 4 :=
      Reaches.trans hr_2 (Reaches.trans (Reaches.step hs3) (Reaches.step hs4))
    have hcf3 : s3.flags.cf = decide (b.toNat < 16) := by
      simp [s3, s2, s1, s0, initAbiState, execInstr, cmpFlags64, hrdx, BitVec.ult]
    by_cases hb : b.toNat < 16
    · have hpc4 : s4.pc = 0x10 := by simp [s4, execInstr, hcf3, hb]
      -- Bounds check c < 16 (`0x10`, `0x14`)
      have hs5 := stepX86_at (code := blake3GRoundBytes) (auth := auth) (st := s4) rfl rfl (by rw [hpc4]; exact dB3_10)
      let s5 := execInstr auth (.cmp64RI8 .rcx 0x10#8) 0x14 s4
      have hs6 := stepX86_at (code := blake3GRoundBytes) (auth := auth) (st := s5) rfl rfl dB3_14
      let s6 := execInstr auth (.jcc .ae 0x8d) 0x16 s5
      have hr_6 : Reaches blake3GRoundBytes auth s0 s6 6 :=
        Reaches.trans hr_4 (Reaches.trans (Reaches.step hs5) (Reaches.step hs6))
      have hcf5 : s5.flags.cf = decide (c.toNat < 16) := by
        simp [s5, s4, s3, s2, s1, s0, initAbiState, execInstr, cmpFlags64, hrcx, BitVec.ult]
      by_cases hc : c.toNat < 16
      · have hpc6 : s6.pc = 0x16 := by simp [s6, execInstr, hcf5, hc]
        -- Bounds check d < 16 (`0x16`, `0x1a`)
        have hs7 := stepX86_at (code := blake3GRoundBytes) (auth := auth) (st := s6) rfl rfl (by rw [hpc6]; exact dB3_16)
        let s7 := execInstr auth (.cmp64RI8 .r8 0x10#8) 0x1a s6
        have hs8 := stepX86_at (code := blake3GRoundBytes) (auth := auth) (st := s7) rfl rfl dB3_1a
        let s8 := execInstr auth (.jcc .ae 0x8d) 0x1c s7
        have hr_8 : Reaches blake3GRoundBytes auth s0 s8 8 :=
          Reaches.trans hr_6 (Reaches.trans (Reaches.step hs7) (Reaches.step hs8))
        have hcf7 : s7.flags.cf = decide (d.toNat < 16) := by
          simp [s7, s6, s5, s4, s3, s2, s1, s0, initAbiState, execInstr, cmpFlags64, hr8, BitVec.ult]
        by_cases hd : d.toNat < 16
        · simp only [ha, hb, hc, hd, and_self, ↓reduceIte]
          have hpc8 : s8.pc = 0x1c := by simp [s8, execInstr, hcf7, hd]
          rcases b3_half_round_1 (auth := auth) (initRegs := initRegs) (initMem := initMem)
            (statePtr := statePtr) (a := a) (b := b) (c := c) (d := d) (mxy := mxy) (st := s8)
            ha hb hc hd hr hw rfl rfl hpc8 rfl habi0 hrdi hrsi hrdx hrcx hr8 hr9
            with ⟨sMid, hrMid, hhM, hfM, hpcM, hmemM, habiM, hrdiM, hrsiM, hrdxM, hrcxM, hr8M, hr9M, hr10M⟩
          rcases b3_half_round_2 (auth := auth) (initRegs := initRegs)
            (statePtr := statePtr) (a := a) (b := b) (c := c) (d := d) (mxy := mxy) (st := sMid)
            ha hb hc hd hr hw hhM hfM hpcM hmemM habiM hrdiM hrsiM hrdxM hrcxM hr8M hr9M hr10M
            with ⟨sFin, hrFin, hhF, hfF, hraxF, hmemF, habiF⟩
          have hrun := Reaches.to_run_halted (fuel := BLAKE3_G_FUEL)
            (Reaches.trans (Reaches.trans hr_8 hrMid) hrFin) hhF (by unfold BLAKE3_G_FUEL; omega)
          rw [hrun]
          exact ⟨hhF, hfF, habiF, hraxF, hmemF⟩
        · have hnot : ¬ (a.toNat < 16 ∧ b.toNat < 16 ∧ c.toNat < 16 ∧ d.toNat < 16) := by omega
          simp only [hnot, ↓reduceIte]
          have hpc8 : s8.pc = 0x8d := by simp [s8, execInstr, hcf7, hd]
          have he := b3_oob_exit (auth := auth) (st := s8) rfl rfl hpc8
          have hrun := Reaches.to_run_halted (fuel := BLAKE3_G_FUEL) (Reaches.trans hr_8 he) rfl (by unfold BLAKE3_G_FUEL; omega)
          rw [hrun]
          exact ⟨rfl, rfl, abiPreserved_setReg habi0 (r := .rax) rfl (by decide), by simp [setReg], rfl⟩
      · have hnot : ¬ (a.toNat < 16 ∧ b.toNat < 16 ∧ c.toNat < 16 ∧ d.toNat < 16) := by omega
        simp only [hnot, ↓reduceIte]
        have hpc6 : s6.pc = 0x8d := by simp [s6, execInstr, hcf5, hc]
        have he := b3_oob_exit (auth := auth) (st := s6) rfl rfl hpc6
        have hrun := Reaches.to_run_halted (fuel := BLAKE3_G_FUEL) (Reaches.trans hr_6 he) rfl (by unfold BLAKE3_G_FUEL; omega)
        rw [hrun]
        exact ⟨rfl, rfl, abiPreserved_setReg habi0 (r := .rax) rfl (by decide), by simp [setReg], rfl⟩
    · have hnot : ¬ (a.toNat < 16 ∧ b.toNat < 16 ∧ c.toNat < 16 ∧ d.toNat < 16) := by omega
      simp only [hnot, ↓reduceIte]
      have hpc4 : s4.pc = 0x8d := by simp [s4, execInstr, hcf3, hb]
      have he := b3_oob_exit (auth := auth) (st := s4) rfl rfl hpc4
      have hrun := Reaches.to_run_halted (fuel := BLAKE3_G_FUEL) (Reaches.trans hr_4 he) rfl (by unfold BLAKE3_G_FUEL; omega)
      rw [hrun]
      exact ⟨rfl, rfl, abiPreserved_setReg habi0 (r := .rax) rfl (by decide), by simp [setReg], rfl⟩
  · have hnot : ¬ (a.toNat < 16 ∧ b.toNat < 16 ∧ c.toNat < 16 ∧ d.toNat < 16) := by omega
    simp only [hnot, ↓reduceIte]
    have hpc2 : s2.pc = 0x8d := by simp [s2, execInstr, hcf1, ha]
    have he := b3_oob_exit (auth := auth) (st := s2) rfl rfl hpc2
    have hrun := Reaches.to_run_halted (fuel := BLAKE3_G_FUEL) (Reaches.trans hr_2 he) rfl (by unfold BLAKE3_G_FUEL; omega)
    rw [hrun]
    exact ⟨rfl, rfl, abiPreserved_setReg habi0 (r := .rax) rfl (by decide), by simp [setReg], rfl⟩

private theorem wordAddr_disjoint (statePtr : BitVec 64) {idx1 idx2 : BitVec 64}
    (h1 : idx1.toNat < 16) (h2 : idx2.toNat < 16) (hne : idx1 ≠ idx2) :
    ∀ i < 4, ∀ j < 4,
      wordAddr statePtr idx1 + BitVec.ofNat 64 i ≠ wordAddr statePtr idx2 + BitVec.ofNat 64 j := by
  intro i hi j hj heq
  rw [wordAddr_eq_ofNat statePtr idx1 h1, wordAddr_eq_ofNat statePtr idx2 h2,
      BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at heq
  have hsub : BitVec.ofNat 64 (idx1.toNat * 4 + i) = BitVec.ofNat 64 (idx2.toNat * 4 + j) := by
    have := congrArg (fun x => x - statePtr) heq
    simpa using this
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat] at hnat
  have hneNat : idx1.toNat ≠ idx2.toNat := fun hn => hne (BitVec.eq_of_toNat_eq hn)
  omega

/-- **BLAKE3 Distinct-Index Functional Agreement & Frame Preservation (`blake3_g_round_distinct_spec`)**:
Whenever `a, b, c, d < 16` are pairwise distinct (as in every BLAKE3 column & diagonal step),
the post-state words `(state[a], state[b], state[c], state[d])` equal the pure functional 4-word
`blake3GSpec`, AND every other word `state[k]` (`k ∉ {a,b,c,d}`) + all outside memory are untouched! -/
theorem blake3_g_round_distinct_spec
    (auth : MemAuth) (initRegs : TcbReg → BitVec 64) (initMem : Mem)
    (statePtr a b c d mxy : BitVec 64)
    (hrdi : initRegs .rdi = statePtr) (hrsi : initRegs .rsi = a) (hrdx : initRegs .rdx = b)
    (hrcx : initRegs .rcx = c) (hr8 : initRegs .r8 = d) (hr9 : initRegs .r9 = mxy)
    (hr : MemReadableRange auth statePtr 64) (hw : MemWritableRange auth statePtr 64)
    (ha : a.toNat < 16) (hb : b.toNat < 16) (hc : c.toNat < 16) (hd : d.toNat < 16)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let post := execAbi blake3GRoundBytes auth BLAKE3_G_FUEL initRegs initMem
    let (va', vb', vc', vd') :=
      blake3GSpec (readU32 initMem (wordAddr statePtr a))
                  (readU32 initMem (wordAddr statePtr b))
                  (readU32 initMem (wordAddr statePtr c))
                  (readU32 initMem (wordAddr statePtr d))
                  (lo32 mxy) (lo32 (mxy >>> 32))
    post.regs .rax = 0#64 ∧
    readU32 post.mem (wordAddr statePtr a) = va' ∧
    readU32 post.mem (wordAddr statePtr b) = vb' ∧
    readU32 post.mem (wordAddr statePtr c) = vc' ∧
    readU32 post.mem (wordAddr statePtr d) = vd' ∧
    (∀ k : BitVec 64, k.toNat < 16 → k ≠ a → k ≠ b → k ≠ c → k ≠ d →
       readU32 post.mem (wordAddr statePtr k) = readU32 initMem (wordAddr statePtr k)) := by
  have hs := blake3_g_round_sound auth initRegs initMem statePtr a b c d mxy
    hrdi hrsi hrdx hrcx hr8 hr9 hr hw
  simp only [ha, hb, hc, hd, and_self, ↓reduceIte] at hs
  rcases hs with ⟨_, _, _, hrax, hmem⟩
  have d_ab := wordAddr_disjoint statePtr ha hb hab
  have d_ac := wordAddr_disjoint statePtr ha hc hac
  have d_ad := wordAddr_disjoint statePtr ha hd had
  have d_ba := wordAddr_disjoint statePtr hb ha (Ne.symm hab)
  have d_bc := wordAddr_disjoint statePtr hb hc hbc
  have d_bd := wordAddr_disjoint statePtr hb hd hbd
  have d_ca := wordAddr_disjoint statePtr hc ha (Ne.symm hac)
  have d_cb := wordAddr_disjoint statePtr hc hb (Ne.symm hbc)
  have d_cd := wordAddr_disjoint statePtr hc hd hcd
  have d_da := wordAddr_disjoint statePtr hd ha (Ne.symm had)
  have d_db := wordAddr_disjoint statePtr hd hb (Ne.symm hbd)
  have d_dc := wordAddr_disjoint statePtr hd hc (Ne.symm hcd)
  dsimp only [blake3GSpec]
  refine ⟨hrax, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmem]; unfold blake3GMemSpec
    simp only [readU32_writeU32_same, readU32_writeU32_disjoint _ _ _ _ d_ab,
      readU32_writeU32_disjoint _ _ _ _ d_ac, readU32_writeU32_disjoint _ _ _ _ d_ad,
      readU32_writeU32_disjoint _ _ _ _ d_ba, readU32_writeU32_disjoint _ _ _ _ d_bc,
      readU32_writeU32_disjoint _ _ _ _ d_bd, readU32_writeU32_disjoint _ _ _ _ d_ca,
      readU32_writeU32_disjoint _ _ _ _ d_cb, readU32_writeU32_disjoint _ _ _ _ d_cd,
      readU32_writeU32_disjoint _ _ _ _ d_da, readU32_writeU32_disjoint _ _ _ _ d_db,
      readU32_writeU32_disjoint _ _ _ _ d_dc]
  · rw [hmem]; unfold blake3GMemSpec
    simp only [readU32_writeU32_same, readU32_writeU32_disjoint _ _ _ _ d_ab,
      readU32_writeU32_disjoint _ _ _ _ d_ac, readU32_writeU32_disjoint _ _ _ _ d_ad,
      readU32_writeU32_disjoint _ _ _ _ d_ba, readU32_writeU32_disjoint _ _ _ _ d_bc,
      readU32_writeU32_disjoint _ _ _ _ d_bd, readU32_writeU32_disjoint _ _ _ _ d_ca,
      readU32_writeU32_disjoint _ _ _ _ d_cb, readU32_writeU32_disjoint _ _ _ _ d_cd,
      readU32_writeU32_disjoint _ _ _ _ d_da, readU32_writeU32_disjoint _ _ _ _ d_db,
      readU32_writeU32_disjoint _ _ _ _ d_dc]
  · rw [hmem]; unfold blake3GMemSpec
    simp only [readU32_writeU32_same, readU32_writeU32_disjoint _ _ _ _ d_ab,
      readU32_writeU32_disjoint _ _ _ _ d_ac, readU32_writeU32_disjoint _ _ _ _ d_ad,
      readU32_writeU32_disjoint _ _ _ _ d_ba, readU32_writeU32_disjoint _ _ _ _ d_bc,
      readU32_writeU32_disjoint _ _ _ _ d_bd, readU32_writeU32_disjoint _ _ _ _ d_ca,
      readU32_writeU32_disjoint _ _ _ _ d_cb, readU32_writeU32_disjoint _ _ _ _ d_cd,
      readU32_writeU32_disjoint _ _ _ _ d_da, readU32_writeU32_disjoint _ _ _ _ d_db,
      readU32_writeU32_disjoint _ _ _ _ d_dc]
  · rw [hmem]; unfold blake3GMemSpec
    simp only [readU32_writeU32_same, readU32_writeU32_disjoint _ _ _ _ d_ab,
      readU32_writeU32_disjoint _ _ _ _ d_ac, readU32_writeU32_disjoint _ _ _ _ d_ad,
      readU32_writeU32_disjoint _ _ _ _ d_ba, readU32_writeU32_disjoint _ _ _ _ d_bc,
      readU32_writeU32_disjoint _ _ _ _ d_bd, readU32_writeU32_disjoint _ _ _ _ d_ca,
      readU32_writeU32_disjoint _ _ _ _ d_cb, readU32_writeU32_disjoint _ _ _ _ d_cd,
      readU32_writeU32_disjoint _ _ _ _ d_da, readU32_writeU32_disjoint _ _ _ _ d_db,
      readU32_writeU32_disjoint _ _ _ _ d_dc]
  · intro k hk hka hkb hkc hkd
    have d_ka := wordAddr_disjoint statePtr hk ha hka
    have d_kb := wordAddr_disjoint statePtr hk hb hkb
    have d_kc := wordAddr_disjoint statePtr hk hc hkc
    have d_kd := wordAddr_disjoint statePtr hk hd hkd
    rw [hmem]; unfold blake3GMemSpec
    simp only [readU32_writeU32_disjoint _ _ _ _ d_ka, readU32_writeU32_disjoint _ _ _ _ d_kb,
      readU32_writeU32_disjoint _ _ _ _ d_kc, readU32_writeU32_disjoint _ _ _ _ d_kd]

/-! ## 10. Fail-Closed Negative Controls (`4` Mathematical Refutations) -/

theorem stepX86_faulted (code : List UInt8) (auth : MemAuth) (st : X86State)
    (h : st.faulted = true) : stepX86 code auth st = st := by
  simp [stepX86, h]

theorem runX86_faulted (code : List UInt8) (auth : MemAuth) (n : Nat) (st : X86State)
    (h : st.faulted = true) : runX86 code auth n st = st := by
  induction n with
  | zero => rfl
  | succ k ih => simp [runX86, stepX86_faulted code auth st h, ih]

private def stepX86From (getB : Nat → Option UInt8) (auth : MemAuth) (st : X86State) : X86State :=
  if st.halted || st.faulted then st
  else
    match decodeX86From getB st.pc with
    | some (ins, nextPc) => execInstr auth ins nextPc st
    | none => { st with faulted := true }

private def runX86From (getB : Nat → Option UInt8) (auth : MemAuth) : Nat → X86State → X86State
  | 0, st => st
  | n + 1, st => runX86From getB auth n (stepX86From getB auth st)

private theorem runX86_eq_runX86From {code getB auth}
    (h : (fun i => code[i]?) = getB) (n : Nat) (st : X86State) :
    runX86 code auth n st = runX86From getB auth n st := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih =>
      simp only [runX86, runX86From]
      have hs : stepX86 code auth st = stepX86From getB auth st := by
        simp [stepX86, stepX86From, decodeX86At, h]
      rw [hs]
      exact ih (stepX86From getB auth st)

/-- Replace byte at index `pos` in a byte list (used to construct exact 1-byte tampered binaries). -/
def patchByte (bs : List UInt8) (pos : Nat) (val : UInt8) : List UInt8 :=
  bs.set pos val

private theorem patchByte_getElem? (bs : List UInt8) (pos : Nat) (val : UInt8) (hlt : pos < bs.length) :
    (fun i => (patchByte bs pos val)[i]?) = (fun i => if i == pos then some val else bs[i]?) := by
  funext i
  simp only [patchByte]
  by_cases heq : i = pos
  · subst heq
    simp [List.getElem?_set_self hlt]
  · simp [beq_false_of_ne heq, List.getElem?_set_ne (Ne.symm heq)]

/-- Tampered ELF auditor #1: flips byte `0xde` (`je .Lerr2` `0x74` → `jne .Lerr2` `0x75`)
in the W+X segment check. -/
def elfTamperedWxBytes : List UInt8 := patchByte elf64LoaderAuditBytes 0xde 0x75

/-- Tampered ELF auditor #2: flips byte `0xc7` (`testl $1, %eax` → `testl $2, %eax`)
in the executable `PT_GNU_STACK` check. -/
def elfTamperedExecStackBytes : List UInt8 := patchByte elf64LoaderAuditBytes 0xc7 0x02

/-- Tampered BLAKE3 G-round #3: flips byte `0x32` (`rorl $16` `0x10` → `rorl $15` `0x0f`). -/
def blake3TamperedRot15Bytes : List UInt8 := patchByte blake3GRoundBytes 0x32 0x0f

/-- Tampered BLAKE3 G-round #4: flips byte `0x03` (`cmpq $16, %rsi` `0x10` → `cmpq $32, %rsi` `0x20`). -/
def blake3TamperedOobGuardBytes : List UInt8 := patchByte blake3GRoundBytes 0x03 0x20

private def elfWxGetB (i : Nat) : Option UInt8 := if i == 0xde then some 0x75 else elfByte i
private def elfStackGetB (i : Nat) : Option UInt8 := if i == 0xc7 then some 0x02 else elfByte i
private def b3Rot15GetB (i : Nat) : Option UInt8 := if i == 0x32 then some 0x0f else b3Byte i
private def b3OobGetB (i : Nat) : Option UInt8 := if i == 0x03 then some 0x20 else b3Byte i

private theorem elfWxGetB_eq : (fun i => elfTamperedWxBytes[i]?) = elfWxGetB := by
  have h := patchByte_getElem? elf64LoaderAuditBytes 0xde 0x75 (by rw [elf64LoaderAuditBytes_length]; omega)
  funext i
  have hi := congrFun h i
  simp only [elfTamperedWxBytes, elfWxGetB, ← congrFun elfByte_eq i] at hi ⊢
  exact hi

private theorem elfStackGetB_eq : (fun i => elfTamperedExecStackBytes[i]?) = elfStackGetB := by
  have h := patchByte_getElem? elf64LoaderAuditBytes 0xc7 0x02 (by rw [elf64LoaderAuditBytes_length]; omega)
  funext i
  have hi := congrFun h i
  simp only [elfTamperedExecStackBytes, elfStackGetB, ← congrFun elfByte_eq i] at hi ⊢
  exact hi

private theorem b3Rot15GetB_eq : (fun i => blake3TamperedRot15Bytes[i]?) = b3Rot15GetB := by
  have h := patchByte_getElem? blake3GRoundBytes 0x32 0x0f (by rw [blake3GRoundBytes_length]; omega)
  funext i
  have hi := congrFun h i
  simp only [blake3TamperedRot15Bytes, b3Rot15GetB, ← congrFun b3Byte_eq i] at hi ⊢
  exact hi

private theorem b3OobGetB_eq : (fun i => blake3TamperedOobGuardBytes[i]?) = b3OobGetB := by
  have h := patchByte_getElem? blake3GRoundBytes 0x03 0x20 (by rw [blake3GRoundBytes_length]; omega)
  funext i
  have hi := congrFun h i
  simp only [blake3TamperedOobGuardBytes, b3OobGetB, ← congrFun b3Byte_eq i] at hi ⊢
  exact hi

private def mkMemFromList (base : BitVec 64) (bs : List UInt8) : Mem :=
  fun addr =>
    let off := (addr - base).toNat
    match bs[off]? with
    | some b => b
    | none => 0

private def allAuth : MemAuth := { canRead := fun _ => true, canWrite := fun _ => true }

private def auth64At (base : BitVec 64) : MemAuth :=
  { canRead  := fun a => (a - base).toNat < 64,
    canWrite := fun a => (a - base).toNat < 64 }

/-- Minimal 120-byte ELF64 image with 1 `PT_LOAD` (`p_flags = PF_R | PF_W | PF_X = 7`). -/
private def sampleWxElfBytes : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00, 0,0,0,0,0,0,0,0,
   0x02, 0x00, 0x3e, 0x00, 0x01, 0x00, 0x00, 0x00,
   0,0,0,0,0,0,0,0,
   0x40, 0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,
   0,0,0,0, 0x40, 0x00, 0x38, 0x00, 0x01, 0x00, 0,0, 0,0, 0,0,
   0x01, 0,0,0, 0x07, 0,0,0,
   0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
   0x40, 0,0,0,0,0,0,0, 0x40, 0,0,0,0,0,0,0, 0x00, 0x10, 0,0,0,0,0,0]

/-- Minimal 176-byte ELF64 image with 1 valid `PF_R|PF_X` `PT_LOAD` + 1 exec `PT_GNU_STACK` (`PF_R|PF_X=5`). -/
private def sampleExecStackElfBytes : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00, 0,0,0,0,0,0,0,0,
   0x02, 0x00, 0x3e, 0x00, 0x01, 0x00, 0x00, 0x00,
   0,0,0,0,0,0,0,0,
   0x40, 0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,
   0,0,0,0, 0x40, 0x00, 0x38, 0x00, 0x02, 0x00, 0,0, 0,0, 0,0,
   0x01, 0,0,0, 0x05, 0,0,0,
   0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
   0x40, 0,0,0,0,0,0,0, 0x40, 0,0,0,0,0,0,0, 0x00, 0x10, 0,0,0,0,0,0,
   0x51, 0xe5, 0x74, 0x64, 0x05, 0,0,0,
   0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0, 0x10, 0,0,0,0,0,0,0]

private def elfTestRegs (elfLen : BitVec 64) : TcbReg → BitVec 64
  | .rdi => 0x1000#64
  | .rsi => elfLen
  | .rdx => 0x2000#64
  | _    => 0#64

private def flattenRegs (r : TcbReg → BitVec 64) : TcbReg → BitVec 64 :=
  let v_rax := r .rax; let v_rcx := r .rcx; let v_rdx := r .rdx; let v_rbx := r .rbx
  let v_rsp := r .rsp; let v_rbp := r .rbp; let v_rsi := r .rsi; let v_rdi := r .rdi
  let v_r8  := r .r8;  let v_r9  := r .r9;  let v_r10 := r .r10; let v_r11 := r .r11
  let v_r12 := r .r12; let v_r13 := r .r13; let v_r14 := r .r14; let v_r15 := r .r15
  fun
    | .rax => v_rax | .rcx => v_rcx | .rdx => v_rdx | .rbx => v_rbx
    | .rsp => v_rsp | .rbp => v_rbp | .rsi => v_rsi | .rdi => v_rdi
    | .r8  => v_r8  | .r9  => v_r9  | .r10 => v_r10 | .r11 => v_r11
    | .r12 => v_r12 | .r13 => v_r13 | .r14 => v_r14 | .r15 => v_r15

private theorem flattenRegs_eq (r : TcbReg → BitVec 64) : flattenRegs r = r := by
  funext x; cases x <;> rfl

private def flattenState (st : X86State) : X86State :=
  { st with regs := flattenRegs st.regs }

private theorem flattenState_eq (st : X86State) : flattenState st = st := by
  cases st; simp [flattenState, flattenRegs_eq]

private def runFlat (getB : Nat → Option UInt8) (auth : MemAuth) : Nat → X86State → X86State
  | 0, st => st
  | n + 1, st => runFlat getB auth n (flattenState (stepX86From getB auth st))

private theorem runX86From_eq_runFlat (getB : Nat → Option UInt8) (auth : MemAuth) (n : Nat) (st : X86State) :
    runX86From getB auth n st = runFlat getB auth n st := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih =>
      simp only [runX86From, runFlat, flattenState_eq]
      exact ih (stepX86From getB auth st)

private def flattenB3Mem (m : Mem) : Mem :=
  let b00 := m 0x1000#64; let b01 := m 0x1001#64; let b02 := m 0x1002#64; let b03 := m 0x1003#64
  let b10 := m 0x1010#64; let b11 := m 0x1011#64; let b12 := m 0x1012#64; let b13 := m 0x1013#64
  let b20 := m 0x1020#64; let b21 := m 0x1021#64; let b22 := m 0x1022#64; let b23 := m 0x1023#64
  let b30 := m 0x1030#64; let b31 := m 0x1031#64; let b32 := m 0x1032#64; let b33 := m 0x1033#64
  fun a =>
    if a == 0x1000#64 then b00 else if a == 0x1001#64 then b01 else if a == 0x1002#64 then b02 else if a == 0x1003#64 then b03
    else if a == 0x1010#64 then b10 else if a == 0x1011#64 then b11 else if a == 0x1012#64 then b12 else if a == 0x1013#64 then b13
    else if a == 0x1020#64 then b20 else if a == 0x1021#64 then b21 else if a == 0x1022#64 then b22 else if a == 0x1023#64 then b23
    else if a == 0x1030#64 then b30 else if a == 0x1031#64 then b31 else if a == 0x1032#64 then b32 else if a == 0x1033#64 then b33
    else m a

private theorem ite_beq_mem (m : Mem) (a k : BitVec 64) (r : UInt8) (h : r = m a) :
    (if a == k then m k else r) = m a := by
  by_cases heq : a = k
  · subst heq; simp
  · simp [beq_false_of_ne heq, h]

private theorem flattenB3Mem_eq (m : Mem) : flattenB3Mem m = m := by
  funext a
  unfold flattenB3Mem
  repeat apply ite_beq_mem
  rfl

private def runFlatB3 (getB : Nat → Option UInt8) (auth : MemAuth) : Nat → X86State → X86State
  | 0, st => st
  | n + 1, st =>
      let st' := stepX86From getB auth st
      runFlatB3 getB auth n { st' with regs := flattenRegs st'.regs, mem := flattenB3Mem st'.mem }

private theorem runX86From_eq_runFlatB3 (getB : Nat → Option UInt8) (auth : MemAuth) (n : Nat) (st : X86State) :
    runX86From getB auth n st = runFlatB3 getB auth n st := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih =>
      simp only [runX86From, runFlatB3, flattenRegs_eq, flattenB3Mem_eq]
      exact ih (stepX86From getB auth st)

set_option maxRecDepth 4096 in
private theorem run_wx_75_halts :
    (runFlat elfWxGetB allAuth 75 (initAbiState (elfTestRegs 120#64) (mkMemFromList 0x1000#64 sampleWxElfBytes))).halted = true ∧
    (runFlat elfWxGetB allAuth 75 (initAbiState (elfTestRegs 120#64) (mkMemFromList 0x1000#64 sampleWxElfBytes))).regs .rax = 0#64 := by
  decide

set_option maxRecDepth 4096 in
private theorem run_stack_85_halts :
    (runFlat elfStackGetB allAuth 85 (initAbiState (elfTestRegs 176#64) (mkMemFromList 0x1000#64 sampleExecStackElfBytes))).halted = true ∧
    (runFlat elfStackGetB allAuth 85 (initAbiState (elfTestRegs 176#64) (mkMemFromList 0x1000#64 sampleExecStackElfBytes))).regs .rax = 0#64 := by
  decide

/-- **Negative Control 1 (`elf64_audit_tampered_wx_opcode_refuted`)**:
Flipping the W+X branch opcode (`je` → `jne` at `0xde`) causes the tampered binary to return `0`
(ACCEPT!) on a concrete W+X ELF64 image where `elf64AuditSpec` requires `-2` (`ERR_WX_SEGMENT`)! -/
theorem elf64_audit_tampered_wx_opcode_refuted :
    ¬ (∀ (mem : Mem) (elfPtr elfLen outPtr : BitVec 64) (regs : TcbReg → BitVec 64),
        regs .rdi = elfPtr → regs .rsi = elfLen → regs .rdx = outPtr →
        (execAbi elfTamperedWxBytes allAuth ELF64_AUDIT_FUEL regs mem).regs .rax =
          (elf64AuditSpec mem elfPtr elfLen).retCode) := by
  intro h
  have hspec := h (mkMemFromList 0x1000#64 sampleWxElfBytes) 0x1000#64 120#64 0x2000#64
    (elfTestRegs 120#64) rfl rfl rfl
  have h75 : runX86 elfTamperedWxBytes allAuth 75 (initAbiState (elfTestRegs 120#64) (mkMemFromList 0x1000#64 sampleWxElfBytes)) =
      runFlat elfWxGetB allAuth 75 (initAbiState (elfTestRegs 120#64) (mkMemFromList 0x1000#64 sampleWxElfBytes)) := by
    rw [runX86_eq_runX86From elfWxGetB_eq, runX86From_eq_runFlat]
  have hfull : execAbi elfTamperedWxBytes allAuth ELF64_AUDIT_FUEL (elfTestRegs 120#64) (mkMemFromList 0x1000#64 sampleWxElfBytes) =
      runFlat elfWxGetB allAuth 75 (initAbiState (elfTestRegs 120#64) (mkMemFromList 0x1000#64 sampleWxElfBytes)) := by
    unfold execAbi
    rw [show ELF64_AUDIT_FUEL = 75 + 415 from rfl, runX86_add, h75]
    exact runX86_halted _ _ 415 _ run_wx_75_halts.1
  have hbad : (execAbi elfTamperedWxBytes allAuth ELF64_AUDIT_FUEL (elfTestRegs 120#64)
      (mkMemFromList 0x1000#64 sampleWxElfBytes)).regs .rax = 0#64 := by
    rw [hfull]; exact run_wx_75_halts.2
  have hexp : (elf64AuditSpec (mkMemFromList 0x1000#64 sampleWxElfBytes) 0x1000#64 120#64).retCode =
      ERR_WX_SEGMENT := by decide
  rw [hbad, hexp] at hspec
  exact absurd hspec (by decide)

/-- **Negative Control 2 (`elf64_audit_tampered_exec_stack_refuted`)**:
Flipping `testl $1` → `testl $2` at `0xc7` causes the tampered binary to return `0` (ACCEPT!)
on a concrete executable `PT_GNU_STACK` (`PF_R | PF_X = 5`) where `elf64AuditSpec` requires `-3`! -/
theorem elf64_audit_tampered_exec_stack_refuted :
    ¬ (∀ (mem : Mem) (elfPtr elfLen outPtr : BitVec 64) (regs : TcbReg → BitVec 64),
        regs .rdi = elfPtr → regs .rsi = elfLen → regs .rdx = outPtr →
        (execAbi elfTamperedExecStackBytes allAuth ELF64_AUDIT_FUEL regs mem).regs .rax =
          (elf64AuditSpec mem elfPtr elfLen).retCode) := by
  intro h
  have hspec := h (mkMemFromList 0x1000#64 sampleExecStackElfBytes) 0x1000#64 176#64 0x2000#64
    (elfTestRegs 176#64) rfl rfl rfl
  have h85 : runX86 elfTamperedExecStackBytes allAuth 85 (initAbiState (elfTestRegs 176#64) (mkMemFromList 0x1000#64 sampleExecStackElfBytes)) =
      runFlat elfStackGetB allAuth 85 (initAbiState (elfTestRegs 176#64) (mkMemFromList 0x1000#64 sampleExecStackElfBytes)) := by
    rw [runX86_eq_runX86From elfStackGetB_eq, runX86From_eq_runFlat]
  have hfull : execAbi elfTamperedExecStackBytes allAuth ELF64_AUDIT_FUEL (elfTestRegs 176#64) (mkMemFromList 0x1000#64 sampleExecStackElfBytes) =
      runFlat elfStackGetB allAuth 85 (initAbiState (elfTestRegs 176#64) (mkMemFromList 0x1000#64 sampleExecStackElfBytes)) := by
    unfold execAbi
    rw [show ELF64_AUDIT_FUEL = 85 + 405 from rfl, runX86_add, h85]
    exact runX86_halted _ _ 405 _ run_stack_85_halts.1
  have hbad : (execAbi elfTamperedExecStackBytes allAuth ELF64_AUDIT_FUEL (elfTestRegs 176#64)
      (mkMemFromList 0x1000#64 sampleExecStackElfBytes)).regs .rax = 0#64 := by
    rw [hfull]; exact run_stack_85_halts.2
  have hexp : (elf64AuditSpec (mkMemFromList 0x1000#64 sampleExecStackElfBytes) 0x1000#64 176#64).retCode =
      ERR_EXEC_STACK := by decide
  rw [hbad, hexp] at hspec
  exact absurd hspec (by decide)

private def b3TestRegs (a b c d mxy : BitVec 64) : TcbReg → BitVec 64
  | .rdi => 0x1000#64
  | .rsi => a
  | .rdx => b
  | .rcx => c
  | .r8  => d
  | .r9  => mxy
  | _    => 0#64

private def b3IvMem : Mem :=
  flattenB3Mem <|
    writeU32 (writeU32 (writeU32 (writeU32 (fun _ => 0)
      (wordAddr 0x1000#64 0#64) 0x6a09e667#32)
      (wordAddr 0x1000#64 4#64) 0xbb67ae85#32)
      (wordAddr 0x1000#64 8#64) 0x3c6ef372#32)
      (wordAddr 0x1000#64 12#64) 0xa54ff53a#32

set_option maxRecDepth 4096 in
private theorem run_b3_rot15_42 :
    (runFlatB3 b3Rot15GetB allAuth 42 (initAbiState (b3TestRegs 0#64 4#64 8#64 12#64 0x0102030405060708#64) b3IvMem)).halted = true ∧
    readU32 (runFlatB3 b3Rot15GetB allAuth 42 (initAbiState (b3TestRegs 0#64 4#64 8#64 12#64 0x0102030405060708#64) b3IvMem)).mem (wordAddr 0x1000#64 12#64) ≠
      readU32 (blake3GMemSpec b3IvMem 0x1000#64 0#64 4#64 8#64 12#64
        (lo32 0x0102030405060708#64) (lo32 (0x0102030405060708#64 >>> 32))) (wordAddr 0x1000#64 12#64) := by
  decide

private theorem run_b3_oob_10 :
    (runX86From b3OobGetB (auth64At 0x1000#64) 10 (initAbiState (b3TestRegs 16#64 4#64 8#64 12#64 0#64) b3IvMem)).faulted = true := by
  decide

/-- **Negative Control 3 (`blake3_g_round_tampered_rot15_refuted`)**:
Tampering rotation constant `16` → `15` at byte `0x32` produces a strictly wrong `state[12]`
on BLAKE3 IV input, mathematically refuting soundness against `blake3GSpec`! -/
theorem blake3_g_round_tampered_rot15_refuted :
    ¬ (∀ (mem : Mem) (statePtr a b c d mxy : BitVec 64) (regs : TcbReg → BitVec 64),
        regs .rdi = statePtr → regs .rsi = a → regs .rdx = b →
        regs .rcx = c → regs .r8 = d → regs .r9 = mxy →
        a.toNat < 16 → b.toNat < 16 → c.toNat < 16 → d.toNat < 16 →
        readU32 (execAbi blake3TamperedRot15Bytes allAuth BLAKE3_G_FUEL regs mem).mem (wordAddr statePtr d) =
          readU32 (blake3GMemSpec mem statePtr a b c d (lo32 mxy) (lo32 (mxy >>> 32))) (wordAddr statePtr d)) := by
  intro h
  have h1 := h b3IvMem 0x1000#64 0#64 4#64 8#64 12#64 0x0102030405060708#64
    (b3TestRegs 0#64 4#64 8#64 12#64 0x0102030405060708#64)
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  have h42 : runX86 blake3TamperedRot15Bytes allAuth 42 (initAbiState (b3TestRegs 0#64 4#64 8#64 12#64 0x0102030405060708#64) b3IvMem) =
      runFlatB3 b3Rot15GetB allAuth 42 (initAbiState (b3TestRegs 0#64 4#64 8#64 12#64 0x0102030405060708#64) b3IvMem) := by
    rw [runX86_eq_runX86From b3Rot15GetB_eq, runX86From_eq_runFlatB3]
  have hfull : execAbi blake3TamperedRot15Bytes allAuth BLAKE3_G_FUEL (b3TestRegs 0#64 4#64 8#64 12#64 0x0102030405060708#64) b3IvMem =
      runFlatB3 b3Rot15GetB allAuth 42 (initAbiState (b3TestRegs 0#64 4#64 8#64 12#64 0x0102030405060708#64) b3IvMem) := by
    unfold execAbi
    rw [show BLAKE3_G_FUEL = 42 + 6 from rfl, runX86_add, h42]
    exact runX86_halted _ _ 6 _ run_b3_rot15_42.1
  rw [hfull] at h1
  exact run_b3_rot15_42.2 h1

/-- **Negative Control 4 (`blake3_g_round_tampered_oob_guard_refuted`)**:
Tampering `cmpq $16, %rsi` → `cmpq $32, %rsi` at byte `0x03` causes OOB index `a = 16` to FAULT
on a 64-byte-authorized state buffer (`PROT_NONE` guard!) instead of safely returning `-1`! -/
theorem blake3_g_round_tampered_oob_guard_refuted :
    ¬ (∀ (mem : Mem) (statePtr a b c d mxy : BitVec 64) (regs : TcbReg → BitVec 64),
        regs .rdi = statePtr → regs .rsi = a → regs .rdx = b →
        regs .rcx = c → regs .r8 = d → regs .r9 = mxy →
        (execAbi blake3TamperedOobGuardBytes (auth64At statePtr) BLAKE3_G_FUEL regs mem).faulted = false) := by
  intro h
  have h1 := h b3IvMem 0x1000#64 16#64 4#64 8#64 12#64 0#64
    (b3TestRegs 16#64 4#64 8#64 12#64 0#64) rfl rfl rfl rfl rfl rfl
  have h10 : runX86 blake3TamperedOobGuardBytes (auth64At 0x1000#64) 10 (initAbiState (b3TestRegs 16#64 4#64 8#64 12#64 0#64) b3IvMem) =
      runX86From b3OobGetB (auth64At 0x1000#64) 10 (initAbiState (b3TestRegs 16#64 4#64 8#64 12#64 0#64) b3IvMem) :=
    runX86_eq_runX86From b3OobGetB_eq 10 _
  have hfull : execAbi blake3TamperedOobGuardBytes (auth64At 0x1000#64) BLAKE3_G_FUEL (b3TestRegs 16#64 4#64 8#64 12#64 0#64) b3IvMem =
      runX86From b3OobGetB (auth64At 0x1000#64) 10 (initAbiState (b3TestRegs 16#64 4#64 8#64 12#64 0#64) b3IvMem) := by
    unfold execAbi
    rw [show BLAKE3_G_FUEL = 10 + 38 from rfl, runX86_add, h10]
    exact runX86_faulted _ _ 38 _ run_b3_oob_10
  rw [hfull, run_b3_oob_10] at h1
  cases h1

/-! ## 11. Master Certificate (Single Root Export for `leanexport` + `nanoda_bin`) -/

/-- Master certificate bundling ALL positive soundness theorems, security theorems, ABI preservation,
and all 4 fail-closed negative-control refutations for single-root `leanexport` + `nanoda_bin` (8 MB)
+ `leanchecker-paranoid --fresh`. -/
theorem noble_pcc_self_tcb_master_certificate :
    elf64LoaderAuditBytes.length = 355 ∧
    blake3GRoundBytes.length = 149 ∧
    (∀ auth initRegs initMem elfPtr elfLen outPtr,
      initRegs .rdi = elfPtr → initRegs .rsi = elfLen → initRegs .rdx = outPtr →
      MemReadableRange auth elfPtr elfLen.toNat → MemWritableRange auth outPtr 16 →
      let post := execAbi elf64LoaderAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem
      let spec := elf64AuditSpec initMem elfPtr elfLen
      post.halted = true ∧ post.faulted = false ∧
      post.regs .rax = spec.retCode ∧ AbiPreserved initRegs post.regs) ∧
    (∀ auth initRegs initMem elfPtr elfLen outPtr idx,
      initRegs .rdi = elfPtr → initRegs .rsi = elfLen → initRegs .rdx = outPtr →
      MemReadableRange auth elfPtr elfLen.toNat → MemWritableRange auth outPtr 16 →
      elf64HeaderOk initMem elfPtr elfLen = true →
      idx < (readU16 initMem (elfPtr + 56#64)).toNat →
      readU32 initMem (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56)) = PT_LOAD_U32 →
      (readU32 initMem (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56) + 4#64) &&& 3#32) = 3#32 →
      (execAbi elf64LoaderAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax ≠ 0#64) ∧
    (∀ auth initRegs initMem elfPtr elfLen outPtr idx,
      initRegs .rdi = elfPtr → initRegs .rsi = elfLen → initRegs .rdx = outPtr →
      MemReadableRange auth elfPtr elfLen.toNat → MemWritableRange auth outPtr 16 →
      elf64HeaderOk initMem elfPtr elfLen = true →
      idx < (readU16 initMem (elfPtr + 56#64)).toNat →
      readU32 initMem (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56)) = PT_GNU_STACK_U32 →
      (readU32 initMem (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56) + 4#64) &&& 1#32) ≠ 0#32 →
      (execAbi elf64LoaderAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax ≠ 0#64) ∧
    (∀ auth initRegs initMem elfPtr elfLen outPtr idx,
      initRegs .rdi = elfPtr → initRegs .rsi = elfLen → initRegs .rdx = outPtr →
      MemReadableRange auth elfPtr elfLen.toNat → MemWritableRange auth outPtr 16 →
      elf64HeaderOk initMem elfPtr elfLen = true →
      idx < (readU16 initMem (elfPtr + 56#64)).toNat →
      readU32 initMem (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56)) = PT_LOAD_U32 →
      ((readU64 initMem (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56) + 32#64)).toNat >
        (readU64 initMem (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56) + 40#64)).toNat ∨
       (readU64 initMem (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56) + 8#64)).toNat +
        (readU64 initMem (elfPtr + readU64 initMem (elfPtr + 32#64) + BitVec.ofNat 64 (idx * 56) + 32#64)).toNat > elfLen.toNat) →
      (execAbi elf64LoaderAuditBytes auth ELF64_AUDIT_FUEL initRegs initMem).regs .rax ≠ 0#64) ∧
    (∀ auth initRegs initMem statePtr a b c d mxy,
      initRegs .rdi = statePtr → initRegs .rsi = a → initRegs .rdx = b →
      initRegs .rcx = c → initRegs .r8 = d → initRegs .r9 = mxy →
      MemReadableRange auth statePtr 64 → MemWritableRange auth statePtr 64 →
      a.toNat < 16 → b.toNat < 16 → c.toNat < 16 → d.toNat < 16 →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      let post := execAbi blake3GRoundBytes auth BLAKE3_G_FUEL initRegs initMem
      let (va', vb', vc', vd') :=
        blake3GSpec (readU32 initMem (wordAddr statePtr a))
                    (readU32 initMem (wordAddr statePtr b))
                    (readU32 initMem (wordAddr statePtr c))
                    (readU32 initMem (wordAddr statePtr d))
                    (lo32 mxy) (lo32 (mxy >>> 32))
      post.regs .rax = 0#64 ∧
      readU32 post.mem (wordAddr statePtr a) = va' ∧
      readU32 post.mem (wordAddr statePtr b) = vb' ∧
      readU32 post.mem (wordAddr statePtr c) = vc' ∧
      readU32 post.mem (wordAddr statePtr d) = vd') ∧
    (¬ (∀ mem elfPtr elfLen outPtr regs,
      regs .rdi = elfPtr → regs .rsi = elfLen → regs .rdx = outPtr →
      (execAbi elfTamperedWxBytes allAuth ELF64_AUDIT_FUEL regs mem).regs .rax =
        (elf64AuditSpec mem elfPtr elfLen).retCode)) ∧
    (¬ (∀ mem elfPtr elfLen outPtr regs,
      regs .rdi = elfPtr → regs .rsi = elfLen → regs .rdx = outPtr →
      (execAbi elfTamperedExecStackBytes allAuth ELF64_AUDIT_FUEL regs mem).regs .rax =
        (elf64AuditSpec mem elfPtr elfLen).retCode)) ∧
    (¬ (∀ mem statePtr a b c d mxy regs,
      regs .rdi = statePtr → regs .rsi = a → regs .rdx = b →
      regs .rcx = c → regs .r8 = d → regs .r9 = mxy →
      a.toNat < 16 → b.toNat < 16 → c.toNat < 16 → d.toNat < 16 →
      readU32 (execAbi blake3TamperedRot15Bytes allAuth BLAKE3_G_FUEL regs mem).mem (wordAddr statePtr d) =
        readU32 (blake3GMemSpec mem statePtr a b c d (lo32 mxy) (lo32 (mxy >>> 32))) (wordAddr statePtr d))) ∧
    (¬ (∀ mem statePtr a b c d mxy regs,
      regs .rdi = statePtr → regs .rsi = a → regs .rdx = b →
      regs .rcx = c → regs .r8 = d → regs .r9 = mxy →
      (execAbi blake3TamperedOobGuardBytes (auth64At statePtr) BLAKE3_G_FUEL regs mem).faulted = false)) := by
  refine ⟨elf64LoaderAuditBytes_length, blake3GRoundBytes_length,
    ?_, ?_, ?_, ?_, ?_,
    elf64_audit_tampered_wx_opcode_refuted,
    elf64_audit_tampered_exec_stack_refuted,
    blake3_g_round_tampered_rot15_refuted,
    blake3_g_round_tampered_oob_guard_refuted⟩
  · intro auth initRegs initMem elfPtr elfLen outPtr hrdi hrsi hrdx helf hout
    have h := elf64_audit_sound auth initRegs initMem elfPtr elfLen outPtr hrdi hrsi hrdx helf hout
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro auth initRegs initMem elfPtr elfLen outPtr idx hrdi hrsi hrdx helf hout hhdr hidx hload hwx
    exact (elf64_audit_rejects_wx_always auth initRegs initMem elfPtr elfLen outPtr idx
      hrdi hrsi hrdx helf hout hhdr hidx hload hwx).2.2.1
  · intro auth initRegs initMem elfPtr elfLen outPtr idx hrdi hrsi hrdx helf hout hhdr hidx hgs hexec
    exact (elf64_audit_rejects_exec_stack_always auth initRegs initMem elfPtr elfLen outPtr idx
      hrdi hrsi hrdx helf hout hhdr hidx hgs hexec).2.2.1
  · intro auth initRegs initMem elfPtr elfLen outPtr idx hrdi hrsi hrdx helf hout hhdr hidx hload htrunc
    exact (elf64_audit_rejects_truncated_pt_load auth initRegs initMem elfPtr elfLen outPtr idx
      hrdi hrsi hrdx helf hout hhdr hidx hload htrunc).2.2.1
  · intro auth initRegs initMem statePtr a b c d mxy hrdi hrsi hrdx hrcx hr8 hr9 hr hw
      ha hb hc hd hab hac had hbc hbd hcd
    have h := blake3_g_round_distinct_spec auth initRegs initMem statePtr a b c d mxy
      hrdi hrsi hrdx hrcx hr8 hr9 hr hw ha hb hc hd hab hac had hbc hbd hcd
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end X86_64PccTcbSem
