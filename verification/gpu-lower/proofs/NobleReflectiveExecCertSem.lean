/-
  NobleReflectiveExecCertSem.lean
  ===============================
  Reusable Certificate-Carrying Reflective Symbolic-Execution, Bitvector & Constant-Time
  Checker for Pure Lean 4.35 Option B PCC (`OnixResearch/noble-lang`).

  Design Invariants:
  - Imports ONLY `NobleBaseDefs` (ZERO modifications to pinned `NobleBaseDefs.lean`).
  - Strictly pure Lean 4.35: ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
  - Linear `O(N)` machine-byte stream decoding & symbolic execution so proofs collapse to a
    single `checkExecCert_sound cert rfl` term with zero hand-written per-instruction decode,
    step, or constant-time trace lemmas.
-/

import NobleBaseDefs

namespace NobleReflectiveExecCertSem

open NobleBaseDefs

/-! ============================================================================
    SECTION 1: System V AMD64 GPR + 128-Bit XMM Machine State
    ============================================================================ -/

/-- All 16 architectural x86-64 64-bit general-purpose registers. -/
inductive Gpr where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Hardware 3-bit ModRM/REX register encoding (`0..7`). -/
@[simp] def Gpr.enc3 : Gpr → UInt8
  | .rax | .r8  => 0
  | .rcx | .r9  => 1
  | .rdx | .r10 => 2
  | .rbx | .r11 => 3
  | .rsp | .r12 => 4
  | .rbp | .r13 => 5
  | .rsi | .r14 => 6
  | .rdi | .r15 => 7

/-- True for extended registers `r8..r15` (requiring REX.R / REX.B). -/
@[simp] def Gpr.isExt : Gpr → Bool
  | .r8 | .r9 | .r10 | .r11 | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- System V AMD64 callee-saved GPRs (`rbx, rbp, rsp, r12..r15`). -/
@[simp] def Gpr.isCalleeSaved : Gpr → Bool
  | .rbx | .rsp | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- Decode a GPR from `(rexBit, low3)`. -/
@[simp] def Gpr.ofEnc (ext : Bool) (low3 : UInt8) : Option Gpr :=
  match ext, low3 with
  | false, 0 => some .rax | false, 1 => some .rcx
  | false, 2 => some .rdx | false, 3 => some .rbx
  | false, 4 => some .rsp | false, 5 => some .rbp
  | false, 6 => some .rsi | false, 7 => some .rdi
  | true,  0 => some .r8  | true,  1 => some .r9
  | true,  2 => some .r10 | true,  3 => some .r11
  | true,  4 => some .r12 | true,  5 => some .r13
  | true,  6 => some .r14 | true,  7 => some .r15
  | _,     _ => none

/-- Flat 16-slot GPR file (`O(1)` kernel reduction, zero closure nesting). -/
structure GprFile where
  rax : BitVec 64
  rcx : BitVec 64
  rdx : BitVec 64
  rbx : BitVec 64
  rsp : BitVec 64
  rbp : BitVec 64
  rsi : BitVec 64
  rdi : BitVec 64
  r8  : BitVec 64
  r9  : BitVec 64
  r10 : BitVec 64
  r11 : BitVec 64
  r12 : BitVec 64
  r13 : BitVec 64
  r14 : BitVec 64
  r15 : BitVec 64
  deriving DecidableEq, Repr

@[simp] def GprFile.get (f : GprFile) : Gpr → BitVec 64
  | .rax => f.rax | .rcx => f.rcx | .rdx => f.rdx | .rbx => f.rbx
  | .rsp => f.rsp | .rbp => f.rbp | .rsi => f.rsi | .rdi => f.rdi
  | .r8  => f.r8  | .r9  => f.r9  | .r10 => f.r10 | .r11 => f.r11
  | .r12 => f.r12 | .r13 => f.r13 | .r14 => f.r14 | .r15 => f.r15

@[simp] def GprFile.set (f : GprFile) (r : Gpr) (v : BitVec 64) : GprFile :=
  match r with
  | .rax => { f with rax := v } | .rcx => { f with rcx := v }
  | .rdx => { f with rdx := v } | .rbx => { f with rbx := v }
  | .rsp => { f with rsp := v } | .rbp => { f with rbp := v }
  | .rsi => { f with rsi := v } | .rdi => { f with rdi := v }
  | .r8  => { f with r8  := v } | .r9  => { f with r9  := v }
  | .r10 => { f with r10 := v } | .r11 => { f with r11 := v }
  | .r12 => { f with r12 := v } | .r13 => { f with r13 := v }
  | .r14 => { f with r14 := v } | .r15 => { f with r15 := v }

theorem GprFile.get_set_eq (f : GprFile) (r : Gpr) (v : BitVec 64) :
    (f.set r v).get r = v := by
  cases r <;> rfl

theorem GprFile.get_set_ne (f : GprFile) (r r' : Gpr) (v : BitVec 64) (h : r ≠ r') :
    (f.set r v).get r' = f.get r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

/-- Low 8 SSE2/AVX 128-bit XMM registers (`xmm0..xmm7`). -/
inductive XmmReg where
  | xmm0 | xmm1 | xmm2 | xmm3 | xmm4 | xmm5 | xmm6 | xmm7
  deriving DecidableEq, Repr

@[simp] def XmmReg.ofEnc : UInt8 → Option XmmReg
  | 0 => some .xmm0 | 1 => some .xmm1 | 2 => some .xmm2 | 3 => some .xmm3
  | 4 => some .xmm4 | 5 => some .xmm5 | 6 => some .xmm6 | 7 => some .xmm7
  | _ => none

/-- 128-bit XMM vector modeled as four 32-bit unsigned lanes (`w0..w3`). -/
structure XmmVal where
  w0 : BitVec 32
  w1 : BitVec 32
  w2 : BitVec 32
  w3 : BitVec 32
  deriving DecidableEq, Repr

@[simp] def XmmVal.paddd (a b : XmmVal) : XmmVal :=
  { w0 := a.w0 + b.w0, w1 := a.w1 + b.w1, w2 := a.w2 + b.w2, w3 := a.w3 + b.w3 }

@[simp] def XmmVal.psubd (a b : XmmVal) : XmmVal :=
  { w0 := a.w0 - b.w0, w1 := a.w1 - b.w1, w2 := a.w2 - b.w2, w3 := a.w3 - b.w3 }

@[simp] def XmmVal.pxor (a b : XmmVal) : XmmVal :=
  { w0 := a.w0 ^^^ b.w0, w1 := a.w1 ^^^ b.w1, w2 := a.w2 ^^^ b.w2, w3 := a.w3 ^^^ b.w3 }

/-- Flat 8-slot XMM register file (`O(1)` kernel reduction). -/
structure XmmFile where
  x0 : XmmVal
  x1 : XmmVal
  x2 : XmmVal
  x3 : XmmVal
  x4 : XmmVal
  x5 : XmmVal
  x6 : XmmVal
  x7 : XmmVal
  deriving DecidableEq, Repr

@[simp] def XmmFile.get (f : XmmFile) : XmmReg → XmmVal
  | .xmm0 => f.x0 | .xmm1 => f.x1 | .xmm2 => f.x2 | .xmm3 => f.x3
  | .xmm4 => f.x4 | .xmm5 => f.x5 | .xmm6 => f.x6 | .xmm7 => f.x7

@[simp] def XmmFile.set (f : XmmFile) (r : XmmReg) (v : XmmVal) : XmmFile :=
  match r with
  | .xmm0 => { f with x0 := v } | .xmm1 => { f with x1 := v }
  | .xmm2 => { f with x2 := v } | .xmm3 => { f with x3 := v }
  | .xmm4 => { f with x4 := v } | .xmm5 => { f with x5 := v }
  | .xmm6 => { f with x6 := v } | .xmm7 => { f with x7 := v }

theorem XmmFile.get_set_eq (f : XmmFile) (r : XmmReg) (v : XmmVal) :
    (f.set r v).get r = v := by
  cases r <;> rfl

theorem XmmFile.get_set_ne (f : XmmFile) (r r' : XmmReg) (v : XmmVal) (h : r ≠ r') :
    (f.set r v).get r' = f.get r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

/-- Concrete architectural x86-64/SSE2 machine state. -/
structure MachineState where
  pc        : Nat
  gprs      : GprFile
  xmms      : XmmFile
  mem       : Mem
  readable  : List MemRange
  writable  : List MemRange
  stackUsed : Nat
  maxStack  : Nat
  halted    : Bool

/-! ============================================================================
    SECTION 2: Real x86-64 / SSE2 Machine Instructions & Exact Byte Decoder
    ============================================================================ -/

/-- Decoded x86-64 / SSE2 micro-kernel instruction set. -/
inductive ExecInstr where
  | movRR64      (dst src : Gpr)
  | addRR64      (dst src : Gpr)
  | subRR64      (dst src : Gpr)
  | xorRR64      (dst src : Gpr)
  | andRR64      (dst src : Gpr)
  | orRR64       (dst src : Gpr)
  | rorImm64     (dst : Gpr) (imm : UInt8)
  | rolImm64     (dst : Gpr) (imm : UInt8)
  | shrImm64     (dst : Gpr) (imm : UInt8)
  | shlImm64     (dst : Gpr) (imm : UInt8)
  | addRR32      (dst src : Gpr)
  | xorRR32      (dst src : Gpr)
  | rorImm32     (dst : Gpr) (imm : UInt8)
  | rolImm32     (dst : Gpr) (imm : UInt8)
  | loadU64Disp0 (dst base : Gpr)
  | loadU64Disp8 (dst base : Gpr) (disp8 : UInt8)
  | storeU64Disp0 (base src : Gpr)
  | storeU64Disp8 (base src : Gpr) (disp8 : UInt8)
  | padddXmm     (dst src : XmmReg)
  | psubdXmm     (dst src : XmmReg)
  | pxorXmm      (dst src : XmmReg)
  | jzRegRel8    (condReg : Gpr) (rel8 : UInt8) -- `test r64, r64; jz rel8` (5 bytes)
  | ret
  deriving DecidableEq, Repr

/-- Helper decoder for REX.W (`0x48..0x4F`) 64-bit x86-64 instructions. -/
def decodeRexW (rex op modrm : UInt8) (rest : List UInt8) :
    Option (ExecInstr × Nat × List UInt8) :=
  let rexR := (rex &&& 0x04) != 0
  let rexB := (rex &&& 0x01) != 0
  let modBits := modrm >>> 6
  let regBits := (modrm >>> 3) &&& 7
  let rmBits  := modrm &&& 7
  if op == 0xc1 && modBits == 3 && !rexR then
    match rest, Gpr.ofEnc rexB rmBits with
    | imm :: rest', some dst =>
      match regBits with
      | 0 => some (.rolImm64 dst imm, 4, rest')
      | 1 => some (.rorImm64 dst imm, 4, rest')
      | 4 => some (.shlImm64 dst imm, 4, rest')
      | 5 => some (.shrImm64 dst imm, 4, rest')
      | _ => none
    | _, _ => none
  else if op == 0x85 && modBits == 3 && rexR == rexB && regBits == rmBits then
    match rest, Gpr.ofEnc rexB rmBits with
    | 0x74 :: rel8 :: rest', some condReg => some (.jzRegRel8 condReg rel8, 5, rest')
    | _, _ => none
  else if op == 0x8b && modBits == 0 && rmBits != 4 && rmBits != 5 then
    match Gpr.ofEnc rexR regBits, Gpr.ofEnc rexB rmBits with
    | some dst, some base => some (.loadU64Disp0 dst base, 3, rest)
    | _, _ => none
  else if op == 0x8b && modBits == 1 && rmBits != 4 then
    match rest, Gpr.ofEnc rexR regBits, Gpr.ofEnc rexB rmBits with
    | disp8 :: rest', some dst, some base => some (.loadU64Disp8 dst base disp8, 4, rest')
    | _, _, _ => none
  else if op == 0x89 && modBits == 0 && rmBits != 4 && rmBits != 5 then
    match Gpr.ofEnc rexR regBits, Gpr.ofEnc rexB rmBits with
    | some src, some base => some (.storeU64Disp0 base src, 3, rest)
    | _, _ => none
  else if op == 0x89 && modBits == 1 && rmBits != 4 then
    match rest, Gpr.ofEnc rexR regBits, Gpr.ofEnc rexB rmBits with
    | disp8 :: rest', some src, some base => some (.storeU64Disp8 base src disp8, 4, rest')
    | _, _, _ => none
  else if modBits == 3 then
    match Gpr.ofEnc rexB rmBits, Gpr.ofEnc rexR regBits with
    | some dst, some src =>
      match op with
      | 0x89 => some (.movRR64 dst src, 3, rest)
      | 0x01 => some (.addRR64 dst src, 3, rest)
      | 0x29 => some (.subRR64 dst src, 3, rest)
      | 0x31 => some (.xorRR64 dst src, 3, rest)
      | 0x21 => some (.andRR64 dst src, 3, rest)
      | 0x09 => some (.orRR64  dst src, 3, rest)
      | _    => none
    | _, _ => none
  else none

private theorem decodeRexW_drop (rex op modrm : UInt8) (rest : List UInt8)
    {ins : ExecInstr} {len : Nat} {rem' : List UInt8}
    (h : decodeRexW rex op modrm rest = some (ins, len, rem')) :
    (rex :: op :: modrm :: rest).drop len = rem' := by
  unfold decodeRexW at h
  dsimp only at h
  split at h
  · split at h
    · split at h <;> cases h <;> rfl
    · cases h
  · split at h
    · split at h
      · cases h; rfl
      · cases h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · split at h
        · split at h
          · cases h; rfl
          · cases h
        · split at h
          · split at h
            · cases h; rfl
            · cases h
          · split at h
            · split at h
              · cases h; rfl
              · cases h
            · split at h
              · split at h
                · split at h <;> cases h <;> rfl
                · cases h
              · cases h

/-- Exact x86-64/SSE2 byte decoder operating on the head of a byte stream.
Returns `some (instr, byteLen, remainingBytes)` or `none` on invalid/truncated encoding. -/
def decodeInstrPrefix : List UInt8 → Option (ExecInstr × Nat × List UInt8)
  | 0xc3 :: rest => some (.ret, 1, rest)
  -- SSE2 4×u32 register-register instructions (`66 0F <op> <modrm>` with `mod=11`)
  | 0x66 :: 0x0f :: op :: modrm :: rest =>
    if (modrm >>> 6) == 3 then
      match XmmReg.ofEnc ((modrm >>> 3) &&& 7), XmmReg.ofEnc (modrm &&& 7) with
      | some dst, some src =>
        match op with
        | 0xfe => some (.padddXmm dst src, 4, rest)
        | 0xfa => some (.psubdXmm dst src, 4, rest)
        | 0xef => some (.pxorXmm  dst src, 4, rest)
        | _    => none
      | _, _ => none
    else none
  -- REX.W 64-bit or 32-bit low-GPR instructions
  | b0 :: b1 :: b2 :: rest =>
    if (b0 &&& 0xf8) == 0x48 && ((b0 &&& 0x02) == 0) then
      decodeRexW b0 b1 b2 rest
    else if b0 == 0xc1 && (b1 >>> 6) == 3 then
      match Gpr.ofEnc false (b1 &&& 7) with
      | some dst =>
        match (b1 >>> 3) &&& 7 with
        | 0 => some (.rolImm32 dst b2, 3, rest)
        | 1 => some (.rorImm32 dst b2, 3, rest)
        | _ => none
      | none => none
    else if (b0 == 0x01 || b0 == 0x31) && (b1 >>> 6) == 3 then
      match Gpr.ofEnc false (b1 &&& 7), Gpr.ofEnc false ((b1 >>> 3) &&& 7) with
      | some dst, some src =>
        if b0 == 0x01 then some (.addRR32 dst src, 2, b2 :: rest)
        else some (.xorRR32 dst src, 2, b2 :: rest)
      | _, _ => none
    else none
  -- 2-byte trailing 32-bit add/xor (`01 modrm`, `31 modrm`)
  | op :: modrm :: rest =>
    if (op == 0x01 || op == 0x31) && (modrm >>> 6) == 3 then
      match Gpr.ofEnc false (modrm &&& 7), Gpr.ofEnc false ((modrm >>> 3) &&& 7) with
      | some dst, some src =>
        if op == 0x01 then some (.addRR32 dst src, 2, rest)
        else some (.xorRR32 dst src, 2, rest)
      | _, _ => none
    else none
  | _ => none

/-- Structural soundness of `decodeInstrPrefix`: `bs.drop len = rest` whenever decoding succeeds. -/
theorem decodeInstrPrefix_drop :
    ∀ {bs : List UInt8} {ins : ExecInstr} {len : Nat} {rest : List UInt8},
      decodeInstrPrefix bs = some (ins, len, rest) →
      bs.drop len = rest := by
  intro bs ins len rest h
  unfold decodeInstrPrefix at h
  split at h
  · cases h; rfl
  · split at h
    · split at h
      · split at h <;> cases h <;> rfl
      · cases h
    · cases h
  · split at h
    · exact decodeRexW_drop _ _ _ _ h
    · split at h
      · split at h
        · split at h <;> cases h <;> rfl
        · cases h
      · split at h
        · split at h
          · split at h <;> cases h <;> rfl
          · cases h
        · cases h
  · split at h
    · split at h
      · split at h <;> cases h <;> rfl
      · cases h
    · cases h
  · cases h

/-! ============================================================================
    SECTION 3: Concrete Hardware Step Semantics & Instruction-Derived `CtTrace`
    ============================================================================ -/

/-- Exact 32-bit operation zero-extended to 64-bit (Intel SDM 32-bit GPR write semantics). -/
@[simp] def zext32To64 (v : BitVec 32) : BitVec 64 :=
  BitVec.zeroExtend 64 v

/-- Exact hardware low-32-bit extraction. -/
@[simp] def trunc64To32 (v : BitVec 64) : BitVec 32 :=
  BitVec.truncate 32 v

/-- Exact x86-64 ModRM `mod=01` sign-extension of `disp8` (`-128..+127`) to 64 bits. -/
@[inline] def disp8ToSext64 (d : UInt8) : BitVec 64 :=
  BitVec.signExtend 64 (BitVec.ofNat 8 d.toNat)

private theorem disp8ToSext64_of_lt128 (d : UInt8) (h : d.toNat < 128) :
    disp8ToSext64 d = BitVec.ofNat 64 d.toNat := by
  unfold disp8ToSext64
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmsb : (BitVec.ofNat 8 d.toNat).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  rw [hmsb, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  simp

/-- Exact single-instruction concrete execution producing updated state and instruction-derived
`NobleBaseDefs.CtTrace` (zero self-reported traces). Returns `none` on OOB memory access. -/
def stepExecInstr (ins : ExecInstr) (byteLen : Nat) (st : MachineState) :
    Option (MachineState × CtTrace) :=
  let nextPc := st.pc + byteLen
  let fPc := [CtLeakEvent.fetchPc st.pc]
  match ins with
  | .movRR64 dst src =>
    some ({ st with pc := nextPc, gprs := st.gprs.set dst (st.gprs.get src) }, fPc)
  | .addRR64 dst src =>
    some ({ st with pc := nextPc, gprs := st.gprs.set dst (st.gprs.get dst + st.gprs.get src) }, fPc)
  | .subRR64 dst src =>
    some ({ st with pc := nextPc, gprs := st.gprs.set dst (st.gprs.get dst - st.gprs.get src) }, fPc)
  | .xorRR64 dst src =>
    some ({ st with pc := nextPc, gprs := st.gprs.set dst (st.gprs.get dst ^^^ st.gprs.get src) }, fPc)
  | .andRR64 dst src =>
    some ({ st with pc := nextPc, gprs := st.gprs.set dst (st.gprs.get dst &&& st.gprs.get src) }, fPc)
  | .orRR64 dst src =>
    some ({ st with pc := nextPc, gprs := st.gprs.set dst (st.gprs.get dst ||| st.gprs.get src) }, fPc)
  | .rorImm64 dst imm =>
    some ({ st with pc := nextPc, gprs := st.gprs.set dst (BitVec.rotateRight (st.gprs.get dst) (imm.toNat % 64)) }, fPc)
  | .rolImm64 dst imm =>
    some ({ st with pc := nextPc, gprs := st.gprs.set dst (BitVec.rotateLeft (st.gprs.get dst) (imm.toNat % 64)) }, fPc)
  | .shrImm64 dst imm =>
    some ({ st with pc := nextPc, gprs := st.gprs.set dst (st.gprs.get dst >>> (imm.toNat % 64)) }, fPc)
  | .shlImm64 dst imm =>
    some ({ st with pc := nextPc, gprs := st.gprs.set dst (st.gprs.get dst <<< (imm.toNat % 64)) }, fPc)
  | .addRR32 dst src =>
    let v := zext32To64 (trunc64To32 (st.gprs.get dst) + trunc64To32 (st.gprs.get src))
    some ({ st with pc := nextPc, gprs := st.gprs.set dst v }, fPc)
  | .xorRR32 dst src =>
    let v := zext32To64 (trunc64To32 (st.gprs.get dst) ^^^ trunc64To32 (st.gprs.get src))
    some ({ st with pc := nextPc, gprs := st.gprs.set dst v }, fPc)
  | .rorImm32 dst imm =>
    let v := zext32To64 (BitVec.rotateRight (trunc64To32 (st.gprs.get dst)) (imm.toNat % 32))
    some ({ st with pc := nextPc, gprs := st.gprs.set dst v }, fPc)
  | .rolImm32 dst imm =>
    let v := zext32To64 (BitVec.rotateLeft (trunc64To32 (st.gprs.get dst)) (imm.toNat % 32))
    some ({ st with pc := nextPc, gprs := st.gprs.set dst v }, fPc)
  | .loadU64Disp0 dst base =>
    let addr := st.gprs.get base
    if inAnyRangeSpanB addr 8 st.readable then
      some ({ st with pc := nextPc, gprs := st.gprs.set dst (readU64 st.mem addr) },
            [.fetchPc st.pc, .memLoad addr 8])
    else none
  | .loadU64Disp8 dst base disp8 =>
    let addr := st.gprs.get base + disp8ToSext64 disp8
    if inAnyRangeSpanB addr 8 st.readable then
      some ({ st with pc := nextPc, gprs := st.gprs.set dst (readU64 st.mem addr) },
            [.fetchPc st.pc, .memLoad addr 8])
    else none
  | .storeU64Disp0 base src =>
    let addr := st.gprs.get base
    if inAnyRangeSpanB addr 8 st.writable then
      some ({ st with pc := nextPc, mem := writeU64 st.mem addr (st.gprs.get src) },
            [.fetchPc st.pc, .memStore addr 8])
    else none
  | .storeU64Disp8 base src disp8 =>
    let addr := st.gprs.get base + disp8ToSext64 disp8
    if inAnyRangeSpanB addr 8 st.writable then
      some ({ st with pc := nextPc, mem := writeU64 st.mem addr (st.gprs.get src) },
            [.fetchPc st.pc, .memStore addr 8])
    else none
  | .padddXmm dst src =>
    some ({ st with pc := nextPc, xmms := st.xmms.set dst (XmmVal.paddd (st.xmms.get dst) (st.xmms.get src)) }, fPc)
  | .psubdXmm dst src =>
    some ({ st with pc := nextPc, xmms := st.xmms.set dst (XmmVal.psubd (st.xmms.get dst) (st.xmms.get src)) }, fPc)
  | .pxorXmm dst src =>
    some ({ st with pc := nextPc, xmms := st.xmms.set dst (XmmVal.pxor (st.xmms.get dst) (st.xmms.get src)) }, fPc)
  | .jzRegRel8 condReg rel8 =>
    let taken := st.gprs.get condReg == 0#64
    let target :=
      if taken then
        if rel8.toNat < 128 then nextPc + rel8.toNat else nextPc - (256 - rel8.toNat)
      else nextPc
    some ({ st with pc := target }, [.fetchPc st.pc, .branch st.pc taken])
  | .ret =>
    some ({ st with pc := nextPc, halted := true }, fPc)

/-- Concrete fuel-bounded machine-byte executor directly decoding `code.drop st.pc`. -/
def execMachineBytes (code : List UInt8) : Nat → MachineState → Option (MachineState × CtTrace)
  | 0, st =>
    if st.halted then some (st, [])
    else none
  | fuel + 1, st =>
    if st.halted then some (st, [])
    else
      match decodeInstrPrefix (code.drop st.pc) with
      | some (ins, len, _) =>
        match stepExecInstr ins len st with
        | some (st1, tr1) =>
          match execMachineBytes code fuel st1 with
          | some (st2, tr2) => some (st2, tr1 ++ tr2)
          | none => none
        | none => none
      | none => none

/-! ============================================================================
    SECTION 4: Symbolic Expression Language, Certificate & Reflective Checker
    ============================================================================ -/

/-- Symbolic 64-bit register/memory expression AST (decidable equality for `rfl` checking). -/
inductive SymExpr64 where
  | initGpr   (r : Gpr)
  | const64   (v : BitVec 64)
  | add64     (a b : SymExpr64)
  | sub64     (a b : SymExpr64)
  | xor64     (a b : SymExpr64)
  | and64     (a b : SymExpr64)
  | or64      (a b : SymExpr64)
  | ror64     (a : SymExpr64) (amt : Nat)
  | rol64     (a : SymExpr64) (amt : Nat)
  | shr64     (a : SymExpr64) (amt : Nat)
  | shl64     (a : SymExpr64) (amt : Nat)
  | add32     (a b : SymExpr64)
  | xor32     (a b : SymExpr64)
  | ror32     (a : SymExpr64) (amt : Nat)
  | rol32     (a : SymExpr64) (amt : Nat)
  | memLoad64 (base : Gpr) (off : Nat)
  deriving DecidableEq, Repr

/-- Exact mathematical evaluation of a `SymExpr64` on ANY concrete initial state `st0`. -/
@[simp] def evalSym64 (st0 : MachineState) : SymExpr64 → BitVec 64
  | .initGpr r        => st0.gprs.get r
  | .const64 v        => v
  | .add64 a b        => evalSym64 st0 a + evalSym64 st0 b
  | .sub64 a b        => evalSym64 st0 a - evalSym64 st0 b
  | .xor64 a b        => evalSym64 st0 a ^^^ evalSym64 st0 b
  | .and64 a b        => evalSym64 st0 a &&& evalSym64 st0 b
  | .or64  a b        => evalSym64 st0 a ||| evalSym64 st0 b
  | .ror64 a amt      => BitVec.rotateRight (evalSym64 st0 a) amt
  | .rol64 a amt      => BitVec.rotateLeft  (evalSym64 st0 a) amt
  | .shr64 a amt      => evalSym64 st0 a >>> amt
  | .shl64 a amt      => evalSym64 st0 a <<< amt
  | .add32 a b        => zext32To64 (trunc64To32 (evalSym64 st0 a) + trunc64To32 (evalSym64 st0 b))
  | .xor32 a b        => zext32To64 (trunc64To32 (evalSym64 st0 a) ^^^ trunc64To32 (evalSym64 st0 b))
  | .ror32 a amt      => zext32To64 (BitVec.rotateRight (trunc64To32 (evalSym64 st0 a)) amt)
  | .rol32 a amt      => zext32To64 (BitVec.rotateLeft  (trunc64To32 (evalSym64 st0 a)) amt)
  | .memLoad64 b off  =>
    if off == 0 then readU64 st0.mem (st0.gprs.get b)
    else readU64 st0.mem (st0.gprs.get b + BitVec.ofNat 64 off)

/-- Symbolic 128-bit SSE2 XMM expression AST. -/
inductive SymXmmExpr where
  | initXmm (r : XmmReg)
  | paddd   (a b : SymXmmExpr)
  | psubd   (a b : SymXmmExpr)
  | pxor    (a b : SymXmmExpr)
  deriving DecidableEq, Repr

/-- Exact mathematical evaluation of a `SymXmmExpr` on ANY concrete initial state `st0`. -/
@[simp] def evalSymXmm (st0 : MachineState) : SymXmmExpr → XmmVal
  | .initXmm r => st0.xmms.get r
  | .paddd a b => XmmVal.paddd (evalSymXmm st0 a) (evalSymXmm st0 b)
  | .psubd a b => XmmVal.psubd (evalSymXmm st0 a) (evalSymXmm st0 b)
  | .pxor  a b => XmmVal.pxor  (evalSymXmm st0 a) (evalSymXmm st0 b)

/-- Flat 16-slot symbolic GPR file. -/
structure SymGprFile where
  rax : SymExpr64
  rcx : SymExpr64
  rdx : SymExpr64
  rbx : SymExpr64
  rsp : SymExpr64
  rbp : SymExpr64
  rsi : SymExpr64
  rdi : SymExpr64
  r8  : SymExpr64
  r9  : SymExpr64
  r10 : SymExpr64
  r11 : SymExpr64
  r12 : SymExpr64
  r13 : SymExpr64
  r14 : SymExpr64
  r15 : SymExpr64
  deriving DecidableEq, Repr

@[simp] def SymGprFile.init : SymGprFile :=
  { rax := .initGpr .rax, rcx := .initGpr .rcx, rdx := .initGpr .rdx, rbx := .initGpr .rbx,
    rsp := .initGpr .rsp, rbp := .initGpr .rbp, rsi := .initGpr .rsi, rdi := .initGpr .rdi,
    r8  := .initGpr .r8,  r9  := .initGpr .r9,  r10 := .initGpr .r10, r11 := .initGpr .r11,
    r12 := .initGpr .r12, r13 := .initGpr .r13, r14 := .initGpr .r14, r15 := .initGpr .r15 }

@[simp] def SymGprFile.get (f : SymGprFile) : Gpr → SymExpr64
  | .rax => f.rax | .rcx => f.rcx | .rdx => f.rdx | .rbx => f.rbx
  | .rsp => f.rsp | .rbp => f.rbp | .rsi => f.rsi | .rdi => f.rdi
  | .r8  => f.r8  | .r9  => f.r9  | .r10 => f.r10 | .r11 => f.r11
  | .r12 => f.r12 | .r13 => f.r13 | .r14 => f.r14 | .r15 => f.r15

@[simp] def SymGprFile.set (f : SymGprFile) (r : Gpr) (v : SymExpr64) : SymGprFile :=
  match r with
  | .rax => { f with rax := v } | .rcx => { f with rcx := v }
  | .rdx => { f with rdx := v } | .rbx => { f with rbx := v }
  | .rsp => { f with rsp := v } | .rbp => { f with rbp := v }
  | .rsi => { f with rsi := v } | .rdi => { f with rdi := v }
  | .r8  => { f with r8  := v } | .r9  => { f with r9  := v }
  | .r10 => { f with r10 := v } | .r11 => { f with r11 := v }
  | .r12 => { f with r12 := v } | .r13 => { f with r13 := v }
  | .r14 => { f with r14 := v } | .r15 => { f with r15 := v }

theorem SymGprFile.get_set_eq (f : SymGprFile) (r : Gpr) (v : SymExpr64) :
    (f.set r v).get r = v := by
  cases r <;> rfl

theorem SymGprFile.get_set_ne (f : SymGprFile) (r r' : Gpr) (v : SymExpr64) (h : r ≠ r') :
    (f.set r v).get r' = f.get r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

/-- Flat 8-slot symbolic XMM file. -/
structure SymXmmFile where
  x0 : SymXmmExpr
  x1 : SymXmmExpr
  x2 : SymXmmExpr
  x3 : SymXmmExpr
  x4 : SymXmmExpr
  x5 : SymXmmExpr
  x6 : SymXmmExpr
  x7 : SymXmmExpr
  deriving DecidableEq, Repr

@[simp] def SymXmmFile.init : SymXmmFile :=
  { x0 := .initXmm .xmm0, x1 := .initXmm .xmm1, x2 := .initXmm .xmm2, x3 := .initXmm .xmm3,
    x4 := .initXmm .xmm4, x5 := .initXmm .xmm5, x6 := .initXmm .xmm6, x7 := .initXmm .xmm7 }

@[simp] def SymXmmFile.get (f : SymXmmFile) : XmmReg → SymXmmExpr
  | .xmm0 => f.x0 | .xmm1 => f.x1 | .xmm2 => f.x2 | .xmm3 => f.x3
  | .xmm4 => f.x4 | .xmm5 => f.x5 | .xmm6 => f.x6 | .xmm7 => f.x7

@[simp] def SymXmmFile.set (f : SymXmmFile) (r : XmmReg) (v : SymXmmExpr) : SymXmmFile :=
  match r with
  | .xmm0 => { f with x0 := v } | .xmm1 => { f with x1 := v }
  | .xmm2 => { f with x2 := v } | .xmm3 => { f with x3 := v }
  | .xmm4 => { f with x4 := v } | .xmm5 => { f with x5 := v }
  | .xmm6 => { f with x6 := v } | .xmm7 => { f with x7 := v }

theorem SymXmmFile.get_set_eq (f : SymXmmFile) (r : XmmReg) (v : SymXmmExpr) :
    (f.set r v).get r = v := by
  cases r <;> rfl

theorem SymXmmFile.get_set_ne (f : SymXmmFile) (r r' : XmmReg) (v : SymXmmExpr) (h : r ≠ r') :
    (f.set r v).get r' = f.get r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

/-- Symbolic microarchitectural leakage event depending ONLY on `pc` and public base GPRs. -/
inductive SymCtEvent where
  | fetchPc  (pc : Nat)
  | memLoad  (base : Gpr) (disp : Nat) (width : Nat)
  | memStore (base : Gpr) (disp : Nat) (width : Nat)
  deriving DecidableEq, Repr

/-- Evaluate a symbolic CT event on concrete state `st0`. -/
@[simp] def evalSymCtEvent (st0 : MachineState) : SymCtEvent → CtLeakEvent
  | .fetchPc pc => .fetchPc pc
  | .memLoad base disp w =>
    let addr := if disp == 0 then st0.gprs.get base else st0.gprs.get base + BitVec.ofNat 64 disp
    .memLoad addr w
  | .memStore base disp w =>
    let addr := if disp == 0 then st0.gprs.get base else st0.gprs.get base + BitVec.ofNat 64 disp
    .memStore addr w

/-- Evaluate a symbolic CT event list on concrete state `st0`. -/
@[simp] def evalSymTrace (st0 : MachineState) (evs : List SymCtEvent) : CtTrace :=
  evs.map (evalSymCtEvent st0)

/-- Authorized public memory buffer entry `(baseReg, byteLen, isWritable)`. -/
structure MemBoundSpec where
  baseReg    : Gpr
  byteLen    : Nat
  isWritable : Bool
  deriving DecidableEq, Repr

/-- Single decoded instruction + optional symbolic cutpoint assertion in an `ExecCert`. -/
structure CertStep where
  pc          : Nat
  instr       : ExecInstr
  byteLen     : Nat
  cutpointReg : Option (Gpr × SymExpr64) := none
  deriving DecidableEq, Repr

/-- Constant-time trace certificate binding public registers and expected symbolic trace. -/
structure CtTraceCert where
  publicRegs   : List Gpr
  events       : List SymCtEvent
  forbidBranch : Bool := true
  deriving DecidableEq, Repr

/-- Data-only execution, bitvector, memory-safety, ABI, and constant-time certificate. -/
structure ExecCert where
  codeBytes        : List UInt8
  steps            : List CertStep
  ctTraceCert      : CtTraceCert
  memBounds        : List MemBoundSpec
  staticStackBytes : Nat
  maxStackLimit    : Nat
  expectedRetExpr  : SymExpr64
  expectedOutRegs  : List (Gpr × SymExpr64)
  expectedOutXmms  : List (XmmReg × SymXmmExpr) := []
  deriving DecidableEq, Repr

/-- Helper to build a straight-line or bounded-loop-unrolled `List CertStep` from `(instr, byteLen)` pairs. -/
def mkStepsFromPc (pc : Nat) : List (ExecInstr × Nat) → List CertStep
  | [] => []
  | (ins, len) :: rest => { pc := pc, instr := ins, byteLen := len } :: mkStepsFromPc (pc + len) rest

/-- Bounded-loop unrolling helper: repeats a loop body `iters` times followed by an epilogue. -/
def unrollLoopSteps (body : List (ExecInstr × Nat)) (iters : Nat) (epilogue : List (ExecInstr × Nat)) :
    List CertStep :=
  let rec repeatBody : Nat → List (ExecInstr × Nat)
    | 0 => epilogue
    | k + 1 => body ++ repeatBody k
  mkStepsFromPc 0 (repeatBody iters)

/-- True iff `ins` modifies a System V AMD64 callee-saved GPR. -/
@[simp] def writesCalleeSaved : ExecInstr → Bool
  | .movRR64 d _ | .addRR64 d _ | .subRR64 d _ | .xorRR64 d _
  | .andRR64 d _ | .orRR64 d _ | .rorImm64 d _ | .rolImm64 d _
  | .shrImm64 d _ | .shlImm64 d _ | .addRR32 d _ | .xorRR32 d _
  | .rorImm32 d _ | .rolImm32 d _ | .loadU64Disp0 d _ | .loadU64Disp8 d _ _ =>
    d.isCalleeSaved
  | _ => false

/-- Check whether an 8-byte memory access at `(base, disp)` is authorized by `memBounds`. -/
@[simp] def memAccessAuthorizedB (bounds : List MemBoundSpec) (base : Gpr) (disp : Nat)
    (needWrite : Bool) : Bool :=
  bounds.any fun b =>
    (b.baseReg == base) && (disp + 8 ≤ b.byteLen) && (!needWrite || b.isWritable)

/-- Symbolic state carried through the reflective checker. -/
structure SymState where
  gprs      : SymGprFile
  xmms      : SymXmmFile
  hasStored : Bool
  deriving DecidableEq, Repr

/-- Single-step symbolic executor + CT/safety verifier.
Returns `some (nextSymState, emittedSymCtEvents, isRet)` or `none` if any safety/CT check fails. -/
def symStepCheck (pubRegs : List Gpr) (bounds : List MemBoundSpec) (forbidBranch : Bool)
    (pc : Nat) (ins : ExecInstr) (sst : SymState) : Option (SymState × List SymCtEvent × Bool) :=
  if writesCalleeSaved ins then none
  else
    let fPc := [SymCtEvent.fetchPc pc]
    match ins with
    | .movRR64 dst src =>
      some ({ sst with gprs := sst.gprs.set dst (sst.gprs.get src) }, fPc, false)
    | .addRR64 dst src =>
      some ({ sst with gprs := sst.gprs.set dst (.add64 (sst.gprs.get dst) (sst.gprs.get src)) }, fPc, false)
    | .subRR64 dst src =>
      some ({ sst with gprs := sst.gprs.set dst (.sub64 (sst.gprs.get dst) (sst.gprs.get src)) }, fPc, false)
    | .xorRR64 dst src =>
      some ({ sst with gprs := sst.gprs.set dst (.xor64 (sst.gprs.get dst) (sst.gprs.get src)) }, fPc, false)
    | .andRR64 dst src =>
      some ({ sst with gprs := sst.gprs.set dst (.and64 (sst.gprs.get dst) (sst.gprs.get src)) }, fPc, false)
    | .orRR64 dst src =>
      some ({ sst with gprs := sst.gprs.set dst (.or64 (sst.gprs.get dst) (sst.gprs.get src)) }, fPc, false)
    | .rorImm64 dst imm =>
      some ({ sst with gprs := sst.gprs.set dst (.ror64 (sst.gprs.get dst) (imm.toNat % 64)) }, fPc, false)
    | .rolImm64 dst imm =>
      some ({ sst with gprs := sst.gprs.set dst (.rol64 (sst.gprs.get dst) (imm.toNat % 64)) }, fPc, false)
    | .shrImm64 dst imm =>
      some ({ sst with gprs := sst.gprs.set dst (.shr64 (sst.gprs.get dst) (imm.toNat % 64)) }, fPc, false)
    | .shlImm64 dst imm =>
      some ({ sst with gprs := sst.gprs.set dst (.shl64 (sst.gprs.get dst) (imm.toNat % 64)) }, fPc, false)
    | .addRR32 dst src =>
      some ({ sst with gprs := sst.gprs.set dst (.add32 (sst.gprs.get dst) (sst.gprs.get src)) }, fPc, false)
    | .xorRR32 dst src =>
      some ({ sst with gprs := sst.gprs.set dst (.xor32 (sst.gprs.get dst) (sst.gprs.get src)) }, fPc, false)
    | .rorImm32 dst imm =>
      some ({ sst with gprs := sst.gprs.set dst (.ror32 (sst.gprs.get dst) (imm.toNat % 32)) }, fPc, false)
    | .rolImm32 dst imm =>
      some ({ sst with gprs := sst.gprs.set dst (.rol32 (sst.gprs.get dst) (imm.toNat % 32)) }, fPc, false)
    | .loadU64Disp0 dst base =>
      if !sst.hasStored && (sst.gprs.get base == .initGpr base) &&
         pubRegs.contains base && memAccessAuthorizedB bounds base 0 false then
        some ({ sst with gprs := sst.gprs.set dst (.memLoad64 base 0) },
              [.fetchPc pc, .memLoad base 0 8], false)
      else none
    | .loadU64Disp8 dst base disp8 =>
      if !sst.hasStored && (sst.gprs.get base == .initGpr base) && (disp8.toNat < 128) &&
         pubRegs.contains base && memAccessAuthorizedB bounds base disp8.toNat false then
        some ({ sst with gprs := sst.gprs.set dst (.memLoad64 base disp8.toNat) },
              [.fetchPc pc, .memLoad base disp8.toNat 8], false)
      else none
    | .storeU64Disp0 base _src =>
      if (sst.gprs.get base == .initGpr base) &&
         pubRegs.contains base && memAccessAuthorizedB bounds base 0 true then
        some ({ sst with hasStored := true }, [.fetchPc pc, .memStore base 0 8], false)
      else none
    | .storeU64Disp8 base _src disp8 =>
      if (sst.gprs.get base == .initGpr base) && (disp8.toNat < 128) &&
         pubRegs.contains base && memAccessAuthorizedB bounds base disp8.toNat true then
        some ({ sst with hasStored := true }, [.fetchPc pc, .memStore base disp8.toNat 8], false)
      else none
    | .padddXmm dst src =>
      some ({ sst with xmms := sst.xmms.set dst (.paddd (sst.xmms.get dst) (sst.xmms.get src)) }, fPc, false)
    | .psubdXmm dst src =>
      some ({ sst with xmms := sst.xmms.set dst (.psubd (sst.xmms.get dst) (sst.xmms.get src)) }, fPc, false)
    | .pxorXmm dst src =>
      some ({ sst with xmms := sst.xmms.set dst (.pxor (sst.xmms.get dst) (sst.xmms.get src)) }, fPc, false)
    | .jzRegRel8 _ _ =>
      -- Fail closed on any secret-dependent / conditional branch!
      let _ := forbidBranch
      none
    | .ret =>
      some (sst, fPc, true)

/-- Helper: check optional cutpoint register assertion. -/
@[simp] def checkCutpoint (cut : Option (Gpr × SymExpr64)) (sst : SymState) : Bool :=
  match cut with
  | none => true
  | some (r, expected) => sst.gprs.get r == expected

/-- Linear single-pass reflective stream checker over `(remBytes, steps, expectedCtEvents)`. -/
def checkStepsLoop (pubRegs : List Gpr) (bounds : List MemBoundSpec) (forbidBranch : Bool)
    (pc : Nat) (rem : List UInt8) (steps : List CertStep) (evs : List SymCtEvent)
    (sst : SymState) : Option SymState :=
  match steps with
  | [] => none
  | step :: restSteps =>
    match decodeInstrPrefix rem with
    | some (ins, len, rem') =>
      if (step.pc == pc) && (step.instr == ins) && (step.byteLen == len) then
        match symStepCheck pubRegs bounds forbidBranch pc ins sst with
        | some (sst1, stepEvs, isRet) =>
          if checkCutpoint step.cutpointReg sst1 then
            match isRet with
            | true =>
              if restSteps.isEmpty && rem'.isEmpty && (evs == stepEvs) then some sst1
              else none
            | false =>
              match stepEvs with
              | [e0] =>
                match evs with
                | ev0 :: evRest =>
                  if ev0 == e0 then
                    checkStepsLoop pubRegs bounds forbidBranch (pc + len) rem' restSteps evRest sst1
                  else none
                | _ => none
              | [e0, e1] =>
                match evs with
                | ev0 :: ev1 :: evRest =>
                  if ev0 == e0 && ev1 == e1 then
                    checkStepsLoop pubRegs bounds forbidBranch (pc + len) rem' restSteps evRest sst1
                  else none
                | _ => none
              | _ => none
          else none
        | none => none
      else none
    | none => none

/-- Check whether every `(r, e)` in `expectedOutRegs` matches the final symbolic GPR file. -/
def checkOutRegs (gprs : SymGprFile) : List (Gpr × SymExpr64) → Bool
  | [] => true
  | (r, e) :: rest => (gprs.get r == e) && checkOutRegs gprs rest

/-- Check whether every `(x, e)` in `expectedOutXmms` matches the final symbolic XMM file. -/
def checkOutXmms (xmms : SymXmmFile) : List (XmmReg × SymXmmExpr) → Bool
  | [] => true
  | (x, e) :: rest => (xmms.get x == e) && checkOutXmms xmms rest

/-- Top-level pure-Lean reflective certificate checker (`rfl`-decidable). -/
def checkExecCert (cert : ExecCert) : Bool :=
  (8 ≤ cert.staticStackBytes) &&
  (cert.staticStackBytes ≤ cert.maxStackLimit) &&
  (cert.memBounds.all (fun b => b.baseReg != .rsp)) &&
  cert.ctTraceCert.forbidBranch &&
  match checkStepsLoop cert.ctTraceCert.publicRegs cert.memBounds cert.ctTraceCert.forbidBranch
          0 cert.codeBytes cert.steps cert.ctTraceCert.events
          { gprs := SymGprFile.init, xmms := SymXmmFile.init, hasStored := false } with
  | some sstF =>
    (sstF.gprs.get .rax == cert.expectedRetExpr) &&
    checkOutRegs sstF.gprs cert.expectedOutRegs &&
    checkOutXmms sstF.xmms cert.expectedOutXmms
  | none => false

/-! ============================================================================
    SECTION 5: Semantic Soundness Proof (`checkExecCert_sound`)
    ============================================================================ -/

/-- Semantic agreement between a concrete state `st` and symbolic state `sst` relative to entry `st0`. -/
def SymAgrees (st0 st : MachineState) (sst : SymState) : Prop :=
  (∀ r : Gpr, st.gprs.get r = evalSym64 st0 (sst.gprs.get r)) ∧
  (∀ x : XmmReg, st.xmms.get x = evalSymXmm st0 (sst.xmms.get x)) ∧
  (sst.hasStored = false → st.mem = st0.mem) ∧
  st.readable = st0.readable ∧
  st.writable = st0.writable ∧
  st.maxStack = st0.maxStack

/-- Entry validity precondition for concrete execution of `cert`:
- Execution begins at `pc = 0`, unhalted, with initial stack usage `≤ cert.staticStackBytes`.
- Every authorized buffer in `cert.memBounds` lies in `st0.readable` (and `st0.writable` if writable)
  for every valid 8-byte offset `disp + 8 ≤ byteLen`. -/
def ValidEntryState (cert : ExecCert) (st0 : MachineState) : Prop :=
  st0.pc = 0 ∧
  st0.halted = false ∧
  st0.maxStack ≤ cert.staticStackBytes ∧
  (∀ b ∈ cert.memBounds, ∀ disp : Nat, disp + 8 ≤ b.byteLen →
    let addr := if disp == 0 then st0.gprs.get b.baseReg else st0.gprs.get b.baseReg + BitVec.ofNat 64 disp
    inAnyRangeSpanB addr 8 st0.readable = true ∧
    (b.isWritable = true → inAnyRangeSpanB addr 8 st0.writable = true))

/-- Public register agreement predicate for `NobleBaseDefs.CtSecretIndependent`. -/
def publicGprsEq (pubRegs : List Gpr) (st1 st2 : MachineState) : Prop :=
  ∀ r ∈ pubRegs, st1.gprs.get r = st2.gprs.get r

private theorem symAgrees_init (st0 : MachineState) :
    SymAgrees st0 st0 { gprs := SymGprFile.init, xmms := SymXmmFile.init, hasStored := false } := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro r; cases r <;> rfl
  · intro x; cases x <;> rfl
  · intro _; rfl

private theorem memAccessAuthorizedB_sound (bounds : List MemBoundSpec) (st0 : MachineState)
    (hbounds : ∀ b ∈ bounds, ∀ disp : Nat, disp + 8 ≤ b.byteLen →
      let addr := if disp == 0 then st0.gprs.get b.baseReg else st0.gprs.get b.baseReg + BitVec.ofNat 64 disp
      inAnyRangeSpanB addr 8 st0.readable = true ∧
      (b.isWritable = true → inAnyRangeSpanB addr 8 st0.writable = true))
    (base : Gpr) (disp : Nat) (needWrite : Bool)
    (hauth : memAccessAuthorizedB bounds base disp needWrite = true) :
    let addr := if disp == 0 then st0.gprs.get base else st0.gprs.get base + BitVec.ofNat 64 disp
    (needWrite = false → inAnyRangeSpanB addr 8 st0.readable = true) ∧
    (needWrite = true → inAnyRangeSpanB addr 8 st0.writable = true) := by
  unfold memAccessAuthorizedB at hauth
  rw [List.any_eq_true] at hauth
  rcases hauth with ⟨b, hbMem, hbOk⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hbOk
  rcases hbOk with ⟨⟨hbaseEq, hdispLe⟩, hwriteOk⟩
  subst hbaseEq
  have hbSpec := hbounds b hbMem disp hdispLe
  constructor
  · intro _; exact hbSpec.1
  · intro hnw
    cases hwriteOk with
    | inl hfalse => rw [hnw] at hfalse; cases hfalse
    | inr hbw => exact hbSpec.2 hbw

private theorem evalSymCtEvent_pub_eq (pubRegs : List Gpr) (st1 st2 : MachineState)
    (hpub : publicGprsEq pubRegs st1 st2) (e : SymCtEvent)
    (hEventPub : match e with
      | .fetchPc _ => True
      | .memLoad b _ _ => b ∈ pubRegs
      | .memStore b _ _ => b ∈ pubRegs) :
    evalSymCtEvent st1 e = evalSymCtEvent st2 e := by
  cases e with
  | fetchPc pc => rfl
  | memLoad b disp w =>
    simp only [evalSymCtEvent]
    rw [hpub b hEventPub]
  | memStore b disp w =>
    simp only [evalSymCtEvent]
    rw [hpub b hEventPub]

/-- Helper: updating a single GPR preserves `SymAgrees`. -/
private theorem symAgrees_set_gpr {st0 st : MachineState} {sst : SymState}
    (hag : SymAgrees st0 st sst) (dst : Gpr) (e : SymExpr64)
    (hval : evalSym64 st0 e = v) (nextPc : Nat) :
    SymAgrees st0 { st with pc := nextPc, gprs := st.gprs.set dst v }
      { sst with gprs := sst.gprs.set dst e } := by
  rcases hag with ⟨hg, hx, hm, hr, hw, hs⟩
  refine ⟨?_, hx, hm, hr, hw, hs⟩
  intro r
  by_cases h : dst = r
  · subst h; rw [GprFile.get_set_eq, SymGprFile.get_set_eq, hval]
  · rw [GprFile.get_set_ne _ _ _ _ h, SymGprFile.get_set_ne _ _ _ _ h, hg r]

/-- Helper: updating a single XMM register preserves `SymAgrees`. -/
private theorem symAgrees_set_xmm {st0 st : MachineState} {sst : SymState}
    (hag : SymAgrees st0 st sst) (dst : XmmReg) (e : SymXmmExpr)
    (hval : evalSymXmm st0 e = v) (nextPc : Nat) :
    SymAgrees st0 { st with pc := nextPc, xmms := st.xmms.set dst v }
      { sst with xmms := sst.xmms.set dst e } := by
  rcases hag with ⟨hg, hx, hm, hr, hw, hs⟩
  refine ⟨hg, ?_, hm, hr, hw, hs⟩
  intro x
  by_cases h : dst = x
  · subst h; rw [XmmFile.get_set_eq, SymXmmFile.get_set_eq, hval]
  · rw [XmmFile.get_set_ne _ _ _ _ h, SymXmmFile.get_set_ne _ _ _ _ h, hx x]

/-- Single-step soundness linking `symStepCheck` to concrete `stepExecInstr`. -/
private theorem symStepCheck_sound (pubRegs : List Gpr) (bounds : List MemBoundSpec)
    (forbidBranch : Bool) (st0 st : MachineState) (sst sst1 : SymState)
    (ins : ExecInstr) (len : Nat) (stepEvs : List SymCtEvent) (isRet : Bool)
    (hbounds : ∀ b ∈ bounds, ∀ disp : Nat, disp + 8 ≤ b.byteLen →
      let addr := if disp == 0 then st0.gprs.get b.baseReg else st0.gprs.get b.baseReg + BitVec.ofNat 64 disp
      inAnyRangeSpanB addr 8 st0.readable = true ∧
      (b.isWritable = true → inAnyRangeSpanB addr 8 st0.writable = true))
    (hag : SymAgrees st0 st sst) (hnh : st.halted = false)
    (hstep : symStepCheck pubRegs bounds forbidBranch st.pc ins sst = some (sst1, stepEvs, isRet)) :
    ∃ st1,
      stepExecInstr ins len st = some (st1, evalSymTrace st0 stepEvs) ∧
      st1.pc = st.pc + len ∧
      st1.halted = isRet ∧
      SymAgrees st0 st1 sst1 ∧
      (∀ r : Gpr, r.isCalleeSaved = true → st1.gprs.get r = st.gprs.get r) ∧
      (∀ e ∈ stepEvs, match e with
        | .fetchPc _ => True
        | .memLoad b _ _ => b ∈ pubRegs
        | .memStore b _ _ => b ∈ pubRegs) := by
  unfold symStepCheck at hstep
  split at hstep
  · cases hstep
  · rename_i hnoCS
    have hcsFalse : writesCalleeSaved ins = false := by
      cases hw : writesCalleeSaved ins
      · rfl
      · exact absurd hw hnoCS
    have hcsPres : ∀ (dst : Gpr) (v : BitVec 64), dst.isCalleeSaved = false →
        ∀ r : Gpr, r.isCalleeSaved = true → (st.gprs.set dst v).get r = st.gprs.get r := by
      intro dst v hdst r hr
      apply GprFile.get_set_ne
      intro heq; subst heq; rw [hr] at hdst; cases hdst
    cases ins with
    | movRR64 dst src =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
      · exact symAgrees_set_gpr hag dst _ (hag.1 src).symm _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | addRR64 dst src =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
      · exact symAgrees_set_gpr hag dst _ (by simp only [evalSym64, hag.1 dst, hag.1 src]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | subRR64 dst src =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
      · exact symAgrees_set_gpr hag dst _ (by simp only [evalSym64, hag.1 dst, hag.1 src]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | xorRR64 dst src =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
      · exact symAgrees_set_gpr hag dst _ (by simp only [evalSym64, hag.1 dst, hag.1 src]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | andRR64 dst src =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
      · exact symAgrees_set_gpr hag dst _ (by simp only [evalSym64, hag.1 dst, hag.1 src]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | orRR64 dst src =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
      · exact symAgrees_set_gpr hag dst _ (by simp only [evalSym64, hag.1 dst, hag.1 src]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | rorImm64 dst imm =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
      · exact symAgrees_set_gpr hag dst _ (by simp only [evalSym64, hag.1 dst]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | rolImm64 dst imm =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
      · exact symAgrees_set_gpr hag dst _ (by simp only [evalSym64, hag.1 dst]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | shrImm64 dst imm =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
      · exact symAgrees_set_gpr hag dst _ (by simp only [evalSym64, hag.1 dst]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | shlImm64 dst imm =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
      · exact symAgrees_set_gpr hag dst _ (by simp only [evalSym64, hag.1 dst]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | addRR32 dst src =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
      · exact symAgrees_set_gpr hag dst _ (by simp only [evalSym64, hag.1 dst, hag.1 src]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | xorRR32 dst src =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
      · exact symAgrees_set_gpr hag dst _ (by simp only [evalSym64, hag.1 dst, hag.1 src]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | rorImm32 dst imm =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
      · exact symAgrees_set_gpr hag dst _ (by simp only [evalSym64, hag.1 dst]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | rolImm32 dst imm =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
      · exact symAgrees_set_gpr hag dst _ (by simp only [evalSym64, hag.1 dst]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | loadU64Disp0 dst base =>
      dsimp only at hstep
      split at hstep
      · rename_i hcond
        cases hstep
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨hns, hbaseInit⟩, hpubMem⟩, hauth⟩
        have hbaseVal : st.gprs.get base = st0.gprs.get base := by
          rw [hag.1 base, hbaseInit]; rfl
        have hmemEq : st.mem = st0.mem := hag.2.2.1 hns
        have hreadOk : inAnyRangeSpanB (st.gprs.get base) 8 st.readable = true := by
          rw [hbaseVal, hag.2.2.2.1]
          exact (memAccessAuthorizedB_sound bounds st0 hbounds base 0 false hauth).1 rfl
        refine ⟨{ st with pc := st.pc + len, gprs := st.gprs.set dst (readU64 st.mem (st.gprs.get base)) },
          ?_, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
        · unfold stepExecInstr
          dsimp only
          rw [hreadOk]
          simp only [↓reduceIte, evalSymTrace, List.map_cons, List.map_nil, evalSymCtEvent,
            beq_self_eq_true, hbaseVal]
        · exact symAgrees_set_gpr hag dst _ (by simp only [evalSym64, beq_self_eq_true, ↓reduceIte, hbaseVal, hmemEq]) _
        · intro e he
          cases he with
          | head => trivial
          | tail _ ht =>
            cases ht with
            | head => exact List.contains_iff_mem.mp hpubMem
            | tail _ ht2 => cases ht2
      · cases hstep
    | loadU64Disp8 dst base disp8 =>
      dsimp only at hstep
      split at hstep
      · rename_i hcond
        cases hstep
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨hns, hbaseInit⟩, hdispLt⟩, hpubMem⟩, hauth⟩
        have hbaseVal : st.gprs.get base = st0.gprs.get base := by
          rw [hag.1 base, hbaseInit]; rfl
        have hmemEq : st.mem = st0.mem := hag.2.2.1 hns
        have hsext : disp8ToSext64 disp8 = BitVec.ofNat 64 disp8.toNat :=
          disp8ToSext64_of_lt128 disp8 hdispLt
        have haddrEq :
            (if (disp8.toNat == 0) = true then st0.gprs.get base else st0.gprs.get base + BitVec.ofNat 64 disp8.toNat) =
            st0.gprs.get base + BitVec.ofNat 64 disp8.toNat := by
          by_cases hz : disp8.toNat = 0
          · simp [hz]
          · simp [hz]
        have hreadOk : inAnyRangeSpanB (st.gprs.get base + BitVec.ofNat 64 disp8.toNat) 8 st.readable = true := by
          rw [hbaseVal, hag.2.2.2.1, ← haddrEq]
          exact (memAccessAuthorizedB_sound bounds st0 hbounds base disp8.toNat false hauth).1 rfl
        refine ⟨{ st with pc := st.pc + len, gprs := st.gprs.set dst (readU64 st.mem (st.gprs.get base + BitVec.ofNat 64 disp8.toNat)) },
          ?_, rfl, hnh, ?_, hcsPres dst _ hcsFalse, ?_⟩
        · unfold stepExecInstr
          dsimp only
          rw [hsext, hreadOk]
          simp only [↓reduceIte, evalSymTrace, List.map_cons, List.map_nil, evalSymCtEvent,
            hbaseVal, haddrEq]
        · exact symAgrees_set_gpr hag dst _ (by
            unfold evalSym64
            rw [hbaseVal, hmemEq]
            by_cases hz : disp8.toNat = 0
            · simp [hz]
            · simp [hz]) _
        · intro e he
          cases he with
          | head => trivial
          | tail _ ht =>
            cases ht with
            | head => exact List.contains_iff_mem.mp hpubMem
            | tail _ ht2 => cases ht2
      · cases hstep
    | storeU64Disp0 base src =>
      dsimp only at hstep
      split at hstep
      · rename_i hcond
        cases hstep
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨hbaseInit, hpubMem⟩, hauth⟩
        have hbaseVal : st.gprs.get base = st0.gprs.get base := by
          rw [hag.1 base, hbaseInit]; rfl
        have hwriteOk : inAnyRangeSpanB (st.gprs.get base) 8 st.writable = true := by
          rw [hbaseVal, hag.2.2.2.2.1]
          exact (memAccessAuthorizedB_sound bounds st0 hbounds base 0 true hauth).2 rfl
        refine ⟨{ st with pc := st.pc + len, mem := writeU64 st.mem (st.gprs.get base) (st.gprs.get src) },
          ?_, rfl, hnh, ?_, fun _ _ => rfl, ?_⟩
        · unfold stepExecInstr
          dsimp only
          rw [hwriteOk]
          simp only [↓reduceIte, evalSymTrace, List.map_cons, List.map_nil, evalSymCtEvent,
            beq_self_eq_true, hbaseVal]
        · rcases hag with ⟨hg, hx, _, hr, hw, hs⟩
          exact ⟨hg, hx, (fun h => by cases h), hr, hw, hs⟩
        · intro e he
          cases he with
          | head => trivial
          | tail _ ht =>
            cases ht with
            | head => exact List.contains_iff_mem.mp hpubMem
            | tail _ ht2 => cases ht2
      · cases hstep
    | storeU64Disp8 base src disp8 =>
      dsimp only at hstep
      split at hstep
      · rename_i hcond
        cases hstep
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨hbaseInit, hdispLt⟩, hpubMem⟩, hauth⟩
        have hbaseVal : st.gprs.get base = st0.gprs.get base := by
          rw [hag.1 base, hbaseInit]; rfl
        have hsext : disp8ToSext64 disp8 = BitVec.ofNat 64 disp8.toNat :=
          disp8ToSext64_of_lt128 disp8 hdispLt
        have haddrEq :
            (if (disp8.toNat == 0) = true then st0.gprs.get base else st0.gprs.get base + BitVec.ofNat 64 disp8.toNat) =
            st0.gprs.get base + BitVec.ofNat 64 disp8.toNat := by
          by_cases hz : disp8.toNat = 0
          · simp [hz]
          · simp [hz]
        have hwriteOk : inAnyRangeSpanB (st.gprs.get base + BitVec.ofNat 64 disp8.toNat) 8 st.writable = true := by
          rw [hbaseVal, hag.2.2.2.2.1, ← haddrEq]
          exact (memAccessAuthorizedB_sound bounds st0 hbounds base disp8.toNat true hauth).2 rfl
        refine ⟨{ st with pc := st.pc + len, mem := writeU64 st.mem (st.gprs.get base + BitVec.ofNat 64 disp8.toNat) (st.gprs.get src) },
          ?_, rfl, hnh, ?_, fun _ _ => rfl, ?_⟩
        · unfold stepExecInstr
          dsimp only
          rw [hsext, hwriteOk]
          simp only [↓reduceIte, evalSymTrace, List.map_cons, List.map_nil, evalSymCtEvent,
            hbaseVal, haddrEq]
        · rcases hag with ⟨hg, hx, _, hr, hw, hs⟩
          exact ⟨hg, hx, (fun h => by cases h), hr, hw, hs⟩
        · intro e he
          cases he with
          | head => trivial
          | tail _ ht =>
            cases ht with
            | head => exact List.contains_iff_mem.mp hpubMem
            | tail _ ht2 => cases ht2
      · cases hstep
    | padddXmm dst src =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, fun _ _ => rfl, ?_⟩
      · exact symAgrees_set_xmm hag dst _ (by simp only [evalSymXmm, hag.2.1 dst, hag.2.1 src]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | psubdXmm dst src =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, fun _ _ => rfl, ?_⟩
      · exact symAgrees_set_xmm hag dst _ (by simp only [evalSymXmm, hag.2.1 dst, hag.2.1 src]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | pxorXmm dst src =>
      cases hstep
      refine ⟨_, rfl, rfl, hnh, ?_, fun _ _ => rfl, ?_⟩
      · exact symAgrees_set_xmm hag dst _ (by simp only [evalSymXmm, hag.2.1 dst, hag.2.1 src]) _
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht
    | jzRegRel8 _ _ =>
      cases hstep
    | ret =>
      cases hstep
      refine ⟨_, rfl, rfl, rfl, ?_, fun _ _ => rfl, ?_⟩
      · rcases hag with ⟨hg, hx, hm, hr, hw, hs⟩
        exact ⟨hg, hx, hm, hr, hw, hs⟩
      · intro e he; cases he with | head => trivial | tail _ ht => cases ht

/-- Inductive soundness of the linear stream checker `checkStepsLoop`. -/
private theorem checkStepsLoop_sound (pubRegs : List Gpr) (bounds : List MemBoundSpec)
    (forbidBranch : Bool) (code : List UInt8) (st0 : MachineState)
    (hbounds : ∀ b ∈ bounds, ∀ disp : Nat, disp + 8 ≤ b.byteLen →
      let addr := if disp == 0 then st0.gprs.get b.baseReg else st0.gprs.get b.baseReg + BitVec.ofNat 64 disp
      inAnyRangeSpanB addr 8 st0.readable = true ∧
      (b.isWritable = true → inAnyRangeSpanB addr 8 st0.writable = true)) :
    ∀ (steps : List CertStep) (pc : Nat) (rem : List UInt8) (evs : List SymCtEvent)
      (st : MachineState) (sst sstF : SymState),
      st.pc = pc →
      st.halted = false →
      code.drop pc = rem →
      SymAgrees st0 st sst →
      checkStepsLoop pubRegs bounds forbidBranch pc rem steps evs sst = some sstF →
      ∃ stF,
        execMachineBytes code steps.length st = some (stF, evalSymTrace st0 evs) ∧
        stF.halted = true ∧
        SymAgrees st0 stF sstF ∧
        (∀ r : Gpr, r.isCalleeSaved = true → stF.gprs.get r = st.gprs.get r) ∧
        (∀ e ∈ evs, match e with
          | .fetchPc _ => True
          | .memLoad b _ _ => b ∈ pubRegs
          | .memStore b _ _ => b ∈ pubRegs) := by
  intro steps
  induction steps with
  | nil =>
    intro pc rem evs st sst sstF _ _ _ _ hloop
    simp [checkStepsLoop] at hloop
  | cons step restSteps ih =>
    intro pc rem evs st sst sstF hpc hnh hdrop hag hloop
    unfold checkStepsLoop at hloop
    cases hdec : decodeInstrPrefix rem with
    | none => rw [hdec] at hloop; cases hloop
    | some decoded =>
      rcases decoded with ⟨ins, len, rem'⟩
      rw [hdec] at hloop
      dsimp only at hloop
      split at hloop
      · rename_i hmeta
        cases hsym : symStepCheck pubRegs bounds forbidBranch pc ins sst with
        | none => rw [hsym] at hloop; cases hloop
        | some stepped =>
          rcases stepped with ⟨sst1, stepEvs, isRet⟩
          rw [hsym] at hloop
          dsimp only at hloop
          split at hloop
          · cases isRet with
            | true =>
              dsimp only at hloop
              split at hloop
              · rename_i hEndOk
                cases hloop
                simp only [Bool.and_eq_true, beq_iff_eq] at hEndOk
                rcases hEndOk with ⟨⟨hRestEmpty, _⟩, hEvsEq⟩
                cases restSteps with
                | cons _ _ => simp at hRestEmpty
                | nil =>
                  subst hEvsEq
                  have hsymPc : symStepCheck pubRegs bounds forbidBranch st.pc ins sst = some (sstF, evs, true) := by
                    rw [hpc]; exact hsym
                  rcases symStepCheck_sound pubRegs bounds forbidBranch st0 st sst sstF ins len evs true
                      hbounds hag hnh hsymPc with ⟨st1, hExec1, _, hHalt1, hag1, hcs1, hpub1⟩
                  refine ⟨st1, ?_, hHalt1, hag1, hcs1, hpub1⟩
                  simp only [List.length_cons, List.length_nil, Nat.zero_add, execMachineBytes, hnh,
                    Bool.false_eq_true, ↓reduceIte, hpc, hdrop, hdec, hExec1, hHalt1, List.append_nil]
              · cases hloop
            | false =>
              dsimp only at hloop
              have hsymPc : symStepCheck pubRegs bounds forbidBranch st.pc ins sst = some (sst1, stepEvs, false) := by
                rw [hpc]; exact hsym
              rcases symStepCheck_sound pubRegs bounds forbidBranch st0 st sst sst1 ins len stepEvs false
                  hbounds hag hnh hsymPc with ⟨st1, hExec1, hPc1, hHalt1, hag1, hcs1, hpub1⟩
              have hDrop1 : code.drop (pc + len) = rem' := by
                rw [← List.drop_drop, hdrop]
                exact decodeInstrPrefix_drop hdec
              have hPc1' : st1.pc = pc + len := by rw [hPc1, hpc]
              cases stepEvs with
              | nil => cases hloop
              | cons e0 tailEvs =>
                cases tailEvs with
                | nil =>
                  cases evs with
                  | nil => cases hloop
                  | cons ev0 evRest =>
                    dsimp only at hloop
                    split at hloop
                    · rename_i he0Eq
                      have he0 : ev0 = e0 := beq_iff_eq.mp he0Eq
                      subst he0
                      rcases ih (pc + len) rem' evRest st1 sst1 sstF hPc1' hHalt1 hDrop1 hag1 hloop with
                        ⟨stF, hExecRest, hHaltF, hagF, hcsRest, hpubRest⟩
                      refine ⟨stF, ?_, hHaltF, hagF, ?_, ?_⟩
                      · simp only [List.length_cons, execMachineBytes, hnh, Bool.false_eq_true,
                          ↓reduceIte, hpc, hdrop, hdec, hExec1, hExecRest, evalSymTrace, List.map_cons,
                          List.map_nil, List.singleton_append]
                      · intro r hr; rw [hcsRest r hr, hcs1 r hr]
                      · intro e he
                        cases he with
                        | head => exact hpub1 ev0 (List.Mem.head [])
                        | tail _ ht => exact hpubRest e ht
                    · cases hloop
                | cons e1 tailEvs2 =>
                  cases tailEvs2 with
                  | nil =>
                    cases evs with
                    | nil => cases hloop
                    | cons ev0 evRest0 =>
                      cases evRest0 with
                      | nil => cases hloop
                      | cons ev1 evRest =>
                        dsimp only at hloop
                        split at hloop
                        · rename_i he01Eq
                          simp only [Bool.and_eq_true, beq_iff_eq] at he01Eq
                          rcases he01Eq with ⟨he0, he1⟩
                          subst he0; subst he1
                          rcases ih (pc + len) rem' evRest st1 sst1 sstF hPc1' hHalt1 hDrop1 hag1 hloop with
                            ⟨stF, hExecRest, hHaltF, hagF, hcsRest, hpubRest⟩
                          refine ⟨stF, ?_, hHaltF, hagF, ?_, ?_⟩
                          · simp only [List.length_cons, execMachineBytes, hnh, Bool.false_eq_true,
                              ↓reduceIte, hpc, hdrop, hdec, hExec1, hExecRest, evalSymTrace, List.map_cons,
                              List.map_nil, List.cons_append, List.nil_append]
                          · intro r hr; rw [hcsRest r hr, hcs1 r hr]
                          · intro e he
                            cases he with
                            | head => exact hpub1 ev0 (List.Mem.head _)
                            | tail _ ht =>
                              cases ht with
                              | head => exact hpub1 ev1 (List.Mem.tail _ (List.Mem.head _))
                              | tail _ ht2 => exact hpubRest e ht2
                        · cases hloop
                  | cons _ _ => cases hloop
          · cases hloop
      · cases hloop

private theorem checkOutRegs_sound (st0 stF : MachineState) (sstF : SymState)
    (hag : SymAgrees st0 stF sstF) :
    ∀ regs : List (Gpr × SymExpr64),
      checkOutRegs sstF.gprs regs = true →
      ∀ p ∈ regs, stF.gprs.get p.1 = evalSym64 st0 p.2 := by
  intro regs
  induction regs with
  | nil => intro _ p hp; cases hp
  | cons hd tl ih =>
    intro h p hp
    simp only [checkOutRegs, Bool.and_eq_true, beq_iff_eq] at h
    cases hp with
    | head => rw [hag.1 hd.1, h.1]
    | tail _ ht => exact ih h.2 p ht

private theorem checkOutXmms_sound (st0 stF : MachineState) (sstF : SymState)
    (hag : SymAgrees st0 stF sstF) :
    ∀ xmms : List (XmmReg × SymXmmExpr),
      checkOutXmms sstF.xmms xmms = true →
      ∀ p ∈ xmms, stF.xmms.get p.1 = evalSymXmm st0 p.2 := by
  intro xmms
  induction xmms with
  | nil => intro _ p hp; cases hp
  | cons hd tl ih =>
    intro h p hp
    simp only [checkOutXmms, Bool.and_eq_true, beq_iff_eq] at h
    cases hp with
    | head => rw [hag.2.1 hd.1, h.1]
    | tail _ ht => exact ih h.2 p ht

private theorem evalSymTrace_pub_eq (pubRegs : List Gpr) (st1 st2 : MachineState)
    (hpub : publicGprsEq pubRegs st1 st2) :
    ∀ evs : List SymCtEvent,
      (∀ e ∈ evs, match e with
        | .fetchPc _ => True
        | .memLoad b _ _ => b ∈ pubRegs
        | .memStore b _ _ => b ∈ pubRegs) →
      evalSymTrace st1 evs = evalSymTrace st2 evs := by
  intro evs
  induction evs with
  | nil => intro _; rfl
  | cons e rest ih =>
    intro hall
    simp only [evalSymTrace, List.map_cons]
    congr 1
    · exact evalSymCtEvent_pub_eq pubRegs st1 st2 hpub e (hall e (List.Mem.head _))
    · exact ih (fun e' he' => hall e' (List.Mem.tail _ he'))

/-- **Master Reflective Soundness Theorem (`checkExecCert_sound`).**
Whenever the pure-Lean decidable certificate checker `checkExecCert cert` returns `true`:
1. For EVERY valid concrete initial machine state `st0` (arbitrary 64-bit registers, arbitrary
   128-bit XMM lanes, arbitrary initial memory `mem0`), executing the raw machine bytes
   `cert.codeBytes` succeeds cleanly without OOB fault and halts at `ret`.
2. Return register `rax`, all checked GPR outputs `expectedOutRegs`, and all checked SIMD XMM
   outputs `expectedOutXmms` equal their exact mathematical specifications.
3. All System V AMD64 callee-saved GPRs are preserved and `maxStack ≤ cert.maxStackLimit`.
4. The emitted instruction-derived `NobleBaseDefs.CtTrace` satisfies
   `NobleBaseDefs.CtSecretIndependent` across ALL secret register and memory inputs. -/
theorem checkExecCert_sound (cert : ExecCert) (hcheck : checkExecCert cert = true) :
    (∀ st0 : MachineState,
      ValidEntryState cert st0 →
      ∃ stF tr,
        execMachineBytes cert.codeBytes cert.steps.length st0 = some (stF, tr) ∧
        stF.halted = true ∧
        stF.gprs.get .rax = evalSym64 st0 cert.expectedRetExpr ∧
        (∀ p ∈ cert.expectedOutRegs, stF.gprs.get p.1 = evalSym64 st0 p.2) ∧
        (∀ p ∈ cert.expectedOutXmms, stF.xmms.get p.1 = evalSymXmm st0 p.2) ∧
        (∀ r : Gpr, r.isCalleeSaved = true → stF.gprs.get r = st0.gprs.get r) ∧
        stF.maxStack ≤ cert.maxStackLimit ∧
        tr = evalSymTrace st0 cert.ctTraceCert.events) ∧
    CtSecretIndependent
      (fun (x y : { st : MachineState // ValidEntryState cert st }) =>
        publicGprsEq cert.ctTraceCert.publicRegs x.val y.val)
      (fun x => (execMachineBytes cert.codeBytes cert.steps.length x.val).map Prod.snd) := by
  unfold checkExecCert at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨_, hStackLe⟩, _⟩, _⟩, hmatch⟩
  cases hloop : checkStepsLoop cert.ctTraceCert.publicRegs cert.memBounds cert.ctTraceCert.forbidBranch
      0 cert.codeBytes cert.steps cert.ctTraceCert.events
      { gprs := SymGprFile.init, xmms := SymXmmFile.init, hasStored := false } with
  | none => rw [hloop] at hmatch; cases hmatch
  | some sstF =>
    rw [hloop] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨hRaxEq, hOutRegs⟩, hOutXmms⟩
    have hExecAll :
        ∀ st0 : MachineState, ValidEntryState cert st0 →
          ∃ stF,
            execMachineBytes cert.codeBytes cert.steps.length st0 =
              some (stF, evalSymTrace st0 cert.ctTraceCert.events) ∧
            stF.halted = true ∧
            SymAgrees st0 stF sstF ∧
            (∀ r : Gpr, r.isCalleeSaved = true → stF.gprs.get r = st0.gprs.get r) ∧
            (∀ e ∈ cert.ctTraceCert.events, match e with
              | .fetchPc _ => True
              | .memLoad b _ _ => b ∈ cert.ctTraceCert.publicRegs
              | .memStore b _ _ => b ∈ cert.ctTraceCert.publicRegs) := by
      intro st0 hv
      rcases hv with ⟨hpc0, hnh0, _, hbounds⟩
      exact checkStepsLoop_sound cert.ctTraceCert.publicRegs cert.memBounds
        cert.ctTraceCert.forbidBranch cert.codeBytes st0 hbounds
        cert.steps 0 cert.codeBytes cert.ctTraceCert.events st0
        { gprs := SymGprFile.init, xmms := SymXmmFile.init, hasStored := false } sstF
        hpc0 hnh0 rfl (symAgrees_init st0) hloop
    constructor
    · intro st0 hv
      rcases hExecAll st0 hv with ⟨stF, hExec, hHalt, hagF, hcsF, _⟩
      refine ⟨stF, evalSymTrace st0 cert.ctTraceCert.events, hExec, hHalt, ?_, ?_, ?_, hcsF, ?_, rfl⟩
      · rw [hagF.1 .rax, hRaxEq]
      · exact checkOutRegs_sound st0 stF sstF hagF cert.expectedOutRegs hOutRegs
      · exact checkOutXmms_sound st0 stF sstF hagF cert.expectedOutXmms hOutXmms
      · rw [hagF.2.2.2.2.2]; exact Nat.le_trans hv.2.2.1 hStackLe
    · intro x y hpub
      rcases hExecAll x.val x.property with ⟨stFx, hExecX, _, _, _, hPubEvs⟩
      rcases hExecAll y.val y.property with ⟨stFy, hExecY, _, _, _, _⟩
      dsimp only
      rw [hExecX, hExecY]
      simp only [Option.map_some]
      congr 1
      exact evalSymTrace_pub_eq cert.ctTraceCert.publicRegs x.val y.val hpub
        cert.ctTraceCert.events hPubEvs

/-! ============================================================================
    SECTION 6: Fail-Closed Negative Control Theorems (Proved by `rfl`)
    ============================================================================ -/

/-- Minimal valid baseline certificate (`mov rax, rdi; add rax, rsi; ret`, 7 bytes)
used to derive exact 1-mutation fail-closed negative controls. -/
def baselineValidCert : ExecCert :=
  { codeBytes := [0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3]
    steps := mkStepsFromPc 0 [(.movRR64 .rax .rdi, 3), (.addRR64 .rax .rsi, 3), (.ret, 1)]
    ctTraceCert := { publicRegs := [], events := [.fetchPc 0, .fetchPc 3, .fetchPc 6] }
    memBounds := []
    staticStackBytes := 8
    maxStackLimit := 64
    expectedRetExpr := .add64 (.initGpr .rdi) (.initGpr .rsi)
    expectedOutRegs := [(.rax, .add64 (.initGpr .rdi) (.initGpr .rsi))] }

/-- Sanity check: unmodified baseline certificate passes `checkExecCert`. -/
theorem baselineValidCert_ok : checkExecCert baselineValidCert = true := rfl

/-- Negative Control 1 (1-bit opcode tamper): flipping bit 0 of opcode byte `0x01` -> `0x00`
(`add rax, rsi` corrupted) MUST fail closed with `checkExecCert = false`. -/
def tamperedOpcodeCert : ExecCert :=
  { baselineValidCert with codeBytes := [0x48, 0x89, 0xf8, 0x48, 0x00, 0xf0, 0xc3] }

theorem neg_control_opcode_bitflip : checkExecCert tamperedOpcodeCert = false := rfl

/-- Negative Control 2 (wrong postcondition): claiming `xor64` instead of `add64`
MUST fail closed with `checkExecCert = false`. -/
def wrongPostcondCert : ExecCert :=
  { baselineValidCert with expectedRetExpr := .xor64 (.initGpr .rdi) (.initGpr .rsi) }

theorem neg_control_wrong_postcondition : checkExecCert wrongPostcondCert = false := rfl

/-- Negative Control 3 (secret-dependent branch CT violation): inserting `test rsi, rsi; jz +0`
(`48 85 f6 74 00`) on secret register `rsi` MUST fail closed with `checkExecCert = false`. -/
def secretBranchCtViolationCert : ExecCert :=
  { codeBytes := [0x48, 0x85, 0xf6, 0x74, 0x00, 0x48, 0x89, 0xf8, 0xc3]
    steps := mkStepsFromPc 0 [(.jzRegRel8 .rsi 0, 5), (.movRR64 .rax .rdi, 3), (.ret, 1)]
    ctTraceCert := { publicRegs := [], events := [.fetchPc 0, .fetchPc 5, .fetchPc 8] }
    memBounds := []
    staticStackBytes := 8
    maxStackLimit := 64
    expectedRetExpr := .initGpr .rdi
    expectedOutRegs := [] }

theorem neg_control_secret_branch_ct_violation :
    checkExecCert secretBranchCtViolationCert = false := rfl

/-- Negative Control 4 (callee-saved ABI clobber): `mov rbx, rdi` (`48 89 fb`) clobbers
callee-saved `rbx` and MUST fail closed with `checkExecCert = false`. -/
def calleeSavedClobberCert : ExecCert :=
  { codeBytes := [0x48, 0x89, 0xfb, 0x48, 0x89, 0xf8, 0xc3]
    steps := mkStepsFromPc 0 [(.movRR64 .rbx .rdi, 3), (.movRR64 .rax .rdi, 3), (.ret, 1)]
    ctTraceCert := { publicRegs := [], events := [.fetchPc 0, .fetchPc 3, .fetchPc 6] }
    memBounds := []
    staticStackBytes := 8
    maxStackLimit := 64
    expectedRetExpr := .initGpr .rdi
    expectedOutRegs := [] }

theorem neg_control_callee_saved_clobber :
    checkExecCert calleeSavedClobberCert = false := rfl

/-- Negative Control 5 (Wave 22 Red-Team P0-1 — signed ModRM `disp8 >= 0x80` OOB):
`48 8b 47 80` is `mov rax, [rdi - 128]` on x86-64 hardware and MUST fail closed. -/
def negDisp8OobCert : ExecCert :=
  { codeBytes := [0x48, 0x8b, 0x47, 0x80, 0xc3]
    steps := mkStepsFromPc 0 [(.loadU64Disp8 .rax .rdi 0x80, 4), (.ret, 1)]
    ctTraceCert := { publicRegs := [.rdi], events := [.fetchPc 0, .memLoad .rdi 128 8, .fetchPc 4] }
    memBounds := [{ baseReg := .rdi, byteLen := 256, isWritable := false }]
    staticStackBytes := 8
    maxStackLimit := 64
    expectedRetExpr := .memLoad64 .rdi 128
    expectedOutRegs := [] }

theorem neg_control_negative_disp8_oob : checkExecCert negDisp8OobCert = false := rfl

/-- Negative Control 6 (Wave 22 Red-Team P0-2 — `.rsp` writable memBound / return-address protection):
Listing `.rsp` in `memBounds` MUST fail closed so `[rsp + disp]` cannot overwrite the caller return address. -/
def rspMemBoundCert : ExecCert :=
  { baselineValidCert with
    memBounds := [{ baseReg := .rsp, byteLen := 64, isWritable := true }] }

theorem neg_control_rsp_membound_rejected : checkExecCert rspMemBoundCert = false := rfl

/-- Wave 23 (`F1-3`) regression proof: exact signed x86-64 `rel8` PC arithmetic in `stepExecInstr`
`.jzRegRel8` — `rel8 = 0xfb` (`-5`) at `pc = 10` (`nextPc = 15`) branches backward to `pc = 10`,
and `rel8 = 0x05` (`+5`) branches forward to `pc = 20`. -/
theorem stepExecInstr_jzRegRel8_signed_target :
    let zeroXmm : XmmVal := { w0 := 0#32, w1 := 0#32, w2 := 0#32, w3 := 0#32 }
    let st : MachineState :=
      { pc := 10
        gprs := { rax := 0#64, rcx := 0#64, rdx := 0#64, rbx := 0#64,
                  rsp := 0#64, rbp := 0#64, rsi := 0#64, rdi := 0#64,
                  r8  := 0#64, r9  := 0#64, r10 := 0#64, r11 := 0#64,
                  r12 := 0#64, r13 := 0#64, r14 := 0#64, r15 := 0#64 }
        xmms := { x0 := zeroXmm, x1 := zeroXmm, x2 := zeroXmm, x3 := zeroXmm,
                  x4 := zeroXmm, x5 := zeroXmm, x6 := zeroXmm, x7 := zeroXmm }
        mem := fun _ => 0, readable := [], writable := [],
        stackUsed := 8, maxStack := 8, halted := false }
    ((stepExecInstr (.jzRegRel8 .rax 0xfb) 5 st).map (fun p => p.1.pc) = some 10) ∧
    ((stepExecInstr (.jzRegRel8 .rax 0x05) 5 st).map (fun p => p.1.pc) = some 20) :=
  ⟨rfl, rfl⟩

end NobleReflectiveExecCertSem
