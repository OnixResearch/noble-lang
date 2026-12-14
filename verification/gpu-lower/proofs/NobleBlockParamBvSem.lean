/-!
# Total 64-Bit Bitvector Semantics & Decoded x86-64 Machine-Byte Validator
# for Block-Parameter Arithmetic (`NobleBlockParamBvSem`)

Astra 6.2 Phase 2C Track A:
Total 64-bit bitvector specification (`BitVec 64`) and decoded x86-64 machine-byte
validator matching the exact bytes emitted by `crates/noble-lower/src/bp_o1_dispatch.rs`
and the SSA arithmetic semantics in `crates/noble-ssa/src/block_params.rs`.

## Verification Properties
- Pure Lean 4.35 (`["propext", "Classical.choice", "Quot.sound"]` ONLY).
- `0 sorryAx`, `0 native_decide`, `0 bv_decide`, `0 admit`.
- Passes `nanoda_bin` under strict 8 MiB stack (`ulimit -s 8192`) and
  `leanchecker-paranoid --fresh`.
- Covers zero divisors, `I64_MIN / -1`, `I64_MIN % -1`, negative operands,
  masked shift counts (`s &&& 63`), logical vs arithmetic right shift (`0xE8` vs `0xF8`),
  and `#DE`-freedom of guarded `cqo; idiv rcx`.
-/

namespace NobleBlockParamBvSem

/-- Signed 64-bit minimum (`-2^63 = 0x8000_0000_0000_0000`). -/
def I64_MIN : BitVec 64 := 0x8000000000000000#64

/-- Signed 64-bit `-1` (`0xFFFF_FFFF_FFFF_FFFF`). -/
def NEG_ONE : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

/-- Shift count mask for 64-bit x86-64 shifts (`63 = 0x3F`). -/
def SHIFT_MASK : BitVec 64 := 63#64

-- ============================================================================
-- 1. Total 64-Bit Bitvector SSA Arithmetic Operations
-- ============================================================================

/-- Wrapping 64-bit addition (`BpBinOp::Add`). -/
def bpAdd (a b : BitVec 64) : BitVec 64 := a + b

/-- Wrapping 64-bit subtraction (`BpBinOp::Sub`). -/
def bpSub (a b : BitVec 64) : BitVec 64 := a - b

/-- Wrapping 64-bit multiplication (`BpBinOp::Mul`). -/
def bpMul (a b : BitVec 64) : BitVec 64 := a * b

/-- Total signed 64-bit division (`BpBinOp::Div`):
    - `b == 0` -> `0`
    - `a == I64_MIN && b == -1` -> `I64_MIN`
    - otherwise -> truncated signed division `BitVec.sdiv a b`. -/
def bpSdiv (a b : BitVec 64) : BitVec 64 :=
  if b == 0#64 then
    0#64
  else if a == I64_MIN && b == NEG_ONE then
    I64_MIN
  else
    BitVec.sdiv a b

/-- Total signed 64-bit remainder (`BpBinOp::Rem`):
    - `b == 0` -> `0`
    - `a == I64_MIN && b == -1` -> `0`
    - otherwise -> truncated signed remainder `BitVec.srem a b`. -/
def bpSrem (a b : BitVec 64) : BitVec 64 :=
  if b == 0#64 then
    0#64
  else if a == I64_MIN && b == NEG_ONE then
    0#64
  else
    BitVec.srem a b

/-- Bitwise AND (`BpBinOp::And`). -/
def bpAnd (a b : BitVec 64) : BitVec 64 := a &&& b

/-- Bitwise OR (`BpBinOp::Or`). -/
def bpOr (a b : BitVec 64) : BitVec 64 := a ||| b

/-- Bitwise XOR (`BpBinOp::Xor`). -/
def bpXor (a b : BitVec 64) : BitVec 64 := a ^^^ b

/-- Wrapping 64-bit left shift with masked count (`BpBinOp::Shl`). -/
def bpShl (a s : BitVec 64) : BitVec 64 :=
  a <<< (s &&& SHIFT_MASK).toNat

/-- Logical (zero-filling) 64-bit right shift with masked count (`BpBinOp::Shr`). -/
def bpShrLogical (a s : BitVec 64) : BitVec 64 :=
  a >>> (s &&& SHIFT_MASK).toNat

-- ============================================================================
-- 2. Decoded x86-64 Instruction Set & Byte Decoder
-- ============================================================================

/-- Decoded x86-64 instructions emitted by `crates/noble-lower/src/bp_o1_dispatch.rs`. -/
inductive BvX86Inst where
  | testRcxRcx
  | jeRel32 (disp : Nat)
  | jneRel32 (disp : Nat)
  | jmpRel32 (disp : Nat)
  | movabsRax (imm : BitVec 64)
  | movabsRdx (imm : BitVec 64)
  | cmpRcxRdx
  | cmpRaxRdx
  | cqo
  | idivRcx
  | movRaxRdx
  | shrRaxCl
  | sarRaxCl
  | shlRaxCl
  | addRaxRcx
  | subRaxRcx
  | imulRaxRcx
  | andRaxRcx
  | orRaxRcx
  | xorRaxRcx
  deriving DecidableEq, Repr

/-- Decode a little-endian unsigned 32-bit displacement. -/
def decodeU32LE (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216

/-- Decode a little-endian 64-bit immediate into `BitVec 64`. -/
def decodeU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  let lo : Nat := decodeU32LE b0 b1 b2 b3
  let hi : Nat := decodeU32LE b4 b5 b6 b7
  BitVec.ofNat 64 (lo + hi * 4294967296)

/-- Decode one x86-64 instruction from a byte list, returning `(inst, byteLen, rest)`. -/
def decodeOne : List UInt8 → Option (BvX86Inst × Nat × List UInt8)
  | 0x48 :: 0x85 :: 0xC9 :: rest => some (.testRcxRcx, 3, rest)
  | 0x0F :: 0x84 :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.jeRel32 (decodeU32LE b0 b1 b2 b3), 6, rest)
  | 0x0F :: 0x85 :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.jneRel32 (decodeU32LE b0 b1 b2 b3), 6, rest)
  | 0xE9 :: b0 :: b1 :: b2 :: b3 :: rest =>
      some (.jmpRel32 (decodeU32LE b0 b1 b2 b3), 5, rest)
  | 0x48 :: 0xB8 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      some (.movabsRax (decodeU64LE b0 b1 b2 b3 b4 b5 b6 b7), 10, rest)
  | 0x48 :: 0xBA :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      some (.movabsRdx (decodeU64LE b0 b1 b2 b3 b4 b5 b6 b7), 10, rest)
  | 0x48 :: 0x39 :: 0xD1 :: rest => some (.cmpRcxRdx, 3, rest)
  | 0x48 :: 0x39 :: 0xD0 :: rest => some (.cmpRaxRdx, 3, rest)
  | 0x48 :: 0x99 :: rest => some (.cqo, 2, rest)
  | 0x48 :: 0xF7 :: 0xF9 :: rest => some (.idivRcx, 3, rest)
  | 0x48 :: 0x89 :: 0xD0 :: rest => some (.movRaxRdx, 3, rest)
  | 0x48 :: 0xD3 :: 0xE8 :: rest => some (.shrRaxCl, 3, rest)
  | 0x48 :: 0xD3 :: 0xF8 :: rest => some (.sarRaxCl, 3, rest)
  | 0x48 :: 0xD3 :: 0xE0 :: rest => some (.shlRaxCl, 3, rest)
  | 0x48 :: 0x01 :: 0xC8 :: rest => some (.addRaxRcx, 3, rest)
  | 0x48 :: 0x29 :: 0xC8 :: rest => some (.subRaxRcx, 3, rest)
  | 0x48 :: 0x0F :: 0xAF :: 0xC1 :: rest => some (.imulRaxRcx, 4, rest)
  | 0x48 :: 0x21 :: 0xC8 :: rest => some (.andRaxRcx, 3, rest)
  | 0x48 :: 0x09 :: 0xC8 :: rest => some (.orRaxRcx, 3, rest)
  | 0x48 :: 0x31 :: 0xC8 :: rest => some (.xorRaxRcx, 3, rest)
  | _ => none

/-- Decode a full byte sequence into `(offset, inst, nextOffset)` entries. -/
def decodeStream (fuel : Nat) (off : Nat) (bytes : List UInt8) :
    Option (List (Nat × BvX86Inst × Nat)) :=
  match bytes with
  | [] => some []
  | _ =>
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match decodeOne bytes with
      | none => none
      | some (inst, len, rest) =>
        match decodeStream fuel' (off + len) rest with
        | none => none
        | some tail => some ((off, inst, off + len) :: tail)

/-- Lookup the decoded instruction at byte offset `ip`. -/
def lookupInst (prog : List (Nat × BvX86Inst × Nat)) (ip : Nat) :
    Option (BvX86Inst × Nat) :=
  match prog with
  | [] => none
  | (off, inst, nextOff) :: rest =>
    if off == ip then some (inst, nextOff) else lookupInst rest ip

-- ============================================================================
-- 3. x86-64 Machine State & Small-Step Semantics
-- ============================================================================

/-- Minimal x86-64 register/flag/fault state for ALU + guarded-div snippets. -/
structure X86State where
  rax : BitVec 64
  rcx : BitVec 64
  rdx : BitVec 64
  zf : Bool
  ip : Nat
  fault : Bool
  deriving DecidableEq, Repr

/-- Single-instruction x86-64 transition (honestly modeling `#DE` fault on `idiv`). -/
def stepInst (inst : BvX86Inst) (nextIp : Nat) (st : X86State) : X86State :=
  match inst with
  | .testRcxRcx =>
      { st with zf := (st.rcx == 0#64), ip := nextIp }
  | .jeRel32 disp =>
      { st with ip := if st.zf then nextIp + disp else nextIp }
  | .jneRel32 disp =>
      { st with ip := if !st.zf then nextIp + disp else nextIp }
  | .jmpRel32 disp =>
      { st with ip := nextIp + disp }
  | .movabsRax imm =>
      { st with rax := imm, ip := nextIp }
  | .movabsRdx imm =>
      { st with rdx := imm, ip := nextIp }
  | .cmpRcxRdx =>
      { st with zf := (st.rcx == st.rdx), ip := nextIp }
  | .cmpRaxRdx =>
      { st with zf := (st.rax == st.rdx), ip := nextIp }
  | .cqo =>
      { st with rdx := if st.rax.msb then NEG_ONE else 0#64, ip := nextIp }
  | .idivRcx =>
      if st.rcx == 0#64 || (st.rax == I64_MIN && st.rcx == NEG_ONE) then
        { st with fault := true, ip := nextIp }
      else
        { st with
          rax := BitVec.sdiv st.rax st.rcx
          rdx := BitVec.srem st.rax st.rcx
          ip := nextIp }
  | .movRaxRdx =>
      { st with rax := st.rdx, ip := nextIp }
  | .shrRaxCl =>
      { st with rax := st.rax >>> (st.rcx &&& SHIFT_MASK).toNat, ip := nextIp }
  | .sarRaxCl =>
      { st with rax := BitVec.sshiftRight st.rax (st.rcx &&& SHIFT_MASK).toNat, ip := nextIp }
  | .shlRaxCl =>
      { st with rax := st.rax <<< (st.rcx &&& SHIFT_MASK).toNat, ip := nextIp }
  | .addRaxRcx =>
      { st with rax := st.rax + st.rcx, ip := nextIp }
  | .subRaxRcx =>
      { st with rax := st.rax - st.rcx, ip := nextIp }
  | .imulRaxRcx =>
      { st with rax := st.rax * st.rcx, ip := nextIp }
  | .andRaxRcx =>
      { st with rax := st.rax &&& st.rcx, ip := nextIp }
  | .orRaxRcx =>
      { st with rax := st.rax ||| st.rcx, ip := nextIp }
  | .xorRaxRcx =>
      { st with rax := st.rax ^^^ st.rcx, ip := nextIp }

/-- Execute a decoded instruction table until `ip == endIp` or fault/fuel exhaustion. -/
def runProg (fuel : Nat) (prog : List (Nat × BvX86Inst × Nat)) (endIp : Nat)
    (st : X86State) : Option X86State :=
  if st.fault then
    none
  else if st.ip == endIp then
    some st
  else
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match lookupInst prog st.ip with
      | none => none
      | some (inst, nextIp) =>
        runProg fuel' prog endIp (stepInst inst nextIp st)

/-- Decode and execute a raw x86-64 byte sequence on `(rax := a, rcx := b)`. -/
def execDecodedBytes (bytes : List UInt8) (a b : BitVec 64) : Option (BitVec 64) :=
  match decodeStream bytes.length 0 bytes with
  | none => none
  | some prog =>
    let st0 : X86State :=
      { rax := a, rcx := b, rdx := 0#64, zf := false, ip := 0, fault := false }
    match runProg 32 prog bytes.length st0 with
    | none => none
    | some stFinal => some stFinal.rax

/-- Strict decoded-byte validator for logical right shift (`shr rax, cl`, `0x48 0xD3 0xE8`). -/
def validateShrBytes (bytes : List UInt8) : Bool :=
  match decodeStream bytes.length 0 bytes with
  | some [(_, .shrRaxCl, _)] => true
  | _ => false

-- ============================================================================
-- 4. Exact Emitted Machine Bytes from `crates/noble-lower/src/bp_o1_dispatch.rs`
-- ============================================================================

/-- Exact 72-byte sequence emitted by `X86Emitter::emit_div_or_rem(false)` (`BpBinOp::Div`). -/
def sdivEmittedBytes : List UInt8 :=
  [ -- [0..3] test rcx, rcx
    0x48, 0x85, 0xC9,
    -- [3..9] je +43 (target 52 = div_zero)
    0x0F, 0x84, 0x2B, 0x00, 0x00, 0x00,
    -- [9..19] movabs rdx, -1
    0x48, 0xBA, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    -- [19..22] cmp rcx, rdx
    0x48, 0x39, 0xD1,
    -- [22..28] jne +39 (target 67 = do_idiv)
    0x0F, 0x85, 0x27, 0x00, 0x00, 0x00,
    -- [28..38] movabs rdx, i64::MIN
    0x48, 0xBA, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80,
    -- [38..41] cmp rax, rdx
    0x48, 0x39, 0xD0,
    -- [41..47] jne +20 (target 67 = do_idiv)
    0x0F, 0x85, 0x14, 0x00, 0x00, 0x00,
    -- [47..52] jmp +20 (target 72 = done; rax is already I64_MIN)
    0xE9, 0x14, 0x00, 0x00, 0x00,
    -- [52..62] div_zero: movabs rax, 0
    0x48, 0xB8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    -- [62..67] jmp +5 (target 72 = done)
    0xE9, 0x05, 0x00, 0x00, 0x00,
    -- [67..69] do_idiv: cqo
    0x48, 0x99,
    -- [69..72] idiv rcx
    0x48, 0xF7, 0xF9 ]

/-- Exact 85-byte sequence emitted by `X86Emitter::emit_div_or_rem(true)` (`BpBinOp::Rem`). -/
def sremEmittedBytes : List UInt8 :=
  [ -- [0..3] test rcx, rcx
    0x48, 0x85, 0xC9,
    -- [3..9] je +53 (target 62 = div_zero)
    0x0F, 0x84, 0x35, 0x00, 0x00, 0x00,
    -- [9..19] movabs rdx, -1
    0x48, 0xBA, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    -- [19..22] cmp rcx, rdx
    0x48, 0x39, 0xD1,
    -- [22..28] jne +49 (target 77 = do_idiv)
    0x0F, 0x85, 0x31, 0x00, 0x00, 0x00,
    -- [28..38] movabs rdx, i64::MIN
    0x48, 0xBA, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80,
    -- [38..41] cmp rax, rdx
    0x48, 0x39, 0xD0,
    -- [41..47] jne +30 (target 77 = do_idiv)
    0x0F, 0x85, 0x1E, 0x00, 0x00, 0x00,
    -- [47..57] movabs rax, 0 (I64_MIN % -1 -> 0)
    0x48, 0xB8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    -- [57..62] jmp +23 (target 85 = done)
    0xE9, 0x17, 0x00, 0x00, 0x00,
    -- [62..72] div_zero: movabs rax, 0
    0x48, 0xB8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    -- [72..77] jmp +8 (target 85 = done)
    0xE9, 0x08, 0x00, 0x00, 0x00,
    -- [77..79] do_idiv: cqo
    0x48, 0x99,
    -- [79..82] idiv rcx
    0x48, 0xF7, 0xF9,
    -- [82..85] mov rax, rdx
    0x48, 0x89, 0xD0 ]

/-- Exact 3-byte sequence emitted for `BpBinOp::Shr` (`shr rax, cl`, logical). -/
def shrEmittedBytes : List UInt8 := [0x48, 0xD3, 0xE8]

/-- Negative-control 3-byte sequence swapping `0xE8` (`shr`) for `0xF8` (`sar`). -/
def sarTamperedBytes : List UInt8 := [0x48, 0xD3, 0xF8]

-- ============================================================================
-- 5. Exported Theorems (Factored Cleanly for 8 MiB `nanoda_bin` Stack)
-- ============================================================================

/-- Theorem 1: Total signed division by zero always yields `0`. -/
theorem bp_sdiv_by_zero_is_zero : ∀ a : BitVec 64, bpSdiv a 0#64 = 0#64 := by
  intro a
  simp [bpSdiv]

/-- Theorem 2: Total signed division of `I64_MIN` by `-1` yields `I64_MIN` (no `#DE`). -/
theorem bp_sdiv_min_neg1_is_min : bpSdiv I64_MIN NEG_ONE = I64_MIN := by
  decide

/-- Theorem 3: Total signed remainder by zero always yields `0`. -/
theorem bp_srem_by_zero_is_zero : ∀ a : BitVec 64, bpSrem a 0#64 = 0#64 := by
  intro a
  simp [bpSrem]

/-- Theorem 4: Total signed remainder of `I64_MIN` by `-1` yields `0` (no `#DE`). -/
theorem bp_srem_min_neg1_is_zero : bpSrem I64_MIN NEG_ONE = 0#64 := by
  decide

/-- Helper: masking a shift count with `63#64` is idempotent. -/
private theorem shift_mask_idempotent (s : BitVec 64) :
    (s &&& SHIFT_MASK) &&& SHIFT_MASK = s &&& SHIFT_MASK := by
  rw [BitVec.and_assoc]
  have h : SHIFT_MASK &&& SHIFT_MASK = SHIFT_MASK := by decide
  rw [h]

/-- Theorem 5: Logical right shift masks the shift count by `63` and zero-fills the MSB
    (proving `0x8000_0000_0000_0000 >>> 1 = 0x4000_0000_0000_0000`, NOT sign-extension). -/
theorem bp_shr_masked_count_logical :
    (∀ a s : BitVec 64, bpShrLogical a s = bpShrLogical a (s &&& SHIFT_MASK)) ∧
    bpShrLogical I64_MIN 1#64 = 0x4000000000000000#64 := by
  constructor
  · intro a s
    simp only [bpShrLogical, shift_mask_idempotent]
  · decide

/-- Decoded instruction table for `sdivEmittedBytes`. -/
private def sdivProg : List (Nat × BvX86Inst × Nat) :=
  [ (0,  .testRcxRcx, 3),
    (3,  .jeRel32 43, 9),
    (9,  .movabsRdx NEG_ONE, 19),
    (19, .cmpRcxRdx, 22),
    (22, .jneRel32 39, 28),
    (28, .movabsRdx I64_MIN, 38),
    (38, .cmpRaxRdx, 41),
    (41, .jneRel32 20, 47),
    (47, .jmpRel32 20, 52),
    (52, .movabsRax 0#64, 62),
    (62, .jmpRel32 5, 67),
    (67, .cqo, 69),
    (69, .idivRcx, 72) ]

private theorem decode_sdiv_bytes :
    decodeStream sdivEmittedBytes.length 0 sdivEmittedBytes = some sdivProg := by
  decide

/-- Theorem 6: The decoded x86-64 byte sequence from `bp_o1_dispatch.rs` refines `bpSdiv`
    for ALL 64-bit `(a, b)` (zero divisor, `I64_MIN / -1`, negative operands, and normal cases)
    with zero `#DE` faults. -/
theorem decoded_sdiv_bytes_refine_bpSdiv :
    ∀ a b : BitVec 64, execDecodedBytes sdivEmittedBytes a b = some (bpSdiv a b) := by
  intro a b
  unfold execDecodedBytes
  rw [decode_sdiv_bytes]
  change (match runProg 32 sdivProg 72 { rax := a, rcx := b, rdx := 0#64, zf := false, ip := 0, fault := false } with
          | none => none
          | some stFinal => some stFinal.rax) = some (bpSdiv a b)
  by_cases hb0 : (b == 0#64) = true
  · simp [bpSdiv, hb0, runProg, sdivProg, lookupInst, stepInst]
  · simp only [Bool.not_eq_true] at hb0
    by_cases hbm1 : (b == NEG_ONE) = true
    · by_cases hamin : (a == I64_MIN) = true
      · have ha : a = I64_MIN := by simpa using hamin
        simp [bpSdiv, hb0, hbm1, ha, runProg, sdivProg, lookupInst, stepInst]
      · simp only [Bool.not_eq_true] at hamin
        simp [bpSdiv, hb0, hbm1, hamin, runProg, sdivProg, lookupInst, stepInst]
    · simp only [Bool.not_eq_true] at hbm1
      simp [bpSdiv, hb0, hbm1, runProg, sdivProg, lookupInst, stepInst]

/-- Decoded instruction table for `sremEmittedBytes`. -/
private def sremProg : List (Nat × BvX86Inst × Nat) :=
  [ (0,  .testRcxRcx, 3),
    (3,  .jeRel32 53, 9),
    (9,  .movabsRdx NEG_ONE, 19),
    (19, .cmpRcxRdx, 22),
    (22, .jneRel32 49, 28),
    (28, .movabsRdx I64_MIN, 38),
    (38, .cmpRaxRdx, 41),
    (41, .jneRel32 30, 47),
    (47, .movabsRax 0#64, 57),
    (57, .jmpRel32 23, 62),
    (62, .movabsRax 0#64, 72),
    (72, .jmpRel32 8, 77),
    (77, .cqo, 79),
    (79, .idivRcx, 82),
    (82, .movRaxRdx, 85) ]

private theorem decode_srem_bytes :
    decodeStream sremEmittedBytes.length 0 sremEmittedBytes = some sremProg := by
  decide

/-- Theorem 7: The decoded x86-64 byte sequence from `bp_o1_dispatch.rs` refines `bpSrem`
    for ALL 64-bit `(a, b)` (zero divisor, `I64_MIN % -1`, negative operands, and normal cases)
    with zero `#DE` faults. -/
theorem decoded_srem_bytes_refine_bpSrem :
    ∀ a b : BitVec 64, execDecodedBytes sremEmittedBytes a b = some (bpSrem a b) := by
  intro a b
  unfold execDecodedBytes
  rw [decode_srem_bytes]
  change (match runProg 32 sremProg 85 { rax := a, rcx := b, rdx := 0#64, zf := false, ip := 0, fault := false } with
          | none => none
          | some stFinal => some stFinal.rax) = some (bpSrem a b)
  by_cases hb0 : (b == 0#64) = true
  · simp [bpSrem, hb0, runProg, sremProg, lookupInst, stepInst]
  · simp only [Bool.not_eq_true] at hb0
    by_cases hbm1 : (b == NEG_ONE) = true
    · by_cases hamin : (a == I64_MIN) = true
      · simp [bpSrem, hb0, hbm1, hamin, runProg, sremProg, lookupInst, stepInst]
      · simp only [Bool.not_eq_true] at hamin
        simp [bpSrem, hb0, hbm1, hamin, runProg, sremProg, lookupInst, stepInst]
    · simp only [Bool.not_eq_true] at hbm1
      simp [bpSrem, hb0, hbm1, runProg, sremProg, lookupInst, stepInst]

private theorem decode_shr_bytes :
    decodeStream shrEmittedBytes.length 0 shrEmittedBytes = some [(0, .shrRaxCl, 3)] := by
  decide

/-- Theorem 8: The decoded `0x48 0xD3 0xE8` (`shr rax, cl`) byte sequence is accepted by
    `validateShrBytes` and produces `bpShrLogical a b` for ALL 64-bit `(a, b)`. -/
theorem decoded_shr_bytes_refine_bpShrLogical :
    ∀ a b : BitVec 64,
      validateShrBytes shrEmittedBytes = true ∧
      execDecodedBytes shrEmittedBytes a b = some (bpShrLogical a b) := by
  intro a b
  constructor
  · decide
  · unfold execDecodedBytes
    rw [decode_shr_bytes]
    simp [bpShrLogical, shrEmittedBytes, runProg, lookupInst, stepInst]

/-- Theorem 9 (Fail-Closed Negative Control): Swapping `0xE8` (`shr`) for `0xF8` (`sar`)
    is rejected by the decoded-byte validator `validateShrBytes`. -/
theorem neg_sar_opcode_0xF8_rejected_by_shr_validator :
    validateShrBytes sarTamperedBytes = false := by
  decide

end NobleBlockParamBvSem
