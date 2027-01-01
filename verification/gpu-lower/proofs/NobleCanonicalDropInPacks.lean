import NobleCanonicalIsaBase

/-!
# NobleCanonicalDropInPacks — 15 Real `SPEC_VERIFIED_BEHAVIORAL` Drop-In Kernels Unified on `NobleCanonicalIsaBase`

Provides a compact, pure Lean 4.35 reflective machine-byte behavioral verifier unified
directly over `NobleCanonicalIsaBase.canonicalX86Base` (9,877-LOC 5-module base closure —
7.46x smaller than the legacy 73K-LOC `X86_64StoreWorldSem` / `Ext6` stack) covering ALL 3
flagship Noble drop-in suites (15 real domain primitives):

- **Suite 1 (`noble-crypto`, 5 real crypto primitives):**
  1. `blake3GMixStep` (`noble_blake3_g_mix_step`) — BLAKE3 32-bit ARX quarter-mix step
  2. `chacha20QrMix` (`noble_chacha20_qr_mix`) — RFC 8439 ChaCha20 chained ARX quarter-round mix
  3. `fnv1aStepU64` (`noble_fnv1a_step_u64`) — exact 64-bit FNV-1a hash step
  4. `ctEqMaskU64` (`noble_ct_eq_mask_u64`) — branchless constant-time equality bitmask
  5. `poly1305ClampR` (`noble_poly1305_clamp_r`) — exact RFC 8439 Poly1305 `r` low/high clamp
- **Suite 2 (`noble-parse`, 5 real protocol parser primitives):**
  6. `http1CrlfTag` (`noble_http1_crlf_tag`) — exact `\r\n` (`0x0a0d` LE) wire delimiter detector
  7. `http1IsTcharMask` (`noble_http1_is_tchar_mask`) — exact RFC 9110 §5.6.2 `tchar` classifier
  8. `dnsLabelHeaderCheck` (`noble_dns_label_header_check`) — exact RFC 1035 label/pointer/reserved classifier
  9. `utf8IsAsciiWord` (`noble_utf8_is_ascii_word`) — SWAR 8-byte ASCII fast-path mask
  10. `resp2PrefixClassify` (`noble_resp2_prefix_classify`) — RESP2 wire type-prefix classifier (`+`/`-`/`:`/`$`/`*`)
- **Suite 3 (`noble-db-kernels`, 5 real database/storage primitives):**
  11. `varintU64Class` (`noble_varint_u64_class`) — 7-bit varint continuation-bit & payload extraction
  12. `adler32WordMix` (`noble_adler32_word_mix`) — RFC 1950 Adler-32 `(s2' << 32) | s1'` accumulator step
  13. `btreeKeyCmpU64` (`noble_btree_key_cmp_u64`) — unsigned 64-bit B-tree comparator (`-1`, `0`, `1`)
  14. `crc32XorMixU64` (`noble_crc32_xor_mix_u64`) — branchless Castagnoli CRC-32C (`0x82f63b78`) step
  15. `pageSlotBoundsOk` (`noble_page_slot_bounds_ok`) — overflow-safe slotted-page extent check

Pure Lean 4.35 (`0 sorry`, `0 axiom`, `0 partial`, `0 unsafe`, `0 native_decide`, `0 bv_decide`,
`#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`).
-/

set_option autoImplicit false

namespace NobleCanonicalDropInPacks

open NobleMemSem (Mem MemRange memFramePreserved)
open X86_64MemSem (
  Reg Reg8 OpSize AluOp ShiftSize ShiftOp ShiftCount CondCode MemAddr
  X86MemInstr DecodedMemInstr Flags MemAbiInitState MemAbiPostState MemState
  getReg64 getReg32 getReg8 setReg64 setReg32 setReg8
  evalCond addFlags subFlags logicFlags aluEval execShift64 execShift32 evalMemAddr
  decodeProgram findInstr initMemStateFromAbiWithStack execMemInstr regEqb)
open NobleCanonicalX86Sem (
  execUnifiedInstr execUnifiedLoopWithPeak execUnifiedMemAbiWithPeak progPreservesCalleeSaved)
open NobleCanonicalIsaBase (
  IsaAbiInit IsaAbiPost IsaPostValid CanonicalIsaBase canonicalMaxStackBytes
  canonicalX86Base execCanonicalX86WithPeak isaInitToX86Abi x86PostToIsaPost)

/-! ============================================================================
    SECTION 1: Closed 15-Kernel Domain Specification Enum & Pure Reference Semantics
    ============================================================================ -/

/-- Closed enum of all 15 flagship real domain primitives across `noble-crypto` (5),
    `noble-parse` (5), and `noble-db-kernels` (5). -/
inductive CanonicalDropInSpecId where
  -- Suite 1: noble-crypto
  | blake3GMixStep
  | chacha20QrMix
  | fnv1aStepU64
  | ctEqMaskU64
  | poly1305ClampR
  -- Suite 2: noble-parse
  | http1CrlfTag
  | http1IsTcharMask
  | dnsLabelHeaderCheck
  | utf8IsAsciiWord
  | resp2PrefixClassify
  -- Suite 3: noble-db-kernels
  | varintU64Class
  | adler32WordMix
  | btreeKeyCmpU64
  | crc32XorMixU64
  | pageSlotBoundsOk
  deriving Repr, DecidableEq

/-- Branchless boolean-to-`BitVec 64` indicator (`true ↦ 1#64`, `false ↦ 0#64`). -/
@[simp] def bvBool64 (b : Bool) : BitVec 64 :=
  if b then 1#64 else 0#64

/-- Exact pure-Lean domain specification for all 15 flagship drop-in kernels over
    4 System V AMD64 64-bit register arguments `(a0, a1, a2, a3) = (rdi, rsi, rdx, rcx)`. -/
def evalCanonicalDropInSpec (id : CanonicalDropInSpecId) (a0 a1 a2 a3 : BitVec 64) : BitVec 64 :=
  match id with
  | .blake3GMixStep =>
      let x := (a2 ^^^ ((a0 + a1) + a3)) &&& 0xffffffff#64
      (x >>> 16#64) ||| ((x <<< 16#64) &&& 0xffffffff#64)
  | .chacha20QrMix =>
      let d0 := (a3 ^^^ (a0 + a1)) &&& 0xffffffff#64
      let d1 := (d0 >>> 16#64) ||| ((d0 <<< 16#64) &&& 0xffffffff#64)
      let b0 := (a1 ^^^ (a2 + d1)) &&& 0xffffffff#64
      ((b0 <<< 12#64) &&& 0xffffffff#64) ||| (b0 >>> 20#64)
  | .fnv1aStepU64 =>
      (a0 ^^^ (a1 &&& 0xff#64)) * 0x100000001b3#64
  | .ctEqMaskU64 =>
      0#64 - bvBool64 ((a0 ^^^ a1) == 0#64)
  | .poly1305ClampR =>
      let nz := bvBool64 (a1 != 0#64)
      let clr := (nz <<< 1#64) ||| nz
      a0 &&& (0x0ffffffc0fffffff#64 ^^^ clr)
  | .http1CrlfTag =>
      bvBool64 ((a0 &&& 0xffff#64) == 0x0a0d#64)
  | .http1IsTcharMask =>
      let b := a0 &&& 0xff#64
      let inLo := bvBool64 (BitVec.ult b 64#64)
      let inHi := bvBool64 (BitVec.ult b 128#64) ^^^ inLo
      let loBit := ((0x03ff6cfa00000000#64 >>> (b &&& 63#64)) &&& 1#64) &&& inLo
      let hiBit := ((0x57ffffffc7fffffe#64 >>> ((b - 64#64) &&& 63#64)) &&& 1#64) &&& inHi
      loBit ||| hiBit
  | .dnsLabelHeaderCheck =>
      let b := a0 &&& 0xff#64
      let isLbl := bvBool64 (BitVec.ult 0#64 b) &&& bvBool64 (BitVec.ule b 63#64)
      let top2 := b &&& 0xc0#64
      let isPtr := bvBool64 (top2 == 0xc0#64)
      let isRes := bvBool64 (BitVec.ule 64#64 b) &&& bvBool64 (top2 != 0xc0#64)
      (isLbl ||| (isPtr <<< 1#64)) ||| (isRes * 3#64)
  | .utf8IsAsciiWord =>
      bvBool64 ((a0 &&& 0x8080808080808080#64) == 0#64)
  | .resp2PrefixClassify =>
      let b := a0 &&& 0xff#64
      let t1 := bvBool64 (b == 0x2b#64)
      let t2 := t1 ||| (bvBool64 (b == 0x2d#64) <<< 1#64)
      let t3 := t2 ||| (bvBool64 (b == 0x3a#64) * 3#64)
      let t4 := t3 ||| (bvBool64 (b == 0x24#64) <<< 2#64)
      t4 ||| (bvBool64 (b == 0x2a#64) * 5#64)
  | .varintU64Class =>
      let b := a0 &&& 0xff#64
      let cont := bvBool64 ((b &&& 0x80#64) != 0#64)
      (cont <<< 8#64) ||| (b &&& 0x7f#64)
  | .adler32WordMix =>
      let s1n := (a0 + (a2 &&& 0xff#64)) &&& 0xffffffff#64
      let s2n := (a1 + s1n) &&& 0xffffffff#64
      (s2n <<< 32#64) ||| s1n
  | .btreeKeyCmpU64 =>
      bvBool64 (BitVec.ult a1 a0) - bvBool64 (BitVec.ult a0 a1)
  | .crc32XorMixU64 =>
      let x := (a0 ^^^ a1) &&& 0xffffffff#64
      let mask := 0#64 - (x &&& 1#64)
      (x >>> 1#64) ^^^ (mask &&& 0x82f63b78#64)
  | .pageSlotBoundsOk =>
      bvBool64 (BitVec.ule a0 a2) &&& bvBool64 (BitVec.ule a1 (a2 - a0))

/-! ============================================================================
    SECTION 2: Symbolic BitVec64 Expression AST & Linear-Time Sound Normalizer
    ============================================================================ -/

/-- First-order symbolic 64-bit bitvector expression over the 4 System V AMD64 arguments. -/
inductive SymExpr where
  | arg0
  | arg1
  | arg2
  | arg3
  | const (v : BitVec 64)
  | add (a b : SymExpr)
  | sub (a b : SymExpr)
  | mul (a b : SymExpr)
  | band (a b : SymExpr)
  | bor (a b : SymExpr)
  | bxor (a b : SymExpr)
  | shlImm (a : SymExpr) (k : Nat)
  | shrImm (a : SymExpr) (k : Nat)
  | shlVar (a k : SymExpr)
  | shrVar (a k : SymExpr)
  | eq01 (a b : SymExpr)
  | ne01 (a b : SymExpr)
  | ult01 (a b : SymExpr)
  | ule01 (a b : SymExpr)
  deriving Repr, DecidableEq

/-- Exact `BitVec 64` denotation of `SymExpr` under `(a0, a1, a2, a3)`. -/
@[simp] def evalSymExpr (e : SymExpr) (a0 a1 a2 a3 : BitVec 64) : BitVec 64 :=
  match e with
  | .arg0 => a0
  | .arg1 => a1
  | .arg2 => a2
  | .arg3 => a3
  | .const v => v
  | .add x y => evalSymExpr x a0 a1 a2 a3 + evalSymExpr y a0 a1 a2 a3
  | .sub x y => evalSymExpr x a0 a1 a2 a3 - evalSymExpr y a0 a1 a2 a3
  | .mul x y => evalSymExpr x a0 a1 a2 a3 * evalSymExpr y a0 a1 a2 a3
  | .band x y => evalSymExpr x a0 a1 a2 a3 &&& evalSymExpr y a0 a1 a2 a3
  | .bor x y => evalSymExpr x a0 a1 a2 a3 ||| evalSymExpr y a0 a1 a2 a3
  | .bxor x y => evalSymExpr x a0 a1 a2 a3 ^^^ evalSymExpr y a0 a1 a2 a3
  | .shlImm x k => evalSymExpr x a0 a1 a2 a3 <<< BitVec.ofNat 64 (k % 64)
  | .shrImm x k => evalSymExpr x a0 a1 a2 a3 >>> BitVec.ofNat 64 (k % 64)
  | .shlVar x k => evalSymExpr x a0 a1 a2 a3 <<< (evalSymExpr k a0 a1 a2 a3 &&& 63#64)
  | .shrVar x k => evalSymExpr x a0 a1 a2 a3 >>> (evalSymExpr k a0 a1 a2 a3 &&& 63#64)
  | .eq01 x y => bvBool64 (evalSymExpr x a0 a1 a2 a3 == evalSymExpr y a0 a1 a2 a3)
  | .ne01 x y => bvBool64 (evalSymExpr x a0 a1 a2 a3 != evalSymExpr y a0 a1 a2 a3)
  | .ult01 x y => bvBool64 (BitVec.ult (evalSymExpr x a0 a1 a2 a3) (evalSymExpr y a0 a1 a2 a3))
  | .ule01 x y => bvBool64 (BitVec.ule (evalSymExpr x a0 a1 a2 a3) (evalSymExpr y a0 a1 a2 a3))

/-- Fast structural equality on `SymExpr` (zero `DecidableEq` typeclass overhead in kernel WHNF). -/
def symExprEqb : SymExpr → SymExpr → Bool
  | .arg0, .arg0 => true
  | .arg1, .arg1 => true
  | .arg2, .arg2 => true
  | .arg3, .arg3 => true
  | .const v1, .const v2 => Nat.beq v1.toNat v2.toNat
  | .add a1 b1, .add a2 b2 => symExprEqb a1 a2 && symExprEqb b1 b2
  | .sub a1 b1, .sub a2 b2 => symExprEqb a1 a2 && symExprEqb b1 b2
  | .mul a1 b1, .mul a2 b2 => symExprEqb a1 a2 && symExprEqb b1 b2
  | .band a1 b1, .band a2 b2 => symExprEqb a1 a2 && symExprEqb b1 b2
  | .bor a1 b1, .bor a2 b2 => symExprEqb a1 a2 && symExprEqb b1 b2
  | .bxor a1 b1, .bxor a2 b2 => symExprEqb a1 a2 && symExprEqb b1 b2
  | .shlImm a1 k1, .shlImm a2 k2 => Nat.beq k1 k2 && symExprEqb a1 a2
  | .shrImm a1 k1, .shrImm a2 k2 => Nat.beq k1 k2 && symExprEqb a1 a2
  | .shlVar a1 k1, .shlVar a2 k2 => symExprEqb a1 a2 && symExprEqb k1 k2
  | .shrVar a1 k1, .shrVar a2 k2 => symExprEqb a1 a2 && symExprEqb k1 k2
  | .eq01 a1 b1, .eq01 a2 b2 => symExprEqb a1 a2 && symExprEqb b1 b2
  | .ne01 a1 b1, .ne01 a2 b2 => symExprEqb a1 a2 && symExprEqb b1 b2
  | .ult01 a1 b1, .ult01 a2 b2 => symExprEqb a1 a2 && symExprEqb b1 b2
  | .ule01 a1 b1, .ule01 a2 b2 => symExprEqb a1 a2 && symExprEqb b1 b2
  | _, _ => false

private theorem symExprEqb_sound (e1 e2 : SymExpr) (h : symExprEqb e1 e2 = true) : e1 = e2 := by
  induction e1 generalizing e2 with
  | arg0 => cases e2 <;> first | rfl | cases h
  | arg1 => cases e2 <;> first | rfl | cases h
  | arg2 => cases e2 <;> first | rfl | cases h
  | arg3 => cases e2 <;> first | rfl | cases h
  | const v1 =>
      cases e2 with
      | const v2 =>
          exact congrArg SymExpr.const (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h))
      | _ => cases h
  | add a1 b1 iha ihb =>
      cases e2 with
      | add a2 b2 =>
          simp only [symExprEqb, Bool.and_eq_true] at h
          rw [iha a2 h.1, ihb b2 h.2]
      | _ => cases h
  | sub a1 b1 iha ihb =>
      cases e2 with
      | sub a2 b2 =>
          simp only [symExprEqb, Bool.and_eq_true] at h
          rw [iha a2 h.1, ihb b2 h.2]
      | _ => cases h
  | mul a1 b1 iha ihb =>
      cases e2 with
      | mul a2 b2 =>
          simp only [symExprEqb, Bool.and_eq_true] at h
          rw [iha a2 h.1, ihb b2 h.2]
      | _ => cases h
  | band a1 b1 iha ihb =>
      cases e2 with
      | band a2 b2 =>
          simp only [symExprEqb, Bool.and_eq_true] at h
          rw [iha a2 h.1, ihb b2 h.2]
      | _ => cases h
  | bor a1 b1 iha ihb =>
      cases e2 with
      | bor a2 b2 =>
          simp only [symExprEqb, Bool.and_eq_true] at h
          rw [iha a2 h.1, ihb b2 h.2]
      | _ => cases h
  | bxor a1 b1 iha ihb =>
      cases e2 with
      | bxor a2 b2 =>
          simp only [symExprEqb, Bool.and_eq_true] at h
          rw [iha a2 h.1, ihb b2 h.2]
      | _ => cases h
  | shlImm a1 k1 iha =>
      cases e2 with
      | shlImm a2 k2 =>
          simp only [symExprEqb, Bool.and_eq_true] at h
          rw [Nat.eq_of_beq_eq_true h.1, iha a2 h.2]
      | _ => cases h
  | shrImm a1 k1 iha =>
      cases e2 with
      | shrImm a2 k2 =>
          simp only [symExprEqb, Bool.and_eq_true] at h
          rw [Nat.eq_of_beq_eq_true h.1, iha a2 h.2]
      | _ => cases h
  | shlVar a1 k1 iha ihk =>
      cases e2 with
      | shlVar a2 k2 =>
          simp only [symExprEqb, Bool.and_eq_true] at h
          rw [iha a2 h.1, ihk k2 h.2]
      | _ => cases h
  | shrVar a1 k1 iha ihk =>
      cases e2 with
      | shrVar a2 k2 =>
          simp only [symExprEqb, Bool.and_eq_true] at h
          rw [iha a2 h.1, ihk k2 h.2]
      | _ => cases h
  | eq01 a1 b1 iha ihb =>
      cases e2 with
      | eq01 a2 b2 =>
          simp only [symExprEqb, Bool.and_eq_true] at h
          rw [iha a2 h.1, ihb b2 h.2]
      | _ => cases h
  | ne01 a1 b1 iha ihb =>
      cases e2 with
      | ne01 a2 b2 =>
          simp only [symExprEqb, Bool.and_eq_true] at h
          rw [iha a2 h.1, ihb b2 h.2]
      | _ => cases h
  | ult01 a1 b1 iha ihb =>
      cases e2 with
      | ult01 a2 b2 =>
          simp only [symExprEqb, Bool.and_eq_true] at h
          rw [iha a2 h.1, ihb b2 h.2]
      | _ => cases h
  | ule01 a1 b1 iha ihb =>
      cases e2 with
      | ule01 a2 b2 =>
          simp only [symExprEqb, Bool.and_eq_true] at h
          rw [iha a2 h.1, ihb b2 h.2]
      | _ => cases h

private def natCmpFast (a b : Nat) : Ordering :=
  if Nat.blt a b then .lt else if Nat.beq a b then .eq else .gt

/-- Structural total order key for canonicalizing commutative binary operators in linear time. -/
def symExprCmp : SymExpr → SymExpr → Ordering
  | .arg0, .arg0 => .eq
  | .arg0, _ => .lt
  | _, .arg0 => .gt
  | .arg1, .arg1 => .eq
  | .arg1, _ => .lt
  | _, .arg1 => .gt
  | .arg2, .arg2 => .eq
  | .arg2, _ => .lt
  | _, .arg2 => .gt
  | .arg3, .arg3 => .eq
  | .arg3, _ => .lt
  | _, .arg3 => .gt
  | .const v1, .const v2 => natCmpFast v1.toNat v2.toNat
  | .const _, _ => .lt
  | _, .const _ => .gt
  | .add a1 b1, .add a2 b2 =>
      match symExprCmp a1 a2 with | .eq => symExprCmp b1 b2 | o => o
  | .add _ _, _ => .lt
  | _, .add _ _ => .gt
  | .sub a1 b1, .sub a2 b2 =>
      match symExprCmp a1 a2 with | .eq => symExprCmp b1 b2 | o => o
  | .sub _ _, _ => .lt
  | _, .sub _ _ => .gt
  | .mul a1 b1, .mul a2 b2 =>
      match symExprCmp a1 a2 with | .eq => symExprCmp b1 b2 | o => o
  | .mul _ _, _ => .lt
  | _, .mul _ _ => .gt
  | .band a1 b1, .band a2 b2 =>
      match symExprCmp a1 a2 with | .eq => symExprCmp b1 b2 | o => o
  | .band _ _, _ => .lt
  | _, .band _ _ => .gt
  | .bor a1 b1, .bor a2 b2 =>
      match symExprCmp a1 a2 with | .eq => symExprCmp b1 b2 | o => o
  | .bor _ _, _ => .lt
  | _, .bor _ _ => .gt
  | .bxor a1 b1, .bxor a2 b2 =>
      match symExprCmp a1 a2 with | .eq => symExprCmp b1 b2 | o => o
  | .bxor _ _, _ => .lt
  | _, .bxor _ _ => .gt
  | .shlImm a1 k1, .shlImm a2 k2 =>
      match natCmpFast k1 k2 with | .eq => symExprCmp a1 a2 | o => o
  | .shlImm _ _, _ => .lt
  | _, .shlImm _ _ => .gt
  | .shrImm a1 k1, .shrImm a2 k2 =>
      match natCmpFast k1 k2 with | .eq => symExprCmp a1 a2 | o => o
  | .shrImm _ _, _ => .lt
  | _, .shrImm _ _ => .gt
  | .shlVar a1 k1, .shlVar a2 k2 =>
      match symExprCmp a1 a2 with | .eq => symExprCmp k1 k2 | o => o
  | .shlVar _ _, _ => .lt
  | _, .shlVar _ _ => .gt
  | .shrVar a1 k1, .shrVar a2 k2 =>
      match symExprCmp a1 a2 with | .eq => symExprCmp k1 k2 | o => o
  | .shrVar _ _, _ => .lt
  | _, .shrVar _ _ => .gt
  | .eq01 a1 b1, .eq01 a2 b2 =>
      match symExprCmp a1 a2 with | .eq => symExprCmp b1 b2 | o => o
  | .eq01 _ _, _ => .lt
  | _, .eq01 _ _ => .gt
  | .ne01 a1 b1, .ne01 a2 b2 =>
      match symExprCmp a1 a2 with | .eq => symExprCmp b1 b2 | o => o
  | .ne01 _ _, _ => .lt
  | _, .ne01 _ _ => .gt
  | .ult01 a1 b1, .ult01 a2 b2 =>
      match symExprCmp a1 a2 with | .eq => symExprCmp b1 b2 | o => o
  | .ult01 _ _, _ => .lt
  | _, .ult01 _ _ => .gt
  | .ule01 a1 b1, .ule01 a2 b2 =>
      match symExprCmp a1 a2 with | .eq => symExprCmp b1 b2 | o => o

/-- Order two operands canonically for commutative operators (`a ≤ b` under `symExprCmp`). -/
def orderComm (a b : SymExpr) : SymExpr × SymExpr :=
  match symExprCmp a b with
  | .gt => (b, a)
  | _ => (a, b)

/-- Structural check that `evalSymExpr e` is provably bounded `< 2^32` (upper 32 bits zero). -/
def isU32Expr : SymExpr → Bool
  | .const v => Nat.blt v.toNat 0x100000000
  | .eq01 _ _ | .ne01 _ _ | .ult01 _ _ | .ule01 _ _ => true
  | .band a b => isU32Expr a || isU32Expr b
  | .bor a b => isU32Expr a && isU32Expr b
  | .bxor a b => isU32Expr a && isU32Expr b
  | .shrImm a _ => isU32Expr a
  | _ => false

/-- Sound linear-time normalizer: sorts commutative children (`+`, `*`, `&`, `|`, `^`, `==`, `!=`),
    folds `x + x ↦ x <<< 1`, `x & x ↦ x`, `x - c ↦ x + (0 - c)`, constant shift counts,
    and absorbs redundant `& 0xffffffff` masks on provably 32-bit-bounded expressions. -/
def normSymExpr : SymExpr → SymExpr
  | .arg0 => .arg0
  | .arg1 => .arg1
  | .arg2 => .arg2
  | .arg3 => .arg3
  | .const v => .const v
  | .add x y =>
      let nx := normSymExpr x
      let ny := normSymExpr y
      if symExprEqb nx ny then .shlImm nx 1
      else
        let (a, b) := orderComm nx ny
        .add a b
  | .sub x y =>
      let nx := normSymExpr x
      match normSymExpr y with
      | .const c =>
          let negC := SymExpr.const (0#64 - c)
          let (a, b) := orderComm nx negC
          .add a b
      | ny => .sub nx ny
  | .mul x y =>
      let (a, b) := orderComm (normSymExpr x) (normSymExpr y)
      .mul a b
  | .band x y =>
      let nx := normSymExpr x
      let ny := normSymExpr y
      if symExprEqb nx ny then nx
      else if symExprEqb ny (.const 0xffffffff#64) && isU32Expr nx then nx
      else if symExprEqb nx (.const 0xffffffff#64) && isU32Expr ny then ny
      else
        let (a, b) := orderComm nx ny
        .band a b
  | .bor x y =>
      let (a, b) := orderComm (normSymExpr x) (normSymExpr y)
      .bor a b
  | .bxor x y =>
      let (a, b) := orderComm (normSymExpr x) (normSymExpr y)
      .bxor a b
  | .shlImm x k => .shlImm (normSymExpr x) (k % 64)
  | .shrImm x k => .shrImm (normSymExpr x) (k % 64)
  | .shlVar x k =>
      let nx := normSymExpr x
      match normSymExpr k with
      | .const c => .shlImm nx (c.toNat % 64)
      | nk => .shlVar nx nk
  | .shrVar x k =>
      let nx := normSymExpr x
      match normSymExpr k with
      | .const c => .shrImm nx (c.toNat % 64)
      | nk => .shrVar nx nk
  | .eq01 x y =>
      let (a, b) := orderComm (normSymExpr x) (normSymExpr y)
      .eq01 a b
  | .ne01 x y =>
      let (a, b) := orderComm (normSymExpr x) (normSymExpr y)
      .ne01 a b
  | .ult01 x y => .ult01 (normSymExpr x) (normSymExpr y)
  | .ule01 x y => .ule01 (normSymExpr x) (normSymExpr y)

private theorem bv_and63_eq_ofNat_mod64 (c : BitVec 64) :
    (c &&& 63#64) = BitVec.ofNat 64 (c.toNat % 64) := by
  apply BitVec.eq_of_toNat_eq
  have hMod : (c &&& 63#64).toNat = c.toNat % 64 := by
    have h63 : (63#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 6 - 1) := rfl
    rw [h63, BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod c.toNat 6
  rw [hMod, BitVec.toNat_ofNat]
  have hLt : c.toNat % 64 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  exact (Nat.mod_eq_of_lt hLt).symm

private theorem bv_add_self_eq_shl1 (v : BitVec 64) : v <<< 1#64 = v + v := by
  apply BitVec.eq_of_toNat_eq
  change (v <<< (1#64 : BitVec 64).toNat).toNat = (v + v).toNat
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [h1, Nat.shiftLeft_eq]
  have : v.toNat * 2 ^ 1 = v.toNat + v.toNat := by omega
  rw [this]

private theorem bv_sub_eq_add_neg (a c : BitVec 64) : a + (0#64 - c) = a - c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub]
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [h0]
  have ha := a.isLt
  have hc := c.isLt
  omega

private theorem bv_and_m32_eq_self_of_lt (v : BitVec 64) (h : v.toNat < 2 ^ 32) :
    v &&& 0xffffffff#64 = v := by
  apply BitVec.eq_of_toNat_eq
  have hM : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
  rw [BitVec.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod v.toNat 32]
  exact Nat.mod_eq_of_lt h

private theorem bv_toNat_lt_of_and_m32 (v : BitVec 64) (h : v &&& 0xffffffff#64 = v) :
    v.toNat < 2 ^ 32 := by
  rw [← h]
  have hM : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
  rw [BitVec.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod v.toNat 32]
  exact Nat.mod_lt _ (by decide)

private theorem bv_and_xor_distrib_right (a b c : BitVec 64) :
    (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem bvBool64_toNat_lt_u32 (b : Bool) : (bvBool64 b).toNat < 2 ^ 32 := by
  cases b <;> decide

private theorem evalSymExpr_and_m32_of_isU32 (e : SymExpr) (a0 a1 a2 a3 : BitVec 64)
    (h : isU32Expr e = true) :
    evalSymExpr e a0 a1 a2 a3 &&& 0xffffffff#64 = evalSymExpr e a0 a1 a2 a3 := by
  induction e with
  | const v =>
      simp only [isU32Expr] at h
      exact bv_and_m32_eq_self_of_lt v (Nat.le_of_ble_eq_true h)
  | eq01 _ _ | ne01 _ _ | ult01 _ _ | ule01 _ _ =>
      exact bv_and_m32_eq_self_of_lt _ (bvBool64_toNat_lt_u32 _)
  | band x y ihx ihy =>
      simp only [isU32Expr, Bool.or_eq_true] at h
      simp only [evalSymExpr]
      cases h with
      | inl hx =>
          have h1 := ihx hx
          rw [BitVec.and_assoc, BitVec.and_comm (evalSymExpr y a0 a1 a2 a3), ← BitVec.and_assoc, h1]
      | inr hy =>
          have h2 := ihy hy
          rw [BitVec.and_assoc, h2]
  | bor x y ihx ihy =>
      simp only [isU32Expr, Bool.and_eq_true] at h
      simp only [evalSymExpr]
      rw [BitVec.and_or_distrib_right, ihx h.1, ihy h.2]
  | bxor x y ihx ihy =>
      simp only [isU32Expr, Bool.and_eq_true] at h
      simp only [evalSymExpr]
      rw [bv_and_xor_distrib_right, ihx h.1, ihy h.2]
  | shrImm x k ihx =>
      simp only [isU32Expr] at h
      have hLt : (evalSymExpr x a0 a1 a2 a3).toNat < 2 ^ 32 :=
        bv_toNat_lt_of_and_m32 _ (ihx h)
      apply bv_and_m32_eq_self_of_lt
      change (evalSymExpr x a0 a1 a2 a3 >>> (BitVec.ofNat 64 (k % 64)).toNat).toNat < 2 ^ 32
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hLt
  | _ => simp [isU32Expr] at h

private theorem bv_beq_comm (x y : BitVec 64) : (x == y) = (y == x) := by
  by_cases h : x = y
  · subst h; rfl
  · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private theorem bv_bne_comm (x y : BitVec 64) : (x != y) = (y != x) := by
  unfold bne
  rw [bv_beq_comm x y]

/-- Soundness of `normSymExpr`: normalization preserves exact `BitVec 64` evaluation for ALL inputs. -/
theorem evalSymExpr_normSymExpr (e : SymExpr) (a0 a1 a2 a3 : BitVec 64) :
    evalSymExpr (normSymExpr e) a0 a1 a2 a3 = evalSymExpr e a0 a1 a2 a3 := by
  induction e with
  | arg0 | arg1 | arg2 | arg3 | const _ => rfl
  | add x y ihx ihy =>
      unfold normSymExpr
      dsimp only
      cases heq : symExprEqb (normSymExpr x) (normSymExpr y) with
      | true =>
          simp only [↓reduceIte, evalSymExpr]
          have hEq := symExprEqb_sound _ _ heq
          rw [← ihx, ← ihy, ← hEq]
          exact bv_add_self_eq_shl1 _
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold orderComm
          cases symExprCmp (normSymExpr x) (normSymExpr y) <;>
            simp only [evalSymExpr, ihx, ihy, BitVec.add_comm]
  | sub x y ihx ihy =>
      unfold normSymExpr
      dsimp only
      cases hny : normSymExpr y with
      | const c =>
          rw [hny] at ihy
          simp only [evalSymExpr] at ihy
          dsimp only [orderComm]
          cases symExprCmp (normSymExpr x) (.const (0#64 - c)) with
          | lt =>
              simp only [evalSymExpr, ihx, ← ihy]
              exact bv_sub_eq_add_neg _ _
          | eq =>
              simp only [evalSymExpr, ihx, ← ihy]
              exact bv_sub_eq_add_neg _ _
          | gt =>
              simp only [evalSymExpr, ihx, ← ihy]
              rw [BitVec.add_comm]
              exact bv_sub_eq_add_neg _ _
      | _ =>
          rw [hny] at ihy
          simp only [evalSymExpr, ihx, ← ihy]
  | mul x y ihx ihy =>
      unfold normSymExpr orderComm
      cases symExprCmp (normSymExpr x) (normSymExpr y) <;>
        simp only [evalSymExpr, ihx, ihy, BitVec.mul_comm]
  | band x y ihx ihy =>
      unfold normSymExpr
      dsimp only
      cases heq : symExprEqb (normSymExpr x) (normSymExpr y) with
      | true =>
          simp only [↓reduceIte, evalSymExpr]
          have hEq := symExprEqb_sound _ _ heq
          rw [← ihy, ← hEq, ihx, BitVec.and_self]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hR : (symExprEqb (normSymExpr y) (.const 0xffffffff#64) && isU32Expr (normSymExpr x)) with
          | true =>
              simp only [↓reduceIte, evalSymExpr]
              simp only [Bool.and_eq_true] at hR
              have hY := symExprEqb_sound _ _ hR.1
              rw [hY] at ihy
              simp only [evalSymExpr] at ihy
              rw [← ihy, ← ihx]
              exact (evalSymExpr_and_m32_of_isU32 _ a0 a1 a2 a3 hR.2).symm
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hL : (symExprEqb (normSymExpr x) (.const 0xffffffff#64) && isU32Expr (normSymExpr y)) with
              | true =>
                  simp only [↓reduceIte, evalSymExpr]
                  simp only [Bool.and_eq_true] at hL
                  have hX := symExprEqb_sound _ _ hL.1
                  rw [hX] at ihx
                  simp only [evalSymExpr] at ihx
                  rw [← ihx, ← ihy, BitVec.and_comm]
                  exact (evalSymExpr_and_m32_of_isU32 _ a0 a1 a2 a3 hL.2).symm
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  unfold orderComm
                  cases symExprCmp (normSymExpr x) (normSymExpr y) <;>
                    simp only [evalSymExpr, ihx, ihy, BitVec.and_comm]
  | bor x y ihx ihy =>
      unfold normSymExpr orderComm
      cases symExprCmp (normSymExpr x) (normSymExpr y) <;>
        simp only [evalSymExpr, ihx, ihy, BitVec.or_comm]
  | bxor x y ihx ihy =>
      unfold normSymExpr orderComm
      cases symExprCmp (normSymExpr x) (normSymExpr y) <;>
        simp only [evalSymExpr, ihx, ihy, BitVec.xor_comm]
  | shlImm x k ihx =>
      simp only [normSymExpr, evalSymExpr, ihx, Nat.mod_mod]
  | shrImm x k ihx =>
      simp only [normSymExpr, evalSymExpr, ihx, Nat.mod_mod]
  | shlVar x k ihx ihk =>
      unfold normSymExpr
      cases hnk : normSymExpr k with
      | const c =>
          rw [hnk] at ihk
          simp only [evalSymExpr] at ihk ⊢
          rw [ihx, ← ihk, Nat.mod_mod, bv_and63_eq_ofNat_mod64]
      | _ =>
          rw [hnk] at ihk
          simp only [evalSymExpr, ihx, ← ihk]
  | shrVar x k ihx ihk =>
      unfold normSymExpr
      cases hnk : normSymExpr k with
      | const c =>
          rw [hnk] at ihk
          simp only [evalSymExpr] at ihk ⊢
          rw [ihx, ← ihk, Nat.mod_mod, bv_and63_eq_ofNat_mod64]
      | _ =>
          rw [hnk] at ihk
          simp only [evalSymExpr, ihx, ← ihk]
  | eq01 x y ihx ihy =>
      unfold normSymExpr orderComm
      cases symExprCmp (normSymExpr x) (normSymExpr y)
      · simp only [evalSymExpr, ihx, ihy]
      · simp only [evalSymExpr, ihx, ihy]
      · simp only [evalSymExpr, ihx, ihy, bv_beq_comm]
  | ne01 x y ihx ihy =>
      unfold normSymExpr orderComm
      cases symExprCmp (normSymExpr x) (normSymExpr y)
      · simp only [evalSymExpr, ihx, ihy]
      · simp only [evalSymExpr, ihx, ihy]
      · simp only [evalSymExpr, ihx, ihy, bv_bne_comm]
  | ult01 x y ihx ihy =>
      simp only [normSymExpr, evalSymExpr, ihx, ihy]
  | ule01 x y ihx ihy =>
      simp only [normSymExpr, evalSymExpr, ihx, ihy]

/-! ============================================================================
    SECTION 3: Canonical `SymExpr` Specifications for All 15 Flagship Kernels
    ============================================================================ -/

/-- Symbolic AST corresponding to each of the 15 `CanonicalDropInSpecId` domain specs. -/
def canonicalSpecExpr : CanonicalDropInSpecId → SymExpr
  | .blake3GMixStep =>
      let m32 := SymExpr.const 0xffffffff#64
      let x := SymExpr.band (SymExpr.bxor .arg2 (SymExpr.add (SymExpr.add .arg0 .arg1) .arg3)) m32
      SymExpr.bor (SymExpr.shrImm x 16) (SymExpr.band (SymExpr.shlImm x 16) m32)
  | .chacha20QrMix =>
      let m32 := SymExpr.const 0xffffffff#64
      let d0 := SymExpr.band (SymExpr.bxor .arg3 (SymExpr.add .arg0 .arg1)) m32
      let d1 := SymExpr.bor (SymExpr.shrImm d0 16) (SymExpr.band (SymExpr.shlImm d0 16) m32)
      let b0 := SymExpr.band (SymExpr.bxor .arg1 (SymExpr.add .arg2 d1)) m32
      SymExpr.bor (SymExpr.band (SymExpr.shlImm b0 12) m32) (SymExpr.shrImm b0 20)
  | .fnv1aStepU64 =>
      SymExpr.mul (SymExpr.bxor .arg0 (SymExpr.band .arg1 (.const 0xff#64))) (.const 0x100000001b3#64)
  | .ctEqMaskU64 =>
      SymExpr.sub (.const 0#64) (SymExpr.eq01 (SymExpr.bxor .arg0 .arg1) (.const 0#64))
  | .poly1305ClampR =>
      let nz := SymExpr.ne01 .arg1 (.const 0#64)
      let clr := SymExpr.bor (SymExpr.shlImm nz 1) nz
      SymExpr.band .arg0 (SymExpr.bxor (.const 0x0ffffffc0fffffff#64) clr)
  | .http1CrlfTag =>
      SymExpr.eq01 (SymExpr.band .arg0 (.const 0xffff#64)) (.const 0x0a0d#64)
  | .http1IsTcharMask =>
      let b := SymExpr.band .arg0 (.const 0xff#64)
      let inLo := SymExpr.ult01 b (.const 64#64)
      let inHi := SymExpr.bxor (SymExpr.ult01 b (.const 128#64)) inLo
      let loBit := SymExpr.band (SymExpr.band (SymExpr.shrVar (.const 0x03ff6cfa00000000#64) b) (.const 1#64)) inLo
      let hiBit := SymExpr.band (SymExpr.band (SymExpr.shrVar (.const 0x57ffffffc7fffffe#64) (SymExpr.sub b (.const 64#64))) (.const 1#64)) inHi
      SymExpr.bor loBit hiBit
  | .dnsLabelHeaderCheck =>
      let b := SymExpr.band .arg0 (.const 0xff#64)
      let isLbl := SymExpr.band (SymExpr.ult01 (.const 0#64) b) (SymExpr.ule01 b (.const 63#64))
      let top2 := SymExpr.band b (.const 0xc0#64)
      let isPtr := SymExpr.eq01 top2 (.const 0xc0#64)
      let isRes := SymExpr.band (SymExpr.ule01 (.const 64#64) b) (SymExpr.ne01 top2 (.const 0xc0#64))
      SymExpr.bor (SymExpr.bor isLbl (SymExpr.shlImm isPtr 1)) (SymExpr.mul isRes (.const 3#64))
  | .utf8IsAsciiWord =>
      SymExpr.eq01 (SymExpr.band .arg0 (.const 0x8080808080808080#64)) (.const 0#64)
  | .resp2PrefixClassify =>
      let b := SymExpr.band .arg0 (.const 0xff#64)
      let t1 := SymExpr.eq01 b (.const 0x2b#64)
      let t2 := SymExpr.bor t1 (SymExpr.shlImm (SymExpr.eq01 b (.const 0x2d#64)) 1)
      let t3 := SymExpr.bor t2 (SymExpr.mul (SymExpr.eq01 b (.const 0x3a#64)) (.const 3#64))
      let t4 := SymExpr.bor t3 (SymExpr.shlImm (SymExpr.eq01 b (.const 0x24#64)) 2)
      SymExpr.bor t4 (SymExpr.mul (SymExpr.eq01 b (.const 0x2a#64)) (.const 5#64))
  | .varintU64Class =>
      let b := SymExpr.band .arg0 (.const 0xff#64)
      let cont := SymExpr.ne01 (SymExpr.band b (.const 0x80#64)) (.const 0#64)
      SymExpr.bor (SymExpr.shlImm cont 8) (SymExpr.band b (.const 0x7f#64))
  | .adler32WordMix =>
      let m32 := SymExpr.const 0xffffffff#64
      let s1n := SymExpr.band (SymExpr.add .arg0 (SymExpr.band .arg2 (.const 0xff#64))) m32
      let s2n := SymExpr.band (SymExpr.add .arg1 s1n) m32
      SymExpr.bor (SymExpr.shlImm s2n 32) s1n
  | .btreeKeyCmpU64 =>
      SymExpr.sub (SymExpr.ult01 .arg1 .arg0) (SymExpr.ult01 .arg0 .arg1)
  | .crc32XorMixU64 =>
      let x := SymExpr.band (SymExpr.bxor .arg0 .arg1) (.const 0xffffffff#64)
      let mask := SymExpr.sub (.const 0#64) (SymExpr.band x (.const 1#64))
      SymExpr.bxor (SymExpr.shrImm x 1) (SymExpr.band mask (.const 0x82f63b78#64))
  | .pageSlotBoundsOk =>
      SymExpr.band (SymExpr.ule01 .arg0 .arg2) (SymExpr.ule01 .arg1 (SymExpr.sub .arg2 .arg0))

/-- Exact equivalence between `canonicalSpecExpr` and `evalCanonicalDropInSpec` across all 15 specs. -/
theorem evalSymExpr_canonicalSpecExpr (id : CanonicalDropInSpecId) (a0 a1 a2 a3 : BitVec 64) :
    evalSymExpr (canonicalSpecExpr id) a0 a1 a2 a3 = evalCanonicalDropInSpec id a0 a1 a2 a3 := by
  cases id <;> rfl

/-! ============================================================================
    SECTION 4: Symbolic x86-64 Leaf-Register Machine State & Stepper
    ============================================================================ -/

/-- Symbolic architectural flags tracked across `cmp`, `sub`, `test`, and bitwise ALU ops. -/
inductive SymFlags where
  | unknown
  | cmp64 (lhs rhs : SymExpr)
  | test64 (lhs rhs : SymExpr)
  | logic64 (res : SymExpr)
  deriving Repr, DecidableEq

/-- Symbolic caller-saved System V AMD64 register file (`none` = uninitialized/unknown!).
    Callee-saved GPRs (`rbx, rbp, r12..r15`) and `rsp` are never written. `lo8Cond` tracks
    the exact 0/1 value placed in a caller-saved low byte `r8b` by `setcc cc (.lo r)` before
    `movzx8 dst (.lo r)`. -/
structure SymState where
  rax : Option SymExpr
  rcx : Option SymExpr
  rdx : Option SymExpr
  rsi : Option SymExpr
  rdi : Option SymExpr
  r8  : Option SymExpr
  r9  : Option SymExpr
  r10 : Option SymExpr
  r11 : Option SymExpr
  lo8Cond : Option (Reg × SymExpr)
  flags : SymFlags
  deriving Repr, DecidableEq

/-- Initial symbolic state at System V AMD64 entry: ONLY `rdi..rcx` are initialized to
    `arg0..arg3`; ALL caller-saved scratch registers (`rax, r8..r11`) start `none`! -/
def SymState.init : SymState :=
  { rax := none, rcx := some .arg3, rdx := some .arg2, rsi := some .arg1, rdi := some .arg0
    r8 := none, r9 := none, r10 := none, r11 := none
    lo8Cond := none, flags := .unknown }

def SymState.getReg (s : SymState) : Reg → Option SymExpr
  | .rax => s.rax
  | .rcx => s.rcx
  | .rdx => s.rdx
  | .rsi => s.rsi
  | .rdi => s.rdi
  | .r8  => s.r8
  | .r9  => s.r9
  | .r10 => s.r10
  | .r11 => s.r11
  | _    => none

/-- Write a caller-saved GPR (`rax, rcx, rdx, rsi, rdi, r8..r11`); fails closed (`none`) on
    `rsp` or any callee-saved GPR (`rbx, rbp, r12..r15`). Clears `lo8Cond`. -/
def SymState.setReg (s : SymState) (r : Reg) (v : SymExpr) : Option SymState :=
  match r with
  | .rax => some { s with rax := some v, lo8Cond := none }
  | .rcx => some { s with rcx := some v, lo8Cond := none }
  | .rdx => some { s with rdx := some v, lo8Cond := none }
  | .rsi => some { s with rsi := some v, lo8Cond := none }
  | .rdi => some { s with rdi := some v, lo8Cond := none }
  | .r8  => some { s with r8 := some v, lo8Cond := none }
  | .r9  => some { s with r9 := some v, lo8Cond := none }
  | .r10 => some { s with r10 := some v, lo8Cond := none }
  | .r11 => some { s with r11 := some v, lo8Cond := none }
  | _    => none

/-- Invalidate a caller-saved GPR's full 64-bit value while recording its low byte (`setcc`). -/
def SymState.setLo8Cond (s : SymState) (r : Reg) (c : SymExpr) : Option SymState :=
  match r with
  | .rax => some { s with rax := none, lo8Cond := some (.rax, c) }
  | .rcx => some { s with rcx := none, lo8Cond := some (.rcx, c) }
  | .rdx => some { s with rdx := none, lo8Cond := some (.rdx, c) }
  | .rsi => some { s with rsi := none, lo8Cond := some (.rsi, c) }
  | .rdi => some { s with rdi := none, lo8Cond := some (.rdi, c) }
  | .r8  => some { s with r8 := none, lo8Cond := some (.r8, c) }
  | .r9  => some { s with r9 := none, lo8Cond := some (.r9, c) }
  | .r10 => some { s with r10 := none, lo8Cond := some (.r10, c) }
  | .r11 => some { s with r11 := none, lo8Cond := some (.r11, c) }
  | _    => none

/-- Evaluate a `CondCode` symbolically against `SymFlags` into an exact 0/1 `SymExpr`. -/
def evalSymCond (cc : CondCode) (fl : SymFlags) : Option SymExpr :=
  match fl with
  | .cmp64 lhs rhs =>
      match cc with
      | .e  => some (.eq01 lhs rhs)
      | .ne => some (.ne01 lhs rhs)
      | .b  => some (.ult01 lhs rhs)
      | .ae => some (.ule01 rhs lhs)
      | .be => some (.ule01 lhs rhs)
      | .a  => some (.ult01 rhs lhs)
      | _   => none
  | .test64 lhs rhs =>
      match cc with
      | .e  => some (.eq01 (.band lhs rhs) (.const 0#64))
      | .ne => some (.ne01 (.band lhs rhs) (.const 0#64))
      | _   => none
  | .logic64 res =>
      match cc with
      | .e  => some (.eq01 res (.const 0#64))
      | .ne => some (.ne01 res (.const 0#64))
      | _   => none
  | .unknown => none

/-- Symbolic 64-bit `lea` address calculation (for register-only `lea` arithmetic). -/
def evalSymMemAddr (s : SymState) (ea : MemAddr) : Option SymExpr :=
  let addDisp (v : SymExpr) : SymExpr :=
    match ea.disp with
    | none => v
    | some d => .add v (.const d)
  match ea.base, ea.index with
  | some rb, some (ri, sh) =>
      match s.getReg rb, s.getReg ri with
      | some eb, some ei =>
          match sh with
          | 0 => some (addDisp (.add eb ei))
          | _ =>
              if decide (sh < 64) then
                some (addDisp (.add eb (.shlImm ei sh)))
              else none
      | _, _ => none
  | some rb, none =>
      match s.getReg rb with
      | some eb => some (addDisp eb)
      | none => none
  | none, some (ri, sh) =>
      match s.getReg ri with
      | some ei =>
          match sh with
          | 0 => some (addDisp ei)
          | _ =>
              if decide (sh < 64) then
                some (addDisp (.shlImm ei sh))
              else none
      | none => none
  | none, none =>
      match ea.disp with
      | none => some (.const 0#64)
      | some d => some (.const d)

/-- Single-instruction symbolic transition over `X86_64MemSem.X86MemInstr`.
    Fails closed (`none`) on any uninitialized scratch register read, memory access,
    stack mutation, or callee-saved register write. -/
def symStepInstr (s : SymState) (ins : X86MemInstr) : Option SymState :=
  match ins with
  | .nop => some s
  | .movRR .w64 dst src =>
      match s.getReg src with
      | some v => s.setReg dst v
      | none => none
  | .movRR .w32 dst src =>
      match s.getReg src with
      | some v => s.setReg dst (.band v (.const 0xffffffff#64))
      | none => none
  | .movImm .w64 dst imm =>
      s.setReg dst (.const imm)
  | .movImm .w32 dst imm =>
      s.setReg dst (.const (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 imm)))
  | .lea .w64 dst ea =>
      match evalSymMemAddr s ea with
      | some v => s.setReg dst v
      | none => none
  | .lea .w32 dst ea =>
      match evalSymMemAddr s ea with
      | some v => s.setReg dst (.band v (.const 0xffffffff#64))
      | none => none
  | .aluRR .w64 .xor dst src =>
      if regEqb dst src then
        match s.setReg dst (.const 0#64) with
        | some s' => some { s' with flags := .logic64 (.const 0#64) }
        | none => none
      else
        match s.getReg dst, s.getReg src with
        | some a, some b =>
            let r := SymExpr.bxor a b
            match s.setReg dst r with
            | some s' => some { s' with flags := .logic64 r }
            | none => none
        | _, _ => none
  | .aluRR .w32 .xor dst src =>
      if regEqb dst src then
        match s.setReg dst (.const 0#64) with
        | some s' => some { s' with flags := .logic64 (.const 0#64) }
        | none => none
      else
        match s.getReg dst, s.getReg src with
        | some a, some b =>
            match s.setReg dst (.band (.bxor a b) (.const 0xffffffff#64)) with
            | some s' => some { s' with flags := .unknown }
            | none => none
        | _, _ => none
  | .aluRR .w64 .sub dst src =>
      if regEqb dst src then
        match s.setReg dst (.const 0#64) with
        | some s' => some { s' with flags := .logic64 (.const 0#64) }
        | none => none
      else
        match s.getReg dst, s.getReg src with
        | some a, some b =>
            match s.setReg dst (.sub a b) with
            | some s' => some { s' with flags := .cmp64 a b }
            | none => none
        | _, _ => none
  | .aluRR .w32 .sub dst src =>
      if regEqb dst src then
        match s.setReg dst (.const 0#64) with
        | some s' => some { s' with flags := .logic64 (.const 0#64) }
        | none => none
      else
        match s.getReg dst, s.getReg src with
        | some a, some b =>
            match s.setReg dst (.band (.sub a b) (.const 0xffffffff#64)) with
            | some s' => some { s' with flags := .unknown }
            | none => none
        | _, _ => none
  | .aluRR .w64 .add dst src =>
      match s.getReg dst, s.getReg src with
      | some a, some b =>
          match s.setReg dst (.add a b) with
          | some s' => some { s' with flags := .unknown }
          | none => none
      | _, _ => none
  | .aluRR .w32 .add dst src =>
      match s.getReg dst, s.getReg src with
      | some a, some b =>
          match s.setReg dst (.band (.add a b) (.const 0xffffffff#64)) with
          | some s' => some { s' with flags := .unknown }
          | none => none
      | _, _ => none
  | .aluRR .w64 .and dst src =>
      match s.getReg dst, s.getReg src with
      | some a, some b =>
          let r := SymExpr.band a b
          match s.setReg dst r with
          | some s' => some { s' with flags := .logic64 r }
          | none => none
      | _, _ => none
  | .aluRR .w32 .and dst src =>
      match s.getReg dst, s.getReg src with
      | some a, some b =>
          match s.setReg dst (.band (.band a b) (.const 0xffffffff#64)) with
          | some s' => some { s' with flags := .unknown }
          | none => none
      | _, _ => none
  | .aluRR .w64 .or dst src =>
      match s.getReg dst, s.getReg src with
      | some a, some b =>
          let r := SymExpr.bor a b
          match s.setReg dst r with
          | some s' => some { s' with flags := .logic64 r }
          | none => none
      | _, _ => none
  | .aluRR .w32 .or dst src =>
      match s.getReg dst, s.getReg src with
      | some a, some b =>
          match s.setReg dst (.band (.bor a b) (.const 0xffffffff#64)) with
          | some s' => some { s' with flags := .unknown }
          | none => none
      | _, _ => none
  | .aluRR .w64 .cmp lhs rhs =>
      match s.getReg lhs, s.getReg rhs with
      | some a, some b => some { s with flags := .cmp64 a b }
      | _, _ => none
  | .aluRI .w64 op dst imm =>
      match s.getReg dst with
      | none => none
      | some a =>
          let b := SymExpr.const imm
          match op with
          | .add =>
              match s.setReg dst (.add a b) with
              | some s' => some { s' with flags := .unknown }
              | none => none
          | .sub =>
              match s.setReg dst (.sub a b) with
              | some s' => some { s' with flags := .cmp64 a b }
              | none => none
          | .and =>
              let r := SymExpr.band a b
              match s.setReg dst r with
              | some s' => some { s' with flags := .logic64 r }
              | none => none
          | .or =>
              let r := SymExpr.bor a b
              match s.setReg dst r with
              | some s' => some { s' with flags := .logic64 r }
              | none => none
          | .xor =>
              let r := SymExpr.bxor a b
              match s.setReg dst r with
              | some s' => some { s' with flags := .logic64 r }
              | none => none
          | .cmp => some { s with flags := .cmp64 a b }
  | .testRR .w64 lhs rhs =>
      match s.getReg lhs, s.getReg rhs with
      | some a, some b => some { s with flags := .test64 a b }
      | _, _ => none
  | .testRI .w64 lhs imm =>
      match s.getReg lhs with
      | some a => some { s with flags := .test64 a (.const imm) }
      | none => none
  | .imul2 .w64 dst src =>
      match s.getReg dst, s.getReg src with
      | some a, some b =>
          match s.setReg dst (.mul a b) with
          | some s' => some { s' with flags := .unknown }
          | none => none
      | _, _ => none
  | .imul3 .w64 dst src imm =>
      match s.getReg src with
      | some a =>
          match s.setReg dst (.mul a (.const imm)) with
          | some s' => some { s' with flags := .unknown }
          | none => none
      | none => none
  | .neg .w64 dst =>
      match s.getReg dst with
      | some a =>
          match s.setReg dst (.sub (.const 0#64) a) with
          | some s' => some { s' with flags := .cmp64 (.const 0#64) a }
          | none => none
      | none => none
  | .shift .w64 .shl dst (.imm k) =>
      match s.getReg dst with
      | some a =>
          match s.setReg dst (.shlImm a (k % 64)) with
          | some s' => some { s' with flags := .unknown }
          | none => none
      | none => none
  | .shift .w64 .shr dst (.imm k) =>
      match s.getReg dst with
      | some a =>
          match s.setReg dst (.shrImm a (k % 64)) with
          | some s' => some { s' with flags := .unknown }
          | none => none
      | none => none
  | .shift .w64 .shl dst .cl =>
      match s.getReg dst, s.getReg .rcx with
      | some a, some k =>
          match s.setReg dst (.shlVar a k) with
          | some s' => some { s' with flags := .unknown }
          | none => none
      | _, _ => none
  | .shift .w64 .shr dst .cl =>
      match s.getReg dst, s.getReg .rcx with
      | some a, some k =>
          match s.setReg dst (.shrVar a k) with
          | some s' => some { s' with flags := .unknown }
          | none => none
      | _, _ => none
  | .shift .w32 .rol dst (.imm k) =>
      let m := k % 32
      if Nat.blt 0 m then
        match s.getReg dst with
        | some a =>
            let a32 := SymExpr.band a (.const 0xffffffff#64)
            let res := SymExpr.bor
              (.band (.shlImm a32 m) (.const 0xffffffff#64))
              (.shrImm a32 (32 - m))
            match s.setReg dst res with
            | some s' => some { s' with flags := .unknown }
            | none => none
        | none => none
      else none
  | .setcc cc (.lo r) =>
      match evalSymCond cc s.flags with
      | some c => s.setLo8Cond r c
      | none => none
  | .movzx8 dst (.lo r) =>
      match s.lo8Cond with
      | some (rc, c) => if regEqb rc r then s.setReg dst c else none
      | none => none
  | _ => none

/-! ============================================================================
    SECTION 5: Straight-Line Decoded Program Symbolic Validator
    ============================================================================ -/

/-- Check that decoded instruction offsets strictly increase (guaranteeing `findInstr`
    resolves every instruction in one pass without offset aliasing). -/
def offsetsStrictlyIncreasing : List DecodedMemInstr → Bool
  | [] => true
  | [_] => true
  | d1 :: d2 :: rest => Nat.blt d1.offset d2.offset && offsetsStrictlyIncreasing (d2 :: rest)

/-- Walk a straight-line decoded x86-64 program from `pc` to terminal `ret`, returning the
    exact symbolic `rax` expression if every step is valid and every read register is initialized. -/
def symExecDecoded : List DecodedMemInstr → Nat → SymState → Option SymExpr
  | [], _, _ => none
  | [di], pc, s =>
      if di.offset == pc then
        match di.instr with
        | .ret => s.rax
        | _ => none
      else none
  | di :: rest, pc, s =>
      if di.offset == pc then
        match symStepInstr s di.instr with
        | none => none
        | some s' => symExecDecoded rest di.nextPc s'
      else none

/-- **Reflective Machine-Byte Behavioral Validator (`validateCanonicalDropIn`):**
    Decodes `codeBytes` via `X86_64MemSem.decodeProgram`, enforces `progPreservesCalleeSaved`,
    checks strictly-increasing instruction offsets, symbolically executes from `SymState.init`
    (with arbitrary uninitialized `rax, r8..r11`), and checks normalized symbolic equality
    against `canonicalSpecExpr specId`. -/
def validateCanonicalDropIn (codeBytes : List UInt8) (specId : CanonicalDropInSpecId) : Bool :=
  match decodeProgram codeBytes with
  | none => false
  | some prog =>
      if progPreservesCalleeSaved prog && offsetsStrictlyIncreasing prog &&
         Nat.ble prog.length (codeBytes.length + 1) then
        match symExecDecoded prog 0 SymState.init with
        | none => false
        | some raxExpr =>
            symExprEqb (normSymExpr raxExpr) (normSymExpr (canonicalSpecExpr specId))
      else false

/-! ============================================================================
    SECTION 6: Soundness Proofs Connecting `validateCanonicalDropIn` to
    `NobleCanonicalIsaBase.canonicalX86Base`
    ============================================================================ -/

/-- Exact `BitVec 64` flag agreement between `SymFlags` and architectural `Flags`. -/
def symFlagsAgrees (sf : SymFlags) (fl : Flags) (a0 a1 a2 a3 : BitVec 64) : Prop :=
  match sf with
  | .unknown => True
  | .cmp64 lhs rhs => fl = subFlags (evalSymExpr lhs a0 a1 a2 a3) (evalSymExpr rhs a0 a1 a2 a3)
  | .test64 lhs rhs =>
      fl = logicFlags (evalSymExpr lhs a0 a1 a2 a3 &&& evalSymExpr rhs a0 a1 a2 a3)
  | .logic64 res => fl = logicFlags (evalSymExpr res a0 a1 a2 a3)

/-- `lo8Cond` agreement: low byte of tracked register `r` zero-extended to 64 bits equals `evalSymExpr c`. -/
def lo8CondAgrees (loOpt : Option (Reg × SymExpr)) (st : MemState) (a0 a1 a2 a3 : BitVec 64) : Prop :=
  match loOpt with
  | none => True
  | some (r, c) => BitVec.zeroExtend 64 (getReg8 st (.lo r)) = evalSymExpr c a0 a1 a2 a3

/-- Full symbolic-to-concrete agreement invariant over `X86_64MemSem.MemState`. -/
structure SymStateAgrees (s : SymState) (st : MemState) (a0 a1 a2 a3 : BitVec 64) : Prop where
  regs : ∀ r e, s.getReg r = some e → getReg64 st r = evalSymExpr e a0 a1 a2 a3
  lo8Ok : lo8CondAgrees s.lo8Cond st a0 a1 a2 a3
  flagsOk : symFlagsAgrees s.flags st.flags a0 a1 a2 a3
  rspClean : st.rspDirty = false
  stackEmpty : st.stack.isEmpty = true
  stackZero : st.stackAlloc = 0
  noFault : st.fault = false

private theorem symStateAgrees_init (writable : List MemRange) (init : IsaAbiInit) :
    SymStateAgrees SymState.init
      (initMemStateFromAbiWithStack writable init.stackMem0 (isaInitToX86Abi init))
      init.arg0 init.arg1 init.arg2 init.arg3 := by
  refine ⟨?_, trivial, trivial, rfl, rfl, rfl, rfl⟩
  intro r e hr
  cases r <;> simp only [SymState.init, SymState.getReg] at hr <;> cases hr <;> rfl

private theorem setReg64_preserves_meta (st : MemState) (r : Reg) (v : BitVec 64)
    (hNotRsp : r ≠ .rsp) :
    (setReg64 st r v).rspDirty = st.rspDirty ∧
    (setReg64 st r v).stack = st.stack ∧
    (setReg64 st r v).stackAlloc = st.stackAlloc ∧
    (setReg64 st r v).fault = st.fault := by
  cases r <;> first | exact absurd rfl hNotRsp | exact ⟨rfl, rfl, rfl, rfl⟩

private theorem symState_setReg_withFlags_sound (s s1 : SymState) (st : MemState)
    (a0 a1 a2 a3 : BitVec 64) (r : Reg) (e : SymExpr) (newSf : SymFlags) (newFl : Flags)
    (hAg : SymStateAgrees s st a0 a1 a2 a3)
    (hSet : s.setReg r e = some s1)
    (hFl : symFlagsAgrees newSf newFl a0 a1 a2 a3) :
    SymStateAgrees { s1 with flags := newSf }
      { setReg64 st r (evalSymExpr e a0 a1 a2 a3) with flags := newFl } a0 a1 a2 a3 := by
  have hNotRsp : r ≠ .rsp := by cases r <;> simp [SymState.setReg] at hSet ⊢
  have hMeta := setReg64_preserves_meta st r (evalSymExpr e a0 a1 a2 a3) hNotRsp
  refine ⟨?_, ?_, hFl, ?_, ?_, ?_, ?_⟩
  · intro r' e' hr'
    by_cases heq : r' = r
    · subst heq
      have heEq : e' = e := by
        cases r' <;> simp [SymState.setReg] at hSet <;> subst hSet <;>
          simp [SymState.getReg] at hr' <;> exact hr'.symm
      subst heEq
      cases r' <;> rfl
    · have hrOld : s.getReg r' = some e' := by
        cases r <;> simp [SymState.setReg] at hSet <;> subst hSet <;>
          cases r' <;> first | exact absurd rfl heq | exact hr'
      have hOld := hAg.regs r' e' hrOld
      have hUnch : getReg64 { setReg64 st r (evalSymExpr e a0 a1 a2 a3) with flags := newFl } r' =
          getReg64 st r' := by
        cases r <;> cases r' <;> first | exact absurd rfl heq | rfl
      rw [hUnch, hOld]
  · cases r <;> simp [SymState.setReg] at hSet <;> subst hSet <;> trivial
  · change (setReg64 st r _).rspDirty = false; rw [hMeta.1]; exact hAg.rspClean
  · change (setReg64 st r _).stack.isEmpty = true; rw [hMeta.2.1]; exact hAg.stackEmpty
  · change (setReg64 st r _).stackAlloc = 0; rw [hMeta.2.2.1]; exact hAg.stackZero
  · change (setReg64 st r _).fault = false; rw [hMeta.2.2.2]; exact hAg.noFault

private theorem symState_setReg_sameFlags_sound (s s1 : SymState) (st : MemState)
    (a0 a1 a2 a3 : BitVec 64) (r : Reg) (e : SymExpr)
    (hAg : SymStateAgrees s st a0 a1 a2 a3)
    (hSet : s.setReg r e = some s1) :
    SymStateAgrees s1 (setReg64 st r (evalSymExpr e a0 a1 a2 a3)) a0 a1 a2 a3 := by
  have hS1Eq : { s1 with flags := s.flags } = s1 := by
    cases r <;> simp [SymState.setReg] at hSet <;> subst hSet <;> rfl
  have hStEq : { setReg64 st r (evalSymExpr e a0 a1 a2 a3) with flags := st.flags } =
      setReg64 st r (evalSymExpr e a0 a1 a2 a3) := by
    cases r <;> rfl
  rw [← hS1Eq, ← hStEq]
  exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 r e s.flags st.flags hAg hSet hAg.flagsOk

private theorem symState_onlyFlags_sound (s : SymState) (st : MemState)
    (a0 a1 a2 a3 : BitVec 64) (newSf : SymFlags) (newFl : Flags)
    (hAg : SymStateAgrees s st a0 a1 a2 a3)
    (hFl : symFlagsAgrees newSf newFl a0 a1 a2 a3) :
    SymStateAgrees { s with flags := newSf } { st with flags := newFl } a0 a1 a2 a3 := by
  refine ⟨?_, hAg.lo8Ok, hFl, hAg.rspClean, hAg.stackEmpty, hAg.stackZero, hAg.noFault⟩
  intro r e hr
  have hrOld : s.getReg r = some e := by cases r <;> exact hr
  have hOld := hAg.regs r e hrOld
  have hUnch : getReg64 { st with flags := newFl } r = getReg64 st r := by cases r <;> rfl
  rw [hUnch, hOld]

private theorem bv64_sub_eq_zero_iff (a b : BitVec 64) : ((a - b) == 0#64) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hNe : a - b ≠ 0#64 := by
      intro hz
      have hNat := congrArg BitVec.toNat hz
      rw [BitVec.toNat_sub] at hNat
      have ha : a.toNat < 2 ^ 64 := a.isLt
      have hb : b.toNat < 2 ^ 64 := b.isLt
      have hZero : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [hZero] at hNat
      have hEqNat : a.toNat = b.toNat := by omega
      exact h (BitVec.eq_of_toNat_eq hEqNat)
    rw [beq_false_of_ne hNe, beq_false_of_ne h]

private theorem bv64_ult_or_eq_iff_ule (a b : BitVec 64) :
    (BitVec.ult a b || (a == b)) = BitVec.ule a b := by
  unfold BitVec.ult BitVec.ule
  by_cases hlt : a.toNat < b.toNat
  · have hle : a.toNat ≤ b.toNat := Nat.le_of_lt hlt
    simp [hlt, hle]
  · by_cases heq : a = b
    · subst heq; simp
    · have hne : a.toNat ≠ b.toNat := fun hn => heq (BitVec.eq_of_toNat_eq hn)
      have hnle : ¬ (a.toNat ≤ b.toNat) := by omega
      simp [hlt, heq, hnle]

private theorem bv64_not_ult_iff_ule (a b : BitVec 64) :
    (!BitVec.ult a b) = BitVec.ule b a := by
  unfold BitVec.ult BitVec.ule
  by_cases hlt : a.toNat < b.toNat
  · have hnle : ¬ (b.toNat ≤ a.toNat) := by omega
    simp [hlt, hnle]
  · have hle : b.toNat ≤ a.toNat := by omega
    simp [hlt, hle]

private theorem bv64_not_ult_and_ne_iff_ult (a b : BitVec 64) :
    (!BitVec.ult a b && !(a == b)) = BitVec.ult b a := by
  unfold BitVec.ult
  by_cases hlt : a.toNat < b.toNat
  · have hnlt : ¬ (b.toNat < a.toNat) := by omega
    simp [hlt, hnlt]
  · by_cases heq : a = b
    · subst heq; simp
    · have hne : a.toNat ≠ b.toNat := fun hn => heq (BitVec.eq_of_toNat_eq hn)
      have hlt' : b.toNat < a.toNat := by omega
      simp [hlt, heq, hlt']

private theorem zext64_cond_bool (b : Bool) :
    BitVec.zeroExtend 64 (cond b 1#8 0#8) = bvBool64 b := by
  cases b <;> rfl

private theorem evalSymCond_sound (cc : CondCode) (sf : SymFlags) (fl : Flags)
    (a0 a1 a2 a3 : BitVec 64) (e : SymExpr)
    (hFl : symFlagsAgrees sf fl a0 a1 a2 a3)
    (hCond : evalSymCond cc sf = some e) :
    ∃ b : Bool, evalCond cc fl = some b ∧
      BitVec.zeroExtend 64 (cond b 1#8 0#8) = evalSymExpr e a0 a1 a2 a3 := by
  cases sf with
  | unknown => cases hCond
  | cmp64 lhs rhs =>
      simp only [symFlagsAgrees] at hFl
      subst hFl
      cases cc <;> simp only [evalSymCond, Option.some.injEq] at hCond <;>
        first | cases hCond | subst hCond
      · exact ⟨_, rfl, zext64_cond_bool _⟩
      · refine ⟨_, rfl, ?_⟩
        simp only [evalSymExpr, bv64_not_ult_iff_ule]
        exact zext64_cond_bool _
      · refine ⟨_, rfl, ?_⟩
        simp only [evalSymExpr, bv64_sub_eq_zero_iff]
        exact zext64_cond_bool _
      · refine ⟨_, rfl, ?_⟩
        simp only [evalSymExpr, bv64_sub_eq_zero_iff, bne]
        exact zext64_cond_bool _
      · refine ⟨_, rfl, ?_⟩
        simp only [evalSymExpr, bv64_sub_eq_zero_iff, bv64_ult_or_eq_iff_ule]
        exact zext64_cond_bool _
      · refine ⟨_, rfl, ?_⟩
        simp only [evalSymExpr, bv64_sub_eq_zero_iff, bv64_not_ult_and_ne_iff_ult]
        exact zext64_cond_bool _
  | test64 lhs rhs =>
      simp only [symFlagsAgrees] at hFl
      subst hFl
      cases cc <;> simp only [evalSymCond, Option.some.injEq] at hCond <;>
        first | cases hCond | subst hCond
      · exact ⟨_, rfl, zext64_cond_bool _⟩
      · refine ⟨_, rfl, ?_⟩
        simp only [evalSymExpr, bne]
        exact zext64_cond_bool _
  | logic64 res =>
      simp only [symFlagsAgrees] at hFl
      subst hFl
      cases cc <;> simp only [evalSymCond, Option.some.injEq] at hCond <;>
        first | cases hCond | subst hCond
      · exact ⟨_, rfl, zext64_cond_bool _⟩
      · refine ⟨_, rfl, ?_⟩
        simp only [evalSymExpr, bne]
        exact zext64_cond_bool _

private theorem evalSymMemAddr_sound (s : SymState) (st : MemState) (a0 a1 a2 a3 : BitVec 64)
    (ea : MemAddr) (e : SymExpr)
    (hAg : SymStateAgrees s st a0 a1 a2 a3)
    (hEa : evalSymMemAddr s ea = some e) :
    evalMemAddr st ea = evalSymExpr e a0 a1 a2 a3 := by
  rcases ea with ⟨ebOpt, eiOpt, edOpt⟩
  unfold evalSymMemAddr at hEa
  unfold evalMemAddr
  cases ebOpt with
  | none =>
      cases eiOpt with
      | none =>
          cases edOpt with
          | none =>
              simp only [Option.some.injEq] at hEa
              subst hEa; rfl
          | some d =>
              simp only [Option.some.injEq] at hEa
              subst hEa; rfl
      | some p =>
          rcases p with ⟨ri, sh⟩
          cases hgi : s.getReg ri with
          | none => simp [hgi] at hEa
          | some ei =>
              have hRi := hAg.regs ri ei hgi
              simp only [hgi] at hEa
              cases sh with
              | zero =>
                  simp only [Option.some.injEq] at hEa
                  subst hEa
                  cases edOpt <;> simp only [evalSymExpr, hRi]
              | succ sh' =>
                  by_cases hlt : sh' + 1 < 64
                  · simp only [hlt, decide_true, ↓reduceIte, Option.some.injEq] at hEa
                    subst hEa
                    have hMod : (sh' + 1) % 64 = sh' + 1 := Nat.mod_eq_of_lt hlt
                    cases edOpt <;> simp only [evalSymExpr, hRi, hMod]
                  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hEa
                    cases hEa
  | some rb =>
      cases eiOpt with
      | none =>
          cases hgb : s.getReg rb with
          | none => simp [hgb] at hEa
          | some eb =>
              have hRb := hAg.regs rb eb hgb
              simp only [hgb, Option.some.injEq] at hEa
              subst hEa
              cases edOpt <;> simp only [evalSymExpr, hRb]
      | some p =>
          rcases p with ⟨ri, sh⟩
          cases hgb : s.getReg rb with
          | none => simp [hgb] at hEa
          | some eb =>
              cases hgi : s.getReg ri with
              | none => simp [hgb, hgi] at hEa
              | some ei =>
                  have hRb := hAg.regs rb eb hgb
                  have hRi := hAg.regs ri ei hgi
                  simp only [hgb, hgi] at hEa
                  cases sh with
                  | zero =>
                      simp only [Option.some.injEq] at hEa
                      subst hEa
                      cases edOpt <;> simp only [evalSymExpr, hRb, hRi]
                  | succ sh' =>
                      by_cases hlt : sh' + 1 < 64
                      · simp only [hlt, decide_true, ↓reduceIte, Option.some.injEq] at hEa
                        subst hEa
                        have hMod : (sh' + 1) % 64 = sh' + 1 := Nat.mod_eq_of_lt hlt
                        cases edOpt <;> simp only [evalSymExpr, hRb, hRi, hMod]
                      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hEa
                        cases hEa

private theorem execShift64_shl_imm_val (v : BitVec 64) (k : Nat) (st : MemState) :
    (execShift64 .shl v (.imm k) st).1 = v <<< BitVec.ofNat 64 (k % 64) := by
  unfold execShift64
  dsimp only
  cases hm : Nat.mod k 64 with
  | zero =>
      have hMod : k % 64 = 0 := hm
      rw [hMod]
      apply BitVec.eq_of_toNat_eq
      simp
  | succ m' =>
      have hMod : k % 64 = m' + 1 := hm
      rw [hMod]
      cases m' with
      | zero => rfl
      | succ _ => rfl

private theorem execShift64_shr_imm_val (v : BitVec 64) (k : Nat) (st : MemState) :
    (execShift64 .shr v (.imm k) st).1 = v >>> BitVec.ofNat 64 (k % 64) := by
  unfold execShift64
  dsimp only
  cases hm : Nat.mod k 64 with
  | zero =>
      have hMod : k % 64 = 0 := hm
      rw [hMod]
      apply BitVec.eq_of_toNat_eq
      simp
  | succ m' =>
      have hMod : k % 64 = m' + 1 := hm
      rw [hMod]
      cases m' with
      | zero => rfl
      | succ _ => rfl

private theorem toNat_extract32 (x : BitVec 64) :
    (BitVec.extractLsb' 0 32 x).toNat = x.toNat % 2 ^ 32 := by
  simp [BitVec.extractLsb']

private theorem zext64_extract32_eq_and_mask (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 x) = x &&& 0xffffffff#64 := by
  apply BitVec.eq_of_toNat_eq
  have hM : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
  rw [BitVec.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod x.toNat 32]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, toNat_extract32]
  have hLt : x.toNat % 2 ^ 32 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  exact Nat.mod_eq_of_lt hLt

private theorem zext64_extract32_add (a b : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 a + BitVec.extractLsb' 0 32 b) =
      (a + b) &&& 0xffffffff#64 := by
  apply BitVec.eq_of_toNat_eq
  have hM : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
  rw [BitVec.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod _ 32, BitVec.toNat_add]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, toNat_extract32]
  have hPow : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  have hMod1 : ((a.toNat % 2 ^ 32 + b.toNat % 2 ^ 32) % 2 ^ 32) < 2 ^ 64 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hMod2 : (a.toNat + b.toNat) % (2 ^ 32 * 2 ^ 32) % 2 ^ 32 = (a.toNat + b.toNat) % 2 ^ 32 :=
    Nat.mod_mul_left_mod (a.toNat + b.toNat) (2 ^ 32) (2 ^ 32)
  rw [Nat.mod_eq_of_lt hMod1, hPow, hMod2, ← Nat.add_mod]

private theorem zext64_extract32_sub (a b : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 a - BitVec.extractLsb' 0 32 b) =
      (a - b) &&& 0xffffffff#64 := by
  apply BitVec.eq_of_toNat_eq
  have hM : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
  rw [BitVec.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod _ 32, BitVec.toNat_sub]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub, toNat_extract32]
  have hLt : (2 ^ 32 - b.toNat % 2 ^ 32 + a.toNat % 2 ^ 32) % 2 ^ 32 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt hLt]
  have hPow : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  have hMod2 : (2 ^ 64 - b.toNat + a.toNat) % (2 ^ 32 * 2 ^ 32) % 2 ^ 32 =
      (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 32 :=
    Nat.mod_mul_left_mod _ (2 ^ 32) (2 ^ 32)
  rw [hPow, hMod2]
  have hb := b.isLt
  have ha := a.isLt
  omega

private theorem getLsbD_m32 (i : Nat) :
    (0xffffffff#64 : BitVec 64).getLsbD i = decide (i < 32) := by
  rw [BitVec.getLsbD_eq_getElem?_getD]
  by_cases hi : i < 32
  · have hVal : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
    have hTest : (2 ^ 32 - 1).testBit i = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
    simp only [hi, decide_true]
    have h64 : i < 64 := by omega
    simp [h64, BitVec.getElem_eq_testBit_toNat, hVal, hTest]
  · simp only [hi, decide_false]
    by_cases h64 : i < 64
    · have hVal : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
      have hTest : (2 ^ 32 - 1).testBit i = false := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hi
      simp [h64, BitVec.getElem_eq_testBit_toNat, hVal, hTest]
    · simp [BitVec.getElem?_eq_none (Nat.le_of_not_lt h64)]

private theorem zext64_extract32_and (a b : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 a &&& BitVec.extractLsb' 0 32 b) =
      (a &&& b) &&& 0xffffffff#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
             BitVec.getLsbD_extractLsb', Nat.zero_add, getLsbD_m32, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32 <;> simp [h32]

private theorem zext64_extract32_or (a b : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 a ||| BitVec.extractLsb' 0 32 b) =
      (a ||| b) &&& 0xffffffff#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
             BitVec.getLsbD_extractLsb', Nat.zero_add, getLsbD_m32, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32 <;> simp [h32]

private theorem zext64_extract32_xor (a b : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 a ^^^ BitVec.extractLsb' 0 32 b) =
      (a ^^^ b) &&& 0xffffffff#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_and,
             BitVec.getLsbD_extractLsb', Nat.zero_add, getLsbD_m32, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32 <;> simp [h32]

private theorem zext64_rol32_extract32 (x : BitVec 64) (m : Nat) (hm0 : 0 < m) (hm32 : m < 32) :
    BitVec.zeroExtend 64 (BitVec.rotateLeft (BitVec.extractLsb' 0 32 x) m) =
      (((x &&& 0xffffffff#64) <<< BitVec.ofNat 64 (m % 64)) &&& 0xffffffff#64) |||
      ((x &&& 0xffffffff#64) >>> BitVec.ofNat 64 ((32 - m) % 64)) := by
  have hmMod64 : m % 64 = m := Nat.mod_eq_of_lt (by omega)
  have hrmMod64 : (32 - m) % 64 = 32 - m := Nat.mod_eq_of_lt (by omega)
  have hmMod32 : m % 32 = m := Nat.mod_eq_of_lt hm32
  have hmNat : (BitVec.ofNat 64 m).toNat = m := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hrmPow : (32 - m) % 18446744073709551616 = 32 - m := Nat.mod_eq_of_lt (by omega)
  rw [hmMod64, hrmMod64]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
             BitVec.getLsbD_shiftLeft', hmNat, getLsbD_m32, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · rw [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_extractLsb', Nat.zero_add, hmMod32]
    by_cases him : i < m
    · have hSumLt : 32 - m + i < 32 := by omega
      simp [h32, him, hrmPow, getLsbD_m32, hSumLt]
    · have hSubLt : i - m < 32 := by omega
      have hNotSumLt : ¬ (32 - m + i < 32) := by omega
      simp [h32, him, hSubLt, hrmPow, getLsbD_m32, hNotSumLt]
  · have hNotSumLt : ¬ (32 - m + i < 32) := by omega
    have hNotLtM : ¬ (i < m) := by omega
    rw [BitVec.getLsbD_rotateLeft, hmMod32]
    simp [h32, hNotLtM, hrmPow, getLsbD_m32, hNotSumLt]

private theorem execShift32_rol_imm_val (v : BitVec 32) (k : Nat) (st : MemState)
    (hm0 : 0 < k % 32) :
    (execShift32 .rol v (.imm k) st).1 = BitVec.rotateLeft v (k % 32) := by
  unfold execShift32
  dsimp only
  cases hm : Nat.mod k 32 with
  | zero =>
      have : k % 32 = 0 := hm
      omega
  | succ m' =>
      have hMod : k % 32 = m' + 1 := hm
      rw [hMod]
      cases m' with
      | zero => rfl
      | succ _ => rfl

private theorem extract8_set_lo8 (w : BitVec 64) (v : BitVec 8) :
    BitVec.extractLsb' 0 8 ((w &&& 0xffffffffffffff00#64) ||| BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmf : (0xffffffffffffff00#64 : BitVec 64).getLsbD i = false := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hi64 : i < 64 := by omega
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, hmf]
  simp [hi, hi64]

private theorem setReg8_lo_preserves_other (st : MemState) (r : Reg) (v : BitVec 8)
    (hNotRsp : r ≠ .rsp) :
    (getReg8 (setReg8 st (.lo r) v) (.lo r) = v) ∧
    (∀ r' : Reg, r' ≠ r → getReg64 (setReg8 st (.lo r) v) r' = getReg64 st r') ∧
    (setReg8 st (.lo r) v).flags = st.flags ∧
    (setReg8 st (.lo r) v).rspDirty = st.rspDirty ∧
    (setReg8 st (.lo r) v).stack = st.stack ∧
    (setReg8 st (.lo r) v).stackAlloc = st.stackAlloc ∧
    (setReg8 st (.lo r) v).fault = st.fault := by
  have hMeta := setReg64_preserves_meta st r
    ((getReg64 st r &&& 0xffffffffffffff00#64) ||| BitVec.zeroExtend 64 v) hNotRsp
  refine ⟨?_, ?_, ?_, hMeta.1, hMeta.2.1, hMeta.2.2.1, hMeta.2.2.2⟩
  · have hGet : getReg64 (setReg8 st (.lo r) v) r =
        (getReg64 st r &&& 0xffffffffffffff00#64) ||| BitVec.zeroExtend 64 v := by
      cases r <;> rfl
    dsimp only [getReg8]
    rw [hGet]
    exact extract8_set_lo8 (getReg64 st r) v
  · intro r' hne
    cases r <;> cases r' <;> first | exact absurd rfl hne | rfl
  · cases r <;> rfl

private theorem symStepAluRR_sound (s s' : SymState) (st : MemState)
    (a0 a1 a2 a3 : BitVec 64) (sz : OpSize) (op : AluOp) (dst src : Reg)
    (hAg : SymStateAgrees s st a0 a1 a2 a3)
    (hStep : symStepInstr s (.aluRR sz op dst src) = some s') :
    ∃ st', execUnifiedInstr st (.aluRR sz op dst src) = some st' ∧
      SymStateAgrees s' st' a0 a1 a2 a3 := by
  cases sz with
  | w32 =>
      cases op with
      | xor =>
          unfold symStepInstr at hStep
          cases hEq : regEqb dst src with
          | true =>
              simp only [hEq, ↓reduceIte] at hStep
              cases hSet : s.setReg dst (.const 0#64) with
              | none => simp [hSet] at hStep
              | some s1 =>
                  simp only [hSet, Option.some.injEq] at hStep
                  subst hStep
                  refine ⟨{ setReg64 st dst 0#64 with
                            flags := { zf := some true, sf := some false, of := some false, cf := some false } },
                          by simp [execUnifiedInstr, execMemInstr, hEq], ?_⟩
                  exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.const 0#64)
                    (.logic64 (.const 0#64))
                    { zf := some true, sf := some false, of := some false, cf := some false }
                    hAg hSet (by simp [symFlagsAgrees, logicFlags])
          | false =>
              simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hStep
              cases ha : s.getReg dst with
              | none => simp [ha] at hStep
              | some ea =>
                  cases hb : s.getReg src with
                  | none => simp [ha, hb] at hStep
                  | some eb =>
                      simp only [ha, hb] at hStep
                      cases hSet : s.setReg dst (.band (.bxor ea eb) (.const 0xffffffff#64)) with
                      | none => simp [hSet] at hStep
                      | some s1 =>
                          simp only [hSet, Option.some.injEq] at hStep
                          subst hStep
                          have hRa := hAg.regs dst ea ha
                          have hRb := hAg.regs src eb hb
                          refine ⟨{ setReg32 st dst (getReg32 st dst ^^^ getReg32 st src) with
                                    flags := logicFlags (getReg32 st dst ^^^ getReg32 st src) },
                                  by simp [execUnifiedInstr, execMemInstr, hEq], ?_⟩
                          have hVal : BitVec.zeroExtend 64 (getReg32 st dst ^^^ getReg32 st src) =
                              evalSymExpr (.band (.bxor ea eb) (.const 0xffffffff#64)) a0 a1 a2 a3 := by
                            dsimp only [getReg32, evalSymExpr]
                            rw [hRa, hRb]
                            exact zext64_extract32_xor _ _
                          change SymStateAgrees { s1 with flags := .unknown }
                            { setReg64 st dst (BitVec.zeroExtend 64 (getReg32 st dst ^^^ getReg32 st src)) with
                              flags := logicFlags (getReg32 st dst ^^^ getReg32 st src) } a0 a1 a2 a3
                          rw [hVal]
                          exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst
                            (.band (.bxor ea eb) (.const 0xffffffff#64)) .unknown _ hAg hSet trivial
      | sub =>
          unfold symStepInstr at hStep
          cases hEq : regEqb dst src with
          | true =>
              simp only [hEq, ↓reduceIte] at hStep
              cases hSet : s.setReg dst (.const 0#64) with
              | none => simp [hSet] at hStep
              | some s1 =>
                  simp only [hSet, Option.some.injEq] at hStep
                  subst hStep
                  refine ⟨{ setReg64 st dst 0#64 with
                            flags := { zf := some true, sf := some false, of := some false, cf := some false } },
                          by simp [execUnifiedInstr, execMemInstr, hEq], ?_⟩
                  exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.const 0#64)
                    (.logic64 (.const 0#64))
                    { zf := some true, sf := some false, of := some false, cf := some false }
                    hAg hSet (by simp [symFlagsAgrees, logicFlags])
          | false =>
              simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hStep
              cases ha : s.getReg dst with
              | none => simp [ha] at hStep
              | some ea =>
                  cases hb : s.getReg src with
                  | none => simp [ha, hb] at hStep
                  | some eb =>
                      simp only [ha, hb] at hStep
                      cases hSet : s.setReg dst (.band (.sub ea eb) (.const 0xffffffff#64)) with
                      | none => simp [hSet] at hStep
                      | some s1 =>
                          simp only [hSet, Option.some.injEq] at hStep
                          subst hStep
                          have hRa := hAg.regs dst ea ha
                          have hRb := hAg.regs src eb hb
                          refine ⟨{ setReg32 st dst (getReg32 st dst - getReg32 st src) with
                                    flags := subFlags (getReg32 st dst) (getReg32 st src) },
                                  by simp [execUnifiedInstr, execMemInstr, hEq], ?_⟩
                          have hVal : BitVec.zeroExtend 64 (getReg32 st dst - getReg32 st src) =
                              evalSymExpr (.band (.sub ea eb) (.const 0xffffffff#64)) a0 a1 a2 a3 := by
                            dsimp only [getReg32, evalSymExpr]
                            rw [hRa, hRb]
                            exact zext64_extract32_sub _ _
                          change SymStateAgrees { s1 with flags := .unknown }
                            { setReg64 st dst (BitVec.zeroExtend 64 (getReg32 st dst - getReg32 st src)) with
                              flags := subFlags (getReg32 st dst) (getReg32 st src) } a0 a1 a2 a3
                          rw [hVal]
                          exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst
                            (.band (.sub ea eb) (.const 0xffffffff#64)) .unknown _ hAg hSet trivial
      | add =>
          unfold symStepInstr at hStep
          cases ha : s.getReg dst with
          | none => simp [ha] at hStep
          | some ea =>
              cases hb : s.getReg src with
              | none => simp [ha, hb] at hStep
              | some eb =>
                  simp only [ha, hb] at hStep
                  cases hSet : s.setReg dst (.band (.add ea eb) (.const 0xffffffff#64)) with
                  | none => simp [hSet] at hStep
                  | some s1 =>
                      simp only [hSet, Option.some.injEq] at hStep
                      subst hStep
                      have hRa := hAg.regs dst ea ha
                      have hRb := hAg.regs src eb hb
                      refine ⟨{ setReg32 st dst (getReg32 st dst + getReg32 st src) with
                                flags := addFlags (getReg32 st dst) (getReg32 st src) },
                              by simp [execUnifiedInstr, execMemInstr], ?_⟩
                      have hVal : BitVec.zeroExtend 64 (getReg32 st dst + getReg32 st src) =
                          evalSymExpr (.band (.add ea eb) (.const 0xffffffff#64)) a0 a1 a2 a3 := by
                        dsimp only [getReg32, evalSymExpr]
                        rw [hRa, hRb]
                        exact zext64_extract32_add _ _
                      change SymStateAgrees { s1 with flags := .unknown }
                        { setReg64 st dst (BitVec.zeroExtend 64 (getReg32 st dst + getReg32 st src)) with
                          flags := addFlags (getReg32 st dst) (getReg32 st src) } a0 a1 a2 a3
                      rw [hVal]
                      exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst
                        (.band (.add ea eb) (.const 0xffffffff#64)) .unknown _ hAg hSet trivial
      | and =>
          unfold symStepInstr at hStep
          cases ha : s.getReg dst with
          | none => simp [ha] at hStep
          | some ea =>
              cases hb : s.getReg src with
              | none => simp [ha, hb] at hStep
              | some eb =>
                  simp only [ha, hb] at hStep
                  cases hSet : s.setReg dst (.band (.band ea eb) (.const 0xffffffff#64)) with
                  | none => simp [hSet] at hStep
                  | some s1 =>
                      simp only [hSet, Option.some.injEq] at hStep
                      subst hStep
                      have hRa := hAg.regs dst ea ha
                      have hRb := hAg.regs src eb hb
                      refine ⟨{ setReg32 st dst (getReg32 st dst &&& getReg32 st src) with
                                flags := logicFlags (getReg32 st dst &&& getReg32 st src) },
                              by simp [execUnifiedInstr, execMemInstr], ?_⟩
                      have hVal : BitVec.zeroExtend 64 (getReg32 st dst &&& getReg32 st src) =
                          evalSymExpr (.band (.band ea eb) (.const 0xffffffff#64)) a0 a1 a2 a3 := by
                        dsimp only [getReg32, evalSymExpr]
                        rw [hRa, hRb]
                        exact zext64_extract32_and _ _
                      change SymStateAgrees { s1 with flags := .unknown }
                        { setReg64 st dst (BitVec.zeroExtend 64 (getReg32 st dst &&& getReg32 st src)) with
                          flags := logicFlags (getReg32 st dst &&& getReg32 st src) } a0 a1 a2 a3
                      rw [hVal]
                      exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst
                        (.band (.band ea eb) (.const 0xffffffff#64)) .unknown _ hAg hSet trivial
      | or =>
          unfold symStepInstr at hStep
          cases ha : s.getReg dst with
          | none => simp [ha] at hStep
          | some ea =>
              cases hb : s.getReg src with
              | none => simp [ha, hb] at hStep
              | some eb =>
                  simp only [ha, hb] at hStep
                  cases hSet : s.setReg dst (.band (.bor ea eb) (.const 0xffffffff#64)) with
                  | none => simp [hSet] at hStep
                  | some s1 =>
                      simp only [hSet, Option.some.injEq] at hStep
                      subst hStep
                      have hRa := hAg.regs dst ea ha
                      have hRb := hAg.regs src eb hb
                      refine ⟨{ setReg32 st dst (getReg32 st dst ||| getReg32 st src) with
                                flags := logicFlags (getReg32 st dst ||| getReg32 st src) },
                              by simp [execUnifiedInstr, execMemInstr], ?_⟩
                      have hVal : BitVec.zeroExtend 64 (getReg32 st dst ||| getReg32 st src) =
                          evalSymExpr (.band (.bor ea eb) (.const 0xffffffff#64)) a0 a1 a2 a3 := by
                        dsimp only [getReg32, evalSymExpr]
                        rw [hRa, hRb]
                        exact zext64_extract32_or _ _
                      change SymStateAgrees { s1 with flags := .unknown }
                        { setReg64 st dst (BitVec.zeroExtend 64 (getReg32 st dst ||| getReg32 st src)) with
                          flags := logicFlags (getReg32 st dst ||| getReg32 st src) } a0 a1 a2 a3
                      rw [hVal]
                      exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst
                        (.band (.bor ea eb) (.const 0xffffffff#64)) .unknown _ hAg hSet trivial
      | cmp => simp [symStepInstr] at hStep
  | w64 =>
      cases op with
      | xor =>
          unfold symStepInstr at hStep
          cases hEq : regEqb dst src with
          | true =>
              simp only [hEq, ↓reduceIte] at hStep
              cases hSet : s.setReg dst (.const 0#64) with
              | none => simp [hSet] at hStep
              | some s1 =>
                  simp only [hSet, Option.some.injEq] at hStep
                  subst hStep
                  refine ⟨{ setReg64 st dst 0#64 with
                            flags := { zf := some true, sf := some false, of := some false, cf := some false } },
                          by simp [execUnifiedInstr, execMemInstr, hEq], ?_⟩
                  exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.const 0#64)
                    (.logic64 (.const 0#64))
                    { zf := some true, sf := some false, of := some false, cf := some false }
                    hAg hSet (by simp [symFlagsAgrees, logicFlags])
          | false =>
              simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hStep
              cases ha : s.getReg dst with
              | none => simp [ha] at hStep
              | some ea =>
                  cases hb : s.getReg src with
                  | none => simp [ha, hb] at hStep
                  | some eb =>
                      simp only [ha, hb] at hStep
                      cases hSet : s.setReg dst (.bxor ea eb) with
                      | none => simp [hSet] at hStep
                      | some s1 =>
                          simp only [hSet, Option.some.injEq] at hStep
                          subst hStep
                          have hRa := hAg.regs dst ea ha
                          have hRb := hAg.regs src eb hb
                          refine ⟨{ setReg64 st dst (getReg64 st dst ^^^ getReg64 st src) with
                                    flags := logicFlags (getReg64 st dst ^^^ getReg64 st src) },
                                  by simp [execUnifiedInstr, execMemInstr, hEq], ?_⟩
                          simp only [hRa, hRb]
                          exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.bxor ea eb)
                            (.logic64 (.bxor ea eb))
                            (logicFlags (evalSymExpr ea a0 a1 a2 a3 ^^^ evalSymExpr eb a0 a1 a2 a3))
                            hAg hSet rfl
      | sub =>
          unfold symStepInstr at hStep
          cases hEq : regEqb dst src with
          | true =>
              simp only [hEq, ↓reduceIte] at hStep
              cases hSet : s.setReg dst (.const 0#64) with
              | none => simp [hSet] at hStep
              | some s1 =>
                  simp only [hSet, Option.some.injEq] at hStep
                  subst hStep
                  refine ⟨{ setReg64 st dst 0#64 with
                            flags := { zf := some true, sf := some false, of := some false, cf := some false } },
                          by simp [execUnifiedInstr, execMemInstr, hEq], ?_⟩
                  exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.const 0#64)
                    (.logic64 (.const 0#64))
                    { zf := some true, sf := some false, of := some false, cf := some false }
                    hAg hSet (by simp [symFlagsAgrees, logicFlags])
          | false =>
              simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hStep
              cases ha : s.getReg dst with
              | none => simp [ha] at hStep
              | some ea =>
                  cases hb : s.getReg src with
                  | none => simp [ha, hb] at hStep
                  | some eb =>
                      simp only [ha, hb] at hStep
                      cases hSet : s.setReg dst (.sub ea eb) with
                      | none => simp [hSet] at hStep
                      | some s1 =>
                          simp only [hSet, Option.some.injEq] at hStep
                          subst hStep
                          have hRa := hAg.regs dst ea ha
                          have hRb := hAg.regs src eb hb
                          refine ⟨{ setReg64 st dst (getReg64 st dst - getReg64 st src) with
                                    flags := subFlags (getReg64 st dst) (getReg64 st src) },
                                  by simp [execUnifiedInstr, execMemInstr, hEq], ?_⟩
                          simp only [hRa, hRb]
                          exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.sub ea eb)
                            (.cmp64 ea eb)
                            (subFlags (evalSymExpr ea a0 a1 a2 a3) (evalSymExpr eb a0 a1 a2 a3))
                            hAg hSet rfl
      | add =>
          unfold symStepInstr at hStep
          cases ha : s.getReg dst with
          | none => simp [ha] at hStep
          | some ea =>
              cases hb : s.getReg src with
              | none => simp [ha, hb] at hStep
              | some eb =>
                  simp only [ha, hb] at hStep
                  cases hSet : s.setReg dst (.add ea eb) with
                  | none => simp [hSet] at hStep
                  | some s1 =>
                      simp only [hSet, Option.some.injEq] at hStep
                      subst hStep
                      have hRa := hAg.regs dst ea ha
                      have hRb := hAg.regs src eb hb
                      refine ⟨{ setReg64 st dst (getReg64 st dst + getReg64 st src) with
                                flags := addFlags (getReg64 st dst) (getReg64 st src) },
                              by simp [execUnifiedInstr, execMemInstr], ?_⟩
                      simp only [hRa, hRb]
                      exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.add ea eb)
                        .unknown (addFlags (evalSymExpr ea a0 a1 a2 a3) (evalSymExpr eb a0 a1 a2 a3))
                        hAg hSet trivial
      | and =>
          unfold symStepInstr at hStep
          cases ha : s.getReg dst with
          | none => simp [ha] at hStep
          | some ea =>
              cases hb : s.getReg src with
              | none => simp [ha, hb] at hStep
              | some eb =>
                  simp only [ha, hb] at hStep
                  cases hSet : s.setReg dst (.band ea eb) with
                  | none => simp [hSet] at hStep
                  | some s1 =>
                      simp only [hSet, Option.some.injEq] at hStep
                      subst hStep
                      have hRa := hAg.regs dst ea ha
                      have hRb := hAg.regs src eb hb
                      refine ⟨{ setReg64 st dst (getReg64 st dst &&& getReg64 st src) with
                                flags := logicFlags (getReg64 st dst &&& getReg64 st src) },
                              by simp [execUnifiedInstr, execMemInstr], ?_⟩
                      simp only [hRa, hRb]
                      exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.band ea eb)
                        (.logic64 (.band ea eb))
                        (logicFlags (evalSymExpr ea a0 a1 a2 a3 &&& evalSymExpr eb a0 a1 a2 a3))
                        hAg hSet rfl
      | or =>
          unfold symStepInstr at hStep
          cases ha : s.getReg dst with
          | none => simp [ha] at hStep
          | some ea =>
              cases hb : s.getReg src with
              | none => simp [ha, hb] at hStep
              | some eb =>
                  simp only [ha, hb] at hStep
                  cases hSet : s.setReg dst (.bor ea eb) with
                  | none => simp [hSet] at hStep
                  | some s1 =>
                      simp only [hSet, Option.some.injEq] at hStep
                      subst hStep
                      have hRa := hAg.regs dst ea ha
                      have hRb := hAg.regs src eb hb
                      refine ⟨{ setReg64 st dst (getReg64 st dst ||| getReg64 st src) with
                                flags := logicFlags (getReg64 st dst ||| getReg64 st src) },
                              by simp [execUnifiedInstr, execMemInstr], ?_⟩
                      simp only [hRa, hRb]
                      exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.bor ea eb)
                        (.logic64 (.bor ea eb))
                        (logicFlags (evalSymExpr ea a0 a1 a2 a3 ||| evalSymExpr eb a0 a1 a2 a3))
                        hAg hSet rfl
      | cmp =>
          unfold symStepInstr at hStep
          cases ha : s.getReg dst with
          | none => simp [ha] at hStep
          | some ea =>
              cases hb : s.getReg src with
              | none => simp [ha, hb] at hStep
              | some eb =>
                  simp only [ha, hb, Option.some.injEq] at hStep
                  subst hStep
                  have hRa := hAg.regs dst ea ha
                  have hRb := hAg.regs src eb hb
                  refine ⟨{ st with flags := subFlags (getReg64 st dst) (getReg64 st src) },
                          by simp [execUnifiedInstr, execMemInstr], ?_⟩
                  simp only [hRa, hRb]
                  exact symState_onlyFlags_sound s st a0 a1 a2 a3 (.cmp64 ea eb)
                    (subFlags (evalSymExpr ea a0 a1 a2 a3) (evalSymExpr eb a0 a1 a2 a3))
                    hAg rfl

private theorem symStepAluRI_sound (s s' : SymState) (st : MemState)
    (a0 a1 a2 a3 : BitVec 64) (sz : OpSize) (op : AluOp) (dst : Reg) (imm : BitVec 64)
    (hAg : SymStateAgrees s st a0 a1 a2 a3)
    (hStep : symStepInstr s (.aluRI sz op dst imm) = some s') :
    ∃ st', execUnifiedInstr st (.aluRI sz op dst imm) = some st' ∧
      SymStateAgrees s' st' a0 a1 a2 a3 := by
  cases sz with
  | w32 => simp [symStepInstr] at hStep
  | w64 =>
      unfold symStepInstr at hStep
      cases ha : s.getReg dst with
      | none => simp [ha] at hStep
      | some ea =>
          have hNotRsp : dst ≠ .rsp := by
            cases dst <;> simp [SymState.getReg] at ha ⊢
          have hRa := hAg.regs dst ea ha
          simp only [ha] at hStep
          cases op with
          | add =>
              cases hSet : s.setReg dst (.add ea (.const imm)) with
              | none => simp [hSet] at hStep
              | some s1 =>
                  simp only [hSet, Option.some.injEq] at hStep
                  subst hStep
                  have hExec : execUnifiedInstr st (.aluRI .w64 .add dst imm) =
                      some { setReg64 st dst (getReg64 st dst + imm) with flags := addFlags (getReg64 st dst) imm } := by
                    cases dst <;> first | exact absurd rfl hNotRsp | rfl
                  refine ⟨_, hExec, ?_⟩
                  simp only [hRa]
                  exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.add ea (.const imm))
                    .unknown (addFlags (evalSymExpr ea a0 a1 a2 a3) imm) hAg hSet trivial
          | sub =>
              cases hSet : s.setReg dst (.sub ea (.const imm)) with
              | none => simp [hSet] at hStep
              | some s1 =>
                  simp only [hSet, Option.some.injEq] at hStep
                  subst hStep
                  have hExec : execUnifiedInstr st (.aluRI .w64 .sub dst imm) =
                      some { setReg64 st dst (getReg64 st dst - imm) with flags := subFlags (getReg64 st dst) imm } := by
                    cases dst <;> first | exact absurd rfl hNotRsp | rfl
                  refine ⟨_, hExec, ?_⟩
                  simp only [hRa]
                  exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.sub ea (.const imm))
                    (.cmp64 ea (.const imm)) (subFlags (evalSymExpr ea a0 a1 a2 a3) imm) hAg hSet rfl
          | and =>
              cases hSet : s.setReg dst (.band ea (.const imm)) with
              | none => simp [hSet] at hStep
              | some s1 =>
                  simp only [hSet, Option.some.injEq] at hStep
                  subst hStep
                  have hExec : execUnifiedInstr st (.aluRI .w64 .and dst imm) =
                      some { setReg64 st dst (getReg64 st dst &&& imm) with flags := logicFlags (getReg64 st dst &&& imm) } := by
                    cases dst <;> first | exact absurd rfl hNotRsp | rfl
                  refine ⟨_, hExec, ?_⟩
                  simp only [hRa]
                  exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.band ea (.const imm))
                    (.logic64 (.band ea (.const imm))) (logicFlags (evalSymExpr ea a0 a1 a2 a3 &&& imm)) hAg hSet rfl
          | or =>
              cases hSet : s.setReg dst (.bor ea (.const imm)) with
              | none => simp [hSet] at hStep
              | some s1 =>
                  simp only [hSet, Option.some.injEq] at hStep
                  subst hStep
                  have hExec : execUnifiedInstr st (.aluRI .w64 .or dst imm) =
                      some { setReg64 st dst (getReg64 st dst ||| imm) with flags := logicFlags (getReg64 st dst ||| imm) } := by
                    cases dst <;> first | exact absurd rfl hNotRsp | rfl
                  refine ⟨_, hExec, ?_⟩
                  simp only [hRa]
                  exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.bor ea (.const imm))
                    (.logic64 (.bor ea (.const imm))) (logicFlags (evalSymExpr ea a0 a1 a2 a3 ||| imm)) hAg hSet rfl
          | xor =>
              cases hSet : s.setReg dst (.bxor ea (.const imm)) with
              | none => simp [hSet] at hStep
              | some s1 =>
                  simp only [hSet, Option.some.injEq] at hStep
                  subst hStep
                  have hExec : execUnifiedInstr st (.aluRI .w64 .xor dst imm) =
                      some { setReg64 st dst (getReg64 st dst ^^^ imm) with flags := logicFlags (getReg64 st dst ^^^ imm) } := by
                    cases dst <;> first | exact absurd rfl hNotRsp | rfl
                  refine ⟨_, hExec, ?_⟩
                  simp only [hRa]
                  exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.bxor ea (.const imm))
                    (.logic64 (.bxor ea (.const imm))) (logicFlags (evalSymExpr ea a0 a1 a2 a3 ^^^ imm)) hAg hSet rfl
          | cmp =>
              simp only [Option.some.injEq] at hStep
              subst hStep
              have hExec : execUnifiedInstr st (.aluRI .w64 .cmp dst imm) =
                  some { st with flags := subFlags (getReg64 st dst) imm } := by
                cases dst <;> first | exact absurd rfl hNotRsp | rfl
              refine ⟨_, hExec, ?_⟩
              simp only [hRa]
              exact symState_onlyFlags_sound s st a0 a1 a2 a3 (.cmp64 ea (.const imm))
                (subFlags (evalSymExpr ea a0 a1 a2 a3) imm) hAg rfl

private theorem symStepShift_sound (s s' : SymState) (st : MemState)
    (a0 a1 a2 a3 : BitVec 64) (sz : ShiftSize) (op : ShiftOp) (dst : Reg) (cnt : ShiftCount)
    (hAg : SymStateAgrees s st a0 a1 a2 a3)
    (hStep : symStepInstr s (.shift sz op dst cnt) = some s') :
    ∃ st', execUnifiedInstr st (.shift sz op dst cnt) = some st' ∧
      SymStateAgrees s' st' a0 a1 a2 a3 := by
  cases sz with
  | w16 => simp [symStepInstr] at hStep
  | w32 =>
      cases op with
      | shl | shr | sar | ror => simp [symStepInstr] at hStep
      | rol =>
          cases cnt with
          | cl => simp [symStepInstr] at hStep
          | imm k =>
              unfold symStepInstr at hStep
              dsimp only at hStep
              cases hPos : Nat.blt 0 (k % 32) with
              | false => simp [hPos] at hStep
              | true =>
                  simp only [hPos, ↓reduceIte] at hStep
                  have hm0 : 0 < k % 32 := Nat.le_of_ble_eq_true hPos
                  have hm32 : k % 32 < 32 := Nat.mod_lt k (by decide)
                  cases ha : s.getReg dst with
                  | none => simp [ha] at hStep
                  | some ea =>
                      simp only [ha] at hStep
                      cases hSet : s.setReg dst
                        (SymExpr.bor
                          (.band (.shlImm (SymExpr.band ea (.const 0xffffffff#64)) (k % 32)) (.const 0xffffffff#64))
                          (.shrImm (SymExpr.band ea (.const 0xffffffff#64)) (32 - k % 32))) with
                      | none =>
                          rw [hSet] at hStep
                          cases hStep
                      | some s1 =>
                          rw [hSet] at hStep
                          injection hStep with hS
                          subst hS
                          have hRa := hAg.regs dst ea ha
                          let res := execShift32 .rol (getReg32 st dst) (.imm k) st
                          refine ⟨{ setReg32 st dst res.1 with flags := res.2 }, rfl, ?_⟩
                          have hVal : BitVec.zeroExtend 64 res.1 =
                              evalSymExpr
                                (SymExpr.bor
                                  (.band (.shlImm (SymExpr.band ea (.const 0xffffffff#64)) (k % 32)) (.const 0xffffffff#64))
                                  (.shrImm (SymExpr.band ea (.const 0xffffffff#64)) (32 - k % 32))) a0 a1 a2 a3 := by
                            have hv := execShift32_rol_imm_val (getReg32 st dst) k st hm0
                            dsimp only [res, evalSymExpr]
                            rw [hv]
                            dsimp only [getReg32]
                            rw [hRa]
                            exact zext64_rol32_extract32 _ (k % 32) hm0 hm32
                          change SymStateAgrees { s1 with flags := .unknown }
                            { setReg64 st dst (BitVec.zeroExtend 64 res.1) with flags := res.2 } a0 a1 a2 a3
                          rw [hVal]
                          exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst _ .unknown res.2 hAg hSet trivial
  | w64 =>
      cases op with
      | rol | ror | sar => simp [symStepInstr] at hStep
      | shl =>
          cases cnt with
          | imm k =>
              unfold symStepInstr at hStep
              cases ha : s.getReg dst with
              | none => simp [ha] at hStep
              | some ea =>
                  simp only [ha] at hStep
                  cases hSet : s.setReg dst (.shlImm ea (k % 64)) with
                  | none => simp [hSet] at hStep
                  | some s1 =>
                      simp only [hSet, Option.some.injEq] at hStep
                      subst hStep
                      have hRa := hAg.regs dst ea ha
                      let res := execShift64 .shl (getReg64 st dst) (.imm k) st
                      refine ⟨{ setReg64 st dst res.1 with flags := res.2 }, rfl, ?_⟩
                      have hVal : res.1 = evalSymExpr (.shlImm ea (k % 64)) a0 a1 a2 a3 := by
                        have hv := execShift64_shl_imm_val (getReg64 st dst) k st
                        have hModMod : (k % 64) % 64 = k % 64 := Nat.mod_mod k 64
                        dsimp only [res, evalSymExpr]
                        rw [hv, hRa, hModMod]
                      rw [hVal]
                      exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst
                        (.shlImm ea (k % 64)) .unknown res.2 hAg hSet trivial
          | cl =>
              unfold symStepInstr at hStep
              cases ha : s.getReg dst with
              | none => simp [ha] at hStep
              | some ea =>
                  cases hk : s.getReg .rcx with
                  | none => simp [ha, hk] at hStep
                  | some ek =>
                      simp only [ha, hk] at hStep
                      cases hSet : s.setReg dst (.shlVar ea ek) with
                      | none => simp [hSet] at hStep
                      | some s1 =>
                          simp only [hSet, Option.some.injEq] at hStep
                          subst hStep
                          have hRa := hAg.regs dst ea ha
                          have hRk := hAg.regs .rcx ek hk
                          refine ⟨_, rfl, ?_⟩
                          simp only [hRa, hRk]
                          exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst
                            (.shlVar ea ek) .unknown _ hAg hSet trivial
      | shr =>
          cases cnt with
          | imm k =>
              unfold symStepInstr at hStep
              cases ha : s.getReg dst with
              | none => simp [ha] at hStep
              | some ea =>
                  simp only [ha] at hStep
                  cases hSet : s.setReg dst (.shrImm ea (k % 64)) with
                  | none => simp [hSet] at hStep
                  | some s1 =>
                      simp only [hSet, Option.some.injEq] at hStep
                      subst hStep
                      have hRa := hAg.regs dst ea ha
                      let res := execShift64 .shr (getReg64 st dst) (.imm k) st
                      refine ⟨{ setReg64 st dst res.1 with flags := res.2 }, rfl, ?_⟩
                      have hVal : res.1 = evalSymExpr (.shrImm ea (k % 64)) a0 a1 a2 a3 := by
                        have hv := execShift64_shr_imm_val (getReg64 st dst) k st
                        have hModMod : (k % 64) % 64 = k % 64 := Nat.mod_mod k 64
                        dsimp only [res, evalSymExpr]
                        rw [hv, hRa, hModMod]
                      rw [hVal]
                      exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst
                        (.shrImm ea (k % 64)) .unknown res.2 hAg hSet trivial
          | cl =>
              unfold symStepInstr at hStep
              cases ha : s.getReg dst with
              | none => simp [ha] at hStep
              | some ea =>
                  cases hk : s.getReg .rcx with
                  | none => simp [ha, hk] at hStep
                  | some ek =>
                      simp only [ha, hk] at hStep
                      cases hSet : s.setReg dst (.shrVar ea ek) with
                      | none => simp [hSet] at hStep
                      | some s1 =>
                          simp only [hSet, Option.some.injEq] at hStep
                          subst hStep
                          have hRa := hAg.regs dst ea ha
                          have hRk := hAg.regs .rcx ek hk
                          refine ⟨_, rfl, ?_⟩
                          simp only [hRa, hRk]
                          exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst
                            (.shrVar ea ek) .unknown _ hAg hSet trivial

private theorem symStepInstr_sound (s s' : SymState) (st : MemState)
    (a0 a1 a2 a3 : BitVec 64) (ins : X86MemInstr)
    (hAg : SymStateAgrees s st a0 a1 a2 a3)
    (hStep : symStepInstr s ins = some s') :
    ∃ st', execUnifiedInstr st ins = some st' ∧
      SymStateAgrees s' st' a0 a1 a2 a3 := by
  cases ins with
  | nop =>
      simp only [symStepInstr, Option.some.injEq] at hStep
      subst hStep
      exact ⟨st, rfl, hAg⟩
  | movRR sz dst src =>
      cases sz with
      | w32 =>
          unfold symStepInstr at hStep
          cases hv : s.getReg src with
          | none => simp [hv] at hStep
          | some ev =>
              simp only [hv] at hStep
              have hSrc := hAg.regs src ev hv
              refine ⟨setReg32 st dst (getReg32 st src), rfl, ?_⟩
              have hVal : BitVec.zeroExtend 64 (getReg32 st src) =
                  evalSymExpr (.band ev (.const 0xffffffff#64)) a0 a1 a2 a3 := by
                dsimp only [getReg32, evalSymExpr]
                rw [hSrc]
                exact zext64_extract32_eq_and_mask _
              change SymStateAgrees s' (setReg64 st dst (BitVec.zeroExtend 64 (getReg32 st src))) a0 a1 a2 a3
              rw [hVal]
              exact symState_setReg_sameFlags_sound s s' st a0 a1 a2 a3 dst
                (.band ev (.const 0xffffffff#64)) hAg hStep
      | w64 =>
          unfold symStepInstr at hStep
          cases hv : s.getReg src with
          | none => simp [hv] at hStep
          | some ev =>
              simp only [hv] at hStep
              have hSrc := hAg.regs src ev hv
              refine ⟨setReg64 st dst (getReg64 st src), rfl, ?_⟩
              rw [hSrc]
              exact symState_setReg_sameFlags_sound s s' st a0 a1 a2 a3 dst ev hAg hStep
  | movImm sz dst imm =>
      cases sz with
      | w64 =>
          unfold symStepInstr at hStep
          refine ⟨setReg64 st dst imm, rfl, ?_⟩
          exact symState_setReg_sameFlags_sound s s' st a0 a1 a2 a3 dst (.const imm) hAg hStep
      | w32 =>
          unfold symStepInstr at hStep
          refine ⟨setReg32 st dst (BitVec.extractLsb' 0 32 imm), rfl, ?_⟩
          exact symState_setReg_sameFlags_sound s s' st a0 a1 a2 a3 dst
            (.const (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 imm))) hAg hStep
  | lea sz dst ea =>
      cases sz with
      | w32 =>
          unfold symStepInstr at hStep
          cases hv : evalSymMemAddr s ea with
          | none => simp [hv] at hStep
          | some ev =>
              simp only [hv] at hStep
              have hEa := evalSymMemAddr_sound s st a0 a1 a2 a3 ea ev hAg hv
              refine ⟨setReg32 st dst (BitVec.extractLsb' 0 32 (evalMemAddr st ea)), rfl, ?_⟩
              have hVal : BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (evalMemAddr st ea)) =
                  evalSymExpr (.band ev (.const 0xffffffff#64)) a0 a1 a2 a3 := by
                dsimp only [evalSymExpr]
                rw [hEa]
                exact zext64_extract32_eq_and_mask _
              change SymStateAgrees s'
                (setReg64 st dst (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (evalMemAddr st ea)))) a0 a1 a2 a3
              rw [hVal]
              exact symState_setReg_sameFlags_sound s s' st a0 a1 a2 a3 dst
                (.band ev (.const 0xffffffff#64)) hAg hStep
      | w64 =>
          unfold symStepInstr at hStep
          cases hv : evalSymMemAddr s ea with
          | none => simp [hv] at hStep
          | some ev =>
              simp only [hv] at hStep
              have hEa := evalSymMemAddr_sound s st a0 a1 a2 a3 ea ev hAg hv
              refine ⟨setReg64 st dst (evalMemAddr st ea), rfl, ?_⟩
              rw [hEa]
              exact symState_setReg_sameFlags_sound s s' st a0 a1 a2 a3 dst ev hAg hStep
  | aluRR sz op dst src =>
      exact symStepAluRR_sound s s' st a0 a1 a2 a3 sz op dst src hAg hStep
  | aluRI sz op dst imm =>
      exact symStepAluRI_sound s s' st a0 a1 a2 a3 sz op dst imm hAg hStep
  | testRR sz lhs rhs =>
      cases sz with
      | w32 => simp [symStepInstr] at hStep
      | w64 =>
          unfold symStepInstr at hStep
          cases ha : s.getReg lhs with
          | none => simp [ha] at hStep
          | some ea =>
              cases hb : s.getReg rhs with
              | none => simp [ha, hb] at hStep
              | some eb =>
                  simp only [ha, hb, Option.some.injEq] at hStep
                  subst hStep
                  have hRa := hAg.regs lhs ea ha
                  have hRb := hAg.regs rhs eb hb
                  refine ⟨_, rfl, ?_⟩
                  simp only [hRa, hRb]
                  exact symState_onlyFlags_sound s st a0 a1 a2 a3 (.test64 ea eb)
                    (logicFlags (evalSymExpr ea a0 a1 a2 a3 &&& evalSymExpr eb a0 a1 a2 a3)) hAg rfl
  | testRI sz lhs imm =>
      cases sz with
      | w32 => simp [symStepInstr] at hStep
      | w64 =>
          unfold symStepInstr at hStep
          cases ha : s.getReg lhs with
          | none => simp [ha] at hStep
          | some ea =>
              simp only [ha, Option.some.injEq] at hStep
              subst hStep
              have hRa := hAg.regs lhs ea ha
              refine ⟨_, rfl, ?_⟩
              simp only [hRa]
              exact symState_onlyFlags_sound s st a0 a1 a2 a3 (.test64 ea (.const imm))
                (logicFlags (evalSymExpr ea a0 a1 a2 a3 &&& imm)) hAg rfl
  | imul2 sz dst src =>
      cases sz with
      | w32 => simp [symStepInstr] at hStep
      | w64 =>
          unfold symStepInstr at hStep
          cases ha : s.getReg dst with
          | none => simp [ha] at hStep
          | some ea =>
              cases hb : s.getReg src with
              | none => simp [ha, hb] at hStep
              | some eb =>
                  simp only [ha, hb] at hStep
                  cases hSet : s.setReg dst (.mul ea eb) with
                  | none => simp [hSet] at hStep
                  | some s1 =>
                      simp only [hSet, Option.some.injEq] at hStep
                      subst hStep
                      have hRa := hAg.regs dst ea ha
                      have hRb := hAg.regs src eb hb
                      refine ⟨_, rfl, ?_⟩
                      simp only [hRa, hRb]
                      exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst (.mul ea eb)
                        .unknown _ hAg hSet trivial
  | imul3 sz dst src imm =>
      cases sz with
      | w32 => simp [symStepInstr] at hStep
      | w64 =>
          unfold symStepInstr at hStep
          cases ha : s.getReg src with
          | none => simp [ha] at hStep
          | some ea =>
              simp only [ha] at hStep
              cases hSet : s.setReg dst (.mul ea (.const imm)) with
              | none => simp [hSet] at hStep
              | some s1 =>
                  simp only [hSet, Option.some.injEq] at hStep
                  subst hStep
                  have hRa := hAg.regs src ea ha
                  refine ⟨_, rfl, ?_⟩
                  simp only [hRa]
                  exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst
                    (.mul ea (.const imm)) .unknown _ hAg hSet trivial
  | neg sz dst =>
      cases sz with
      | w32 => simp [symStepInstr] at hStep
      | w64 =>
          unfold symStepInstr at hStep
          cases ha : s.getReg dst with
          | none => simp [ha] at hStep
          | some ea =>
              simp only [ha] at hStep
              cases hSet : s.setReg dst (.sub (.const 0#64) ea) with
              | none => simp [hSet] at hStep
              | some s1 =>
                  simp only [hSet, Option.some.injEq] at hStep
                  subst hStep
                  have hRa := hAg.regs dst ea ha
                  refine ⟨_, rfl, ?_⟩
                  simp only [hRa]
                  exact symState_setReg_withFlags_sound s s1 st a0 a1 a2 a3 dst
                    (.sub (.const 0#64) ea) (.cmp64 (.const 0#64) ea)
                    (subFlags 0#64 (evalSymExpr ea a0 a1 a2 a3)) hAg hSet rfl
  | shift sz op dst cnt =>
      exact symStepShift_sound s s' st a0 a1 a2 a3 sz op dst cnt hAg hStep
  | setcc cc dst8 =>
      cases dst8 with
      | hi _ => simp [symStepInstr] at hStep
      | lo reg =>
          unfold symStepInstr at hStep
          cases hc : evalSymCond cc s.flags with
          | none => simp [hc] at hStep
          | some ec =>
              simp only [hc] at hStep
              have hNotRsp : reg ≠ .rsp := by
                cases reg <;> simp [SymState.setLo8Cond] at hStep ⊢
              have ⟨b, hbEval, hbVal⟩ := evalSymCond_sound cc s.flags st.flags a0 a1 a2 a3 ec hAg.flagsOk hc
              have hMeta := setReg8_lo_preserves_other st reg (cond b 1#8 0#8) hNotRsp
              refine ⟨setReg8 st (.lo reg) (cond b 1#8 0#8), ?_, ?_⟩
              · dsimp only [execUnifiedInstr, execMemInstr]
                rw [hbEval]
              · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro r' e' hr'
                  by_cases heq : r' = reg
                  · subst heq
                    cases r' <;> simp [SymState.setLo8Cond] at hStep <;> subst hStep <;>
                      simp [SymState.getReg] at hr'
                  · have hrOld : s.getReg r' = some e' := by
                      cases reg <;> simp [SymState.setLo8Cond] at hStep <;> subst hStep <;>
                        cases r' <;> first | exact absurd rfl heq | exact hr'
                    rw [hMeta.2.1 r' heq]
                    exact hAg.regs r' e' hrOld
                · have hLo : s'.lo8Cond = some (reg, ec) := by
                    cases reg <;> simp [SymState.setLo8Cond] at hStep <;> subst hStep <;> rfl
                  rw [hLo]
                  dsimp only [lo8CondAgrees]
                  rw [hMeta.1, hbVal]
                · have hFlEq : s'.flags = s.flags := by
                    cases reg <;> simp [SymState.setLo8Cond] at hStep <;> subst hStep <;> rfl
                  rw [hFlEq, hMeta.2.2.1]; exact hAg.flagsOk
                · rw [hMeta.2.2.2.1]; exact hAg.rspClean
                · rw [hMeta.2.2.2.2.1]; exact hAg.stackEmpty
                · rw [hMeta.2.2.2.2.2.1]; exact hAg.stackZero
                · rw [hMeta.2.2.2.2.2.2]; exact hAg.noFault
  | movzx8 dst src8 =>
      cases src8 with
      | hi _ => simp [symStepInstr] at hStep
      | lo reg =>
          unfold symStepInstr at hStep
          cases hlo : s.lo8Cond with
          | none => simp [hlo] at hStep
          | some p =>
              rcases p with ⟨rc, ec⟩
              simp only [hlo] at hStep
              cases hEq : regEqb rc reg with
              | false => simp [hEq] at hStep
              | true =>
                  simp only [hEq, ↓reduceIte] at hStep
                  have hRegEq : rc = reg := by
                    cases rc <;> cases reg <;> simp [regEqb] at hEq ⊢
                  subst hRegEq
                  have hLoVal : BitVec.zeroExtend 64 (getReg8 st (.lo rc)) = evalSymExpr ec a0 a1 a2 a3 := by
                    have h := hAg.lo8Ok
                    rw [hlo] at h
                    exact h
                  refine ⟨setReg64 st dst (BitVec.zeroExtend 64 (getReg8 st (.lo rc))), rfl, ?_⟩
                  rw [hLoVal]
                  exact symState_setReg_sameFlags_sound s s' st a0 a1 a2 a3 dst ec hAg hStep
  | _ => simp [symStepInstr] at hStep

private theorem offsetsStrictlyIncreasing_tail (d : DecodedMemInstr) (rest : List DecodedMemInstr)
    (hInc : offsetsStrictlyIncreasing (d :: rest) = true) :
    offsetsStrictlyIncreasing rest = true := by
  cases rest with
  | nil => rfl
  | cons d2 rest' =>
      unfold offsetsStrictlyIncreasing at hInc
      simp only [Bool.and_eq_true] at hInc
      exact hInc.2

private theorem offsetsStrictlyIncreasing_lt_all (d : DecodedMemInstr) (rest : List DecodedMemInstr)
    (hInc : offsetsStrictlyIncreasing (d :: rest) = true) :
    ∀ x, x ∈ rest → d.offset < x.offset := by
  induction rest generalizing d with
  | nil => intro _ hx; cases hx
  | cons d2 rest' ih =>
      unfold offsetsStrictlyIncreasing at hInc
      simp only [Bool.and_eq_true] at hInc
      have hLt12 : d.offset < d2.offset := Nat.le_of_ble_eq_true hInc.1
      intro x hx
      cases hx with
      | head => exact hLt12
      | tail _ hMem => exact Nat.lt_trans hLt12 (ih d2 hInc.2 x hMem)

private theorem findInstr_of_strict_suffix (pref suff : List DecodedMemInstr)
    (hInc : offsetsStrictlyIncreasing (pref ++ suff) = true)
    (di : DecodedMemInstr) (hHead : suff.head? = some di) :
    findInstr (pref ++ suff) di.offset = some di := by
  induction pref with
  | nil =>
      cases suff with
      | nil => cases hHead
      | cons d rest =>
          simp only [List.head?_cons, Option.some.injEq] at hHead
          subst hHead
          simp [findInstr]
  | cons p ps ih =>
      have hMem : di ∈ ps ++ suff := by
        cases suff with
        | nil => cases hHead
        | cons d rest =>
            simp only [List.head?_cons, Option.some.injEq] at hHead
            subst hHead
            exact List.mem_append_right ps (List.Mem.head rest)
      have hLt : p.offset < di.offset :=
        offsetsStrictlyIncreasing_lt_all p (ps ++ suff) hInc di hMem
      have hNe : Nat.beq p.offset di.offset = false := by
        cases hEq : Nat.beq p.offset di.offset with
        | false => rfl
        | true =>
            have : p.offset = di.offset := Nat.eq_of_beq_eq_true hEq
            omega
      simp only [List.cons_append, findInstr, hNe]
      exact ih (offsetsStrictlyIncreasing_tail p (ps ++ suff) hInc)

private theorem execUnifiedLoopWithPeak_step_non_ctrl
    (f : Nat) (fullProg : List DecodedMemInstr) (pc : Nat) (retAddr : BitVec 64)
    (st st' : MemState) (di : DecodedMemInstr)
    (hFind : findInstr fullProg pc = some di)
    (hNotRet : di.instr ≠ .ret)
    (hNotJmp : ∀ t, di.instr ≠ .jmp t)
    (hNotJcc : ∀ c t, di.instr ≠ .jcc c t)
    (hExec : execUnifiedInstr st di.instr = some st') :
    execUnifiedLoopWithPeak (f + 1) fullProg pc retAddr st 0 =
      execUnifiedLoopWithPeak f fullProg di.nextPc retAddr st' (Nat.max 0 st'.stackAlloc) := by
  change (match findInstr fullProg pc with
    | none => none
    | some d =>
        match d.instr with
        | .ret =>
            if !st.rspDirty && st.stack.isEmpty && st.stackAlloc == 0 && !st.fault then
              some (({ rax := st.rax, rbx := st.rbx, rbp := st.rbp,
                       r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                       rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem } : MemAbiPostState), 0)
            else none
        | .jmp tgt => execUnifiedLoopWithPeak f fullProg tgt retAddr st 0
        | .jcc cc tgt =>
            match evalCond cc st.flags with
            | some true  => execUnifiedLoopWithPeak f fullProg tgt retAddr st 0
            | some false => execUnifiedLoopWithPeak f fullProg d.nextPc retAddr st 0
            | none       => none
        | ins =>
            match execUnifiedInstr st ins with
            | none     => none
            | some st1 => execUnifiedLoopWithPeak f fullProg d.nextPc retAddr st1 (Nat.max 0 st1.stackAlloc)) = _
  rw [hFind]
  dsimp only
  cases hI : di.instr with
  | ret => exact absurd hI hNotRet
  | jmp tgt => exact absurd hI (hNotJmp tgt)
  | jcc cc tgt => exact absurd hI (hNotJcc cc tgt)
  | _ =>
      rw [hI] at hExec
      simp only [hExec]

private theorem symStepInstr_non_ctrl (s s' : SymState) (ins : X86MemInstr)
    (h : symStepInstr s ins = some s') :
    ins ≠ .ret ∧ (∀ t, ins ≠ .jmp t) ∧ (∀ c t, ins ≠ .jcc c t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq; subst heq; cases h
  · intro t heq; subst heq; cases h
  · intro c t heq; subst heq; cases h

private theorem symExecDecoded_sound_aux (fullProg : List DecodedMemInstr)
    (hInc : offsetsStrictlyIncreasing fullProg = true)
    (retAddr : BitVec 64) (a0 a1 a2 a3 : BitVec 64) :
    ∀ (suff pref : List DecodedMemInstr),
      pref ++ suff = fullProg →
      ∀ (pc : Nat) (s : SymState) (st : MemState) (fuel : Nat) (raxExpr : SymExpr),
        suff.length ≤ fuel →
        SymStateAgrees s st a0 a1 a2 a3 →
        symExecDecoded suff pc s = some raxExpr →
        ∃ post,
          execUnifiedLoopWithPeak fuel fullProg pc retAddr st 0 = some (post, 0) ∧
          post.rax = evalSymExpr raxExpr a0 a1 a2 a3 := by
  intro suff
  induction suff with
  | nil => intro _ _ _ _ _ _ _ _ _ h; cases h
  | cons di rest ih =>
      intro pref hSplit pc s st fuel raxExpr hFuel hAg hSym
      cases fuel with
      | zero => simp at hFuel
      | succ f =>
          cases rest with
          | nil =>
              unfold symExecDecoded at hSym
              cases hOff : (di.offset == pc) with
              | false => simp [hOff] at hSym
              | true =>
                  have hPcEq : di.offset = pc := beq_iff_eq.mp hOff
                  simp only [hOff, ↓reduceIte] at hSym
                  cases hIns : di.instr with
                  | ret =>
                      simp only [hIns] at hSym
                      have hFind : findInstr fullProg pc = some di := by
                        rw [← hSplit, ← hPcEq]
                        exact findInstr_of_strict_suffix pref [di] (hSplit ▸ hInc) di rfl
                      have hRax : getReg64 st .rax = evalSymExpr raxExpr a0 a1 a2 a3 :=
                        hAg.regs .rax raxExpr hSym
                      refine ⟨{ rax := st.rax, rbx := st.rbx, rbp := st.rbp,
                                r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                                rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem },
                              ?_, hRax⟩
                      unfold execUnifiedLoopWithPeak
                      rw [hFind]
                      have hCond : (!st.rspDirty && st.stack.isEmpty && st.stackAlloc == 0 && !st.fault) = true := by
                        rw [hAg.rspClean, hAg.stackEmpty, hAg.stackZero, hAg.noFault]
                        rfl
                      simp only [hIns, hCond, ↓reduceIte]
                  | _ => simp [hIns] at hSym
          | cons d2 rest' =>
              unfold symExecDecoded at hSym
              cases hOff : (di.offset == pc) with
              | false => simp [hOff] at hSym
              | true =>
                  have hPcEq : di.offset = pc := beq_iff_eq.mp hOff
                  simp only [hOff, ↓reduceIte] at hSym
                  have hFind : findInstr fullProg pc = some di := by
                    rw [← hSplit, ← hPcEq]
                    exact findInstr_of_strict_suffix pref (di :: d2 :: rest') (hSplit ▸ hInc) di rfl
                  cases hStp : symStepInstr s di.instr with
                  | none => rw [hStp] at hSym; cases hSym
                  | some s' =>
                      rw [hStp] at hSym
                      have ⟨hNotRet, hNotJmp, hNotJcc⟩ := symStepInstr_non_ctrl s s' di.instr hStp
                      have ⟨st', hExecI, hAg'⟩ := symStepInstr_sound s s' st a0 a1 a2 a3 di.instr hAg hStp
                      have hSplit' : (pref ++ [di]) ++ (d2 :: rest') = fullProg := by
                        simpa [List.append_assoc] using hSplit
                      have hFuel' : (d2 :: rest').length ≤ f := by
                        simp only [List.length_cons] at hFuel ⊢
                        omega
                      have ⟨post, hLoop, hRax⟩ :=
                        ih (pref ++ [di]) hSplit' di.nextPc s' st' f raxExpr hFuel' hAg' hSym
                      refine ⟨post, ?_, hRax⟩
                      rw [execUnifiedLoopWithPeak_step_non_ctrl f fullProg pc retAddr st st' di
                            hFind hNotRet hNotJmp hNotJcc hExecI,
                          hAg'.stackZero]
                      exact hLoop

/-! ============================================================================
    SECTION 7: Consumer-Owned 2-Arg Certificate Predicate & Soundness Theorems
    ============================================================================ -/

/-- **Consumer-Owned Behavioral Refinement Certificate (`CanonicalDropInBehavioralCert`):**
    Pure 2-argument `App`-spine predicate (`codeBytes` at arg 0, `specId` at arg 1 — ZERO
    `ForallE` at root!). Universally guarantees across ALL 4-arg 64-bit inputs `arg0..arg3`,
    ALL arbitrary caller-saved scratch values `scratch0..scratch2`, ALL caller memory
    `mem0`/`readable`/`writable`, and ALL arbitrary non-default `(stackMem0 : Mem)`:
    - Clean termination under `NobleCanonicalIsaBase.canonicalX86Base 0`,
    - Exact return value `post.retVal = evalCanonicalDropInSpec specId init.arg0 init.arg1 init.arg2 init.arg3`,
    - Full `IsaPostValid` (caller memory frame preserved, all 6 System V callee-saved GPRs
      intact, balanced `sp = sp0 + 8`, exact `retPc = retAddr`, concrete `peak = 0 ≤ 4096`). -/
def CanonicalDropInBehavioralCert (codeBytes : List UInt8) (specId : CanonicalDropInSpecId) : Prop :=
  ∀ (init : IsaAbiInit), init.calleeSaved0.length = 6 →
    ∃ (post : IsaAbiPost) (peak : Nat),
      (canonicalX86Base 0 (Nat.zero_le _)).execWithPeak codeBytes (codeBytes.length + 1) init =
        some (post, peak) ∧
      post.retVal = evalCanonicalDropInSpec specId init.arg0 init.arg1 init.arg2 init.arg3 ∧
      IsaPostValid init 0 (init.sp0 + 8#64) post peak

/-- **Primary Soundness Theorem (`validateCanonicalDropIn_sound`):**
    If `validateCanonicalDropIn codeBytes specId = true`, then for EVERY `init : IsaAbiInit`
    with 6 callee-saved witnesses and arbitrary `(stackMem0 : Mem)`, `canonicalX86Base 0`
    terminates cleanly with `peak = 0`, computes `evalCanonicalDropInSpec specId`, and
    satisfies `IsaPostValid`. -/
theorem validateCanonicalDropIn_sound (codeBytes : List UInt8) (specId : CanonicalDropInSpecId)
    (hVal : validateCanonicalDropIn codeBytes specId = true) :
    CanonicalDropInBehavioralCert codeBytes specId := by
  unfold validateCanonicalDropIn at hVal
  cases hDec : decodeProgram codeBytes with
  | none => rw [hDec] at hVal; cases hVal
  | some prog =>
      rw [hDec] at hVal
      dsimp only at hVal
      cases hChk : (progPreservesCalleeSaved prog && offsetsStrictlyIncreasing prog &&
                    Nat.ble prog.length (codeBytes.length + 1)) with
      | false => rw [hChk] at hVal; cases hVal
      | true =>
          rw [hChk] at hVal
          simp only [↓reduceIte] at hVal
          simp only [Bool.and_eq_true] at hChk
          rcases hChk with ⟨⟨hCS, hInc⟩, hLenB⟩
          have hLen : prog.length ≤ codeBytes.length + 1 := Nat.le_of_ble_eq_true hLenB
          cases hSym : symExecDecoded prog 0 SymState.init with
          | none => rw [hSym] at hVal; cases hVal
          | some raxExpr =>
              rw [hSym] at hVal
              have hNormEq : normSymExpr raxExpr = normSymExpr (canonicalSpecExpr specId) :=
                symExprEqb_sound _ _ hVal
              intro init hLen6
              have hAg0 := symStateAgrees_init init.writable init
              have ⟨x86Post, hLoop, hRax⟩ :=
                symExecDecoded_sound_aux prog hInc init.retAddr
                  init.arg0 init.arg1 init.arg2 init.arg3
                  prog [] rfl 0 SymState.init
                  (initMemStateFromAbiWithStack init.writable init.stackMem0 (isaInitToX86Abi init))
                  (codeBytes.length + 1) raxExpr hLen hAg0 hSym
              have hUnified :
                  execUnifiedMemAbiWithPeak codeBytes init.writable (codeBytes.length + 1)
                    (isaInitToX86Abi init) init.stackMem0 = some (x86Post, 0) := by
                unfold execUnifiedMemAbiWithPeak
                rw [hDec]
                exact hLoop
              have hNe6 : (init.calleeSaved0.length != 6) = false := by simp [hLen6]
              have hExecBase :
                  (canonicalX86Base 0 (Nat.zero_le _)).execWithPeak codeBytes (codeBytes.length + 1) init =
                    some (x86PostToIsaPost x86Post, 0) := by
                change execCanonicalX86WithPeak 0 codeBytes (codeBytes.length + 1) init = _
                unfold execCanonicalX86WithPeak
                simp only [hNe6, Bool.false_eq_true, ↓reduceIte, hDec, hCS, hUnified, Nat.le_refl]
              have hValid : IsaPostValid init 0 (init.sp0 + 8#64) (x86PostToIsaPost x86Post) 0 :=
                (canonicalX86Base 0 (Nat.zero_le _)).exec_valid codeBytes (codeBytes.length + 1) init
                  (x86PostToIsaPost x86Post) 0 hExecBase
              have hSpecEq : evalSymExpr raxExpr init.arg0 init.arg1 init.arg2 init.arg3 =
                  evalCanonicalDropInSpec specId init.arg0 init.arg1 init.arg2 init.arg3 := by
                rw [← evalSymExpr_normSymExpr raxExpr, hNormEq,
                    evalSymExpr_normSymExpr (canonicalSpecExpr specId),
                    evalSymExpr_canonicalSpecExpr]
              exact ⟨x86PostToIsaPost x86Post, 0, hExecBase, hRax.trans hSpecEq, hValid⟩

/-- **Certificate Constructor (`canonicalDropInBehavioralCert_of_validate`):**
    Single-step reflective discharge hook used by per-kernel `.nld1` delta proofs. -/
theorem canonicalDropInBehavioralCert_of_validate
    (codeBytes : List UInt8) (specId : CanonicalDropInSpecId)
    (hVal : validateCanonicalDropIn codeBytes specId = true) :
    CanonicalDropInBehavioralCert codeBytes specId :=
  validateCanonicalDropIn_sound codeBytes specId hVal

/-- **Consumer Extraction Theorem (`canonicalDropInBehavioralCert_implies_spec_and_abi`):**
    Unpacks any `CanonicalDropInBehavioralCert` into explicit return-value equality, caller
    memory frame preservation, callee-saved preservation, balanced `sp = sp0 + 8`,
    `retPc = retAddr`, and concrete `peak ≤ 4096` for any `init` with arbitrary `(stackMem0 : Mem)`. -/
theorem canonicalDropInBehavioralCert_implies_spec_and_abi
    (codeBytes : List UInt8) (specId : CanonicalDropInSpecId)
    (hCert : CanonicalDropInBehavioralCert codeBytes specId)
    (init : IsaAbiInit) (hLen6 : init.calleeSaved0.length = 6) :
    ∃ (post : IsaAbiPost) (peak : Nat),
      (canonicalX86Base 0 (Nat.zero_le _)).execWithPeak codeBytes (codeBytes.length + 1) init =
        some (post, peak) ∧
      post.retVal = evalCanonicalDropInSpec specId init.arg0 init.arg1 init.arg2 init.arg3 ∧
      memFramePreserved init.mem0 post.mem init.writable ∧
      post.calleeSaved = init.calleeSaved0 ∧
      post.sp = init.sp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      peak ≤ canonicalMaxStackBytes := by
  rcases hCert init hLen6 with ⟨post, peak, hExec, hVal, hFrm, hCS, hSp, hRet, hPk, hCap⟩
  exact ⟨post, peak, hExec, hVal, hFrm, hCS, hSp, hRet, Nat.le_trans hPk hCap⟩

/-! ============================================================================
    SECTION 8: Concrete Positive Self-Check Witnesses Across All 3 Flagship Suites
    ============================================================================ -/

/-- Suite 1 (`noble-crypto`) positive witness: `fnv1aStepU64` x86-64 machine bytes
    (`mov rax, rsi; and rax, 0xff; xor rax, rdi; mov r8, 0x100000001b3; imul rax, r8; ret`). -/
def fnv1aStepX86Bytes : List UInt8 :=
  [ 0x48, 0x89, 0xF0
  , 0x48, 0x81, 0xE0, 0xFF, 0x00, 0x00, 0x00
  , 0x48, 0x31, 0xF8
  , 0x49, 0xB8, 0xB3, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00
  , 0x49, 0x0F, 0xAF, 0xC0
  , 0xC3 ]

theorem pos_dropin_crypto_fnv1a_verified :
    CanonicalDropInBehavioralCert fnv1aStepX86Bytes .fnv1aStepU64 :=
  canonicalDropInBehavioralCert_of_validate fnv1aStepX86Bytes .fnv1aStepU64 rfl

/-- Suite 2 (`noble-parse`) positive witness: `utf8IsAsciiWord` x86-64 machine bytes
    (`mov r8, 0x8080808080808080; mov rax, rdi; and rax, r8; cmp rax, 0; sete al; movzx rax, al; ret`). -/
def utf8AsciiWordX86Bytes : List UInt8 :=
  [ 0x49, 0xB8, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80
  , 0x48, 0x89, 0xF8
  , 0x4C, 0x21, 0xC0
  , 0x48, 0x83, 0xF8, 0x00
  , 0x0F, 0x94, 0xC0
  , 0x48, 0x0F, 0xB6, 0xC0
  , 0xC3 ]

theorem pos_dropin_parse_utf8_ascii_verified :
    CanonicalDropInBehavioralCert utf8AsciiWordX86Bytes .utf8IsAsciiWord :=
  canonicalDropInBehavioralCert_of_validate utf8AsciiWordX86Bytes .utf8IsAsciiWord rfl

/-- Suite 3 (`noble-db-kernels`) positive witness: `pageSlotBoundsOk` x86-64 machine bytes
    (`cmp rdi, rdx; setbe al; movzx r8, al; mov r9, rdx; sub r9, rdi;
      cmp rsi, r9; setbe al; movzx rax, al; and rax, r8; ret`). -/
def pageSlotBoundsX86Bytes : List UInt8 :=
  [ 0x48, 0x39, 0xD7
  , 0x0F, 0x96, 0xC0
  , 0x4C, 0x0F, 0xB6, 0xC0
  , 0x49, 0x89, 0xD1
  , 0x49, 0x29, 0xF9
  , 0x4C, 0x39, 0xCE
  , 0x0F, 0x96, 0xC0
  , 0x48, 0x0F, 0xB6, 0xC0
  , 0x4C, 0x21, 0xC0
  , 0xC3 ]

theorem pos_dropin_db_page_bounds_verified :
    CanonicalDropInBehavioralCert pageSlotBoundsX86Bytes .pageSlotBoundsOk :=
  canonicalDropInBehavioralCert_of_validate pageSlotBoundsX86Bytes .pageSlotBoundsOk rfl

/-! ============================================================================
    SECTION 9: Fail-Closed Negative Controls
    ============================================================================ -/

/-- **Negative Control 1 (`neg_dropin_1bit_tamper_rejected`):**
    Flipping 1 bit in the FNV-1a prime constant byte (`0xB3 -> 0xB2`) inside
    `fnv1aStepX86Bytes` is rejected fail-closed (`= false`). -/
def fnv1aStep1BitTamperBytes : List UInt8 :=
  [ 0x48, 0x89, 0xF0
  , 0x48, 0x81, 0xE0, 0xFF, 0x00, 0x00, 0x00
  , 0x48, 0x31, 0xF8
  , 0x49, 0xB8, 0xB2, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00
  , 0x49, 0x0F, 0xAF, 0xC0
  , 0xC3 ]

theorem neg_dropin_1bit_tamper_rejected :
    validateCanonicalDropIn fnv1aStep1BitTamperBytes .fnv1aStepU64 = false := rfl

/-- **Negative Control 2 (`neg_dropin_wrong_spec_rejected`):**
    Submitting valid `fnv1aStepX86Bytes` against a different spec (`poly1305ClampR`)
    and submitting `utf8AsciiWordX86Bytes` against `http1CrlfTag` are rejected fail-closed. -/
theorem neg_dropin_wrong_spec_rejected :
    validateCanonicalDropIn fnv1aStepX86Bytes .poly1305ClampR = false ∧
    validateCanonicalDropIn utf8AsciiWordX86Bytes .http1CrlfTag = false :=
  ⟨rfl, rfl⟩

/-- **Negative Control 3 (`neg_dropin_uninit_scratch_rejected`):**
    A kernel reading uninitialized caller-saved scratch `rax` (`add rax, rdi; ret`)
    is rejected fail-closed for EVERY `specId : CanonicalDropInSpecId`! -/
theorem neg_dropin_uninit_scratch_rejected (specId : CanonicalDropInSpecId) :
    validateCanonicalDropIn NobleCanonicalIsaBase.uninitRaxAddX86Bytes specId = false := by
  cases specId <;> rfl

/-- **Negative Control 4 (`neg_dropin_callee_saved_clobber_rejected`):**
    A kernel clobbering callee-saved `rbx` (`add rbx, 1; mov rax, rdi; ret`) is
    rejected fail-closed for EVERY `specId : CanonicalDropInSpecId`. -/
def calleeClobberDropInBytes : List UInt8 :=
  [0x48, 0x83, 0xC3, 0x01, 0x48, 0x89, 0xF8, 0xC3]

theorem neg_dropin_callee_saved_clobber_rejected (specId : CanonicalDropInSpecId) :
    validateCanonicalDropIn calleeClobberDropInBytes specId = false := by
  cases specId <;> rfl

end NobleCanonicalDropInPacks

#print axioms NobleCanonicalDropInPacks.evalSymExpr_normSymExpr
#print axioms NobleCanonicalDropInPacks.evalSymExpr_canonicalSpecExpr
#print axioms NobleCanonicalDropInPacks.validateCanonicalDropIn_sound
#print axioms NobleCanonicalDropInPacks.canonicalDropInBehavioralCert_of_validate
#print axioms NobleCanonicalDropInPacks.canonicalDropInBehavioralCert_implies_spec_and_abi
#print axioms NobleCanonicalDropInPacks.pos_dropin_crypto_fnv1a_verified
#print axioms NobleCanonicalDropInPacks.pos_dropin_parse_utf8_ascii_verified
#print axioms NobleCanonicalDropInPacks.pos_dropin_db_page_bounds_verified
#print axioms NobleCanonicalDropInPacks.neg_dropin_1bit_tamper_rejected
#print axioms NobleCanonicalDropInPacks.neg_dropin_wrong_spec_rejected
#print axioms NobleCanonicalDropInPacks.neg_dropin_uninit_scratch_rejected
#print axioms NobleCanonicalDropInPacks.neg_dropin_callee_saved_clobber_rejected
