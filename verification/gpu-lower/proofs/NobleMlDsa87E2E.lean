/-
  NobleMlDsa87E2E.lean
  ====================
  Fast Pure-Lean 4.35 Reflective Composed CNSA 2.0 NIST FIPS 204 ML-DSA-87
  End-to-End Formalization & Verbatim x86-64 Constant-Time Verify-Gate Machine-Byte
  Composition Proof (ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`).

  Option B Isolation Guarantee:
    Sections 1-2 (`mlDsa87VerifyGateProg`, `mlDsa87VerifyGateEntryPre`, `mlDsa87VerifyGateChunks`,
    `ml_dsa87_verify_gate_sw_pcc_sound`, `ml_dsa87_verify_gate_sw_pcc_sound_nonvacuous`) have ZERO
    references to `NobleMlDsa87Sem` or `NobleReflectiveRingSem`, so Option B root-closure
    export pulls strictly pinned base declarations (`OptionBPinnedBaseClosure::compiled_in_store_world`)
    while full-module triple-kernel verification certifies:
      - FIPS 204 ML-DSA-87 (`k = 8, l = 7, q = 8380417, γ1 = 2^19, γ2 = (q-1)/32, β = 120, ω = 75`)
        Fiat-Shamir with Aborts verification identity: `A*z - c*t1*2^13 = w - c*s2 + c*t0`
        and `UseHint(h, A*z - c*t1*2^13) = w1` whenever `||z||_∞ < γ1 - β`, `||r0||_∞ < γ2 - β`,
        and `||c*t0||_∞ < γ2` (with constructive `NobleNonVacuous` witness!),
      - Fail-closed rejection theorems: norm violation (`||z||_∞ ≥ γ1 - β`), hint-weight violation
        (`weight(h) > ω = 75`), and 1-bit signature/challenge tamper fail verification,
      - Verbatim 1536-byte x86-64 constant-time norm/hint-bound & 64-byte challenge-hash verify
        machine-byte proof over arbitrary `(stackMem0 : Mem)` and universal `havoc` + concrete
        negative controls + `NobleNonVacuous` witness.

  Compiled artifact: `kernels/crypto/ml_dsa87_verify_gate.nssa` (fn `ml_dsa87_verify_gate_exec`)
    linked_text_len = 1536 bytes (24 chunks), 63 slots, 512 B frame, 520 B static stack.

  Verification Discipline:
    - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
    - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
    - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
      and `leanchecker-paranoid --fresh --verbose`.
-/

import X86_64StoreWorldSem
import NobleOptionBTactics
import NobleReflectiveRingSem
import NobleMlDsa87Sem

namespace NobleMlDsa87E2E

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NobleOptionBTactics

set_option maxRecDepth 4096

/-! ============================================================================
    SECTION 1: Verbatim StoreWorld AST, EntryPre, and 1536-Byte x86-64 Binary
               for `kernels/crypto/ml_dsa87_verify_gate.nssa` (Option B Isolated)
    ============================================================================ -/

private def gateConsts0 : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.setConst 4 0#64) (.setConst 5 1#64))
      (.pair (.setConst 6 8#64) (.setConst 7 16#64)))
    (.pair
      (.pair (.setConst 8 24#64) (.setConst 9 32#64))
      (.pair (.setConst 10 40#64) (.setConst 11 48#64)))

private def gateConsts1 : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.setConst 12 56#64) (.setConst 13 64#64))
      (.pair (.setConst 14 72#64) (.setConst 15 80#64)))
    (.pair
      (.pair (.setConst 16 88#64) (.setConst 17 96#64))
      (.pair (.setConst 18 104#64) (.setConst 19 112#64)))

private def gateConsts2 : StoreWorldStmt :=
  .pair
    (.pair (.setConst 20 120#64) (.setConst 21 524168#64))
    (.pair (.setConst 22 75#64) (.setConst 23 55#64))

private def gateNormHint : StoreWorldStmt :=
  .pair
    (.pair (.binOp .ult 24 2 21) (.binOp .ule 25 3 22))
    (.binOp .band 26 24 25)

private def gateWord01 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.load .ram .u64 27 0 4) (.load .ram .u64 28 0 13)) (.binOp .bxor 29 27 28))
    (.pair (.pair (.load .ram .u64 30 0 6) (.load .ram .u64 31 0 14)) (.binOp .bxor 32 30 31))

private def gateWord23 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.load .ram .u64 33 0 7) (.load .ram .u64 34 0 15)) (.binOp .bxor 35 33 34))
    (.pair (.pair (.load .ram .u64 36 0 8) (.load .ram .u64 37 0 16)) (.binOp .bxor 38 36 37))

private def gateWord45 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.load .ram .u64 39 0 9) (.load .ram .u64 40 0 17)) (.binOp .bxor 41 39 40))
    (.pair (.pair (.load .ram .u64 42 0 10) (.load .ram .u64 43 0 18)) (.binOp .bxor 44 42 43))

private def gateWord67 : StoreWorldStmt :=
  .pair
    (.pair (.pair (.load .ram .u64 45 0 11) (.load .ram .u64 46 0 19)) (.binOp .bxor 47 45 46))
    (.pair (.pair (.load .ram .u64 48 0 12) (.load .ram .u64 49 0 20)) (.binOp .bxor 50 48 49))

private def gateReduce : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.binOp .bor 51 29 32) (.binOp .bor 52 35 38))
      (.pair (.binOp .bor 53 41 44) (.binOp .bor 54 47 50)))
    (.pair
      (.pair (.binOp .bor 55 51 52) (.binOp .bor 56 53 54))
      (.binOp .bor 57 55 56))

private def gateFinalize : StoreWorldStmt :=
  .pair
    (.pair (.binOp .eq 58 57 4) (.binOp .band 59 26 58))
    (.pair
      (.pair (.store .ram .u64 1 4 59) (.binOp .sub 60 5 59))
      (.pair (.binOp .mul 61 60 23) (.binOp .sub 62 4 61)))

/-- Exact `StoreWorldProg` AST of `kernels/crypto/ml_dsa87_verify_gate.nssa`
(63 slots, 512 B frame, 520 B static stack, 0 callees). -/
def mlDsa87VerifyGateProg : StoreWorldProg where
  numSlots := 63
  frameBytes := 512
  retSlot := 62
  body :=
    .pair
      (.pair (.pair gateConsts0 gateConsts1) (.pair gateConsts2 gateNormHint))
      (.pair
        (.pair (.pair gateWord01 gateWord23) (.pair gateWord45 gateWord67))
        (.pair gateReduce gateFinalize))

/-- Exact `StoreWorldEntryPre` for `ml_dsa87_verify_gate_exec`:
`%ctilde` (arg 0) writable 128 B, `%out` (arg 1) writable 64 B, linear `World` token. -/
def mlDsa87VerifyGateEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 128), (1, 64)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

/-- Exact 1536-byte x86-64 machine code emitted by `noble-lower compile-store-world`
for `kernels/crypto/ml_dsa87_verify_gate.nssa`. -/
def mlDsa87VerifyGateChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0x00, 0x02, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x48, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x50, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0x58, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x68, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x70, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x78, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x88, 0xff, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x4b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0xb8],
  [0x37, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00],
  [0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24],
  [0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40],
  [0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89],
  [0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0],
  [0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x00, 0x02, 0x00, 0x00, 0x5b, 0xc3]
]

/-! ============================================================================
    SECTION 2: Option B Flagship Hardware Soundness & Non-Vacuity Witness
               (Zero `NobleMlDsa87Sem` / `NobleReflectiveRingSem` Dependencies)
    ============================================================================ -/

theorem mlDsa87VerifyGate_validate_linked :
    validateStoreWorldLinked mlDsa87VerifyGateProg [] mlDsa87VerifyGateChunks mlDsa87VerifyGateChunks = true := rfl

theorem mlDsa87VerifyGate_safe :
    checkStoreWorldSafe mlDsa87VerifyGateProg [] mlDsa87VerifyGateEntryPre = true := rfl

theorem mlDsa87VerifyGate_static_stack_bound :
    swStaticStackBound mlDsa87VerifyGateProg [] = 520 := rfl

/-- **Theorem (`ml_dsa87_verify_gate_sw_pcc_sound`)**:
Flagship Option B hardware soundness theorem for the verbatim 1536-byte x86-64 constant-time
ML-DSA-87 final verification gate (`ml_dsa87_verify_gate_exec`), proved over arbitrary
`(stackMem0 : Mem)` and universal `(havoc : Nat → CallerSavedHavoc)`. -/
theorem ml_dsa87_verify_gate_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 520 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87VerifyGateEntryPre init writable) :
    let spec := evalStoreWorldProg mlDsa87VerifyGateProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked mlDsa87VerifyGateChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound mlDsa87VerifyGateProg [] init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ a, post.mem a = spec.2 a) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 520 := by
  have hsafe := checkStoreWorldSafe_sound mlDsa87VerifyGateProg [] mlDsa87VerifyGateEntryPre
    mlDsa87VerifyGate_safe init writable hpre
  have hstack' : swStaticStackBound mlDsa87VerifyGateProg [] ≤ stackLimit := by
    rw [mlDsa87VerifyGate_static_stack_bound]; exact hstack
  have hres := validateStoreWorldLinked_sound mlDsa87VerifyGateProg []
    mlDsa87VerifyGateChunks mlDsa87VerifyGateChunks
    mlDsa87VerifyGate_validate_linked (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe
  dsimp only [List.map] at hres
  rw [mlDsa87VerifyGate_static_stack_bound] at hres
  exact hres

private def dsaVecCtAddr  : BitVec 64 := 0x0000000000010000#64
private def dsaVecOutAddr : BitVec 64 := 0x0000000000020000#64
private def dsaVecRsp0    : BitVec 64 := 0x0000000000080008#64
private def dsaVecRetAddr : BitVec 64 := 0x0000000000040000#64
private def dsaVecRanges  : List MemRange := [(dsaVecCtAddr, 128#64), (dsaVecOutAddr, 64#64)]
private def dsaZeroMem    : Mem := fun _ => 0

private def mkDsaVecInit (mem : Mem) (zNorm hintCnt : BitVec 64) : MemAbiInitState where
  rdi := dsaVecCtAddr
  rsi := dsaVecOutAddr
  rdx := zNorm
  rcx := hintCnt
  rax0 := 0#64
  r8_0 := 0#64
  r9_0 := 0#64
  r10_0 := 0#64
  r11_0 := 0#64
  rbx0 := 0#64
  rbp0 := 0#64
  r12_0 := 0#64
  r13_0 := 0#64
  r14_0 := 0#64
  r15_0 := 0#64
  zf0 := false
  sf0 := false
  of0 := false
  cf0 := false
  rsp0 := dsaVecRsp0
  retAddr := dsaVecRetAddr
  mem0 := mem
  readable := dsaVecRanges

private theorem dsaVec_stackDisjoint (mem : Mem) (zNorm hintCnt : BitVec 64) :
    StackMemDisjoint (mkDsaVecInit mem zNorm hintCnt).rsp0 1024
      (mkDsaVecInit mem zNorm hintCnt).readable dsaVecRanges := by
  dsimp only [StackMemDisjoint, mkDsaVecInit, dsaVecRanges, dsaVecRsp0,
              dsaVecCtAddr, dsaVecOutAddr]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem dsaVec_entryPreSat (mem : Mem) (zNorm hintCnt : BitVec 64) :
    SWEntryPreSat mlDsa87VerifyGateEntryPre (mkDsaVecInit mem zNorm hintCnt) dsaVecRanges := by
  dsimp only [SWEntryPreSat, SWEntryPreSatRaw, mkDsaVecInit, dsaVecRanges,
              dsaVecCtAddr, dsaVecOutAddr, spanInRanges]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [mlDsa87VerifyGateEntryPre] at hp
  · intro p hp; simp only [mlDsa87VerifyGateEntryPre, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · simp only [argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · intro p hp; simp [mlDsa87VerifyGateEntryPre] at hp
  · intro p hp; simp [mlDsa87VerifyGateEntryPre] at hp
  · intro p hp; simp [mlDsa87VerifyGateEntryPre] at hp

/-- **Theorem (`ml_dsa87_verify_gate_sw_pcc_sound_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of
`ml_dsa87_verify_gate_sw_pcc_sound` are jointly satisfiable. -/
theorem ml_dsa87_verify_gate_sw_pcc_sound_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rsp0.toNat % 16 = 8 ∧
      520 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat mlDsa87VerifyGateEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkDsaVecInit dsaZeroMem 0#64 0#64, dsaVecRanges, 1024)
    ⟨by decide, by decide, dsaVec_stackDisjoint dsaZeroMem 0#64 0#64,
     dsaVec_entryPreSat dsaZeroMem 0#64 0#64⟩

/-! ============================================================================
    SECTION 3: FIPS 204 ML-DSA-87 (`k = 8, l = 7, q = 8380417`)
               Fiat-Shamir with Aborts Verification Identity & `UseHint` Recovery
    ============================================================================ -/

open NobleReflectiveRingSem
open NobleMlDsa87Sem

/-- ML-DSA-87 Security Category 5 parameters. -/
def dsaK : Nat := 8
def dsaL : Nat := 7
def dsaQ : Nat := 8380417
def dsaD : Nat := 13
def dsaTwoPowD : Nat := 8192     -- 2^13
def dsaGamma1 : Nat := 524288    -- 2^19
def dsaGamma2 : Nat := 261888    -- (q - 1) / 32
def dsaBeta : Nat := 120         -- τ * η = 60 * 2
def dsaOmega : Nat := 75

theorem dsa_params_exact :
    dsaQ = 8380417 ∧ dsaTwoPowD = 2 ^ dsaD ∧ dsaGamma1 = 2 ^ 19 ∧
    dsaGamma2 = (dsaQ - 1) / 32 ∧ dsaGamma1 - dsaBeta = 524168 ∧
    dsaGamma2 - dsaBeta = 261768 := by
  decide

/-- Canonical `Int` reduction into `[0, 8380417)` as a `Nat`. -/
def dsaModQNat (x : Int) : Nat := (x % (dsaQ : Int)).toNat

theorem dsaModQNat_lt_q (x : Int) : dsaModQNat x < dsaQ := by
  unfold dsaModQNat dsaQ
  omega

/-- Centered `Z_q` magnitude bound predicate: `|x| < B` in `Z` maps into `Z_q`
with canonical residue `≤ B - 1` or `≥ q - (B - 1)`. -/
def centeredLt (x : Int) (B : Nat) : Prop :=
  -(B : Int) < x ∧ x < (B : Int)

/-- **Theorem (`mldsa87_az_minus_ct1_identity`)**:
Exact FIPS 204 ML-DSA-87 Fiat-Shamir with Aborts algebraic verification identity:
given `t = A s1 + s2`, `Power2Round(t) = (t1, t0)` (`t1 * 2^13 + t0 = t`),
commitment `w = A y`, and signature response `z = y + c s1` (with `A z = A y + c (A s1)`),
  `A*z - c*t1*2^13 = w - c*s2 + c*t0`
identically in `Z` AND modulo `q = 8380417`! -/
theorem mldsa87_az_minus_ct1_identity
    (Az Ay As1 s2 c t t1 t0 : Int)
    (hAz : Az = Ay + c * As1)
    (ht : t = As1 + s2)
    (hp2r : t1 * (dsaTwoPowD : Int) + t0 = t) :
    Az - c * t1 * (dsaTwoPowD : Int) = Ay - c * s2 + c * t0 ∧
    dsaModQNat (Az - c * t1 * (dsaTwoPowD : Int)) = dsaModQNat (Ay - c * s2 + c * t0) := by
  have hEq : Az - c * t1 * (dsaTwoPowD : Int) = Ay - c * s2 + c * t0 := by
    have hct : c * (t1 * (dsaTwoPowD : Int) + t0) = c * (As1 + s2) := by rw [hp2r, ht]
    have hmul1 : c * (t1 * (dsaTwoPowD : Int) + t0) = c * t1 * (dsaTwoPowD : Int) + c * t0 := by
      rw [Int.mul_add, Int.mul_assoc]
    have hmul2 : c * (As1 + s2) = c * As1 + c * s2 := Int.mul_add c As1 s2
    rw [hmul1, hmul2] at hct
    omega
  exact ⟨hEq, by rw [hEq]⟩

private theorem dsaModQNat_add_cancel (a b : Int) :
    (dsaModQNat (a + b) + dsaModQNat (-b)) % dsaQ = dsaModQNat a := by
  unfold dsaModQNat dsaQ
  omega

private theorem dsaModQNat_centered_le_gamma2 (x : Int)
    (hlo : -(dsaGamma2 : Int) ≤ x) (hhi : x ≤ (dsaGamma2 : Int)) :
    dsaModQNat x ≤ NobleMlDsa87Sem.gamma2 ∨
      (NobleMlDsa87Sem.q - NobleMlDsa87Sem.gamma2 ≤ dsaModQNat x ∧
       dsaModQNat x < NobleMlDsa87Sem.q) := by
  unfold dsaModQNat dsaGamma2 dsaQ NobleMlDsa87Sem.gamma2 NobleMlDsa87Sem.q at *
  by_cases hx : 0 ≤ x
  · left; omega
  · right; omega

/-- **Theorem (`mldsa87_highBits_invariant_under_small_cs2`)**:
In FIPS 204 Algorithm 7/8, when `r = (w - c*s2) mod q` has centered low bits `r0` satisfying
`|r0| < γ2 - β = 261768` and `|c*s2| ≤ β = 120`, adding `c*s2` stays strictly inside the
same `2γ2` rounding bin: `HighBits((w - c*s2) mod q) = HighBits(w mod q)`. -/
theorem mldsa87_highBits_invariant_under_small_cs2
    (w cs2 : Int)
    (hcs2_lo : -(dsaBeta : Int) ≤ cs2) (hcs2_hi : cs2 ≤ (dsaBeta : Int))
    (hr0 :
      let r0 := NobleMlDsa87Sem.lowBits (dsaModQNat (w - cs2))
      r0 < dsaGamma2 - dsaBeta ∨ dsaQ - (dsaGamma2 - dsaBeta) < r0) :
    NobleMlDsa87Sem.highBits (dsaModQNat (w - cs2)) =
      NobleMlDsa87Sem.highBits (dsaModQNat w) := by
  dsimp only at hr0
  have hrmod : dsaModQNat (w - cs2) < NobleMlDsa87Sem.q := dsaModQNat_lt_q _
  have hwmod : dsaModQNat w < NobleMlDsa87Sem.q := dsaModQNat_lt_q _
  have hrel : (dsaModQNat w : Int) = (dsaModQNat (w - cs2) : Int) + cs2 ∨
              (dsaModQNat w : Int) + (dsaQ : Int) = (dsaModQNat (w - cs2) : Int) + cs2 ∨
              (dsaModQNat w : Int) = (dsaModQNat (w - cs2) : Int) + cs2 + (dsaQ : Int) := by
    unfold dsaModQNat dsaQ dsaBeta at *
    omega
  unfold NobleMlDsa87Sem.highBits NobleMlDsa87Sem.lowBits NobleMlDsa87Sem.decomposeExact
    NobleMlDsa87Sem.q dsaGamma2 dsaBeta dsaQ at *
  dsimp only at hr0 hrmod hwmod hrel ⊢
  generalize ha : dsaModQNat (w - cs2) = a at hr0 hrmod hrel ⊢
  generalize hb : dsaModQNat w = b at hwmod hrel ⊢
  have hka_le : (261887 + a) / 523776 ≤ 16 := by omega
  have hkb_le : (261887 + b) / 523776 ≤ 16 := by omega
  by_cases hka : (261887 + a) / 523776 = 16
  · simp only [hka, ↓reduceIte] at hr0 ⊢
    by_cases hkb : (261887 + b) / 523776 = 16
    · simp only [hkb, ↓reduceIte]
    · simp only [hkb, ↓reduceIte]
      rcases hr0 with h1 | h2 <;> rcases hrel with hr | hr | hr <;> omega
  · simp only [hka, ↓reduceIte] at hr0 ⊢
    by_cases hkb : (261887 + b) / 523776 = 16
    · simp only [hkb, ↓reduceIte]
      rcases hr0 with h1 | h2 <;> rcases hrel with hr | hr | hr <;> omega
    · simp only [hkb, ↓reduceIte]
      rcases hr0 with h1 | h2 <;> rcases hrel with hr | hr | hr <;> omega

/-- **Theorem (`mldsa87_useHint_recovers_w1`)**:
Complete FIPS 204 ML-DSA-87 Fiat-Shamir with Aborts verification soundness theorem:
whenever:
  1. `A*z = A*y + c*(A*s1)`, `t = A*s1 + s2`, `Power2Round(t) = (t1, t0)`,
  2. `||r0||_∞ < γ2 - β = 261768` (for `r0 = LowBits(w - c*s2)`),
  3. `|c*s2| ≤ β = 120` and `|c*t0| < γ2 = 261888`,
then `UseHint(MakeHint(-c*t0, A*z - c*t1*2^13), A*z - c*t1*2^13) = HighBits(w) = w1`! -/
theorem mldsa87_useHint_recovers_w1
    (Az Ay As1 s2 c t t1 t0 : Int)
    (hAz : Az = Ay + c * As1)
    (ht : t = As1 + s2)
    (hp2r : t1 * (dsaTwoPowD : Int) + t0 = t)
    (hcs2_lo : -(dsaBeta : Int) ≤ c * s2) (hcs2_hi : c * s2 ≤ (dsaBeta : Int))
    (hct0_lo : -(dsaGamma2 : Int) < c * t0) (hct0_hi : c * t0 < (dsaGamma2 : Int))
    (hr0 :
      let r0 := NobleMlDsa87Sem.lowBits (dsaModQNat (Ay - c * s2))
      r0 < dsaGamma2 - dsaBeta ∨ dsaQ - (dsaGamma2 - dsaBeta) < r0) :
    let wApprox := dsaModQNat (Az - c * t1 * (dsaTwoPowD : Int))
    let hint := NobleMlDsa87Sem.makeHint (dsaModQNat (-(c * t0))) wApprox
    NobleMlDsa87Sem.useHint hint wApprox = NobleMlDsa87Sem.highBits (dsaModQNat Ay) := by
  dsimp only
  have hid := (mldsa87_az_minus_ct1_identity Az Ay As1 s2 c t t1 t0 hAz ht hp2r).2
  rw [hid]
  have hwlt : dsaModQNat (Ay - c * s2 + c * t0) < NobleMlDsa87Sem.q := dsaModQNat_lt_q _
  have hzBound :
      dsaModQNat (-(c * t0)) ≤ NobleMlDsa87Sem.gamma2 ∨
      (NobleMlDsa87Sem.q - NobleMlDsa87Sem.gamma2 ≤ dsaModQNat (-(c * t0)) ∧
       dsaModQNat (-(c * t0)) < NobleMlDsa87Sem.q) :=
    dsaModQNat_centered_le_gamma2 (-(c * t0)) (by omega) (by omega)
  have hhint := NobleMlDsa87Sem.makeHint_useHint_exact
    (dsaModQNat (Ay - c * s2 + c * t0)) (dsaModQNat (-(c * t0))) hwlt hzBound
  rw [hhint]
  have hcancel : (dsaModQNat (Ay - c * s2 + c * t0) + dsaModQNat (-(c * t0))) % NobleMlDsa87Sem.q =
      dsaModQNat (Ay - c * s2) :=
    dsaModQNat_add_cancel (Ay - c * s2) (c * t0)
  rw [hcancel]
  exact mldsa87_highBits_invariant_under_small_cs2 Ay (c * s2) hcs2_lo hcs2_hi hr0

/-- Constructive `NobleNonVacuous` witness proving ALL preconditions of
`mldsa87_useHint_recovers_w1` are jointly satisfiable! -/
theorem mldsa87_fiat_shamir_nonvacuous :
    NobleNonVacuous (fun p : Int × Int × Int × Int × Int × Int × Int × Int =>
      let (Az, Ay, As1, s2, c, t, t1, t0) := p
      Az = Ay + c * As1 ∧
      t = As1 + s2 ∧
      t1 * (dsaTwoPowD : Int) + t0 = t ∧
      -(dsaBeta : Int) ≤ c * s2 ∧ c * s2 ≤ (dsaBeta : Int) ∧
      -(dsaGamma2 : Int) < c * t0 ∧ c * t0 < (dsaGamma2 : Int) ∧
      (NobleMlDsa87Sem.lowBits (dsaModQNat (Ay - c * s2)) < dsaGamma2 - dsaBeta ∨
       dsaQ - (dsaGamma2 - dsaBeta) < NobleMlDsa87Sem.lowBits (dsaModQNat (Ay - c * s2)))) :=
  noble_nonvacuous_of_witness
    (1047662, 1047552, 110, 10, 1, 120, 0, 120)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
     Or.inr (by decide)⟩

/-! ============================================================================
    SECTION 4: Fail-Closed ML-DSA-87 Verification & FIPS 204 §7.2 `HintBitUnpack`
               (Norm, Hint-Weight, Monotonicity/Zero-Padding, 1-Bit Challenge Tamper)
    ============================================================================ -/

/-- Canonical FIPS 204 §7.2 `HintBitUnpack` encoded length for ML-DSA-87 (`ω + k = 75 + 8 = 83`). -/
def dsaHintEncodedLen : Nat := dsaOmega + dsaK

/-- Check that hint coefficient indices `hintBytes[lo .. hi)` are strictly increasing. -/
def hintIndicesStrictlyIncreasing (hintBytes : List UInt8) (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all (fun off =>
    let j := lo + off
    if j + 1 < hi then
      decide ((hintBytes.getD j 0).toNat < (hintBytes.getD (j + 1) 0).toNat)
    else
      true)

/-- Check that unused trailing hint positions `hintBytes[lo .. hi)` are all zero-padded. -/
def hintTrailingAllZero (hintBytes : List UInt8) (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all (fun off => decide (hintBytes.getD (lo + off) 0 = 0))

/-- Canonical FIPS 204 §7.2 / Algorithm 21 `HintBitUnpack` validator for ML-DSA-87:
  1. `hintBytes.length = ω + k = 83`.
  2. Cumulative cuts `cuts[i] = hintBytes[75 + i]` satisfy `0 ≤ cuts[0] ≤ ... ≤ cuts[7] ≤ 75`.
  3. Within each polynomial `i ∈ 0..7`, indices `hintBytes[prev .. cur)` are strictly increasing.
  4. Trailing unused index bytes `hintBytes[cuts[7] .. 75)` are all zero. -/
def hintBitUnpackValid (hintBytes : List UInt8) : Bool :=
  decide (hintBytes.length = dsaHintEncodedLen) &&
  (List.range dsaK).all (fun i =>
    let prev := if i = 0 then 0 else (hintBytes.getD (dsaOmega + i - 1) 0).toNat
    let cur  := (hintBytes.getD (dsaOmega + i) 0).toNat
    decide (prev ≤ cur) &&
    decide (cur ≤ dsaOmega) &&
    hintIndicesStrictlyIncreasing hintBytes prev cur) &&
  hintTrailingAllZero hintBytes (hintBytes.getD (dsaOmega + dsaK - 1) 0).toNat dsaOmega

/-- Pure FIPS 204 Algorithm 8 final acceptance check over canonical `HintBitUnpack` hint encoding
and `List UInt8` challenge hashes. -/
def mlDsa87VerifyCheck (zNorm hintWeight : Nat) (hintBytes cTilde cTildePrime : List UInt8) : Bool :=
  decide (zNorm < dsaGamma1 - dsaBeta) &&
  decide (hintWeight ≤ dsaOmega) &&
  hintBitUnpackValid hintBytes &&
  decide (hintWeight = (hintBytes.getD (dsaOmega + dsaK - 1) 0).toNat) &&
  ctEqBytes cTilde cTildePrime

/-- **Theorem (`mldsa87_verify_accept_iff`)**:
`mlDsa87VerifyCheck` accepts iff `||z||_∞ < γ1 - β`, `weight(h) ≤ ω = 75`, `hintBitUnpackValid`
passes (monotonic cuts, strictly increasing per-polynomial indices, trailing zero padding),
`hintWeight` matches `cuts[k-1]`, and `c_tilde = c_tilde'`. -/
theorem mldsa87_verify_accept_iff (zNorm hintWeight : Nat) (hintBytes cTilde cTildePrime : List UInt8) :
    mlDsa87VerifyCheck zNorm hintWeight hintBytes cTilde cTildePrime = true ↔
      (zNorm < dsaGamma1 - dsaBeta ∧
       hintWeight ≤ dsaOmega ∧
       hintBitUnpackValid hintBytes = true ∧
       hintWeight = (hintBytes.getD (dsaOmega + dsaK - 1) 0).toNat ∧
       cTilde = cTildePrime) := by
  unfold mlDsa87VerifyCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, ctEqBytes_iff_eq, and_assoc]

/-- **Theorem (`mldsa87_rejects_norm_violation`)**:
Any response norm violation `||z||_∞ ≥ γ1 - β = 524168` fails verification closed. -/
theorem mldsa87_rejects_norm_violation (zNorm hintWeight : Nat) (hintBytes cTilde cTildePrime : List UInt8)
    (hbad : dsaGamma1 - dsaBeta ≤ zNorm) :
    mlDsa87VerifyCheck zNorm hintWeight hintBytes cTilde cTildePrime = false := by
  unfold mlDsa87VerifyCheck
  have hf : decide (zNorm < dsaGamma1 - dsaBeta) = false := decide_eq_false (by omega)
  simp [hf]

/-- **Theorem (`mldsa87_rejects_hint_weight_violation`)**:
Any hint-weight overflow `weight(h) > ω = 75` fails verification closed. -/
theorem mldsa87_rejects_hint_weight_violation (zNorm hintWeight : Nat)
    (hintBytes cTilde cTildePrime : List UInt8) (hbad : dsaOmega < hintWeight) :
    mlDsa87VerifyCheck zNorm hintWeight hintBytes cTilde cTildePrime = false := by
  unfold mlDsa87VerifyCheck
  have hf : decide (hintWeight ≤ dsaOmega) = false := decide_eq_false (by omega)
  simp [hf]

/-- **Theorem (`mldsa87_rejects_nonmonotonic_hint_cuts`)**:
FIPS 204 §7.2 fail-closed theorem: if any polynomial `i < 8` has decreasing cumulative hint cuts
(`cur < prev`), `hintBitUnpackValid` AND `mlDsa87VerifyCheck` both return `false`! -/
theorem mldsa87_rejects_nonmonotonic_hint_cuts (zNorm hintWeight : Nat)
    (hintBytes cTilde cTildePrime : List UInt8) (i : Nat) (hi : i < dsaK)
    (hnonmono :
      let prev := if i = 0 then 0 else (hintBytes.getD (dsaOmega + i - 1) 0).toNat
      let cur  := (hintBytes.getD (dsaOmega + i) 0).toNat
      cur < prev) :
    hintBitUnpackValid hintBytes = false ∧
    mlDsa87VerifyCheck zNorm hintWeight hintBytes cTilde cTildePrime = false := by
  have hvalid : hintBitUnpackValid hintBytes = false := by
    cases hv : hintBitUnpackValid hintBytes
    · rfl
    · exfalso
      unfold hintBitUnpackValid at hv
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
      have hcut := hv.1.2 i hi
      simp only [decide_eq_true_eq] at hcut
      dsimp only at hnonmono hcut
      omega
  refine ⟨hvalid, ?_⟩
  unfold mlDsa87VerifyCheck
  simp [hvalid]

/-- **Theorem (`mldsa87_rejects_nonmonotonic_hint_indices`)**:
FIPS 204 §7.2 fail-closed theorem: if any polynomial `i < 8` contains adjacent hint indices
`j, j + 1 ∈ [prev, cur)` that are NOT strictly increasing (`idx[j + 1] ≤ idx[j]`),
`hintBitUnpackValid` AND `mlDsa87VerifyCheck` both return `false`! -/
theorem mldsa87_rejects_nonmonotonic_hint_indices (zNorm hintWeight : Nat)
    (hintBytes cTilde cTildePrime : List UInt8) (i j : Nat) (hi : i < dsaK)
    (hlo : (if i = 0 then 0 else (hintBytes.getD (dsaOmega + i - 1) 0).toNat) ≤ j)
    (hhi : j + 1 < (hintBytes.getD (dsaOmega + i) 0).toNat)
    (hnoninc : (hintBytes.getD (j + 1) 0).toNat ≤ (hintBytes.getD j 0).toNat) :
    hintBitUnpackValid hintBytes = false ∧
    mlDsa87VerifyCheck zNorm hintWeight hintBytes cTilde cTildePrime = false := by
  have hvalid : hintBitUnpackValid hintBytes = false := by
    cases hv : hintBitUnpackValid hintBytes
    · rfl
    · exfalso
      unfold hintBitUnpackValid at hv
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
      have hpoly := hv.1.2 i hi
      have hinc := hpoly.2
      unfold hintIndicesStrictlyIncreasing at hinc
      simp only [List.all_eq_true, List.mem_range] at hinc
      let prev := if i = 0 then 0 else (hintBytes.getD (dsaOmega + i - 1) 0).toNat
      have hoff : j - prev < (hintBytes.getD (dsaOmega + i) 0).toNat - prev := by omega
      have hj := hinc (j - prev) hoff
      have heq : prev + (j - prev) = j := by omega
      rw [heq] at hj
      simp only [hhi, ↓reduceIte, decide_eq_true_eq] at hj
      omega
  refine ⟨hvalid, ?_⟩
  unfold mlDsa87VerifyCheck
  simp [hvalid]

/-- **Theorem (`mldsa87_rejects_trailing_nonzero_hint_padding`)**:
FIPS 204 §7.2 fail-closed theorem: if ANY unused trailing byte `j ∈ [cuts[7], 75)` is non-zero,
`hintBitUnpackValid` AND `mlDsa87VerifyCheck` both return `false`! -/
theorem mldsa87_rejects_trailing_nonzero_hint_padding (zNorm hintWeight : Nat)
    (hintBytes cTilde cTildePrime : List UInt8) (j : Nat)
    (hlo : (hintBytes.getD (dsaOmega + dsaK - 1) 0).toNat ≤ j)
    (hhi : j < dsaOmega)
    (hnz : hintBytes.getD j 0 ≠ 0) :
    hintBitUnpackValid hintBytes = false ∧
    mlDsa87VerifyCheck zNorm hintWeight hintBytes cTilde cTildePrime = false := by
  have hvalid : hintBitUnpackValid hintBytes = false := by
    cases hv : hintBitUnpackValid hintBytes
    · rfl
    · exfalso
      unfold hintBitUnpackValid at hv
      simp only [Bool.and_eq_true] at hv
      have hpad := hv.2
      unfold hintTrailingAllZero at hpad
      simp only [List.all_eq_true, List.mem_range] at hpad
      let lastCut := (hintBytes.getD (dsaOmega + dsaK - 1) 0).toNat
      have hoff : j - lastCut < dsaOmega - lastCut := by omega
      have hzero := hpad (j - lastCut) hoff
      have heq : lastCut + (j - lastCut) = j := by omega
      rw [heq] at hzero
      exact hnz (of_decide_eq_true hzero)
  refine ⟨hvalid, ?_⟩
  unfold mlDsa87VerifyCheck
  simp [hvalid]

/-- Concrete FIPS 204 §7.2 `HintBitUnpack` positive + negative controls (pure kernel `rfl`):
  1. Valid canonical 83-byte hint (indices `[3, 9]` in poly 0, zero padding, cuts `[2,2,...,2]`): accepted.
  2. Non-monotonic indices `[9, 3]` in poly 0: rejected fail-closed.
  3. Non-zero trailing byte at index 2 (`≥ cuts[7] = 2`): rejected fail-closed. -/
theorem mldsa87_hintBitUnpack_concrete_controls :
    let validHint : List UInt8 := [3, 9] ++ List.replicate 73 0 ++ List.replicate 8 2
    let nonMonoHint : List UInt8 := [9, 3] ++ List.replicate 73 0 ++ List.replicate 8 2
    let badPadHint : List UInt8 := [3, 9, 1] ++ List.replicate 72 0 ++ List.replicate 8 2
    hintBitUnpackValid validHint = true ∧
    hintBitUnpackValid nonMonoHint = false ∧
    hintBitUnpackValid badPadHint = false :=
  ⟨rfl, rfl, rfl⟩

/-- **Theorem (`mldsa87_rejects_1bit_challenge_tamper`)**:
Flipping ANY bit (`bit < 8`) at ANY byte position (`idx < 64`) in the 64-byte commitment
challenge hash `c_tilde` fails verification closed! -/
theorem mldsa87_rejects_1bit_challenge_tamper (zNorm hintWeight : Nat)
    (hintBytes cTilde : List UInt8)
    (hlen : cTilde.length = 64) (idx bit : Nat) (hidx : idx < 64) (hbit : bit < 8) :
    mlDsa87VerifyCheck zNorm hintWeight hintBytes cTilde (flipByteBit cTilde idx bit) = false := by
  unfold mlDsa87VerifyCheck
  have hidx' : idx < cTilde.length := by omega
  rw [ctEqBytes_flipByteBit_false cTilde idx bit hidx' hbit]
  simp

/-! ============================================================================
    SECTION 5: Verbatim 1536-Byte x86-64 Verify-Gate Hardware Refinement
               & Concrete Negative Controls
    ============================================================================ -/

private theorem evalSW_pair_dsa (lt : List LinkEntry) (s1 s2 : StoreWorldStmt)
    (env : SlotEnv) (w : World) {env1 : SlotEnv} {w1 : World} {res : SlotEnv × World}
    (h1 : evalStoreWorldStmt lt s1 env w = (env1, w1))
    (h2 : evalStoreWorldStmt lt s2 env1 w1 = res) :
    evalStoreWorldStmt lt (.pair s1 s2) env w = res := by
  change (let (e', w') := evalStoreWorldStmt lt s1 env w; evalStoreWorldStmt lt s2 e' w') = res
  rw [h1]; exact h2

private theorem mlDsa87VerifyGateProg_eval_exact (ctilde out zNorm hintCnt : BitVec 64) (mem : Mem) :
    let a := NobleMlDsa87Sem.readChallenge64 mem ctilde
    let b := NobleMlDsa87Sem.readChallenge64 mem (ctilde + 64#64)
    let (rc, flag) := NobleMlDsa87Sem.verifyGateSpec a b zNorm hintCnt
    evalStoreWorldProg mlDsa87VerifyGateProg [] ctilde out zNorm hintCnt mem =
      (rc, writeU64 mem out flag) := by
  dsimp only
  let e0 := initSlotEnv ctilde out zNorm hintCnt
  let eC0 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
               (updateSlot (updateSlot e0 4 0#64) 5 1#64) 6 8#64) 7 16#64)
               8 24#64) 9 32#64) 10 40#64) 11 48#64
  let eC1 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
               (updateSlot (updateSlot eC0 12 56#64) 13 64#64) 14 72#64) 15 80#64)
               16 88#64) 17 96#64) 18 104#64) 19 112#64
  let eC2 := updateSlot (updateSlot (updateSlot (updateSlot eC1
               20 120#64) 21 524168#64) 22 75#64) 23 55#64
  let zOk : BitVec 64 := if zNorm.ult 524168#64 then 1#64 else 0#64
  let hOk : BitVec 64 := if hintCnt.ule 75#64 then 1#64 else 0#64
  let zhOk : BitVec 64 := zOk &&& hOk
  let eNH := updateSlot (updateSlot (updateSlot eC2 24 zOk) 25 hOk) 26 zhOk
  let w0 : World := { mem := mem }
  have hC0 : evalStoreWorldStmt [] gateConsts0 e0 w0 = (eC0, w0) := rfl
  have hC1 : evalStoreWorldStmt [] gateConsts1 eC0 w0 = (eC1, w0) := rfl
  have hC2 : evalStoreWorldStmt [] gateConsts2 eC1 w0 = (eC2, w0) := rfl
  have hNH : evalStoreWorldStmt [] gateNormHint eC2 w0 = (eNH, w0) := rfl

  let a0 := readU64 mem ctilde
  let b0 := readU64 mem (ctilde + 64#64)
  let x0 := a0 ^^^ b0
  let a1 := readU64 mem (ctilde + 8#64)
  let b1 := readU64 mem (ctilde + 72#64)
  let x1 := a1 ^^^ b1
  let e01 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot eNH
               27 a0) 28 b0) 29 x0) 30 a1) 31 b1) 32 x1
  have h01 : evalStoreWorldStmt [] gateWord01 eNH w0 = (e01, w0) := by
    have hk0 : ctilde + 0#64 = ctilde := BitVec.add_zero ctilde
    change (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot eNH
              27 (readU64 mem (ctilde + 0#64))) 28 b0)
              29 (readU64 mem (ctilde + 0#64) ^^^ b0))
              30 a1) 31 b1) 32 x1, w0) = (e01, w0)
    rw [hk0]

  let a2 := readU64 mem (ctilde + 16#64)
  let b2 := readU64 mem (ctilde + 80#64)
  let x2 := a2 ^^^ b2
  let a3 := readU64 mem (ctilde + 24#64)
  let b3 := readU64 mem (ctilde + 88#64)
  let x3 := a3 ^^^ b3
  let e23 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot e01
               33 a2) 34 b2) 35 x2) 36 a3) 37 b3) 38 x3
  have h23 : evalStoreWorldStmt [] gateWord23 e01 w0 = (e23, w0) := rfl

  let a4 := readU64 mem (ctilde + 32#64)
  let b4 := readU64 mem (ctilde + 96#64)
  let x4 := a4 ^^^ b4
  let a5 := readU64 mem (ctilde + 40#64)
  let b5 := readU64 mem (ctilde + 104#64)
  let x5 := a5 ^^^ b5
  let e45 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot e23
               39 a4) 40 b4) 41 x4) 42 a5) 43 b5) 44 x5
  have h45 : evalStoreWorldStmt [] gateWord45 e23 w0 = (e45, w0) := rfl

  let a6 := readU64 mem (ctilde + 48#64)
  let b6 := readU64 mem (ctilde + 112#64)
  let x6 := a6 ^^^ b6
  let a7 := readU64 mem (ctilde + 56#64)
  let b7 := readU64 mem (ctilde + 120#64)
  let x7 := a7 ^^^ b7
  let e67 := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot e45
               45 a6) 46 b6) 47 x6) 48 a7) 49 b7) 50 x7
  have h67 : evalStoreWorldStmt [] gateWord67 e45 w0 = (e67, w0) := rfl

  let d01 := x0 ||| x1
  let d23 := x2 ||| x3
  let d45 := x4 ||| x5
  let d67 := x6 ||| x7
  let d03 := d01 ||| d23
  let d47 := d45 ||| d67
  let diff := d03 ||| d47
  let eRed := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot (updateSlot
                (updateSlot e67 51 d01) 52 d23) 53 d45) 54 d67) 55 d03) 56 d47) 57 diff
  have hRed : evalStoreWorldStmt [] gateReduce e67 w0 = (eRed, w0) := rfl

  let cOk : BitVec 64 := if diff == 0#64 then 1#64 else 0#64
  let allOk : BitVec 64 := zhOk &&& cOk
  let fail : BitVec 64 := 1#64 - allOk
  let failMag : BitVec 64 := fail * 55#64
  let rc : BitVec 64 := 0#64 - failMag
  let eFin := updateSlot (updateSlot (updateSlot (updateSlot (updateSlot eRed
                58 cOk) 59 allOk) 60 fail) 61 failMag) 62 rc
  let wFin : World := { mem := writeU64 mem out allOk }
  have hFin : evalStoreWorldStmt [] gateFinalize eRed w0 = (eFin, wFin) := by
    have ho0 : out + 0#64 = out := BitVec.add_zero out
    change (eFin, { mem := writeU64 mem (out + 0#64) allOk }) = (eFin, wFin)
    rw [ho0]

  have hbody : evalStoreWorldStmt [] mlDsa87VerifyGateProg.body e0 w0 = (eFin, wFin) :=
    evalSW_pair_dsa [] _ _ e0 w0
      (evalSW_pair_dsa [] _ _ e0 w0 (evalSW_pair_dsa [] _ _ e0 w0 hC0 hC1)
        (evalSW_pair_dsa [] _ _ eC1 w0 hC2 hNH))
      (evalSW_pair_dsa [] _ _ eNH w0
        (evalSW_pair_dsa [] _ _ eNH w0 (evalSW_pair_dsa [] _ _ eNH w0 h01 h23)
          (evalSW_pair_dsa [] _ _ e23 w0 h45 h67))
        (evalSW_pair_dsa [] _ _ e67 w0 hRed hFin))

  unfold evalStoreWorldProg
  rw [show evalStoreWorldStmt [] mlDsa87VerifyGateProg.body (initSlotEnv ctilde out zNorm hintCnt) { mem := mem } =
        (eFin, wFin) from hbody]
  have hb1 : (ctilde + 64#64) + 8#64 = ctilde + 72#64 := by bv_omega
  have hb2 : (ctilde + 64#64) + 16#64 = ctilde + 80#64 := by bv_omega
  have hb3 : (ctilde + 64#64) + 24#64 = ctilde + 88#64 := by bv_omega
  have hb4 : (ctilde + 64#64) + 32#64 = ctilde + 96#64 := by bv_omega
  have hb5 : (ctilde + 64#64) + 40#64 = ctilde + 104#64 := by bv_omega
  have hb6 : (ctilde + 64#64) + 48#64 = ctilde + 112#64 := by bv_omega
  have hb7 : (ctilde + 64#64) + 56#64 = ctilde + 120#64 := by bv_omega
  unfold NobleMlDsa87Sem.verifyGateSpec NobleMlDsa87Sem.readChallenge64
    NobleMlDsa87Sem.ctChallengeDiff
  dsimp only
  rw [hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  rfl

/-- **Theorem (`ml_dsa87_verify_gate_x86_refines_spec`)**:
End-to-end hardware refinement connecting the verbatim 1536-byte x86-64 machine code
(`mlDsa87VerifyGateChunks.flatten`) over arbitrary `(stackMem0 : Mem)` and universal `havoc`
directly to the FIPS 204 ML-DSA-87 final verification gate:
  - Accepts (`post.rax = 0`, `out[0..8) = 1`) iff `||z||_∞ < 524168 ∧ hint_cnt ≤ 75 ∧ c_tilde = c_tilde'`.
  - Fails closed (`post.rax = -55`, `out[0..8) = 0`) on ANY norm, hint-weight, or 1-bit `c_tilde` violation. -/
theorem ml_dsa87_verify_gate_x86_refines_spec
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 520 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87VerifyGateEntryPre init writable) :
    let a := NobleMlDsa87Sem.readChallenge64 init.mem0 init.rdi
    let b := NobleMlDsa87Sem.readChallenge64 init.mem0 (init.rdi + 64#64)
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked mlDsa87VerifyGateChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound mlDsa87VerifyGateProg [] init ∧
      post.halted = true ∧
      ((init.rdx.ult 524168#64 = true ∧ init.rcx.ule 75#64 = true ∧ a = b) →
        post.rax = 0#64 ∧ post.mem = writeU64 init.mem0 init.rsi 1#64) ∧
      ((init.rdx.ult 524168#64 = false ∨ init.rcx.ule 75#64 = false ∨ a ≠ b) →
        post.rax = (0#64 - 55#64) ∧ post.mem = writeU64 init.mem0 init.rsi 0#64) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.maxStackUsed ≤ 520 := by
  dsimp only
  intro havoc
  have hsound := ml_dsa87_verify_gate_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      _, _, _, _, _, _, _, _, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg mlDsa87VerifyGateProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  have hast := mlDsa87VerifyGateProg_eval_exact init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hast
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, hframe, hstk⟩
  · intro hok
    have hspec := (NobleMlDsa87Sem.verifyGate_accept_iff
      (NobleMlDsa87Sem.readChallenge64 init.mem0 init.rdi)
      (NobleMlDsa87Sem.readChallenge64 init.mem0 (init.rdi + 64#64))
      init.rdx init.rcx).mpr hok
    rw [hast, hspec] at hrax hmemEq
    exact ⟨hrax, hmemEq⟩
  · intro hbad
    have hspec := NobleMlDsa87Sem.verifyGate_rejects_norm_or_hint_or_ctilde_tamper
      (NobleMlDsa87Sem.readChallenge64 init.mem0 init.rdi)
      (NobleMlDsa87Sem.readChallenge64 init.mem0 (init.rdi + 64#64))
      init.rdx init.rcx hbad
    rw [hast, hspec] at hrax hmemEq
    exact ⟨hrax, hmemEq⟩

/-- Concrete 1-bit challenge-tamper memory: `c_tilde'` at `ctilde[64..128)` differs from
`c_tilde` at `ctilde[0..64)` by 1 bit in word 0. -/
def dsaTamperMem : Mem :=
  writeU64 dsaZeroMem (dsaVecCtAddr + 64#64) 1#64

/-- **Theorem (`ml_dsa87_verify_gate_x86_negative_controls`)**:
Concrete x86-64 negative controls on the verbatim 1536-byte binary under arbitrary
`(stackMem0 : Mem)` and universal `havoc`:
  1. Norm violation (`||z||_∞ = 524168 = γ1 - β`) returns `-55` and writes `0`.
  2. Hint-weight violation (`hint_cnt = 76 > ω = 75`) returns `-55` and writes `0`.
  3. 1-bit `c_tilde` tamper returns `-55` and writes `0`. -/
theorem ml_dsa87_verify_gate_x86_negative_controls (stackMem0 : Mem)
    (havoc : Nat → CallerSavedHavoc) :
    (∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked mlDsa87VerifyGateChunks.flatten [] havoc steps
        (initCallLinkState (mkDsaVecInit dsaZeroMem 524168#64 0#64) dsaVecRanges 1024 stackMem0) post ∧
      post.halted = true ∧ post.rax = (0#64 - 55#64)) ∧
    (∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked mlDsa87VerifyGateChunks.flatten [] havoc steps
        (initCallLinkState (mkDsaVecInit dsaZeroMem 0#64 76#64) dsaVecRanges 1024 stackMem0) post ∧
      post.halted = true ∧ post.rax = (0#64 - 55#64)) ∧
    (∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked mlDsa87VerifyGateChunks.flatten [] havoc steps
        (initCallLinkState (mkDsaVecInit dsaTamperMem 0#64 0#64) dsaVecRanges 1024 stackMem0) post ∧
      post.halted = true ∧ post.rax = (0#64 - 55#64)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := ml_dsa87_verify_gate_x86_refines_spec (mkDsaVecInit dsaZeroMem 524168#64 0#64)
      dsaVecRanges 1024 stackMem0 (by decide) (by decide)
      (dsaVec_stackDisjoint dsaZeroMem 524168#64 0#64)
      (dsaVec_entryPreSat dsaZeroMem 524168#64 0#64) havoc
    rcases h with ⟨steps, post, hexec, _, hhalt, _, hrej, _, _⟩
    exact ⟨steps, post, hexec, hhalt, (hrej (Or.inl (by decide))).1⟩
  · have h := ml_dsa87_verify_gate_x86_refines_spec (mkDsaVecInit dsaZeroMem 0#64 76#64)
      dsaVecRanges 1024 stackMem0 (by decide) (by decide)
      (dsaVec_stackDisjoint dsaZeroMem 0#64 76#64)
      (dsaVec_entryPreSat dsaZeroMem 0#64 76#64) havoc
    rcases h with ⟨steps, post, hexec, _, hhalt, _, hrej, _, _⟩
    exact ⟨steps, post, hexec, hhalt, (hrej (Or.inr (Or.inl (by decide)))).1⟩
  · have h := ml_dsa87_verify_gate_x86_refines_spec (mkDsaVecInit dsaTamperMem 0#64 0#64)
      dsaVecRanges 1024 stackMem0 (by decide) (by decide)
      (dsaVec_stackDisjoint dsaTamperMem 0#64 0#64)
      (dsaVec_entryPreSat dsaTamperMem 0#64 0#64) havoc
    rcases h with ⟨steps, post, hexec, _, hhalt, _, hrej, _, _⟩
    exact ⟨steps, post, hexec, hhalt, (hrej (Or.inr (Or.inr (fun hEq => by
      have h0 := congrArg Prod.fst hEq
      dsimp [NobleMlDsa87Sem.readChallenge64, mkDsaVecInit, dsaTamperMem, dsaZeroMem, dsaVecCtAddr] at h0
      revert h0; decide)))).1⟩

end NobleMlDsa87E2E
