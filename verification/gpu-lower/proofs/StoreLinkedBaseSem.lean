import Aarch64LowerRefinement

/-
  StoreLinkedBaseSem.lean — Wave 54 Track 2:
  Formal Proof-Carrying `storeld` (`NSTO` v1) Base-Offset Call Semantics,
  Zero-Rebuild Atomic Hot-Swap Soundness, and `O(artifacts)` Relocation Complexity.

  Canonical `NSTO` v1 model aligned across all Wave 54 tracks:
  - `ArtifactBaseTable` maps `K` (`0..=64`) immutable content-addressed W^X RX artifacts
    with non-zero 4 KiB page-aligned bases (`baseAddr > 0 ∧ baseAddr % 4096 = 0`) and
    pairwise disjoint virtual address ranges `[baseAddr, baseAddr + codeLen)`.
  - Each artifact places an 8-byte-stride direct-branch W^X entry trampoline vector at
    offset `0 .. entries.length * 8` of its RX code image:
      * x86-64 (`isa_wire_id = 3`): `[0xE9, rel32_le[0..4], 0xCC, 0xCC, 0xCC]`
        (`jmp rel32` where `rel32 = bodyOffset - (slotOff + 5)`, ZERO `0xFF` indirect gadgets).
      * AArch64 (`isa_wire_id = 4`): `[b_imm26_le[0..4], 0x00, 0x00, 0x20, 0xD4]`
        (`B <bodyOffset - slotOff>; BRK #0`, 4-byte aligned, ZERO indirect `BR`/`BLR`).
  - A caller (`callerIsa : NstoIsa`) invokes `(dep_k, slot_i)` via `baseTable[dep_k] + slot_i * 8`
    strictly enforcing `caller.callerIsa = dep.isa` (strictly `K` base-pointer relocations total,
    independent of total exported symbol count `S`, and ZERO callee code bytes duplicated).
  - Atomic zero-rebuild hot-swap replaces `baseTable[dep_k]` with `dep'` satisfying monotone
    contract subsumption `c_new ⊑ c_old` (`depNew.isa = depOld.isa`, `entries'.length >= entries.length`,
    matching `contractId` & behavioral `specFn`, `(capMask' &&& ~~~capMask) = 0`,
    `stackBound' <= stackBound`) and retiring-slot W^X non-aliasing (`regionsDisjoint oldRegion newRegion`)
    even when `bodyOffset' != bodyOffset` and `baseAddr' != baseAddr` — with ZERO caller rebuild.

  TCB Invariants:
  - Pure Lean 4.35 kernel ONLY (`["propext", "Classical.choice", "Quot.sound"]` ONLY;
    ZERO `sorryAx`, ZERO `admit`, ZERO `bv_decide` / `Lean.ofReduceBool` / `native_decide`).
  - Top-level `private theorem` factoring for byte-level decode/encode identities so
    `nanoda_bin` passes strictly under `ulimit -s 8192` (`8 MiB` stack) alongside
    `con-ron --verified --jobs=1` and `leanchecker-paranoid --fresh`.
  - Concrete stack envelopes and arbitrary initial `stackMem0` (TCB Invariant #17: zero
    unconstrained existentials, zero zero-filled stack defaults).
-/

namespace StoreLinkedBaseSem

/-! ============================================================================
    SECTION 1: Canonical `NSTO` v1 Constants & Little-Endian Byte Helpers
    ============================================================================ -/

/-- Maximum dependency artifacts in an `ArtifactBaseTable` (`0..=64`). -/
def nstoMaxDeps : Nat := 64

/-- Maximum exported entry slots per `NSTO` v1 artifact (`1..=4096`). -/
def nstoMaxEntries : Nat := 4096

/-- Fixed entry trampoline stride in bytes (`slot_off = slot_idx * 8`). -/
def nstoTrampolineStride : Nat := 8

/-- Hardware W^X page granularity in bytes (`4096 = 4 KiB`). -/
def nstoPageSize : Nat := 4096

/-- x86-64 direct near `jmp rel32` opcode (`0xE9`). -/
def x86JmpRel32Opcode : UInt8 := 0xE9

/-- x86-64 `int3` trap sled padding byte (`0xCC`). -/
def x86Int3Byte : UInt8 := 0xCC

/-- x86-64 `nop` padding byte (`0x90`). -/
def x86NopByte : UInt8 := 0x90

/-- Maximum permitted leading / inter-body / trailing code gap in bytes (`15`, matching `store_link_core.rs`). -/
def nstoMaxGapBytes : Nat := 15

/-- AArch64 `NOP` instruction word (`0xD503201F`). -/
def a64NopWord : Nat := 0xD503201F

/-- AArch64 `BRK #0` trap instruction word (`0xD4200000`). -/
def a64Brk0Word : Nat := 0xD4200000

/-- x86-64 indirect branch/call group-5 opcode (`0xFF /2` `call r/m64`, `0xFF /4` `jmp r/m64`). -/
def x86IndirectBranchOpcode : UInt8 := 0xFF

/-- AArch64 unconditional direct branch `B imm26` top-6-bit opcode field (`0b000101 = 5`). -/
def a64BOpcodeField : Nat := 5

/-- AArch64 `B imm26` base instruction word (`0x14000000 = 5 * 2^26`). -/
def a64BBaseWord : Nat := 0x14000000

/-- Supported `NSTO` v1 target ISAs. -/
inductive NstoIsa where
  | x86_64
  | aarch64
  deriving DecidableEq, Repr

/-- Canonical `NSTO` v1 `isa_wire_id` (`3 = x86_64-baseline`, `4 = aarch64-neon`). -/
def NstoIsa.wireId : NstoIsa → Nat
  | .x86_64  => 3
  | .aarch64 => 4

/-- Encode a natural number `< 2^32` as 4 little-endian bytes. -/
def u32ToLeBytes (v : Nat) : List UInt8 :=
  [ UInt8.ofNat (v % 256),
    UInt8.ofNat ((v / 256) % 256),
    UInt8.ofNat ((v / 65536) % 256),
    UInt8.ofNat ((v / 16777216) % 256) ]

/-- Decode 4 little-endian bytes to an unsigned 32-bit natural number. -/
def leBytesToU32 (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216

private theorem uint8_ofNat_toNat_mod (n : Nat) :
    (UInt8.ofNat (n % 256)).toNat = n % 256 := by
  have hlt : n % 256 < 256 := Nat.mod_lt n (by decide)
  change (n % 256) % 256 = n % 256
  exact Nat.mod_eq_of_lt hlt

private theorem leBytesToU32_u32ToLeBytes (v : Nat) (hv : v < 2 ^ 32) :
    leBytesToU32
      (UInt8.ofNat (v % 256))
      (UInt8.ofNat ((v / 256) % 256))
      (UInt8.ofNat ((v / 65536) % 256))
      (UInt8.ofNat ((v / 16777216) % 256)) = v := by
  unfold leBytesToU32
  rw [uint8_ofNat_toNat_mod, uint8_ofNat_toNat_mod,
      uint8_ofNat_toNat_mod, uint8_ofNat_toNat_mod]
  omega

private theorem leBytesToU32_lt (b0 b1 b2 b3 : UInt8) :
    leBytesToU32 b0 b1 b2 b3 < 2 ^ 32 := by
  unfold leBytesToU32
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  omega

private theorem a64_word_lt_u32 (imm26 : Nat) (hImm : imm26 < 2 ^ 25) :
    a64BBaseWord + imm26 < 2 ^ 32 := by
  unfold a64BBaseWord
  omega

private theorem a64_word_opcode_eq (imm26 : Nat) (hImm : imm26 < 2 ^ 25) :
    (a64BBaseWord + imm26) / 2 ^ 26 = a64BOpcodeField := by
  unfold a64BBaseWord a64BOpcodeField
  omega

private theorem a64_word_sign_zero (imm26 : Nat) (hImm : imm26 < 2 ^ 25) :
    ((a64BBaseWord + imm26) / 2 ^ 25) % 2 = 0 := by
  unfold a64BBaseWord
  omega

private theorem a64_word_imm26_eq (imm26 : Nat) (hImm : imm26 < 2 ^ 25) :
    (a64BBaseWord + imm26) % 2 ^ 25 = imm26 := by
  unfold a64BBaseWord
  omega

private theorem uint64_capMask_trans (a b c : UInt64)
    (hab : (a &&& ~~~b) = 0) (hbc : (b &&& ~~~c) = 0) :
    (a &&& ~~~c) = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i
  have h1 : (a &&& ~~~b).toBitVec.getLsbD i = (0 : UInt64).toBitVec.getLsbD i :=
    congrArg (fun x => x.toBitVec.getLsbD i) hab
  have h2 : (b &&& ~~~c).toBitVec.getLsbD i = (0 : UInt64).toBitVec.getLsbD i :=
    congrArg (fun x => x.toBitVec.getLsbD i) hbc
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_ofNat,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at h1 h2 ⊢
  cases ha : a.toBitVec.getLsbD i <;>
  cases hb : b.toBitVec.getLsbD i <;>
  cases hc : c.toBitVec.getLsbD i <;>
  cases hlt : decide (i < 64) <;>
  simp_all

private theorem uint64_capMask_refl (a : UInt64) : (a &&& ~~~a) = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_ofNat,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
  cases a.toBitVec.getLsbD i <;> cases decide (i < 64) <;> simp

/-! ============================================================================
    SECTION 2: `NSTO` v1 Entry Trampoline Encoding, Decoding & Zero-Gadget Proofs
    ============================================================================ -/

/-- Encode an 8-byte x86-64 `NSTO` v1 W^X entry trampoline:
    `[0xE9, rel32_le[0..4], 0xCC, 0xCC, 0xCC]` where `rel32 = bodyOff - (slotOff + 5)`. -/
def encodeX86NstoTrampoline (slotOff bodyOff : Nat) : List UInt8 :=
  let rel := bodyOff - (slotOff + 5)
  x86JmpRel32Opcode :: u32ToLeBytes rel ++ [x86Int3Byte, x86Int3Byte, x86Int3Byte]

/-- Decode an 8-byte x86-64 `NSTO` v1 entry trampoline at offset `slotOff`, returning
    the resolved target offset `slotOff + 5 + rel32` iff it is a direct `0xE9 rel32`
    forward jump (`rel32 < 2^31`) padded strictly with three `0xCC` trap bytes. -/
def decodeX86NstoTrampoline (slotOff : Nat) (bytes : List UInt8) : Option Nat :=
  match bytes with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
      if b0 == x86JmpRel32Opcode &&
         b5 == x86Int3Byte && b6 == x86Int3Byte && b7 == x86Int3Byte then
        let rel := leBytesToU32 b1 b2 b3 b4
        if rel < 2 ^ 31 then
          some (slotOff + 5 + rel)
        else
          none
      else
        none
  | _ => none

/-- Bounds-checked x86-64 `NSTO` v1 trampoline decoder enforcing that the decoded target
    lands strictly inside the verified function-body region `[trampEnd, codeLen)`. -/
def decodeX86NstoTrampolineBounded (slotOff codeLen trampEnd : Nat) (bytes : List UInt8) :
    Option Nat :=
  match decodeX86NstoTrampoline slotOff bytes with
  | some target =>
      if trampEnd ≤ target ∧ target < codeLen then some target else none
  | none => none

private theorem decodeX86NstoTrampolineBounded_of_some
    (slotOff codeLen trampEnd : Nat) (bytes : List UInt8) (target : Nat)
    (hDec : decodeX86NstoTrampoline slotOff bytes = some target)
    (hTramp : trampEnd ≤ target) (hBound : target < codeLen) :
    decodeX86NstoTrampolineBounded slotOff codeLen trampEnd bytes = some target := by
  unfold decodeX86NstoTrampolineBounded
  rw [hDec]
  simp [hTramp, hBound]

/-- Decoded instruction-level view of an 8-byte x86-64 trampoline slot. -/
inductive X86TrampolineOp where
  | jmpRel32 (rel : Nat)
  | int3
  | indirectBranch (modrm : UInt8)
  | unknown (op : UInt8)
  deriving DecidableEq, Repr

/-- Decode the instruction sequence beginning at byte 0 of an 8-byte x86-64 trampoline slot. -/
def decodeX86TrampolineOps : List UInt8 → List X86TrampolineOp
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
      if b0 == x86JmpRel32Opcode &&
         b5 == x86Int3Byte && b6 == x86Int3Byte && b7 == x86Int3Byte then
        [.jmpRel32 (leBytesToU32 b1 b2 b3 b4), .int3, .int3, .int3]
      else if b0 == x86IndirectBranchOpcode then
        [.indirectBranch b1]
      else
        [.unknown b0]
  | b0 :: _ => [.unknown b0]
  | [] => []

/-- Predicate recognizing whether a decoded trampoline op stream contains an indirect
    branch/call gadget (`0xFF /2` or `0xFF /4`). -/
def hasIndirectBranchOp (ops : List X86TrampolineOp) : Bool :=
  ops.any fun op =>
    match op with
    | .indirectBranch _ => true
    | _ => false

private theorem decodeX86NstoTrampoline_encode_exact
    (slotOff bodyOff : Nat)
    (hSlot : slotOff + 5 ≤ bodyOff)
    (hRel : bodyOff - (slotOff + 5) < 2 ^ 31) :
    decodeX86NstoTrampoline slotOff (encodeX86NstoTrampoline slotOff bodyOff) = some bodyOff := by
  unfold encodeX86NstoTrampoline u32ToLeBytes
  dsimp only
  rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
      List.nil_append]
  unfold decodeX86NstoTrampoline
  dsimp only
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  have hRel32 : bodyOff - (slotOff + 5) < 2 ^ 32 := by omega
  rw [leBytesToU32_u32ToLeBytes (bodyOff - (slotOff + 5)) hRel32]
  simp only [hRel, ↓reduceIte]
  congr 1
  omega

/-- Flagship Theorem 1a: Exact byte-level `0xE9 rel32; 0xCC×3` decode/encode roundtrip
    and in-bounds target verification (`trampEnd ≤ bodyOff < codeLen`). -/
theorem decodeX86NstoTrampoline_encode_roundtrip
    (slotOff bodyOff codeLen trampEnd : Nat)
    (hSlot : slotOff + 5 ≤ bodyOff)
    (hTramp : trampEnd ≤ bodyOff)
    (hRel : bodyOff - (slotOff + 5) < 2 ^ 31)
    (hBound : bodyOff < codeLen) :
    decodeX86NstoTrampoline slotOff (encodeX86NstoTrampoline slotOff bodyOff) = some bodyOff ∧
    decodeX86NstoTrampolineBounded slotOff codeLen trampEnd
      (encodeX86NstoTrampoline slotOff bodyOff) = some bodyOff ∧
    (encodeX86NstoTrampoline slotOff bodyOff).length = nstoTrampolineStride := by
  have hDec := decodeX86NstoTrampoline_encode_exact slotOff bodyOff hSlot hRel
  refine ⟨hDec, ?_, ?_⟩
  · exact decodeX86NstoTrampolineBounded_of_some slotOff codeLen trampEnd
      (encodeX86NstoTrampoline slotOff bodyOff) bodyOff hDec hTramp hBound
  · rfl

/-- Flagship Theorem 1b: Every accepted x86-64 `NSTO` trampoline starts with direct
    `0xE9` (`≠ 0xFF`), ends with `0xCC×3`, decodes to ZERO `0xFF` indirect branch
    gadgets, and ANY `0xFF` indirect branch slot is strictly rejected (`none`). -/
theorem x86NstoTrampoline_zero_indirect_gadgets
    (slotOff : Nat) (bytes : List UInt8) (target : Nat)
    (hDec : decodeX86NstoTrampoline slotOff bytes = some target) :
    bytes.head? = some x86JmpRel32Opcode ∧
    bytes.head? ≠ some x86IndirectBranchOpcode ∧
    hasIndirectBranchOp (decodeX86TrampolineOps bytes) = false := by
  cases bytes with
  | nil => simp [decodeX86NstoTrampoline] at hDec
  | cons b0 rest0 =>
    cases rest0 with
    | nil => simp [decodeX86NstoTrampoline] at hDec
    | cons b1 rest1 =>
      cases rest1 with
      | nil => simp [decodeX86NstoTrampoline] at hDec
      | cons b2 rest2 =>
        cases rest2 with
        | nil => simp [decodeX86NstoTrampoline] at hDec
        | cons b3 rest3 =>
          cases rest3 with
          | nil => simp [decodeX86NstoTrampoline] at hDec
          | cons b4 rest4 =>
            cases rest4 with
            | nil => simp [decodeX86NstoTrampoline] at hDec
            | cons b5 rest5 =>
              cases rest5 with
              | nil => simp [decodeX86NstoTrampoline] at hDec
              | cons b6 rest6 =>
                cases rest6 with
                | nil => simp [decodeX86NstoTrampoline] at hDec
                | cons b7 rest7 =>
                  cases rest7 with
                  | cons _ _ => simp [decodeX86NstoTrampoline] at hDec
                  | nil =>
                    dsimp only [decodeX86NstoTrampoline] at hDec
                    split at hDec
                    · rename_i hCond
                      have hb0 : b0 = x86JmpRel32Opcode := by
                        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                        exact hCond.1.1.1
                      refine ⟨?_, ?_, ?_⟩
                      · simp [hb0]
                      · simp [hb0, x86JmpRel32Opcode, x86IndirectBranchOpcode]
                      · unfold decodeX86TrampolineOps hasIndirectBranchOp
                        simp [hCond]
                    · simp at hDec

/-- Encode an 8-byte AArch64 `NSTO` v1 W^X entry trampoline:
    `[b_imm26_le[0..4], 0x00, 0x00, 0x20, 0xD4]` (`B <bodyOff - slotOff>; BRK #0`). -/
def encodeA64NstoTrampoline (slotOff bodyOff : Nat) : List UInt8 :=
  let imm26 := (bodyOff - slotOff) / 4
  let word := a64BBaseWord + (imm26 % 2 ^ 25)
  u32ToLeBytes word ++ [0x00, 0x00, 0x20, 0xD4]

/-- Decode an 8-byte AArch64 `NSTO` v1 entry trampoline at offset `slotOff`, enforcing
    unconditional forward `B imm26` (`top6 = 0b000101`, `bit25 = 0`) followed by `BRK #0`
    (`[0x00, 0x00, 0x20, 0xD4]`). -/
def decodeA64NstoTrampoline (slotOff : Nat) (bytes : List UInt8) : Option Nat :=
  match bytes with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
      if b4 == 0x00 && b5 == 0x00 && b6 == 0x20 && b7 == 0xD4 then
        let word := leBytesToU32 b0 b1 b2 b3
        if word / 2 ^ 26 == a64BOpcodeField && (word / 2 ^ 25) % 2 == 0 then
          let imm26 := word % 2 ^ 25
          some (slotOff + imm26 * 4)
        else
          none
      else
        none
  | _ => none

/-- Bounds-checked AArch64 `NSTO` v1 trampoline decoder. -/
def decodeA64NstoTrampolineBounded (slotOff codeLen trampEnd : Nat) (bytes : List UInt8) :
    Option Nat :=
  match decodeA64NstoTrampoline slotOff bytes with
  | some target =>
      if trampEnd ≤ target ∧ target < codeLen then some target else none
  | none => none

private theorem decodeA64NstoTrampolineBounded_of_some
    (slotOff codeLen trampEnd : Nat) (bytes : List UInt8) (target : Nat)
    (hDec : decodeA64NstoTrampoline slotOff bytes = some target)
    (hTramp : trampEnd ≤ target) (hBound : target < codeLen) :
    decodeA64NstoTrampolineBounded slotOff codeLen trampEnd bytes = some target := by
  unfold decodeA64NstoTrampolineBounded
  rw [hDec]
  simp [hTramp, hBound]

private theorem decodeA64NstoTrampoline_encode_exact
    (slotOff bodyOff : Nat)
    (hSlot : slotOff ≤ bodyOff)
    (hAlign : (bodyOff - slotOff) % 4 = 0)
    (hRange : (bodyOff - slotOff) / 4 < 2 ^ 25) :
    decodeA64NstoTrampoline slotOff (encodeA64NstoTrampoline slotOff bodyOff) = some bodyOff := by
  unfold encodeA64NstoTrampoline u32ToLeBytes
  dsimp only
  rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append]
  unfold decodeA64NstoTrampoline
  dsimp only
  have hMod : ((bodyOff - slotOff) / 4) % 2 ^ 25 = (bodyOff - slotOff) / 4 :=
    Nat.mod_eq_of_lt hRange
  rw [hMod]
  have hWordLt := a64_word_lt_u32 ((bodyOff - slotOff) / 4) hRange
  rw [leBytesToU32_u32ToLeBytes (a64BBaseWord + (bodyOff - slotOff) / 4) hWordLt]
  rw [a64_word_opcode_eq _ hRange, a64_word_sign_zero _ hRange, a64_word_imm26_eq _ hRange]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  congr 1
  omega

/-- Flagship Theorem 2: Exact 32-bit `B imm26; BRK #0` AArch64 decode/encode roundtrip
    and in-bounds target verification (`trampEnd ≤ bodyOff < codeLen`). -/
theorem decodeA64NstoTrampoline_encode_roundtrip
    (slotOff bodyOff codeLen trampEnd : Nat)
    (hSlot : slotOff ≤ bodyOff)
    (hAlign : (bodyOff - slotOff) % 4 = 0)
    (hTramp : trampEnd ≤ bodyOff)
    (hRange : (bodyOff - slotOff) / 4 < 2 ^ 25)
    (hBound : bodyOff < codeLen) :
    decodeA64NstoTrampoline slotOff (encodeA64NstoTrampoline slotOff bodyOff) = some bodyOff ∧
    decodeA64NstoTrampolineBounded slotOff codeLen trampEnd
      (encodeA64NstoTrampoline slotOff bodyOff) = some bodyOff ∧
    (encodeA64NstoTrampoline slotOff bodyOff).length = nstoTrampolineStride := by
  have hDec := decodeA64NstoTrampoline_encode_exact slotOff bodyOff hSlot hAlign hRange
  refine ⟨hDec, ?_, ?_⟩
  · exact decodeA64NstoTrampolineBounded_of_some slotOff codeLen trampEnd
      (encodeA64NstoTrampoline slotOff bodyOff) bodyOff hDec hTramp hBound
  · rfl

/-- ISA-dispatched `NSTO` v1 trampoline encoder. -/
def encodeNstoTrampoline (isa : NstoIsa) (slotOff bodyOff : Nat) : List UInt8 :=
  match isa with
  | .x86_64  => encodeX86NstoTrampoline slotOff bodyOff
  | .aarch64 => encodeA64NstoTrampoline slotOff bodyOff

/-- ISA-dispatched `NSTO` v1 trampoline decoder. -/
def decodeNstoTrampoline (isa : NstoIsa) (slotOff : Nat) (bytes : List UInt8) : Option Nat :=
  match isa with
  | .x86_64  => decodeX86NstoTrampoline slotOff bytes
  | .aarch64 => decodeA64NstoTrampoline slotOff bytes

/-! ============================================================================
    SECTION 3: `NSTO` v1 Artifacts, Semantic Contracts & `ArtifactBaseTable`
    ============================================================================ -/

/-- Byte-addressed abstract memory (arbitrary initial `heapMem` and `stackMem0`,
    never zero-filled defaults per TCB Invariant #17). -/
abbrev NstoMem := Nat → UInt8

/-- Concrete execution semantics of a verified function body at runtime.
    Takes `(arg0, arg1, heapMem, stackMem0)` and returns
    `(retVal, finalHeap, finalStack, peakStackUsed, capsUsed)`. -/
structure NstoBodyExec where
  run : UInt64 → UInt64 → NstoMem → NstoMem → UInt64 × NstoMem × NstoMem × Nat × UInt64

/-- A single exported slot in an `NSTO` v1 immutable store artifact. -/
structure NstoEntry where
  contractId : BitVec 256
  slotIndex  : Nat
  bodyOffset : Nat
  bodyLen    : Nat
  stackBound : Nat
  capMask    : UInt64
  specFn     : UInt64 → UInt64 → NstoMem → UInt64 × NstoMem
  bodyExec   : NstoBodyExec

/-- Per-entry semantic refinement & resource envelope soundness:
    for ALL arguments and ALL arbitrary initial `heapMem` and `stackMem0`, the concrete
    body computes the exact contract `specFn`, uses at most `e.stackBound` bytes of stack,
    and exercises ONLY capabilities permitted by `e.capMask`. -/
def NstoEntrySound (e : NstoEntry) : Prop :=
  ∀ (a0 a1 : UInt64) (heapMem stackMem0 : NstoMem),
    let r := e.bodyExec.run a0 a1 heapMem stackMem0
    (r.1, r.2.1) = e.specFn a0 a1 heapMem ∧
    r.2.2.2.1 ≤ e.stackBound ∧
    (r.2.2.2.2 &&& ~~~e.capMask) = 0

/-- An immutable content-addressed `NSTO` v1 RX artifact loaded at `baseAddr`. -/
structure NstoArtifact where
  artifactId : BitVec 256
  abiId      : BitVec 256
  isa        : NstoIsa
  baseAddr   : Nat
  codeLen    : Nat
  entries    : List NstoEntry
  codeBytes  : List UInt8
  wxRxOnly   : Bool

/-- Extract the 8-byte entry trampoline slice for `slotIdx` from `codeBytes`. -/
def trampolineSlice (codeBytes : List UInt8) (slotIdx : Nat) : List UInt8 :=
  (codeBytes.drop (slotIdx * nstoTrampolineStride)).take nstoTrampolineStride

/-- Pairwise VA range disjointness for `[base1, base1 + len1)` and `[base2, base2 + len2)`. -/
abbrev vaRangeDisjoint (base1 len1 base2 len2 : Nat) : Prop :=
  base1 + len1 ≤ base2 ∨ base2 + len2 ≤ base1

/-- Executable boolean checker for VA range disjointness. -/
def vaRangeDisjointB (base1 len1 base2 len2 : Nat) : Bool :=
  decide (base1 + len1 ≤ base2 ∨ base2 + len2 ≤ base1)

private theorem vaRangeDisjoint_symm {b1 l1 b2 l2 : Nat}
    (h : vaRangeDisjoint b1 l1 b2 l2) : vaRangeDisjoint b2 l2 b1 l1 := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

/-- Virtual address region `[baseAddr, baseAddr + len)` of a mapped W^X RX artifact. -/
structure VaRegion where
  baseAddr : Nat
  len      : Nat
  deriving DecidableEq, Repr

/-- Extract the mapped virtual address region `[baseAddr, baseAddr + codeLen)` of an artifact. -/
def NstoArtifact.vaRegion (a : NstoArtifact) : VaRegion :=
  { baseAddr := a.baseAddr, len := a.codeLen }

/-- Non-aliasing predicate for two mapped VA regions `[r1.baseAddr, r1.baseAddr + r1.len)`
    and `[r2.baseAddr, r2.baseAddr + r2.len)`. -/
abbrev regionsDisjoint (r1 r2 : VaRegion) : Prop :=
  vaRangeDisjoint r1.baseAddr r1.len r2.baseAddr r2.len

/-- Executable checker for non-zero 4 KiB page-aligned `baseAddr`. -/
def checkBaseAddrAlignedB (baseAddr : Nat) : Bool :=
  decide (baseAddr > 0 ∧ baseAddr % nstoPageSize = 0)

theorem checkBaseAddrAlignedB_iff (baseAddr : Nat) :
    checkBaseAddrAlignedB baseAddr = true ↔ (baseAddr > 0 ∧ baseAddr % nstoPageSize = 0) := by
  unfold checkBaseAddrAlignedB
  simp

/-- Check that every 4-byte little-endian word in an AArch64 code gap is `NOP` or `BRK #0`. -/
def checkA64GapWordsB : List UInt8 → Bool
  | [] => true
  | b0 :: b1 :: b2 :: b3 :: rest =>
      let w := leBytesToU32 b0 b1 b2 b3
      decide (w = a64NopWord ∨ w = a64Brk0Word) && checkA64GapWordsB rest
  | _ => false

/-- Executable validator for a leading, inter-body, or trailing code gap `[lo, hi)`
    matching `crates/noble-pcc-elf-core/src/store_link_core.rs`:
    - bounded (`hi - lo ≤ 15 B`, `lo ≤ hi ≤ codeBytes.length`),
    - x86-64: every byte is `0xCC` (`INT3`) or `0x90` (`NOP`),
    - AArch64: `lo % 4 = 0`, `(hi - lo) % 4 = 0`, and every 32-bit word is `NOP` or `BRK #0`. -/
def checkNstoGapValidB (isa : NstoIsa) (codeBytes : List UInt8) (lo hi : Nat) : Bool :=
  if lo > hi || hi > codeBytes.length || hi - lo > nstoMaxGapBytes then false
  else
    let gap := (codeBytes.drop lo).take (hi - lo)
    match isa with
    | .x86_64 => gap.all (fun b => b == x86Int3Byte || b == x86NopByte)
    | .aarch64 =>
        decide (lo % 4 = 0 ∧ (hi - lo) % 4 = 0) && checkA64GapWordsB gap

/-- Full `NSTO` v1 artifact validity invariant (aligned 1-to-1 with `store_link_core.rs`):
    1. Strict W^X RX-only mapping (`wxRxOnly = true`),
    2. Non-zero 4 KiB page-aligned base address (`baseAddr > 0 ∧ baseAddr % 4096 = 0`),
    3. `1 ≤ entries.length ≤ 4096`, `codeBytes.length = codeLen`,
       `entries.length * 8 ≤ codeLen`, `baseAddr + codeLen < 2^64`,
       and AArch64 4-byte `codeLen` alignment (`isa = .aarch64 → codeLen % 4 = 0`),
    4. Every entry `i` has `slotIndex = i`, in-bounds non-empty body `[bodyOffset, bodyOffset + bodyLen)`,
       AArch64 4-byte `bodyOffset` and `bodyLen` alignment, an exact valid direct-branch
       entry trampoline at `i * 8` resolving to `bodyOffset`, and `NstoEntrySound`,
    5. Strictly ascending, pairwise non-overlapping function bodies,
    6. Pairwise unique `contractId`s across all entries,
    7. Bounded leading, inter-body, and trailing gaps (`≤ 15 B`) filled strictly with
       ISA trap/NOP bytes (`0xCC`/`0x90` on x86-64; `NOP`/`BRK #0` on AArch64). -/
structure NstoArtifactValid (a : NstoArtifact) : Prop where
  wxRxOnly : a.wxRxOnly = true
  baseAddrPos : a.baseAddr > 0
  baseAddrPageAligned : a.baseAddr % nstoPageSize = 0
  entryCountPos : 1 ≤ a.entries.length
  entryCountMax : a.entries.length ≤ nstoMaxEntries
  codeBytesLen : a.codeBytes.length = a.codeLen
  trampolinesFit : a.entries.length * nstoTrampolineStride ≤ a.codeLen
  noVaWrap : a.baseAddr + a.codeLen < 2 ^ 64
  aarch64CodeLenAligned : a.isa = .aarch64 → a.codeLen % 4 = 0
  entriesValid :
    ∀ (i : Nat) (hi : i < a.entries.length),
      let e := a.entries[i]
      e.slotIndex = i ∧
      a.entries.length * nstoTrampolineStride ≤ e.bodyOffset ∧
      0 < e.bodyLen ∧
      e.bodyOffset + e.bodyLen ≤ a.codeLen ∧
      (a.isa = .aarch64 → e.bodyOffset % 4 = 0 ∧ e.bodyLen % 4 = 0) ∧
      decodeNstoTrampoline a.isa (i * nstoTrampolineStride)
        (trampolineSlice a.codeBytes i) = some e.bodyOffset ∧
      NstoEntrySound e
  bodiesAscendingDisjoint :
    ∀ (i j : Nat) (hi : i < a.entries.length) (hj : j < a.entries.length),
      i < j → a.entries[i].bodyOffset + a.entries[i].bodyLen ≤ a.entries[j].bodyOffset
  uniqueContractIds :
    ∀ (i j : Nat) (hi : i < a.entries.length) (hj : j < a.entries.length),
      i ≠ j → a.entries[i].contractId ≠ a.entries[j].contractId
  leadingGapValid :
    ∀ (h0 : 0 < a.entries.length),
      checkNstoGapValidB a.isa a.codeBytes
        (a.entries.length * nstoTrampolineStride) a.entries[0].bodyOffset = true
  interBodyGapsValid :
    ∀ (i : Nat) (hi : i + 1 < a.entries.length),
      checkNstoGapValidB a.isa a.codeBytes
        (a.entries[i].bodyOffset + a.entries[i].bodyLen) a.entries[i + 1].bodyOffset = true
  trailingGapValid :
    ∀ (hlast : a.entries.length - 1 < a.entries.length),
      checkNstoGapValidB a.isa a.codeBytes
        (a.entries[a.entries.length - 1].bodyOffset + a.entries[a.entries.length - 1].bodyLen)
        a.codeLen = true

/-- Base table mapping `K` (`0..=64`) immutable content-addressed dependency artifacts. -/
structure ArtifactBaseTable where
  deps : List NstoArtifact

/-- Full `ArtifactBaseTable` validity invariant:
    at most 64 dependencies, every dependency is `NstoArtifactValid`, and all mapped W^X RX
    virtual address ranges `[baseAddr, baseAddr + codeLen)` are pairwise disjoint. -/
structure ArtifactBaseTableValid (tbl : ArtifactBaseTable) : Prop where
  depCountMax : tbl.deps.length ≤ nstoMaxDeps
  depsValid : ∀ (k : Nat) (hk : k < tbl.deps.length), NstoArtifactValid tbl.deps[k]
  rangesDisjoint :
    ∀ (i j : Nat) (hi : i < tbl.deps.length) (hj : j < tbl.deps.length),
      i ≠ j →
      vaRangeDisjoint tbl.deps[i].baseAddr tbl.deps[i].codeLen
                      tbl.deps[j].baseAddr tbl.deps[j].codeLen

/-! ============================================================================
    SECTION 4: Store-Linked Base-Offset Call Semantics & Soundness (Theorem 3)
    ============================================================================ -/

/-- Caller-side contract expectation for a single store-linked call site `(depIdx, slotIdx)`. -/
structure StoreLinkedCallSite where
  depIdx                  : Nat
  slotIdx                 : Nat
  expectedContractId      : BitVec 256
  expectedSpec            : UInt64 → UInt64 → NstoMem → UInt64 × NstoMem
  callerCapBudget         : UInt64
  callerCalleeStackBudget : Nat

/-- A store-linked caller holding its target ISA (`callerIsa`), ONLY its own immutable code
    bytes (`callerBytes`, ZERO callee byte duplication), its own stack frame size
    (`callerOwnStack`), and a `(depIdx, slotIdx)` call site referencing `ArtifactBaseTable`. -/
structure StoreLinkedCaller where
  callerIsa      : NstoIsa
  callerBytes    : List UInt8
  callerOwnStack : Nat
  callSite       : StoreLinkedCallSite
  prepArgs       : UInt64 → UInt64 → UInt64 × UInt64
  postRet        : UInt64 → UInt64

/-- Static/load-time contract and ISA compatibility between `caller` and `tbl`. -/
structure CallerCompatibleWithTable (caller : StoreLinkedCaller) (tbl : ArtifactBaseTable) : Prop where
  depInBounds : caller.callSite.depIdx < tbl.deps.length
  isaMatch : caller.callerIsa = (tbl.deps[caller.callSite.depIdx]'depInBounds).isa
  slotInBounds : caller.callSite.slotIdx < (tbl.deps[caller.callSite.depIdx]'depInBounds).entries.length
  contractIdEq :
    ((tbl.deps[caller.callSite.depIdx]'depInBounds).entries[caller.callSite.slotIdx]'slotInBounds).contractId =
      caller.callSite.expectedContractId
  specFnEq :
    ((tbl.deps[caller.callSite.depIdx]'depInBounds).entries[caller.callSite.slotIdx]'slotInBounds).specFn =
      caller.callSite.expectedSpec
  capSubsumed :
    (((tbl.deps[caller.callSite.depIdx]'depInBounds).entries[caller.callSite.slotIdx]'slotInBounds).capMask &&&
      ~~~caller.callSite.callerCapBudget) = 0
  stackSubsumed :
    ((tbl.deps[caller.callSite.depIdx]'depInBounds).entries[caller.callSite.slotIdx]'slotInBounds).stackBound ≤
      caller.callSite.callerCalleeStackBudget

/-- Concrete observable result of executing a store-linked base-offset call. -/
structure StoreLinkedCallResult where
  trampolineVa    : Nat
  resolvedBodyOff : Nat
  resolvedBodyVa  : Nat
  retVal          : UInt64
  finalHeap       : NstoMem
  finalStack      : NstoMem
  inclusiveStack  : Nat
  calleeCapsUsed  : UInt64

/-- Operational semantics of a store-linked call via `baseTable[dep_k] + slot_i * 8`:
    1. Reads `dep := tbl.deps[depIdx]`,
    2. Computes trampoline VA `dep.baseAddr + slotIdx * 8`,
    3. Decodes the 8-byte W^X trampoline directly from `dep.codeBytes` at `slotIdx * 8`,
    4. Verifies target offset matches `entry.bodyOffset` and lands in `[0, dep.codeLen)`,
    5. Executes `entry.bodyExec.run` on arbitrary `(heapMem, stackMem0)` and accounts
       concrete inclusive stack `caller.callerOwnStack + calleePeakStack`.
    Note: `caller.callerBytes` is NEVER consulted for callee code — ZERO callee byte duplication! -/
def execStoreLinkedCall
    (caller : StoreLinkedCaller)
    (tbl : ArtifactBaseTable)
    (in0 in1 : UInt64)
    (heapMem stackMem0 : NstoMem) : Option StoreLinkedCallResult :=
  match tbl.deps[caller.callSite.depIdx]? with
  | none => none
  | some dep =>
      if dep.isa == caller.callerIsa then
        let slotIdx := caller.callSite.slotIdx
        let trampOff := slotIdx * nstoTrampolineStride
        let trampVa := dep.baseAddr + trampOff
        match decodeNstoTrampoline dep.isa trampOff (trampolineSlice dep.codeBytes slotIdx) with
        | none => none
        | some targetOff =>
            match dep.entries[slotIdx]? with
            | none => none
            | some entry =>
                if targetOff == entry.bodyOffset && targetOff < dep.codeLen then
                  let args := caller.prepArgs in0 in1
                  let r := entry.bodyExec.run args.1 args.2 heapMem stackMem0
                  some {
                    trampolineVa    := trampVa
                    resolvedBodyOff := targetOff
                    resolvedBodyVa  := dep.baseAddr + targetOff
                    retVal          := caller.postRet r.1
                    finalHeap       := r.2.1
                    finalStack      := r.2.2.1
                    inclusiveStack  := caller.callerOwnStack + r.2.2.2.1
                    calleeCapsUsed  := r.2.2.2.2
                  }
                else
                  none
      else
        none

/-- Flagship Theorem 3 (`storeld_base_offset_call_sound`):
    Given a valid `ArtifactBaseTable` and a compatible store-linked caller, executing
    `execStoreLinkedCall` deterministically resolves `base[dep_k] + slot_i * 8` through
    the direct W^X trampoline to `base[dep_k] + entry.bodyOffset` inside
    `[base[dep_k], base[dep_k] + dep.codeLen)`, preserves the callee's semantic contract,
    respects the concrete inclusive stack bound `callerOwnStack + entry.stackBound`,
    respects the capability mask, and requires ZERO callee byte duplication in `caller.callerBytes`. -/
theorem storeld_base_offset_call_sound
    (caller : StoreLinkedCaller)
    (tbl : ArtifactBaseTable)
    (hTbl : ArtifactBaseTableValid tbl)
    (hCompat : CallerCompatibleWithTable caller tbl)
    (in0 in1 : UInt64)
    (heapMem stackMem0 : NstoMem) :
    let dep := tbl.deps[caller.callSite.depIdx]'hCompat.depInBounds
    let entry := dep.entries[caller.callSite.slotIdx]'hCompat.slotInBounds
    let args := caller.prepArgs in0 in1
    let specRes := caller.callSite.expectedSpec args.1 args.2 heapMem
    ∃ res : StoreLinkedCallResult,
      execStoreLinkedCall caller tbl in0 in1 heapMem stackMem0 = some res ∧
      res.trampolineVa = dep.baseAddr + caller.callSite.slotIdx * nstoTrampolineStride ∧
      res.resolvedBodyOff = entry.bodyOffset ∧
      res.resolvedBodyVa = dep.baseAddr + entry.bodyOffset ∧
      dep.baseAddr ≤ res.resolvedBodyVa ∧
      res.resolvedBodyVa < dep.baseAddr + dep.codeLen ∧
      res.retVal = caller.postRet specRes.1 ∧
      res.finalHeap = specRes.2 ∧
      res.inclusiveStack ≤ caller.callerOwnStack + entry.stackBound ∧
      res.inclusiveStack ≤ caller.callerOwnStack + caller.callSite.callerCalleeStackBudget ∧
      (res.calleeCapsUsed &&& ~~~entry.capMask) = 0 ∧
      (res.calleeCapsUsed &&& ~~~caller.callSite.callerCapBudget) = 0 := by
  intro dep entry args specRes
  have hDepValid : NstoArtifactValid dep := hTbl.depsValid caller.callSite.depIdx hCompat.depInBounds
  have hEntryValid := hDepValid.entriesValid caller.callSite.slotIdx hCompat.slotInBounds
  change
    entry.slotIndex = caller.callSite.slotIdx ∧
    dep.entries.length * nstoTrampolineStride ≤ entry.bodyOffset ∧
    0 < entry.bodyLen ∧
    entry.bodyOffset + entry.bodyLen ≤ dep.codeLen ∧
    (dep.isa = .aarch64 → entry.bodyOffset % 4 = 0 ∧ entry.bodyLen % 4 = 0) ∧
    decodeNstoTrampoline dep.isa (caller.callSite.slotIdx * nstoTrampolineStride)
      (trampolineSlice dep.codeBytes caller.callSite.slotIdx) = some entry.bodyOffset ∧
    NstoEntrySound entry at hEntryValid
  rcases hEntryValid with ⟨_, _, hBodyPos, hBodyEnd, _, hTrampDec, hEntrySound⟩
  have hBodyLt : entry.bodyOffset < dep.codeLen := by omega
  have hDepGet : tbl.deps[caller.callSite.depIdx]? = some dep :=
    List.getElem?_eq_getElem hCompat.depInBounds
  have hEntryGet : dep.entries[caller.callSite.slotIdx]? = some entry :=
    List.getElem?_eq_getElem hCompat.slotInBounds
  have hRun := hEntrySound args.1 args.2 heapMem stackMem0
  rcases hRun with ⟨hSpecEq, hStackLe, hCapSub⟩
  have hSpecEq' :
      ((entry.bodyExec.run args.1 args.2 heapMem stackMem0).1,
       (entry.bodyExec.run args.1 args.2 heapMem stackMem0).2.1) = specRes := by
    rw [hSpecEq]
    exact congrFun (congrFun (congrFun hCompat.specFnEq args.1) args.2) heapMem
  have hRetEq : (entry.bodyExec.run args.1 args.2 heapMem stackMem0).1 = specRes.1 :=
    congrArg Prod.fst hSpecEq'
  have hHeapEq : (entry.bodyExec.run args.1 args.2 heapMem stackMem0).2.1 = specRes.2 :=
    congrArg Prod.snd hSpecEq'
  have hCapBudget :
      ((entry.bodyExec.run args.1 args.2 heapMem stackMem0).2.2.2.2 &&&
        ~~~caller.callSite.callerCapBudget) = 0 :=
    uint64_capMask_trans _ entry.capMask caller.callSite.callerCapBudget hCapSub hCompat.capSubsumed
  refine ⟨{
      trampolineVa    := dep.baseAddr + caller.callSite.slotIdx * nstoTrampolineStride
      resolvedBodyOff := entry.bodyOffset
      resolvedBodyVa  := dep.baseAddr + entry.bodyOffset
      retVal          := caller.postRet (entry.bodyExec.run args.1 args.2 heapMem stackMem0).1
      finalHeap       := (entry.bodyExec.run args.1 args.2 heapMem stackMem0).2.1
      finalStack      := (entry.bodyExec.run args.1 args.2 heapMem stackMem0).2.2.1
      inclusiveStack  := caller.callerOwnStack + (entry.bodyExec.run args.1 args.2 heapMem stackMem0).2.2.2.1
      calleeCapsUsed  := (entry.bodyExec.run args.1 args.2 heapMem stackMem0).2.2.2.2
    }, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, hCapSub, hCapBudget⟩
  · unfold execStoreLinkedCall
    have hIsaB : (dep.isa == caller.callerIsa) = true :=
      beq_iff_eq.mpr hCompat.isaMatch.symm
    rw [hDepGet]
    dsimp only
    simp only [hIsaB, ↓reduceIte]
    rw [hTrampDec]
    dsimp only
    rw [hEntryGet]
    simp [hBodyLt, args]
  · dsimp only; omega
  · dsimp only; omega
  · rw [hRetEq]
  · exact hHeapEq
  · dsimp only; omega
  · have hSB : entry.stackBound ≤ caller.callSite.callerCalleeStackBudget := hCompat.stackSubsumed
    dsimp only; omega

/-- Companion zero-duplication lemma: changing `caller.callerBytes` (e.g., stripping all
    callee bytes to `[]`) does not alter `execStoreLinkedCall` at all. -/
theorem storeld_zero_callee_byte_duplication
    (caller : StoreLinkedCaller) (newCallerBytes : List UInt8)
    (tbl : ArtifactBaseTable) (in0 in1 : UInt64) (heapMem stackMem0 : NstoMem) :
    execStoreLinkedCall { caller with callerBytes := newCallerBytes } tbl in0 in1 heapMem stackMem0 =
    execStoreLinkedCall caller tbl in0 in1 heapMem stackMem0 := by
  rfl

/-! ============================================================================
    SECTION 5: Zero-Rebuild Atomic Hot-Swap Soundness (Theorem 4)
    ============================================================================ -/

/-- Monotone contract subsumption `c_new ⊑ c_old` for zero-rebuild atomic hot-swap:
    - `depNew` preserves the target ISA (`depNew.isa = depOld.isa`),
    - `depNew` exports at least as many slots as `depOld`,
    - Every legacy slot `i < depOld.entries.length` preserves `contractId` and `specFn`,
      never widens capabilities (`(capMask' &&& ~~~capMask) = 0`), and never widens stack
      bounds (`stackBound' ≤ stackBound`) — EVEN WHEN `bodyOffset' ≠ bodyOffset`,
      `bodyLen' ≠ bodyLen`, and `baseAddr' ≠ baseAddr`! -/
structure nstoArtifactSubsumes (depNew depOld : NstoArtifact) : Prop where
  isaEq     : depNew.isa = depOld.isa
  entriesGe : depOld.entries.length ≤ depNew.entries.length
  slotSubsumes :
    ∀ (i : Nat) (hi : i < depOld.entries.length),
      let eOld := depOld.entries[i]
      let eNew := depNew.entries[i]'(Nat.lt_of_lt_of_le hi entriesGe)
      eNew.contractId = eOld.contractId ∧
      eNew.specFn = eOld.specFn ∧
      (eNew.capMask &&& ~~~eOld.capMask) = 0 ∧
      eNew.stackBound ≤ eOld.stackBound

/-- Executable wire-level hot-swap subsumption checker (checks `isa`, `entries.length`,
    `contractId`, monotone `capMask`, and monotone `stackBound`). -/
def checkNstoHotswapSubsumesB (depNew depOld : NstoArtifact) : Bool :=
  if (depNew.isa == depOld.isa) && decide (depOld.entries.length ≤ depNew.entries.length) then
    (List.range depOld.entries.length).all fun i =>
      match depOld.entries[i]?, depNew.entries[i]? with
      | some eOld, some eNew =>
          (eNew.contractId == eOld.contractId) &&
          ((eNew.capMask &&& ~~~eOld.capMask) == 0) &&
          decide (eNew.stackBound ≤ eOld.stackBound)
      | _, _ => false
  else
    false

/-- Exact equivalence between the executable wire-level hot-swap checker
    `checkNstoHotswapSubsumesB` and all wire-checkable subsumption invariants
    (ISA equality, monotone slot count, per-slot `contractId`, `capMask`, and `stackBound`). -/
theorem checkNstoHotswapSubsumesB_iff (depNew depOld : NstoArtifact) :
    checkNstoHotswapSubsumesB depNew depOld = true ↔
      (depNew.isa = depOld.isa ∧
       ∃ (hLen : depOld.entries.length ≤ depNew.entries.length),
         ∀ (i : Nat) (hi : i < depOld.entries.length),
           let eOld := depOld.entries[i]
           let eNew := depNew.entries[i]'(Nat.lt_of_lt_of_le hi hLen)
           eNew.contractId = eOld.contractId ∧
           (eNew.capMask &&& ~~~eOld.capMask) = 0 ∧
           eNew.stackBound ≤ eOld.stackBound) := by
  unfold checkNstoHotswapSubsumesB
  constructor
  · intro hCheck
    split at hCheck
    · rename_i hHdr
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHdr
      rcases hHdr with ⟨hIsa, hLen⟩
      rw [List.all_eq_true] at hCheck
      refine ⟨hIsa, hLen, ?_⟩
      intro i hi
      have hMem : i ∈ List.range depOld.entries.length := List.mem_range.mpr hi
      have hSlot := hCheck i hMem
      have hOldGet : depOld.entries[i]? = some (depOld.entries[i]'hi) :=
        List.getElem?_eq_getElem hi
      have hNewGet : depNew.entries[i]? = some (depNew.entries[i]'(Nat.lt_of_lt_of_le hi hLen)) :=
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hLen)
      rw [hOldGet, hNewGet] at hSlot
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlot
      exact ⟨hSlot.1.1, hSlot.1.2, hSlot.2⟩
    · simp at hCheck
  · rintro ⟨hIsa, hLen, hSlots⟩
    have hHdr : ((depNew.isa == depOld.isa) && decide (depOld.entries.length ≤ depNew.entries.length)) = true := by
      simp [hIsa, hLen]
    simp only [hHdr, ↓reduceIte]
    rw [List.all_eq_true]
    intro i hMem
    have hi : i < depOld.entries.length := List.mem_range.mp hMem
    have hOldGet : depOld.entries[i]? = some (depOld.entries[i]'hi) :=
      List.getElem?_eq_getElem hi
    have hNewGet : depNew.entries[i]? = some (depNew.entries[i]'(Nat.lt_of_lt_of_le hi hLen)) :=
      List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hLen)
    rw [hOldGet, hNewGet]
    rcases hSlots i hi with ⟨hCid, hCap, hStack⟩
    simp [hCid, hCap, hStack]

/-- Soundness of the executable wire-level hot-swap checker: combined with behavioral
    `specFn` agreement for each preserved slot, `checkNstoHotswapSubsumesB = true` implies
    full `nstoArtifactSubsumes`. -/
theorem checkNstoHotswapSubsumesB_sound
    (depNew depOld : NstoArtifact)
    (hCheck : checkNstoHotswapSubsumesB depNew depOld = true)
    (hSpecEq :
      ∀ (i : Nat) (hiOld : i < depOld.entries.length) (hiNew : i < depNew.entries.length),
        (depNew.entries[i]'hiNew).specFn = (depOld.entries[i]'hiOld).specFn) :
    nstoArtifactSubsumes depNew depOld := by
  rcases (checkNstoHotswapSubsumesB_iff depNew depOld).mp hCheck with ⟨hIsa, hLen, hSlots⟩
  refine {
    isaEq := hIsa
    entriesGe := hLen
    slotSubsumes := ?_
  }
  intro i hi
  rcases hSlots i hi with ⟨hCid, hCap, hStack⟩
  exact ⟨hCid, hSpecEq i hi (Nat.lt_of_lt_of_le hi hLen), hCap, hStack⟩

/-- Completeness of the executable wire-level checker: every `nstoArtifactSubsumes` pair
    passes `checkNstoHotswapSubsumesB`. -/
theorem nstoArtifactSubsumes_checkB
    (depNew depOld : NstoArtifact)
    (hSub : nstoArtifactSubsumes depNew depOld) :
    checkNstoHotswapSubsumesB depNew depOld = true := by
  refine (checkNstoHotswapSubsumesB_iff depNew depOld).mpr ⟨hSub.isaEq, hSub.entriesGe, ?_⟩
  intro i hi
  rcases hSub.slotSubsumes i hi with ⟨hCid, _, hCap, hStack⟩
  exact ⟨hCid, hCap, hStack⟩

/-- Atomic O(1) base-table hot-swap: replaces only slot `depIdx` in `tbl.deps`. -/
def hotSwapBaseTable (tbl : ArtifactBaseTable) (depIdx : Nat) (depNew : NstoArtifact) :
    ArtifactBaseTable :=
  { deps := tbl.deps.set depIdx depNew }

private theorem hotswap_preserves_table_valid
    (tbl : ArtifactBaseTable) (depIdx : Nat) (depNew : NstoArtifact)
    (hTbl : ArtifactBaseTableValid tbl)
    (hk : depIdx < tbl.deps.length)
    (hNewValid : NstoArtifactValid depNew)
    (hNewDisjoint :
      ∀ (j : Nat) (hj : j < tbl.deps.length), j ≠ depIdx →
        vaRangeDisjoint depNew.baseAddr depNew.codeLen
                        tbl.deps[j].baseAddr tbl.deps[j].codeLen) :
    ArtifactBaseTableValid (hotSwapBaseTable tbl depIdx depNew) := by
  constructor
  · simp [hotSwapBaseTable, hTbl.depCountMax]
  · intro k hk'
    have hkOrig : k < tbl.deps.length := by simpa [hotSwapBaseTable] using hk'
    by_cases heq : k = depIdx
    · subst heq
      simpa [hotSwapBaseTable] using hNewValid
    · have hne : depIdx ≠ k := Ne.symm heq
      simpa [hotSwapBaseTable, List.getElem_set_ne hne] using hTbl.depsValid k hkOrig
  · intro i j hi' hj' hij
    have hiOrig : i < tbl.deps.length := by simpa [hotSwapBaseTable] using hi'
    have hjOrig : j < tbl.deps.length := by simpa [hotSwapBaseTable] using hj'
    by_cases hiEq : i = depIdx
    · subst hiEq
      have hjNe : j ≠ i := Ne.symm hij
      have hne : i ≠ j := hij
      simpa [hotSwapBaseTable, List.getElem_set_ne hne]
        using hNewDisjoint j hjOrig hjNe
    · by_cases hjEq : j = depIdx
      · subst hjEq
        have hiNe : i ≠ j := hij
        have hne : j ≠ i := Ne.symm hij
        have hd := hNewDisjoint i hiOrig hiNe
        simpa [hotSwapBaseTable, List.getElem_set_ne hne]
          using vaRangeDisjoint_symm hd
      · have hneI : depIdx ≠ i := Ne.symm hiEq
        have hneJ : depIdx ≠ j := Ne.symm hjEq
        simpa [hotSwapBaseTable, List.getElem_set_ne hneI, List.getElem_set_ne hneJ]
          using hTbl.rangesDisjoint i j hiOrig hjOrig hij

private theorem hotswap_preserves_caller_compat
    (caller : StoreLinkedCaller) (tbl : ArtifactBaseTable)
    (depIdx : Nat) (depNew : NstoArtifact)
    (hCompat : CallerCompatibleWithTable caller tbl)
    (hk : depIdx < tbl.deps.length)
    (hSubsume : nstoArtifactSubsumes depNew (tbl.deps[depIdx]'hk)) :
    CallerCompatibleWithTable caller (hotSwapBaseTable tbl depIdx depNew) := by
  have hDepBounds' : caller.callSite.depIdx < (hotSwapBaseTable tbl depIdx depNew).deps.length := by
    simpa [hotSwapBaseTable] using hCompat.depInBounds
  by_cases hSame : caller.callSite.depIdx = depIdx
  · have hGetNew :
        (hotSwapBaseTable tbl depIdx depNew).deps[caller.callSite.depIdx]'hDepBounds' = depNew := by
      simp [hotSwapBaseTable, hSame]
    have hIsaOld : caller.callerIsa = (tbl.deps[depIdx]'hk).isa := by
      simpa [hSame] using hCompat.isaMatch
    have hSlotOld : caller.callSite.slotIdx < (tbl.deps[depIdx]'hk).entries.length := by
      simpa [hSame] using hCompat.slotInBounds
    have hSlotNew : caller.callSite.slotIdx < depNew.entries.length :=
      Nat.lt_of_lt_of_le hSlotOld hSubsume.entriesGe
    have hSlotSub := hSubsume.slotSubsumes caller.callSite.slotIdx hSlotOld
    rcases hSlotSub with ⟨hCidSub, hSpecSub, hCapSub, hStackSub⟩
    have hCidOld :
        ((tbl.deps[depIdx]'hk).entries[caller.callSite.slotIdx]'hSlotOld).contractId =
          caller.callSite.expectedContractId := by
      simpa [hSame] using hCompat.contractIdEq
    have hSpecOld :
        ((tbl.deps[depIdx]'hk).entries[caller.callSite.slotIdx]'hSlotOld).specFn =
          caller.callSite.expectedSpec := by
      simpa [hSame] using hCompat.specFnEq
    have hCapOld :
        (((tbl.deps[depIdx]'hk).entries[caller.callSite.slotIdx]'hSlotOld).capMask &&&
          ~~~caller.callSite.callerCapBudget) = 0 := by
      simpa [hSame] using hCompat.capSubsumed
    have hStackOld :
        ((tbl.deps[depIdx]'hk).entries[caller.callSite.slotIdx]'hSlotOld).stackBound ≤
          caller.callSite.callerCalleeStackBudget := by
      simpa [hSame] using hCompat.stackSubsumed
    refine {
      depInBounds := hDepBounds'
      isaMatch := by
        simpa [hGetNew] using hIsaOld.trans hSubsume.isaEq.symm
      slotInBounds := by simpa [hGetNew] using hSlotNew
      contractIdEq := by
        simpa [hGetNew] using hCidSub.trans hCidOld
      specFnEq := by
        simpa [hGetNew] using hSpecSub.trans hSpecOld
      capSubsumed := by
        simpa [hGetNew] using uint64_capMask_trans _ _ _ hCapSub hCapOld
      stackSubsumed := by
        simpa [hGetNew] using Nat.le_trans hStackSub hStackOld
    }
  · have hne : depIdx ≠ caller.callSite.depIdx := Ne.symm hSame
    have hGetSame :
        (hotSwapBaseTable tbl depIdx depNew).deps[caller.callSite.depIdx]'hDepBounds' =
          tbl.deps[caller.callSite.depIdx]'hCompat.depInBounds := by
      simp [hotSwapBaseTable, List.getElem_set_ne hne]
    refine {
      depInBounds := hDepBounds'
      isaMatch := by simpa [hGetSame] using hCompat.isaMatch
      slotInBounds := by simpa [hGetSame] using hCompat.slotInBounds
      contractIdEq := by simpa [hGetSame] using hCompat.contractIdEq
      specFnEq := by simpa [hGetSame] using hCompat.specFnEq
      capSubsumed := by simpa [hGetSame] using hCompat.capSubsumed
      stackSubsumed := by simpa [hGetSame] using hCompat.stackSubsumed
    }

/-- Flagship Theorem 4 (`storeld_hotswap_preserves_caller_soundness`):
    Atomically replacing `base[depIdx]` with a new valid artifact `depNew` (with arbitrary
    shifted `bodyOffset`s and new 4 KiB-aligned `baseAddr`!) satisfying `nstoArtifactSubsumes depNew depOld`
    and retiring-slot non-aliasing `regionsDisjoint oldRegion newRegion`:
    1. Preserves `ArtifactBaseTableValid` and pairwise VA disjointness,
    2. Preserves retiring-v1 vs staged-v2 W^X non-aliasing during transition,
    3. Preserves `CallerCompatibleWithTable` (including ISA equality) with ZERO caller bytes modified,
    4. Deterministically resolves to `depNew`'s updated body VA inside `[base', base' + codeLen')`,
    5. Produces the EXACT same semantic `(retVal, finalHeap)` as before the hot-swap,
    6. Preserves the caller's original inclusive stack bound & capability envelope! -/
theorem storeld_hotswap_preserves_caller_soundness
    (caller : StoreLinkedCaller)
    (tbl : ArtifactBaseTable)
    (depIdx : Nat)
    (depNew : NstoArtifact)
    (hTbl : ArtifactBaseTableValid tbl)
    (hCompat : CallerCompatibleWithTable caller tbl)
    (hk : depIdx < tbl.deps.length)
    (hNewValid : NstoArtifactValid depNew)
    (hRetiringDisjoint : regionsDisjoint (tbl.deps[depIdx]'hk).vaRegion depNew.vaRegion)
    (hNewDisjoint :
      ∀ (j : Nat) (hj : j < tbl.deps.length), j ≠ depIdx →
        vaRangeDisjoint depNew.baseAddr depNew.codeLen
                        tbl.deps[j].baseAddr tbl.deps[j].codeLen)
    (hSubsume : nstoArtifactSubsumes depNew (tbl.deps[depIdx]'hk)) :
    let tbl' := hotSwapBaseTable tbl depIdx depNew
    ArtifactBaseTableValid tbl' ∧
    CallerCompatibleWithTable caller tbl' ∧
    regionsDisjoint (tbl.deps[depIdx]'hk).vaRegion depNew.vaRegion ∧
    (∀ (in0 in1 : UInt64) (heapMem stackMem0 : NstoMem),
      ∃ resOld resNew : StoreLinkedCallResult,
        execStoreLinkedCall caller tbl in0 in1 heapMem stackMem0 = some resOld ∧
        execStoreLinkedCall caller tbl' in0 in1 heapMem stackMem0 = some resNew ∧
        resNew.retVal = resOld.retVal ∧
        resNew.finalHeap = resOld.finalHeap ∧
        resNew.inclusiveStack ≤ caller.callerOwnStack + caller.callSite.callerCalleeStackBudget ∧
        (resNew.calleeCapsUsed &&& ~~~caller.callSite.callerCapBudget) = 0) := by
  intro tbl'
  have hTbl' : ArtifactBaseTableValid tbl' :=
    hotswap_preserves_table_valid tbl depIdx depNew hTbl hk hNewValid hNewDisjoint
  have hCompat' : CallerCompatibleWithTable caller tbl' :=
    hotswap_preserves_caller_compat caller tbl depIdx depNew hCompat hk hSubsume
  refine ⟨hTbl', hCompat', hRetiringDisjoint, ?_⟩
  intro in0 in1 heapMem stackMem0
  have hOld := storeld_base_offset_call_sound caller tbl hTbl hCompat in0 in1 heapMem stackMem0
  have hNew := storeld_base_offset_call_sound caller tbl' hTbl' hCompat' in0 in1 heapMem stackMem0
  rcases hOld with ⟨resOld, hExecOld, _, _, _, _, _, hRetOld, hHeapOld, _, _, _, _⟩
  rcases hNew with ⟨resNew, hExecNew, _, _, _, _, _, hRetNew, hHeapNew, _, hStackNew, _, hCapNew⟩
  refine ⟨resOld, resNew, hExecOld, hExecNew, ?_, ?_, hStackNew, hCapNew⟩
  · rw [hRetNew, hRetOld]
  · rw [hHeapNew, hHeapOld]

/-- Flagship Theorem 4b (`storeld_hotswap_transition_non_aliasing`):
    During the W^X hot-swap transition window when BOTH the retiring v1 artifact
    (`tbl.deps[depIdx]`) AND the staged v2 artifact (`depNew`) are simultaneously mapped
    (`stagedDeps := tbl.deps ++ [depNew]`):
    1. Every mapped region in `stagedDeps` is `NstoArtifactValid` (non-zero 4 KiB page-aligned),
    2. All `K + 1` mapped regions in `stagedDeps` are pairwise disjoint (zero overlap between
       retiring v1, staged v2, and all sibling dependencies),
    3. For any caller invoking `depIdx`, pre-swap (`v1`) and post-swap (`v2`) trampoline VAs
       and resolved body VAs are strictly non-aliasing (`resOld.trampolineVa ≠ resNew.trampolineVa`
       and `resOld.resolvedBodyVa ≠ resNew.resolvedBodyVa`) while preserving exact results. -/
theorem storeld_hotswap_transition_non_aliasing
    (caller : StoreLinkedCaller)
    (tbl : ArtifactBaseTable)
    (depIdx : Nat)
    (depNew : NstoArtifact)
    (hTbl : ArtifactBaseTableValid tbl)
    (hCompat : CallerCompatibleWithTable caller tbl)
    (hk : depIdx < tbl.deps.length)
    (hTarget : caller.callSite.depIdx = depIdx)
    (hNewValid : NstoArtifactValid depNew)
    (hRetiringDisjoint : regionsDisjoint (tbl.deps[depIdx]'hk).vaRegion depNew.vaRegion)
    (hNewDisjoint :
      ∀ (j : Nat) (hj : j < tbl.deps.length), j ≠ depIdx →
        vaRangeDisjoint depNew.baseAddr depNew.codeLen
                        tbl.deps[j].baseAddr tbl.deps[j].codeLen)
    (hSubsume : nstoArtifactSubsumes depNew (tbl.deps[depIdx]'hk)) :
    let stagedDeps := tbl.deps ++ [depNew]
    let tbl' := hotSwapBaseTable tbl depIdx depNew
    (∀ (k : Nat) (hStaged : k < stagedDeps.length), NstoArtifactValid (stagedDeps[k]'hStaged)) ∧
    (∀ (i j : Nat) (hi : i < stagedDeps.length) (hj : j < stagedDeps.length),
      i ≠ j → regionsDisjoint (stagedDeps[i]'hi).vaRegion (stagedDeps[j]'hj).vaRegion) ∧
    (∀ (in0 in1 : UInt64) (heapMem stackMem0 : NstoMem),
      ∃ resOld resNew : StoreLinkedCallResult,
        execStoreLinkedCall caller tbl in0 in1 heapMem stackMem0 = some resOld ∧
        execStoreLinkedCall caller tbl' in0 in1 heapMem stackMem0 = some resNew ∧
        resOld.trampolineVa ≠ resNew.trampolineVa ∧
        resOld.resolvedBodyVa ≠ resNew.resolvedBodyVa ∧
        resNew.retVal = resOld.retVal ∧
        resNew.finalHeap = resOld.finalHeap) := by
  intro stagedDeps tbl'
  have hAllDisjointNew :
      ∀ (j : Nat) (hj : j < tbl.deps.length),
        regionsDisjoint (tbl.deps[j]'hj).vaRegion depNew.vaRegion := by
    intro j hj
    by_cases hEq : j = depIdx
    · subst hEq
      exact hRetiringDisjoint
    · exact vaRangeDisjoint_symm (hNewDisjoint j hj hEq)
  refine ⟨?_, ?_, ?_⟩
  · intro k hStaged
    have hLen : stagedDeps.length = tbl.deps.length + 1 := by simp [stagedDeps]
    by_cases hLt : k < tbl.deps.length
    · have hGet : stagedDeps[k]'hStaged = tbl.deps[k]'hLt := by
        simp [stagedDeps, List.getElem_append_left hLt]
      rw [hGet]
      exact hTbl.depsValid k hLt
    · have hEq : k = tbl.deps.length := by omega
      subst hEq
      have hGet : stagedDeps[tbl.deps.length]'hStaged = depNew := by
        simp [stagedDeps]
      rw [hGet]
      exact hNewValid
  · intro i j hi hj hij
    have hLen : stagedDeps.length = tbl.deps.length + 1 := by simp [stagedDeps]
    by_cases hiLt : i < tbl.deps.length
    · by_cases hjLt : j < tbl.deps.length
      · have hGetI : stagedDeps[i]'hi = tbl.deps[i]'hiLt := by
          simp [stagedDeps, List.getElem_append_left hiLt]
        have hGetJ : stagedDeps[j]'hj = tbl.deps[j]'hjLt := by
          simp [stagedDeps, List.getElem_append_left hjLt]
        rw [hGetI, hGetJ]
        exact hTbl.rangesDisjoint i j hiLt hjLt hij
      · have hjEq : j = tbl.deps.length := by omega
        subst hjEq
        have hGetI : stagedDeps[i]'hi = tbl.deps[i]'hiLt := by
          simp [stagedDeps, List.getElem_append_left hiLt]
        have hGetJ : stagedDeps[tbl.deps.length]'hj = depNew := by
          simp [stagedDeps]
        rw [hGetI, hGetJ]
        exact hAllDisjointNew i hiLt
    · have hiEq : i = tbl.deps.length := by omega
      subst hiEq
      have hjLt : j < tbl.deps.length := by omega
      have hGetI : stagedDeps[tbl.deps.length]'hi = depNew := by
        simp [stagedDeps]
      have hGetJ : stagedDeps[j]'hj = tbl.deps[j]'hjLt := by
        simp [stagedDeps, List.getElem_append_left hjLt]
      rw [hGetI, hGetJ]
      exact vaRangeDisjoint_symm (hAllDisjointNew j hjLt)
  · intro in0 in1 heapMem stackMem0
    have hTbl' : ArtifactBaseTableValid tbl' :=
      hotswap_preserves_table_valid tbl depIdx depNew hTbl hk hNewValid hNewDisjoint
    have hCompat' : CallerCompatibleWithTable caller tbl' :=
      hotswap_preserves_caller_compat caller tbl depIdx depNew hCompat hk hSubsume
    have hOld := storeld_base_offset_call_sound caller tbl hTbl hCompat in0 in1 heapMem stackMem0
    have hNew := storeld_base_offset_call_sound caller tbl' hTbl' hCompat' in0 in1 heapMem stackMem0
    rcases hOld with ⟨resOld, hExecOld, hTrampOld, _, _, hBodyLoOld, hBodyHiOld, hRetOld, hHeapOld, _, _, _, _⟩
    rcases hNew with ⟨resNew, hExecNew, hTrampNew, _, _, hBodyLoNew, hBodyHiNew, hRetNew, hHeapNew, _, _, _, _⟩
    have hDepOldEq : tbl.deps[caller.callSite.depIdx]'hCompat.depInBounds = tbl.deps[depIdx]'hk := by
      simp [hTarget]
    have hDepNewEq : tbl'.deps[caller.callSite.depIdx]'hCompat'.depInBounds = depNew := by
      simp [tbl', hotSwapBaseTable, hTarget]
    rw [hDepOldEq] at hTrampOld hBodyLoOld hBodyHiOld
    rw [hDepNewEq] at hTrampNew hBodyLoNew hBodyHiNew
    have hOldValid : NstoArtifactValid (tbl.deps[depIdx]'hk) := hTbl.depsValid depIdx hk
    have hSlotOld : caller.callSite.slotIdx < (tbl.deps[depIdx]'hk).entries.length := by
      simpa [hTarget] using hCompat.slotInBounds
    have hSlotNew : caller.callSite.slotIdx < depNew.entries.length :=
      Nat.lt_of_lt_of_le hSlotOld hSubsume.entriesGe
    have hTrampLtOld : caller.callSite.slotIdx * nstoTrampolineStride < (tbl.deps[depIdx]'hk).codeLen := by
      have hFit := hOldValid.trampolinesFit
      unfold nstoTrampolineStride at hFit ⊢
      omega
    have hTrampLtNew : caller.callSite.slotIdx * nstoTrampolineStride < depNew.codeLen := by
      have hFit := hNewValid.trampolinesFit
      unfold nstoTrampolineStride at hFit ⊢
      omega
    have hTrampNe : resOld.trampolineVa ≠ resNew.trampolineVa := by
      rw [hTrampOld, hTrampNew]
      rcases hRetiringDisjoint with h1 | h2
      · dsimp [NstoArtifact.vaRegion] at h1; omega
      · dsimp [NstoArtifact.vaRegion] at h2; omega
    have hBodyNe : resOld.resolvedBodyVa ≠ resNew.resolvedBodyVa := by
      rcases hRetiringDisjoint with h1 | h2
      · dsimp [NstoArtifact.vaRegion] at h1; omega
      · dsimp [NstoArtifact.vaRegion] at h2; omega
    refine ⟨resOld, resNew, hExecOld, hExecNew, hTrampNe, hBodyNe, ?_, ?_⟩
    · rw [hRetNew, hRetOld]
    · rw [hHeapNew, hHeapOld]

/-! ============================================================================
    SECTION 6: `O(artifacts)` Relocation Complexity Proof (Theorem 5)
    ============================================================================ -/

/-- A single loader base-pointer relocation write `(depIdx, baseAddr)`. -/
structure BaseRelocWrite where
  depIdx   : Nat
  baseAddr : Nat
  deriving DecidableEq, Repr

/-- Exact sequence of loader base-pointer writes required to link `tbl`:
    strictly one base-pointer write per dependency artifact (`O(K)`), NEVER per exported symbol (`O(S)`). -/
def computeStoreldRelocWrites (tbl : ArtifactBaseTable) : List BaseRelocWrite :=
  tbl.deps.zipIdx.map fun (dep, idx) => { depIdx := idx, baseAddr := dep.baseAddr }

/-- Total number of exported symbol slots across all artifacts in `tbl`. -/
def totalExportedSymbols (tbl : ArtifactBaseTable) : Nat :=
  tbl.deps.foldl (fun acc dep => acc + dep.entries.length) 0

/-- Flagship Theorem 5 (`storeld_reloc_writes_eq_dep_count`):
    Loader relocation work is strictly `K = tbl.deps.length` base-pointer writes,
    completely independent of `totalExportedSymbols tbl`! -/
theorem storeld_reloc_writes_eq_dep_count (tbl : ArtifactBaseTable) :
    (computeStoreldRelocWrites tbl).length = tbl.deps.length := by
  unfold computeStoreldRelocWrites
  simp

/-- Every dependency index `k < K` receives its exact base-pointer write `{ depIdx := k, baseAddr := base[k] }`. -/
theorem storeld_reloc_write_at_idx (tbl : ArtifactBaseTable) (k : Nat) (hk : k < tbl.deps.length) :
    (computeStoreldRelocWrites tbl)[k]'(by rw [storeld_reloc_writes_eq_dep_count]; exact hk) =
      { depIdx := k, baseAddr := tbl.deps[k].baseAddr } := by
  unfold computeStoreldRelocWrites
  simp [List.getElem_zipIdx]

private theorem replicate_length_eq {α : Type} (n : Nat) (x : α) :
    (List.replicate n x).length = n :=
  List.length_replicate

/-- Helper constructing an artifact stub with `numEntries` exported slots (for scaling witness). -/
private def mkScalingDep (baseAddr : Nat) (numEntries : Nat) : NstoArtifact :=
  let dummyEntry : NstoEntry := {
    contractId := 0x1111#256
    slotIndex  := 0
    bodyOffset := numEntries * nstoTrampolineStride
    bodyLen    := 16
    stackBound := 16
    capMask    := 0
    specFn     := fun a0 _ h => (a0, h)
    bodyExec   := { run := fun a0 _ h s => (a0, h, s, 0, 0) }
  }
  { artifactId := BitVec.ofNat 256 baseAddr
    abiId      := 0xAB10#256
    isa        := .x86_64
    baseAddr   := baseAddr
    codeLen    := numEntries * nstoTrampolineStride + numEntries * 16
    entries    := List.replicate numEntries dummyEntry
    codeBytes  := []
    wxRxOnly   := true }

/-- Concrete scaling table with `K = 4` dependency artifacts × `1024` exported slots each = `S = 4096` symbols. -/
def scalingTable4x1024 : ArtifactBaseTable :=
  { deps := [
      mkScalingDep 0x100000 1024,
      mkScalingDep 0x200000 1024,
      mkScalingDep 0x300000 1024,
      mkScalingDep 0x400000 1024
    ] }

private theorem mkScalingDep_entries_len (baseAddr numEntries : Nat) :
    (mkScalingDep baseAddr numEntries).entries.length = numEntries := by
  unfold mkScalingDep
  exact List.length_replicate

/-- Concrete Scaling Witness: `K = 4` loader relocation writes for `S = 4096` exported slots! -/
theorem witness_scaling_4_deps_4096_symbols :
    (computeStoreldRelocWrites scalingTable4x1024).length = 4 ∧
    totalExportedSymbols scalingTable4x1024 = 4096 := by
  constructor
  · rw [storeld_reloc_writes_eq_dep_count]
    rfl
  · unfold scalingTable4x1024 totalExportedSymbols
    simp only [List.foldl_cons, List.foldl_nil, mkScalingDep_entries_len]

/-! ============================================================================
    SECTION 7: Concrete Non-Vacuous End-to-End Witnesses (x86-64, AArch64, Hot-Swap)
    ============================================================================ -/

private def addSpec (a0 a1 : UInt64) (h : NstoMem) : UInt64 × NstoMem := (a0 + a1, h)
private def xorSpec (a0 a1 : UInt64) (h : NstoMem) : UInt64 × NstoMem := (a0 ^^^ a1, h)
private def mulSpec (a0 a1 : UInt64) (h : NstoMem) : UInt64 × NstoMem := (a0 * a1, h)

private def addExecV1 : NstoBodyExec := { run := fun a0 a1 h s => (a0 + a1, h, s, 24, 0x01) }
private def xorExecV1 : NstoBodyExec := { run := fun a0 a1 h s => (a0 ^^^ a1, h, s, 28, 0x03) }
private def addExecV2 : NstoBodyExec := { run := fun a0 a1 h s => (a0 + a1, h, s, 8,  0x01) }
private def xorExecV2 : NstoBodyExec := { run := fun a0 a1 h s => (a0 ^^^ a1, h, s, 16, 0x01) }
private def mulExecV2 : NstoBodyExec := { run := fun a0 a1 h s => (a0 * a1, h, s, 8,  0x00) }

/-- Concrete x86-64 `NSTO` v1 artifact `v1` at `0x100000` (2 slots, bodies at offsets `16` and `32`). -/
def witnessDepX86V1 : NstoArtifact :=
  let t0 := encodeX86NstoTrampoline 0 16
  let t1 := encodeX86NstoTrampoline 8 32
  let bodyPadding := List.replicate 48 x86Int3Byte
  { artifactId := 0xA001#256
    abiId      := 0xAB01#256
    isa        := .x86_64
    baseAddr   := 0x100000
    codeLen    := 64
    entries    := [
      { contractId := 0xC001#256, slotIndex := 0, bodyOffset := 16, bodyLen := 16,
        stackBound := 32, capMask := 0x03, specFn := addSpec, bodyExec := addExecV1 },
      { contractId := 0xC002#256, slotIndex := 1, bodyOffset := 32, bodyLen := 24,
        stackBound := 32, capMask := 0x03, specFn := xorSpec, bodyExec := xorExecV1 }
    ]
    codeBytes  := t0 ++ t1 ++ bodyPadding
    wxRxOnly   := true }

/-- Concrete second disjoint x86-64 artifact at `0x200000`. -/
def witnessDepAux : NstoArtifact :=
  let t0 := encodeX86NstoTrampoline 0 8
  let bodyPadding := List.replicate 24 x86Int3Byte
  { artifactId := 0xA002#256
    abiId      := 0xAB01#256
    isa        := .x86_64
    baseAddr   := 0x200000
    codeLen    := 32
    entries    := [
      { contractId := 0xC009#256, slotIndex := 0, bodyOffset := 8, bodyLen := 16,
        stackBound := 16, capMask := 0x01, specFn := addSpec, bodyExec := addExecV2 }
    ]
    codeBytes  := t0 ++ bodyPadding
    wxRxOnly   := true }

/-- Concrete replacement x86-64 artifact `v2` at DIFFERENT `baseAddr = 0x300000`, with
    SHIFTED `bodyOffset`s (`slot 0: 16 -> 24`, `slot 1: 32 -> 48`), TIGHTER `stackBound` (`32 -> 16`),
    TIGHTER `capMask` (`0x03 -> 0x01`), and an EXTRA exported slot (`2 -> 3` entries). -/
def witnessDepX86V2 : NstoArtifact :=
  let t0 := encodeX86NstoTrampoline 0 24
  let t1 := encodeX86NstoTrampoline 8 48
  let t2 := encodeX86NstoTrampoline 16 64
  let bodyPadding := List.replicate 64 x86Int3Byte
  { artifactId := 0xA003#256
    abiId      := 0xAB01#256
    isa        := .x86_64
    baseAddr   := 0x300000
    codeLen    := 88
    entries    := [
      { contractId := 0xC001#256, slotIndex := 0, bodyOffset := 24, bodyLen := 24,
        stackBound := 16, capMask := 0x01, specFn := addSpec, bodyExec := addExecV2 },
      { contractId := 0xC002#256, slotIndex := 1, bodyOffset := 48, bodyLen := 16,
        stackBound := 16, capMask := 0x01, specFn := xorSpec, bodyExec := xorExecV2 },
      { contractId := 0xC003#256, slotIndex := 2, bodyOffset := 64, bodyLen := 16,
        stackBound := 16, capMask := 0x00, specFn := mulSpec, bodyExec := mulExecV2 }
    ]
    codeBytes  := t0 ++ t1 ++ t2 ++ bodyPadding
    wxRxOnly   := true }

/-- Concrete `ArtifactBaseTable` with 2 disjoint W^X RX artifacts. -/
def witnessTableV1 : ArtifactBaseTable :=
  { deps := [witnessDepX86V1, witnessDepAux] }

/-- Concrete store-linked caller invoking `(dep 0, slot 1)` (`xorSpec`) with `callerOwnStack = 16`. -/
def witnessCaller : StoreLinkedCaller :=
  { callerIsa := .x86_64
    callerBytes := [0x48, 0x89, 0xF8, 0xC3]
    callerOwnStack := 16
    callSite := {
      depIdx := 0
      slotIdx := 1
      expectedContractId := 0xC002#256
      expectedSpec := xorSpec
      callerCapBudget := 0x03
      callerCalleeStackBudget := 32
    }
    prepArgs := fun a b => (a, b)
    postRet := fun r => r }

private theorem trampolineSlice_slot0 (t0 rest : List UInt8) (h0 : t0.length = 8) :
    trampolineSlice (t0 ++ rest) 0 = t0 := by
  unfold trampolineSlice nstoTrampolineStride
  simp [h0]

private theorem trampolineSlice_slot1 (t0 t1 rest : List UInt8)
    (h0 : t0.length = 8) (h1 : t1.length = 8) :
    trampolineSlice (t0 ++ t1 ++ rest) 1 = t1 := by
  unfold trampolineSlice nstoTrampolineStride
  rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by omega), List.nil_append]
  simp [h1]

private theorem trampolineSlice_slot2 (t0 t1 t2 rest : List UInt8)
    (h0 : t0.length = 8) (h1 : t1.length = 8) (h2 : t2.length = 8) :
    trampolineSlice (t0 ++ t1 ++ t2 ++ rest) 2 = t2 := by
  unfold trampolineSlice nstoTrampolineStride
  have h01 : (t0 ++ t1).length = 16 := by simp [h0, h1]
  rw [List.append_assoc (t0 ++ t1) t2 rest, List.drop_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by omega), List.nil_append]
  simp [h2]

private theorem encodeX86NstoTrampoline_length (s b : Nat) :
    (encodeX86NstoTrampoline s b).length = 8 := rfl

private theorem encodeA64NstoTrampoline_length (s b : Nat) :
    (encodeA64NstoTrampoline s b).length = 8 := rfl

private theorem cap_01_sub_03 : ((0x01 : UInt64) &&& ~~~(0x03 : UInt64)) = 0 := by decide
private theorem cap_03_sub_03 : ((0x03 : UInt64) &&& ~~~(0x03 : UInt64)) = 0 := by decide
private theorem cap_01_sub_01 : ((0x01 : UInt64) &&& ~~~(0x01 : UInt64)) = 0 := by decide
private theorem cap_00_sub_00 : ((0x00 : UInt64) &&& ~~~(0x00 : UInt64)) = 0 := by decide

private theorem witnessDepX86V1_valid : NstoArtifactValid witnessDepX86V1 := by
  refine {
    wxRxOnly := rfl
    baseAddrPos := by dsimp [witnessDepX86V1]; omega
    baseAddrPageAligned := by decide
    entryCountPos := by decide
    entryCountMax := by decide
    codeBytesLen := by simp [witnessDepX86V1, encodeX86NstoTrampoline_length]
    trampolinesFit := by decide
    noVaWrap := by dsimp [witnessDepX86V1]; omega
    aarch64CodeLenAligned := fun h => nomatch h
    entriesValid := ?_
    bodiesAscendingDisjoint := ?_
    uniqueContractIds := ?_
    leadingGapValid := fun _ => rfl
    interBodyGapsValid := ?_
    trailingGapValid := fun _ => rfl
  }
  · intro i hi
    match i with
    | 0 =>
      refine ⟨rfl, by simp [witnessDepX86V1, nstoTrampolineStride],
              by simp [witnessDepX86V1], by simp [witnessDepX86V1],
              (fun h => nomatch h), ?_, ?_⟩
      · dsimp [witnessDepX86V1, decodeNstoTrampoline]
        rw [List.append_assoc, trampolineSlice_slot0 _ _ (encodeX86NstoTrampoline_length 0 16)]
        exact decodeX86NstoTrampoline_encode_exact 0 16 (by omega) (by omega)
      · intro a0 a1 h s
        exact ⟨rfl, by simp [addExecV1, witnessDepX86V1], cap_01_sub_03⟩
    | 1 =>
      refine ⟨rfl, by simp [witnessDepX86V1, nstoTrampolineStride],
              by simp [witnessDepX86V1], by simp [witnessDepX86V1],
              (fun h => nomatch h), ?_, ?_⟩
      · dsimp [witnessDepX86V1, decodeNstoTrampoline]
        rw [trampolineSlice_slot1 _ _ _ (encodeX86NstoTrampoline_length 0 16)
              (encodeX86NstoTrampoline_length 8 32)]
        exact decodeX86NstoTrampoline_encode_exact 8 32 (by omega) (by omega)
      · intro a0 a1 h s
        exact ⟨rfl, by simp [xorExecV1, witnessDepX86V1], cap_03_sub_03⟩
    | _ + 2 =>
      dsimp [witnessDepX86V1] at hi
      omega
  · intro i j hi hj hij
    match i, j with
    | 0, 1 => simp [witnessDepX86V1]
    | 0, 0 => omega
    | 1, 0 => omega
    | 1, 1 => omega
    | _ + 2, _ => dsimp [witnessDepX86V1] at hi; omega
    | _, _ + 2 => dsimp [witnessDepX86V1] at hj; omega
  · intro i j hi hj hne
    match i, j with
    | 0, 1 => simp only [witnessDepX86V1, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 1, 0 => simp only [witnessDepX86V1, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 0, 0 => exact absurd rfl hne
    | 1, 1 => exact absurd rfl hne
    | _ + 2, _ => dsimp [witnessDepX86V1] at hi; omega
    | _, _ + 2 => dsimp [witnessDepX86V1] at hj; omega
  · intro i hi
    match i with
    | 0 => rfl
    | _ + 1 => dsimp [witnessDepX86V1] at hi; omega

private theorem witnessDepAux_valid : NstoArtifactValid witnessDepAux := by
  refine {
    wxRxOnly := rfl
    baseAddrPos := by dsimp [witnessDepAux]; omega
    baseAddrPageAligned := by decide
    entryCountPos := by decide
    entryCountMax := by decide
    codeBytesLen := by simp [witnessDepAux, encodeX86NstoTrampoline_length]
    trampolinesFit := by decide
    noVaWrap := by dsimp [witnessDepAux]; omega
    aarch64CodeLenAligned := fun h => nomatch h
    entriesValid := ?_
    bodiesAscendingDisjoint := ?_
    uniqueContractIds := ?_
    leadingGapValid := fun _ => rfl
    interBodyGapsValid := ?_
    trailingGapValid := fun _ => rfl
  }
  · intro i hi
    match i with
    | 0 =>
      refine ⟨rfl, by simp [witnessDepAux, nstoTrampolineStride],
              by simp [witnessDepAux], by simp [witnessDepAux],
              (fun h => nomatch h), ?_, ?_⟩
      · dsimp [witnessDepAux, decodeNstoTrampoline]
        rw [trampolineSlice_slot0 _ _ (encodeX86NstoTrampoline_length 0 8)]
        exact decodeX86NstoTrampoline_encode_exact 0 8 (by omega) (by omega)
      · intro a0 a1 h s
        exact ⟨rfl, by simp [addExecV2, witnessDepAux], cap_01_sub_01⟩
    | _ + 1 => dsimp [witnessDepAux] at hi; omega
  · intro i j hi hj hij
    match i, j with
    | 0, 0 => omega
    | _ + 1, _ => dsimp [witnessDepAux] at hi; omega
    | _, _ + 1 => dsimp [witnessDepAux] at hj; omega
  · intro i j hi hj hne
    match i, j with
    | 0, 0 => exact absurd rfl hne
    | _ + 1, _ => dsimp [witnessDepAux] at hi; omega
    | _, _ + 1 => dsimp [witnessDepAux] at hj; omega
  · intro i hi
    dsimp [witnessDepAux] at hi; omega

private theorem witnessDepX86V2_valid : NstoArtifactValid witnessDepX86V2 := by
  refine {
    wxRxOnly := rfl
    baseAddrPos := by dsimp [witnessDepX86V2]; omega
    baseAddrPageAligned := by decide
    entryCountPos := by decide
    entryCountMax := by decide
    codeBytesLen := by simp [witnessDepX86V2, encodeX86NstoTrampoline_length]
    trampolinesFit := by decide
    noVaWrap := by dsimp [witnessDepX86V2]; omega
    aarch64CodeLenAligned := fun h => nomatch h
    entriesValid := ?_
    bodiesAscendingDisjoint := ?_
    uniqueContractIds := ?_
    leadingGapValid := fun _ => rfl
    interBodyGapsValid := ?_
    trailingGapValid := fun _ => rfl
  }
  · intro i hi
    match i with
    | 0 =>
      refine ⟨rfl, by simp [witnessDepX86V2, nstoTrampolineStride],
              by simp [witnessDepX86V2], by simp [witnessDepX86V2],
              (fun h => nomatch h), ?_, ?_⟩
      · dsimp [witnessDepX86V2, decodeNstoTrampoline]
        rw [List.append_assoc, List.append_assoc,
            trampolineSlice_slot0 _ _ (encodeX86NstoTrampoline_length 0 24)]
        exact decodeX86NstoTrampoline_encode_exact 0 24 (by omega) (by omega)
      · intro a0 a1 h s
        exact ⟨rfl, by simp [addExecV2, witnessDepX86V2], cap_01_sub_01⟩
    | 1 =>
      refine ⟨rfl, by simp [witnessDepX86V2, nstoTrampolineStride],
              by simp [witnessDepX86V2], by simp [witnessDepX86V2],
              (fun h => nomatch h), ?_, ?_⟩
      · dsimp [witnessDepX86V2, decodeNstoTrampoline]
        rw [List.append_assoc (encodeX86NstoTrampoline 0 24 ++ encodeX86NstoTrampoline 8 48),
            trampolineSlice_slot1 _ _ _ (encodeX86NstoTrampoline_length 0 24)
              (encodeX86NstoTrampoline_length 8 48)]
        exact decodeX86NstoTrampoline_encode_exact 8 48 (by omega) (by omega)
      · intro a0 a1 h s
        exact ⟨rfl, by simp [xorExecV2, witnessDepX86V2], cap_01_sub_01⟩
    | 2 =>
      refine ⟨rfl, by simp [witnessDepX86V2, nstoTrampolineStride],
              by simp [witnessDepX86V2], by simp [witnessDepX86V2],
              (fun h => nomatch h), ?_, ?_⟩
      · dsimp [witnessDepX86V2, decodeNstoTrampoline]
        rw [trampolineSlice_slot2 _ _ _ _ (encodeX86NstoTrampoline_length 0 24)
              (encodeX86NstoTrampoline_length 8 48) (encodeX86NstoTrampoline_length 16 64)]
        exact decodeX86NstoTrampoline_encode_exact 16 64 (by omega) (by omega)
      · intro a0 a1 h s
        exact ⟨rfl, by simp [mulExecV2, witnessDepX86V2], cap_00_sub_00⟩
    | _ + 3 => dsimp [witnessDepX86V2] at hi; omega
  · intro i j hi hj hij
    match i, j with
    | 0, 1 => simp [witnessDepX86V2]
    | 0, 2 => simp [witnessDepX86V2]
    | 1, 2 => simp [witnessDepX86V2]
    | 0, 0 => omega
    | 1, 0 => omega
    | 1, 1 => omega
    | 2, 0 => omega
    | 2, 1 => omega
    | 2, 2 => omega
    | _ + 3, _ => dsimp [witnessDepX86V2] at hi; omega
    | _, _ + 3 => dsimp [witnessDepX86V2] at hj; omega
  · intro i j hi hj hne
    match i, j with
    | 0, 1 => simp only [witnessDepX86V2, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 0, 2 => simp only [witnessDepX86V2, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 1, 0 => simp only [witnessDepX86V2, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 1, 2 => simp only [witnessDepX86V2, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 2, 0 => simp only [witnessDepX86V2, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 2, 1 => simp only [witnessDepX86V2, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 0, 0 => exact absurd rfl hne
    | 1, 1 => exact absurd rfl hne
    | 2, 2 => exact absurd rfl hne
    | _ + 3, _ => dsimp [witnessDepX86V2] at hi; omega
    | _, _ + 3 => dsimp [witnessDepX86V2] at hj; omega
  · intro i hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => dsimp [witnessDepX86V2] at hi; omega

private theorem witnessTableV1_valid : ArtifactBaseTableValid witnessTableV1 := by
  refine {
    depCountMax := by decide
    depsValid := ?_
    rangesDisjoint := ?_
  }
  · intro k hk
    match k with
    | 0 => exact witnessDepX86V1_valid
    | 1 => exact witnessDepAux_valid
    | _ + 2 => dsimp [witnessTableV1] at hk; omega
  · intro i j hi hj hij
    match i, j with
    | 0, 1 => exact Or.inl (by simp [witnessTableV1, witnessDepX86V1, witnessDepAux])
    | 1, 0 => exact Or.inr (by simp [witnessTableV1, witnessDepX86V1, witnessDepAux])
    | 0, 0 => exact absurd rfl hij
    | 1, 1 => exact absurd rfl hij
    | _ + 2, _ => dsimp [witnessTableV1] at hi; omega
    | _, _ + 2 => dsimp [witnessTableV1] at hj; omega

private theorem witnessCaller_compat : CallerCompatibleWithTable witnessCaller witnessTableV1 :=
  { depInBounds := by decide
    isaMatch := rfl
    slotInBounds := by decide
    contractIdEq := rfl
    specFnEq := rfl
    capSubsumed := cap_03_sub_03
    stackSubsumed := by decide }

private theorem witnessV2_subsumes_V1 : nstoArtifactSubsumes witnessDepX86V2 witnessDepX86V1 := by
  refine {
    isaEq := rfl
    entriesGe := by decide
    slotSubsumes := ?_
  }
  intro i hi
  match i with
  | 0 => exact ⟨rfl, rfl, cap_01_sub_03, by simp [witnessDepX86V2, witnessDepX86V1]⟩
  | 1 => exact ⟨rfl, rfl, cap_01_sub_03, by simp [witnessDepX86V2, witnessDepX86V1]⟩
  | _ + 2 => dsimp [witnessDepX86V1] at hi; omega

/-- Non-Vacuous End-to-End Positive Witness 1: Live x86-64 store-linked call execution
    instantiating `storeld_base_offset_call_sound` on concrete `witnessTableV1`. -/
theorem witness_x86_64_storeld_e2e
    (in0 in1 : UInt64) (heapMem stackMem0 : NstoMem) :
    ∃ res : StoreLinkedCallResult,
      execStoreLinkedCall witnessCaller witnessTableV1 in0 in1 heapMem stackMem0 = some res ∧
      res.trampolineVa = 0x100008 ∧
      res.resolvedBodyVa = 0x100020 ∧
      res.retVal = (in0 ^^^ in1) ∧
      res.inclusiveStack ≤ 48 := by
  have h := storeld_base_offset_call_sound witnessCaller witnessTableV1
    witnessTableV1_valid witnessCaller_compat in0 in1 heapMem stackMem0
  rcases h with ⟨res, hExec, hTramp, _, hBody, _, _, hRet, _, hStack, _, _, _⟩
  exact ⟨res, hExec, hTramp, hBody, hRet, hStack⟩

/-- Non-Vacuous End-to-End Positive Witness 2: Zero-rebuild atomic hot-swap from `depV1`
    (`base 0x100000, bodyOffset 32`) to `depV2` (`base 0x300000, bodyOffset 48` — shifted!)
    preserving exact caller semantics, stack envelope, capabilities, and retiring-slot
    W^X non-aliasing with ZERO caller rebuild. -/
theorem witness_hotswap_shifted_body_offset_zero_caller_rebuild
    (in0 in1 : UInt64) (heapMem stackMem0 : NstoMem) :
    let tbl' := hotSwapBaseTable witnessTableV1 0 witnessDepX86V2
    (witnessDepX86V2.entries[1]'(by decide)).bodyOffset ≠
      (witnessDepX86V1.entries[1]'(by decide)).bodyOffset ∧
    checkNstoHotswapSubsumesB witnessDepX86V2 witnessDepX86V1 = true ∧
    ArtifactBaseTableValid tbl' ∧
    regionsDisjoint witnessDepX86V1.vaRegion witnessDepX86V2.vaRegion ∧
    ∃ resOld resNew : StoreLinkedCallResult,
      execStoreLinkedCall witnessCaller witnessTableV1 in0 in1 heapMem stackMem0 = some resOld ∧
      execStoreLinkedCall witnessCaller tbl' in0 in1 heapMem stackMem0 = some resNew ∧
      resOld.resolvedBodyVa ≠ resNew.resolvedBodyVa ∧
      resNew.retVal = resOld.retVal ∧
      resNew.finalHeap = resOld.finalHeap ∧
      resNew.inclusiveStack ≤ 48 := by
  have hRetiringDisj :
      regionsDisjoint (witnessTableV1.deps[0]'(by decide)).vaRegion witnessDepX86V2.vaRegion :=
    Or.inl (by simp [witnessTableV1, witnessDepX86V1, witnessDepX86V2, NstoArtifact.vaRegion])
  have hDisj :
      ∀ (j : Nat) (hj : j < witnessTableV1.deps.length), j ≠ 0 →
        vaRangeDisjoint witnessDepX86V2.baseAddr witnessDepX86V2.codeLen
                        witnessTableV1.deps[j].baseAddr witnessTableV1.deps[j].codeLen := by
    intro j hj hne
    match j with
    | 0 => exact absurd rfl hne
    | 1 => exact Or.inr (by simp [witnessDepX86V2, witnessTableV1, witnessDepAux])
    | _ + 2 => dsimp [witnessTableV1] at hj; omega
  have hSwap := storeld_hotswap_preserves_caller_soundness
    witnessCaller witnessTableV1 0 witnessDepX86V2
    witnessTableV1_valid witnessCaller_compat (by decide)
    witnessDepX86V2_valid hRetiringDisj hDisj witnessV2_subsumes_V1
  have hTrans := storeld_hotswap_transition_non_aliasing
    witnessCaller witnessTableV1 0 witnessDepX86V2
    witnessTableV1_valid witnessCaller_compat (by decide) rfl
    witnessDepX86V2_valid hRetiringDisj hDisj witnessV2_subsumes_V1
  rcases hSwap with ⟨hTbl', _, hRetOut, hExecAll⟩
  rcases hExecAll in0 in1 heapMem stackMem0 with ⟨resOld, resNew, hEO, hEN, hRet, hHeap, hStack, _⟩
  rcases hTrans.2.2 in0 in1 heapMem stackMem0 with ⟨resOld', resNew', hEO', hEN', _, hBodyNe', _, _⟩
  have hOldEq : resOld' = resOld := Option.some.inj (hEO'.symm.trans hEO)
  have hNewEq : resNew' = resNew := Option.some.inj (hEN'.symm.trans hEN)
  rw [hOldEq, hNewEq] at hBodyNe'
  exact ⟨by decide, by decide, hTbl', hRetOut, resOld, resNew, hEO, hEN, hBodyNe', hRet, hHeap, hStack⟩

/-- Non-Vacuous End-to-End Positive Witness 3: Concrete AArch64 `B imm26; BRK #0`
    trampoline encoding (`slotOff = 8`, `bodyOff = 48` -> `[0x0A, 0x00, 0x00, 0x14, 0x00, 0x00, 0x20, 0xD4]`)
    instantiating `decodeA64NstoTrampoline_encode_roundtrip`. -/
theorem witness_aarch64_storeld_trampoline_roundtrip :
    encodeA64NstoTrampoline 8 48 = [0x0A, 0x00, 0x00, 0x14, 0x00, 0x00, 0x20, 0xD4] ∧
    decodeA64NstoTrampolineBounded 8 64 16 (encodeA64NstoTrampoline 8 48) = some 48 := by
  refine ⟨by decide, ?_⟩
  exact (decodeA64NstoTrampoline_encode_roundtrip 8 48 64 16
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.1

/-! ============================================================================
    SECTION 8: Eight Fail-Closed Adversarial Negative Controls
    ============================================================================ -/

/-- Adversarial overlapping artifact table: `[0x100000, 0x100040)` overlaps `[0x100020, 0x100060)`. -/
def badOverlapTable : ArtifactBaseTable :=
  { deps := [witnessDepX86V1, { witnessDepAux with baseAddr := 0x100020, codeLen := 64 }] }

/-- Negative Control 1: Overlapping artifact VA ranges are strictly rejected. -/
theorem neg_overlapping_artifact_ranges_rejected :
    ¬ ArtifactBaseTableValid badOverlapTable ∧
    vaRangeDisjointB 0x100000 64 0x100020 64 = false := by
  constructor
  · intro hValid
    have hd := hValid.rangesDisjoint 0 1 (by decide) (by decide) (by decide)
    simp [badOverlapTable, witnessDepX86V1, witnessDepAux] at hd
    rcases hd with h1 | h2 <;> omega
  · decide

/-- Adversarial x86-64 artifact whose entry trampoline jumps past `codeLen` (`0x100 ≥ 64`). -/
def badOobTrampolineBytes : List UInt8 := encodeX86NstoTrampoline 0 0x100

def badOobArtifact : NstoArtifact :=
  { witnessDepAux with
    codeBytes := badOobTrampolineBytes ++ List.replicate 24 x86Int3Byte }

private theorem decodeX86NstoTrampolineBounded_of_some_oob
    (slotOff codeLen trampEnd : Nat) (bytes : List UInt8) (target : Nat)
    (hDec : decodeX86NstoTrampoline slotOff bytes = some target)
    (hOob : codeLen ≤ target) :
    decodeX86NstoTrampolineBounded slotOff codeLen trampEnd bytes = none := by
  unfold decodeX86NstoTrampolineBounded
  rw [hDec]
  have hNot : ¬ (trampEnd ≤ target ∧ target < codeLen) := by omega
  simp [hNot]

/-- Negative Control 2: Trampoline targeting out-of-bounds offset (`target ≥ codeLen`) is rejected. -/
theorem neg_trampoline_oob_target_rejected :
    decodeX86NstoTrampolineBounded 0 32 8 badOobTrampolineBytes = none ∧
    ¬ NstoArtifactValid badOobArtifact := by
  have hDec : decodeX86NstoTrampoline 0 badOobTrampolineBytes = some 0x100 :=
    decodeX86NstoTrampoline_encode_exact 0 0x100 (by omega) (by omega)
  constructor
  · exact decodeX86NstoTrampolineBounded_of_some_oob 0 32 8 badOobTrampolineBytes 0x100 hDec (by omega)
  · intro hValid
    have hE := hValid.entriesValid 0 (by decide)
    have hEntryDec := hE.2.2.2.2.2.1
    have hEval :
        decodeNstoTrampoline badOobArtifact.isa (0 * nstoTrampolineStride)
          (trampolineSlice badOobArtifact.codeBytes 0) = some 0x100 := by
      dsimp [badOobArtifact, badOobTrampolineBytes, witnessDepAux, decodeNstoTrampoline]
      rw [trampolineSlice_slot0 _ _ (encodeX86NstoTrampoline_length 0 0x100)]
      exact hDec
    rw [hEval] at hEntryDec
    cases hEntryDec

/-- Adversarial x86-64 indirect-branch gadgets (`jmp rax` = `FF E0`, `call rax` = `FF D0`). -/
def indirectJmpRaxTrampoline : List UInt8 := [0xFF, 0xE0, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC]
def indirectCallRaxTrampoline : List UInt8 := [0xFF, 0xD0, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC]

/-- Negative Control 3: Any `0xFF` indirect branch/call gadget inside a trampoline slot is rejected. -/
theorem neg_indirect_gadget_in_trampoline_rejected :
    decodeX86NstoTrampoline 0 indirectJmpRaxTrampoline = none ∧
    decodeX86NstoTrampoline 0 indirectCallRaxTrampoline = none ∧
    hasIndirectBranchOp (decodeX86TrampolineOps indirectJmpRaxTrampoline) = true ∧
    hasIndirectBranchOp (decodeX86TrampolineOps indirectCallRaxTrampoline) = true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Adversarial replacement artifact escalating `capMask` (`0x03 -> 0x07`, extra bit `0x04`). -/
def badCapEscalatingDep : NstoArtifact :=
  { witnessDepX86V2 with
    entries := [
      { contractId := 0xC001#256, slotIndex := 0, bodyOffset := 24, bodyLen := 24,
        stackBound := 16, capMask := 0x01, specFn := addSpec, bodyExec := addExecV2 },
      { contractId := 0xC002#256, slotIndex := 1, bodyOffset := 48, bodyLen := 16,
        stackBound := 16, capMask := 0x07, specFn := xorSpec, bodyExec := xorExecV2 }
    ] }

/-- Negative Control 4: Hot-swap attempting capability escalation (`(capMask' &&& ~~~capMask) ≠ 0`) is rejected. -/
theorem neg_hotswap_cap_escalation_rejected :
    ¬ nstoArtifactSubsumes badCapEscalatingDep witnessDepX86V1 ∧
    checkNstoHotswapSubsumesB badCapEscalatingDep witnessDepX86V1 = false := by
  constructor
  · intro hSub
    have hSlot := hSub.slotSubsumes 1 (by decide)
    have hCap := hSlot.2.2.1
    have hNe : ((0x07 : UInt64) &&& ~~~(0x03 : UInt64)) ≠ 0 := by decide
    exact hNe hCap
  · decide

/-- Adversarial replacement artifact widening `stackBound` (`32 -> 64`). -/
def badStackWideningDep : NstoArtifact :=
  { witnessDepX86V2 with
    entries := [
      { contractId := 0xC001#256, slotIndex := 0, bodyOffset := 24, bodyLen := 24,
        stackBound := 16, capMask := 0x01, specFn := addSpec, bodyExec := addExecV2 },
      { contractId := 0xC002#256, slotIndex := 1, bodyOffset := 48, bodyLen := 16,
        stackBound := 64, capMask := 0x01, specFn := xorSpec, bodyExec := xorExecV2 }
    ] }

/-- Negative Control 5: Hot-swap attempting stack-bound widening (`stackBound' > stackBound`) is rejected. -/
theorem neg_hotswap_stack_widening_rejected :
    ¬ nstoArtifactSubsumes badStackWideningDep witnessDepX86V1 ∧
    checkNstoHotswapSubsumesB badStackWideningDep witnessDepX86V1 = false := by
  constructor
  · intro hSub
    have hSlot := hSub.slotSubsumes 1 (by decide)
    have hStack := hSlot.2.2.2
    simp [badStackWideningDep, witnessDepX86V1] at hStack
  · decide

/-- Valid AArch64 artifact at `0x400000` implementing the exact same contracts with tighter
    stack/capability bounds as `witnessDepX86V2`, used to prove cross-ISA hot-swap rejection
    is non-vacuous (valid AArch64 artifact rejected strictly because `aarch64 ≠ x86_64`). -/
def badCrossIsaDep : NstoArtifact :=
  let t0 := encodeA64NstoTrampoline 0 24
  let t1 := encodeA64NstoTrampoline 8 48
  let t2 := encodeA64NstoTrampoline 16 64
  let brk4 : List UInt8 := [0x00, 0x00, 0x20, 0xD4]
  let bodyPadding := (List.replicate 16 brk4).flatten
  { artifactId := 0xA004#256
    abiId      := 0xAB02#256
    isa        := .aarch64
    baseAddr   := 0x400000
    codeLen    := 88
    entries    := [
      { contractId := 0xC001#256, slotIndex := 0, bodyOffset := 24, bodyLen := 24,
        stackBound := 16, capMask := 0x01, specFn := addSpec, bodyExec := addExecV2 },
      { contractId := 0xC002#256, slotIndex := 1, bodyOffset := 48, bodyLen := 16,
        stackBound := 16, capMask := 0x01, specFn := xorSpec, bodyExec := xorExecV2 },
      { contractId := 0xC003#256, slotIndex := 2, bodyOffset := 64, bodyLen := 16,
        stackBound := 16, capMask := 0x00, specFn := mulSpec, bodyExec := mulExecV2 }
    ]
    codeBytes  := t0 ++ t1 ++ t2 ++ bodyPadding
    wxRxOnly   := true }

private theorem badCrossIsaDep_valid : NstoArtifactValid badCrossIsaDep := by
  refine {
    wxRxOnly := rfl
    baseAddrPos := by dsimp [badCrossIsaDep]; omega
    baseAddrPageAligned := by decide
    entryCountPos := by decide
    entryCountMax := by decide
    codeBytesLen := by decide
    trampolinesFit := by decide
    noVaWrap := by dsimp [badCrossIsaDep]; omega
    aarch64CodeLenAligned := fun _ => by decide
    entriesValid := ?_
    bodiesAscendingDisjoint := ?_
    uniqueContractIds := ?_
    leadingGapValid := fun _ => rfl
    interBodyGapsValid := ?_
    trailingGapValid := fun _ => by
      simp only [badCrossIsaDep, List.length_cons, List.length_nil,
        List.getElem_cons_zero, List.getElem_cons_succ]
      decide
  }
  · intro i hi
    match i with
    | 0 =>
      refine ⟨rfl, by simp [badCrossIsaDep, nstoTrampolineStride],
              by simp [badCrossIsaDep], by simp [badCrossIsaDep],
              (fun _ => ⟨by simp [badCrossIsaDep], by simp [badCrossIsaDep]⟩), ?_, ?_⟩
      · dsimp [badCrossIsaDep, decodeNstoTrampoline]
        rw [List.append_assoc, List.append_assoc,
            trampolineSlice_slot0 _ _ (encodeA64NstoTrampoline_length 0 24)]
        exact decodeA64NstoTrampoline_encode_exact 0 24 (by omega) (by decide) (by decide)
      · intro a0 a1 h s
        exact ⟨rfl, by simp [addExecV2, badCrossIsaDep], cap_01_sub_01⟩
    | 1 =>
      refine ⟨rfl, by simp [badCrossIsaDep, nstoTrampolineStride],
              by simp [badCrossIsaDep], by simp [badCrossIsaDep],
              (fun _ => ⟨by simp [badCrossIsaDep], by simp [badCrossIsaDep]⟩), ?_, ?_⟩
      · dsimp [badCrossIsaDep, decodeNstoTrampoline]
        rw [List.append_assoc (encodeA64NstoTrampoline 0 24 ++ encodeA64NstoTrampoline 8 48),
            trampolineSlice_slot1 _ _ _ (encodeA64NstoTrampoline_length 0 24)
              (encodeA64NstoTrampoline_length 8 48)]
        exact decodeA64NstoTrampoline_encode_exact 8 48 (by omega) (by decide) (by decide)
      · intro a0 a1 h s
        exact ⟨rfl, by simp [xorExecV2, badCrossIsaDep], cap_01_sub_01⟩
    | 2 =>
      refine ⟨rfl, by simp [badCrossIsaDep, nstoTrampolineStride],
              by simp [badCrossIsaDep], by simp [badCrossIsaDep],
              (fun _ => ⟨by simp [badCrossIsaDep], by simp [badCrossIsaDep]⟩), ?_, ?_⟩
      · dsimp [badCrossIsaDep, decodeNstoTrampoline]
        rw [trampolineSlice_slot2 _ _ _ _ (encodeA64NstoTrampoline_length 0 24)
              (encodeA64NstoTrampoline_length 8 48) (encodeA64NstoTrampoline_length 16 64)]
        exact decodeA64NstoTrampoline_encode_exact 16 64 (by omega) (by decide) (by decide)
      · intro a0 a1 h s
        exact ⟨rfl, by simp [mulExecV2, badCrossIsaDep], cap_00_sub_00⟩
    | _ + 3 => dsimp [badCrossIsaDep] at hi; omega
  · intro i j hi hj hij
    match i, j with
    | 0, 1 => simp [badCrossIsaDep]
    | 0, 2 => simp [badCrossIsaDep]
    | 1, 2 => simp [badCrossIsaDep]
    | 0, 0 => omega
    | 1, 0 => omega
    | 1, 1 => omega
    | 2, 0 => omega
    | 2, 1 => omega
    | 2, 2 => omega
    | _ + 3, _ => dsimp [badCrossIsaDep] at hi; omega
    | _, _ + 3 => dsimp [badCrossIsaDep] at hj; omega
  · intro i j hi hj hne
    match i, j with
    | 0, 1 => simp only [badCrossIsaDep, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 0, 2 => simp only [badCrossIsaDep, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 1, 0 => simp only [badCrossIsaDep, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 1, 2 => simp only [badCrossIsaDep, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 2, 0 => simp only [badCrossIsaDep, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 2, 1 => simp only [badCrossIsaDep, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 0, 0 => exact absurd rfl hne
    | 1, 1 => exact absurd rfl hne
    | 2, 2 => exact absurd rfl hne
    | _ + 3, _ => dsimp [badCrossIsaDep] at hi; omega
    | _, _ + 3 => dsimp [badCrossIsaDep] at hj; omega
  · intro i hi
    match i with
    | 0 => simp only [badCrossIsaDep, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 1 => simp only [badCrossIsaDep, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | _ + 2 => dsimp [badCrossIsaDep] at hi; omega

/-- Negative Control 6: Hot-swap attempting to replace an `x86_64` dependency with a valid
    `aarch64` dependency fails closed in `nstoArtifactSubsumes`, `checkNstoHotswapSubsumesB`,
    `CallerCompatibleWithTable`, and `execStoreLinkedCall`. -/
theorem neg_hotswap_cross_isa_rejected :
    NstoArtifactValid badCrossIsaDep ∧
    ¬ nstoArtifactSubsumes badCrossIsaDep witnessDepX86V1 ∧
    checkNstoHotswapSubsumesB badCrossIsaDep witnessDepX86V1 = false ∧
    ¬ CallerCompatibleWithTable witnessCaller (hotSwapBaseTable witnessTableV1 0 badCrossIsaDep) ∧
    (∀ (in0 in1 : UInt64) (heapMem stackMem0 : NstoMem),
      execStoreLinkedCall witnessCaller (hotSwapBaseTable witnessTableV1 0 badCrossIsaDep)
        in0 in1 heapMem stackMem0 = none) := by
  refine ⟨badCrossIsaDep_valid, ?_, by decide, ?_, ?_⟩
  · intro hSub
    have hIsa := hSub.isaEq
    simp [badCrossIsaDep, witnessDepX86V1] at hIsa
  · intro hCompat
    have hIsa := hCompat.isaMatch
    simp [witnessCaller, hotSwapBaseTable, witnessTableV1, badCrossIsaDep] at hIsa
  · intro in0 in1 heapMem stackMem0
    simp [execStoreLinkedCall, witnessCaller, hotSwapBaseTable, witnessTableV1, badCrossIsaDep]

/-- Adversarial artifact with non-4 KiB-aligned `baseAddr = 0x10000080` (`% 4096 = 128 ≠ 0`). -/
def badUnalignedDep : NstoArtifact :=
  { witnessDepX86V1 with baseAddr := 0x10000080 }

/-- Adversarial artifact with null `baseAddr = 0` (`¬ baseAddr > 0`). -/
def badZeroBaseDep : NstoArtifact :=
  { witnessDepX86V1 with baseAddr := 0 }

/-- Negative Control 7: Unaligned (`0x10000080`) and zero (`0`) `baseAddr` values fail closed. -/
theorem neg_unaligned_base_addr_rejected :
    ¬ NstoArtifactValid badUnalignedDep ∧
    ¬ NstoArtifactValid badZeroBaseDep ∧
    checkBaseAddrAlignedB 0x10000080 = false ∧
    checkBaseAddrAlignedB 0 = false := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro hValid
    have hAligned := hValid.baseAddrPageAligned
    simp [badUnalignedDep, nstoPageSize] at hAligned
  · intro hValid
    have hPos := hValid.baseAddrPos
    simp [badZeroBaseDep] at hPos

/-- Adversarial replacement artifact `v2` mapped at the exact same 4 KiB-aligned base address
    (`0x100000`) as retiring `witnessDepX86V1` (aliasing the retiring slot during hot-swap). -/
def badAliasingV2Dep : NstoArtifact :=
  { witnessDepX86V2 with baseAddr := 0x100000 }

private theorem badAliasingV2Dep_valid : NstoArtifactValid badAliasingV2Dep := by
  refine {
    wxRxOnly := witnessDepX86V2_valid.wxRxOnly
    baseAddrPos := by dsimp [badAliasingV2Dep]; omega
    baseAddrPageAligned := by decide
    entryCountPos := witnessDepX86V2_valid.entryCountPos
    entryCountMax := witnessDepX86V2_valid.entryCountMax
    codeBytesLen := witnessDepX86V2_valid.codeBytesLen
    trampolinesFit := witnessDepX86V2_valid.trampolinesFit
    noVaWrap := by dsimp [badAliasingV2Dep, witnessDepX86V2]; omega
    aarch64CodeLenAligned := witnessDepX86V2_valid.aarch64CodeLenAligned
    entriesValid := witnessDepX86V2_valid.entriesValid
    bodiesAscendingDisjoint := witnessDepX86V2_valid.bodiesAscendingDisjoint
    uniqueContractIds := witnessDepX86V2_valid.uniqueContractIds
    leadingGapValid := witnessDepX86V2_valid.leadingGapValid
    interBodyGapsValid := witnessDepX86V2_valid.interBodyGapsValid
    trailingGapValid := witnessDepX86V2_valid.trailingGapValid
  }

/-- Negative Control 8: Staged v2 artifact aliasing the retiring v1 region (`0x100000`) is
    rejected by `regionsDisjoint` even when valid and contract-subsuming. -/
theorem neg_hotswap_retiring_slot_alias_rejected :
    NstoArtifactValid badAliasingV2Dep ∧
    nstoArtifactSubsumes badAliasingV2Dep witnessDepX86V1 ∧
    ¬ regionsDisjoint witnessDepX86V1.vaRegion badAliasingV2Dep.vaRegion ∧
    vaRangeDisjointB witnessDepX86V1.baseAddr witnessDepX86V1.codeLen
                     badAliasingV2Dep.baseAddr badAliasingV2Dep.codeLen = false := by
  refine ⟨badAliasingV2Dep_valid,
    { isaEq := witnessV2_subsumes_V1.isaEq
      entriesGe := witnessV2_subsumes_V1.entriesGe
      slotSubsumes := witnessV2_subsumes_V1.slotSubsumes },
    ?_, by decide⟩
  intro hDisj
  simp [regionsDisjoint, NstoArtifact.vaRegion, witnessDepX86V1, badAliasingV2Dep,
        witnessDepX86V2] at hDisj
  rcases hDisj with h1 | h2 <;> omega

/-- Negative Control 9 (P2-26): Duplicate `contractId` across entries, non-trap gap byte (`0xC3`),
    oversized gap (`16 > 15 B`), and unaligned AArch64 `bodyLen` (`% 4 ≠ 0`) ALL fail closed
    against the tightened `NstoArtifactValid` invariant. -/
def badDupContractDep : NstoArtifact :=
  { witnessDepX86V1 with
    entries := [
      { contractId := 0xC001#256, slotIndex := 0, bodyOffset := 16, bodyLen := 16,
        stackBound := 32, capMask := 0x03, specFn := addSpec, bodyExec := addExecV1 },
      { contractId := 0xC001#256, slotIndex := 1, bodyOffset := 32, bodyLen := 24,
        stackBound := 32, capMask := 0x03, specFn := xorSpec, bodyExec := xorExecV1 }
    ] }

def badGapByteDep : NstoArtifact :=
  { witnessDepX86V1 with
    codeBytes := witnessDepX86V1.codeBytes.set 60 0xC3 }

def badOversizedGapDep : NstoArtifact :=
  { witnessDepX86V1 with
    entries := [
      { contractId := 0xC001#256, slotIndex := 0, bodyOffset := 16, bodyLen := 16,
        stackBound := 32, capMask := 0x03, specFn := addSpec, bodyExec := addExecV1 },
      { contractId := 0xC002#256, slotIndex := 1, bodyOffset := 32, bodyLen := 16,
        stackBound := 32, capMask := 0x03, specFn := xorSpec, bodyExec := xorExecV1 }
    ] }

def badA64UnalignedLenDep : NstoArtifact :=
  { badCrossIsaDep with
    entries := [
      { contractId := 0xC001#256, slotIndex := 0, bodyOffset := 24, bodyLen := 22,
        stackBound := 16, capMask := 0x01, specFn := addSpec, bodyExec := addExecV2 },
      { contractId := 0xC002#256, slotIndex := 1, bodyOffset := 48, bodyLen := 16,
        stackBound := 16, capMask := 0x01, specFn := xorSpec, bodyExec := xorExecV2 },
      { contractId := 0xC003#256, slotIndex := 2, bodyOffset := 64, bodyLen := 16,
        stackBound := 16, capMask := 0x00, specFn := mulSpec, bodyExec := mulExecV2 }
    ] }

theorem neg_nsto_tightened_invariants_rejected :
    ¬ NstoArtifactValid badDupContractDep ∧
    ¬ NstoArtifactValid badGapByteDep ∧
    ¬ NstoArtifactValid badOversizedGapDep ∧
    ¬ NstoArtifactValid badA64UnalignedLenDep := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hdup := h.uniqueContractIds 0 1 (by decide) (by decide) (by decide)
    exact hdup rfl
  · intro h
    have hgap := h.trailingGapValid (by decide)
    have hbad : checkNstoGapValidB badGapByteDep.isa badGapByteDep.codeBytes
        (badGapByteDep.entries[badGapByteDep.entries.length - 1].bodyOffset +
          badGapByteDep.entries[badGapByteDep.entries.length - 1].bodyLen)
        badGapByteDep.codeLen = false := rfl
    rw [hbad] at hgap
    exact Bool.false_ne_true hgap
  · intro h
    have hgap := h.trailingGapValid (by decide)
    have hbad : checkNstoGapValidB badOversizedGapDep.isa badOversizedGapDep.codeBytes
        (badOversizedGapDep.entries[badOversizedGapDep.entries.length - 1].bodyOffset +
          badOversizedGapDep.entries[badOversizedGapDep.entries.length - 1].bodyLen)
        badOversizedGapDep.codeLen = false := rfl
    rw [hbad] at hgap
    exact Bool.false_ne_true hgap
  · intro h
    have he := h.entriesValid 0 (by decide)
    have hal := he.2.2.2.2.1 rfl
    have hmod : (22 : Nat) % 4 = 0 := hal.2
    omega

/-! ============================================================================
    SECTION 9: Concrete Byte-Decoded Body Execution Bridge (`[P2-26b]`)
               x86-64 & AArch64 Real Machine-Byte Instantiations + Hot-Swap
    ============================================================================ -/

/-- Extract the exact `[bodyOff, bodyOff + bodyLen)` byte slice from an artifact's `codeBytes`. -/
def nstoBodySlice (codeBytes : List UInt8) (bodyOff bodyLen : Nat) : List UInt8 :=
  (codeBytes.drop bodyOff).take bodyLen

/-- Minimal real System V AMD64 instruction subset decoded directly from `NSTO` v1 RX body bytes
    (explicitly rejecting `0xCC` `INT3` traps!). -/
inductive NstoX86Inst where
  | movRaxRdi     -- 48 89 F8       : mov rax, rdi
  | movRaxRsi     -- 48 89 F0       : mov rax, rsi
  | addRaxRsi     -- 48 01 F0       : add rax, rsi
  | xorRaxRsi     -- 48 31 F0       : xor rax, rsi
  | xorRaxRdi     -- 48 31 F8       : xor rax, rdi
  | leaRaxRdiRsi  -- 48 8D 04 37    : lea rax, [rdi + rsi]
  | nop           -- 90             : nop
  | ret           -- C3             : ret
  deriving DecidableEq, Repr

/-- Exact byte-level x86-64 decoder for `NSTO` v1 function bodies. Fails closed (`none`) on
    `0xCC` trap sleds or any unrecognized opcode. -/
def decodeNstoX86Inst : List UInt8 → Option (NstoX86Inst × List UInt8)
  | 0x48 :: 0x89 :: 0xF8 :: rest => some (.movRaxRdi, rest)
  | 0x48 :: 0x89 :: 0xF0 :: rest => some (.movRaxRsi, rest)
  | 0x48 :: 0x01 :: 0xF0 :: rest => some (.addRaxRsi, rest)
  | 0x48 :: 0x31 :: 0xF0 :: rest => some (.xorRaxRsi, rest)
  | 0x48 :: 0x31 :: 0xF8 :: rest => some (.xorRaxRdi, rest)
  | 0x48 :: 0x8D :: 0x04 :: 0x37 :: rest => some (.leaRaxRdiRsi, rest)
  | 0x90 :: rest => some (.nop, rest)
  | 0xC3 :: rest => some (.ret, rest)
  | _ => none

/-- Fuel-bounded iterative decoder for a complete x86-64 `NSTO` function body. -/
def decodeNstoX86ProgAux : Nat → List UInt8 → Option (List NstoX86Inst)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    match decodeNstoX86Inst bs with
    | some (ins, rest) =>
      match decodeNstoX86ProgAux fuel rest with
      | some prog => some (ins :: prog)
      | none => none
    | none => none

/-- Full byte-level x86-64 body decoder (`List UInt8 → Option (List NstoX86Inst)`). -/
def decodeNstoX86Prog (bs : List UInt8) : Option (List NstoX86Inst) :=
  decodeNstoX86ProgAux bs.length bs

/-- Explicit System V AMD64 register state for decoded `NSTO` v1 x86-64 body execution
    (arbitrary non-default `rax0` and callee-saved registers — NEVER a `rax := 0` stub!). -/
structure NstoX86State where
  rdi : UInt64
  rsi : UInt64
  rax : UInt64
  rbx : UInt64
  rbp : UInt64
  r12 : UInt64
  r13 : UInt64
  r14 : UInt64
  r15 : UInt64
  rsp : UInt64
  deriving DecidableEq, Repr

/-- System V AMD64 callee-saved register + stack-pointer preservation predicate. -/
def x86CalleeSavedPreserved (init post : NstoX86State) : Prop :=
  post.rbx = init.rbx ∧
  post.rbp = init.rbp ∧
  post.r12 = init.r12 ∧
  post.r13 = init.r13 ∧
  post.r14 = init.r14 ∧
  post.r15 = init.r15 ∧
  post.rsp = init.rsp

/-- Concrete register-level execution of a decoded x86-64 `NstoX86Inst` body under System V AMD64
    starting from arbitrary `st : NstoX86State` (arbitrary `st.rax` and callee-saved registers!).
    Returns `none` if execution falls off the end without executing `ret`. -/
def execNstoX86Prog : List NstoX86Inst → NstoX86State → Option NstoX86State
  | [], _ => none
  | .ret :: _, st => some st
  | .nop :: rest, st => execNstoX86Prog rest st
  | .movRaxRdi :: rest, st => execNstoX86Prog rest { st with rax := st.rdi }
  | .movRaxRsi :: rest, st => execNstoX86Prog rest { st with rax := st.rsi }
  | .addRaxRsi :: rest, st => execNstoX86Prog rest { st with rax := st.rax + st.rsi }
  | .xorRaxRsi :: rest, st => execNstoX86Prog rest { st with rax := st.rax ^^^ st.rsi }
  | .xorRaxRdi :: rest, st => execNstoX86Prog rest { st with rax := st.rax ^^^ st.rdi }
  | .leaRaxRdiRsi :: rest, st => execNstoX86Prog rest { st with rax := st.rdi + st.rsi }

/-- **Concrete Decoded-Body Validity Predicate (`NstoDecodedBodyValid`, `[P2-26b]`, `[R2-P1-9]`):**
    Bridges an `NSTO` v1 entry's abstract `bodyExec` directly to real byte-level decoded
    instruction execution of `nstoBodySlice dep.codeBytes entry.bodyOffset entry.bodyLen`:
    - On `.x86_64`: `bodyBytes` decodes via `decodeNstoX86Prog` to real x86-64 instructions
      (NEVER `0xCC` traps!) whose execution `execNstoX86Prog` from **ANY arbitrary initial
      `NstoX86State`** (arbitrary `rax0`, arbitrary callee-saved regs `rbx..r15`, `rsp`)
      matches `entry.bodyExec.run` on ALL `(a0, a1, heapMem, stackMem0)` AND preserves all
      System V callee-saved registers (`x86CalleeSavedPreserved init post`)!
    - On `.aarch64`: `bodyBytes` executes via permission-checked **`Aarch64PureSem.execA64AbiAuth`**
      (enforcing `MemAuth` authority isolation on every memory access!) to a halted `A64State`
      whose `x0` return register and memory match `entry.bodyExec.run` on ALL
      `(a0, a1, heapMem, stackMem0)` AND preserves ALL AAPCS64 callee-saved registers
      (`Aarch64PureSem.a64CalleeSavedPreserved init post`)! -/
def NstoDecodedBodyValid (dep : NstoArtifact) (entry : NstoEntry) : Prop :=
  let bodyBytes := nstoBodySlice dep.codeBytes entry.bodyOffset entry.bodyLen
  match dep.isa with
  | .x86_64 =>
    ∃ prog : List NstoX86Inst,
      decodeNstoX86Prog bodyBytes = some prog ∧
      ∀ (a0 a1 : UInt64) (heapMem stackMem0 : NstoMem) (init : NstoX86State),
        init.rdi = a0 →
        init.rsi = a1 →
        let r := entry.bodyExec.run a0 a1 heapMem stackMem0
        ∃ post : NstoX86State,
          execNstoX86Prog prog init = some post ∧
          post.rax = r.1 ∧
          x86CalleeSavedPreserved init post ∧
          r.2.1 = heapMem
  | .aarch64 =>
    0 < bodyBytes.length ∧ bodyBytes.length % 4 = 0 ∧
    ∃ fuel : Nat,
      ∀ (auth : Aarch64PureSem.MemAuth)
        (a0 a1 : UInt64) (heapMem stackMem0 : NstoMem)
        (init : Aarch64PureSem.A64AbiInit),
        Aarch64PureSem.a64AbiPrecond init →
        Aarch64PureSem.MemReadableRange auth (init.regs Aarch64PureSem.regX1) 1 →
        init.regs Aarch64PureSem.regX0 = a0.toBitVec →
        init.regs Aarch64PureSem.regX1 = a1.toBitVec →
        (∀ addr : BitVec 64, init.mem addr = heapMem addr.toNat) →
        ∃ post : Aarch64PureSem.A64State,
          Aarch64PureSem.execA64AbiAuth auth bodyBytes fuel init = some post ∧
          post.halted = true ∧
          post.regs Aarch64PureSem.regX0 = (entry.bodyExec.run a0 a1 heapMem stackMem0).1.toBitVec ∧
          post.mem = init.mem ∧
          Aarch64PureSem.a64CalleeSavedPreserved init post

/-- Concrete observable result of trampoline dispatch + real byte-decoded body execution. -/
structure StoreLinkedDecodedCallResult where
  trampolineVa    : Nat
  resolvedBodyOff : Nat
  resolvedBodyVa  : Nat
  retVal          : UInt64
  deriving DecidableEq, Repr

/-- **Real Byte-Decoded x86-64 Store-Linked Call (`execStoreLinkedDecodedX86Call`, `[P2-26b]`, `[R2-P1-9]`):**
    Dispatches through the 8-byte `0xE9 rel32` W^X trampoline at `slotIdx * 8`, extracts the
    resolved body bytes `[targetOff, targetOff + bodyLen)`, decodes them with `decodeNstoX86Prog`,
    and executes the decoded x86-64 instructions directly from arbitrary `init : NstoX86State`
    (with `rdi/rsi` bound to `caller.prepArgs in0 in1`, NEVER hardcoding `rax := 0`!). -/
def execStoreLinkedDecodedX86Call
    (caller : StoreLinkedCaller)
    (tbl : ArtifactBaseTable)
    (in0 in1 : UInt64)
    (init : NstoX86State) : Option (StoreLinkedDecodedCallResult × NstoX86State) :=
  match tbl.deps[caller.callSite.depIdx]? with
  | none => none
  | some dep =>
    if dep.isa == .x86_64 && caller.callerIsa == .x86_64 then
      let slotIdx := caller.callSite.slotIdx
      let trampOff := slotIdx * nstoTrampolineStride
      let trampVa := dep.baseAddr + trampOff
      match decodeX86NstoTrampoline trampOff (trampolineSlice dep.codeBytes slotIdx) with
      | none => none
      | some targetOff =>
        match dep.entries[slotIdx]? with
        | none => none
        | some entry =>
          if targetOff == entry.bodyOffset && targetOff + entry.bodyLen ≤ dep.codeLen then
            let bodyBytes := nstoBodySlice dep.codeBytes targetOff entry.bodyLen
            match decodeNstoX86Prog bodyBytes with
            | none => none
            | some prog =>
              let args := caller.prepArgs in0 in1
              let st0 : NstoX86State := { init with rdi := args.1, rsi := args.2 }
              match execNstoX86Prog prog st0 with
              | none => none
              | some post =>
                some ({
                  trampolineVa    := trampVa
                  resolvedBodyOff := targetOff
                  resolvedBodyVa  := dep.baseAddr + targetOff
                  retVal          := caller.postRet post.rax
                }, post)
          else none
    else none

/-- **Real Byte-Decoded AArch64 Store-Linked Call (`execStoreLinkedDecodedA64Call`, `[P2-26b]`, `[R2-P1-9]`):**
    Dispatches through the 8-byte `B imm26; BRK #0` W^X trampoline at `slotIdx * 8`, extracts
    the resolved body bytes `[targetOff, targetOff + bodyLen)`, and executes them directly via
    permission-checked **`Aarch64PureSem.execA64AbiAuth auth`** (enforcing `MemAuth` memory
    authority isolation on every load/store, NEVER consulting `entry.bodyExec`!). -/
def execStoreLinkedDecodedA64Call
    (auth : Aarch64PureSem.MemAuth)
    (caller : StoreLinkedCaller)
    (tbl : ArtifactBaseTable)
    (fuel : Nat)
    (init : Aarch64PureSem.A64AbiInit) : Option (StoreLinkedDecodedCallResult × Aarch64PureSem.A64State) :=
  match tbl.deps[caller.callSite.depIdx]? with
  | none => none
  | some dep =>
    if dep.isa == .aarch64 && caller.callerIsa == .aarch64 then
      let slotIdx := caller.callSite.slotIdx
      let trampOff := slotIdx * nstoTrampolineStride
      let trampVa := dep.baseAddr + trampOff
      match decodeA64NstoTrampoline trampOff (trampolineSlice dep.codeBytes slotIdx) with
      | none => none
      | some targetOff =>
        match dep.entries[slotIdx]? with
        | none => none
        | some entry =>
          if targetOff == entry.bodyOffset && targetOff + entry.bodyLen ≤ dep.codeLen then
            let bodyBytes := nstoBodySlice dep.codeBytes targetOff entry.bodyLen
            match Aarch64PureSem.execA64AbiAuth auth bodyBytes fuel init with
            | none => none
            | some post =>
              if post.halted then
                let rawRet := UInt64.ofBitVec (post.regs Aarch64PureSem.regX0)
                some ({
                  trampolineVa    := trampVa
                  resolvedBodyOff := targetOff
                  resolvedBodyVa  := dep.baseAddr + targetOff
                  retVal          := caller.postRet rawRet
                }, post)
              else none
          else none
    else none

/-- **Bridge Theorem 9a (`storeld_decoded_x86_call_agrees`, `[P2-26b]`, `[R2-P1-9]`):**
    When the target x86-64 entry satisfies `NstoDecodedBodyValid`, real byte-decoded execution
    `execStoreLinkedDecodedX86Call` from ANY arbitrary `init : NstoX86State` (arbitrary `rax0`
    and callee-saved regs) agrees IDENTICALLY with `execStoreLinkedCall` on `trampolineVa`,
    `resolvedBodyOff`, `resolvedBodyVa`, and `retVal`, AND preserves all System V callee-saved
    registers (`x86CalleeSavedPreserved init post`)! -/
theorem storeld_decoded_x86_call_agrees
    (caller : StoreLinkedCaller)
    (tbl : ArtifactBaseTable)
    (hTbl : ArtifactBaseTableValid tbl)
    (hCompat : CallerCompatibleWithTable caller tbl)
    (hIsa : caller.callerIsa = .x86_64)
    (hDecBody :
      let dep := tbl.deps[caller.callSite.depIdx]'hCompat.depInBounds
      let entry := dep.entries[caller.callSite.slotIdx]'hCompat.slotInBounds
      NstoDecodedBodyValid dep entry)
    (in0 in1 : UInt64) (heapMem stackMem0 : NstoMem) (init : NstoX86State) :
    ∃ (res : StoreLinkedCallResult) (dres : StoreLinkedDecodedCallResult) (post : NstoX86State),
      execStoreLinkedCall caller tbl in0 in1 heapMem stackMem0 = some res ∧
      execStoreLinkedDecodedX86Call caller tbl in0 in1 init = some (dres, post) ∧
      x86CalleeSavedPreserved init post ∧
      dres.trampolineVa = res.trampolineVa ∧
      dres.resolvedBodyOff = res.resolvedBodyOff ∧
      dres.resolvedBodyVa = res.resolvedBodyVa ∧
      dres.retVal = res.retVal := by
  let dep := tbl.deps[caller.callSite.depIdx]'hCompat.depInBounds
  let entry := dep.entries[caller.callSite.slotIdx]'hCompat.slotInBounds
  have hDepIsa : dep.isa = .x86_64 := hCompat.isaMatch.symm.trans hIsa
  have hDepValid : NstoArtifactValid dep := hTbl.depsValid caller.callSite.depIdx hCompat.depInBounds
  have hEntryValid := hDepValid.entriesValid caller.callSite.slotIdx hCompat.slotInBounds
  change
    entry.slotIndex = caller.callSite.slotIdx ∧
    dep.entries.length * nstoTrampolineStride ≤ entry.bodyOffset ∧
    0 < entry.bodyLen ∧
    entry.bodyOffset + entry.bodyLen ≤ dep.codeLen ∧
    (dep.isa = .aarch64 → entry.bodyOffset % 4 = 0 ∧ entry.bodyLen % 4 = 0) ∧
    decodeNstoTrampoline dep.isa (caller.callSite.slotIdx * nstoTrampolineStride)
      (trampolineSlice dep.codeBytes caller.callSite.slotIdx) = some entry.bodyOffset ∧
    NstoEntrySound entry at hEntryValid
  rcases hEntryValid with ⟨_, _, _, hBodyEnd, _, hTrampDec, hEntrySound⟩
  have hTrampX86 :
      decodeX86NstoTrampoline (caller.callSite.slotIdx * nstoTrampolineStride)
        (trampolineSlice dep.codeBytes caller.callSite.slotIdx) = some entry.bodyOffset := by
    simpa [decodeNstoTrampoline, hDepIsa] using hTrampDec
  change NstoDecodedBodyValid dep entry at hDecBody
  unfold NstoDecodedBodyValid at hDecBody
  rw [hDepIsa] at hDecBody
  dsimp only at hDecBody
  rcases hDecBody with ⟨prog, hProgDec, hProgExec⟩
  obtain ⟨res, hExec, hTrampVa, hBodyOff, hBodyVa, _, _, hRetSpec, _, _, _, _, _⟩ :=
    storeld_base_offset_call_sound caller tbl hTbl hCompat in0 in1 heapMem stackMem0
  let st0 : NstoX86State := { init with rdi := (caller.prepArgs in0 in1).1, rsi := (caller.prepArgs in0 in1).2 }
  obtain ⟨post, hExecPost, hPostRax, hCsPres, _⟩ :=
    hProgExec (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem stackMem0 st0 rfl rfl
  have hSpecRun := (hEntrySound (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem stackMem0).1
  have hRetRunEq :
      (entry.bodyExec.run (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem stackMem0).1 =
        (caller.callSite.expectedSpec (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem).1 := by
    have h1 :
        ((entry.bodyExec.run (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem stackMem0).1,
         (entry.bodyExec.run (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem stackMem0).2.1) =
        caller.callSite.expectedSpec (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem := by
      rw [hSpecRun]
      exact congrFun (congrFun (congrFun hCompat.specFnEq _) _) _
    exact congrArg Prod.fst h1
  have hDepGet : tbl.deps[caller.callSite.depIdx]? = some dep :=
    List.getElem?_eq_getElem hCompat.depInBounds
  have hEntryGet : dep.entries[caller.callSite.slotIdx]? = some entry :=
    List.getElem?_eq_getElem hCompat.slotInBounds
  refine ⟨res, {
      trampolineVa    := dep.baseAddr + caller.callSite.slotIdx * nstoTrampolineStride
      resolvedBodyOff := entry.bodyOffset
      resolvedBodyVa  := dep.baseAddr + entry.bodyOffset
      retVal          := caller.postRet post.rax
    }, post, hExec, ?_, hCsPres, hTrampVa.symm, hBodyOff.symm, hBodyVa.symm, ?_⟩
  · unfold execStoreLinkedDecodedX86Call
    rw [hDepGet]
    simp only [hDepIsa, hIsa, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      hTrampX86, hEntryGet, hBodyEnd, decide_true, hProgDec]
    dsimp only [st0] at hExecPost
    rw [hExecPost]
  · dsimp only
    rw [hPostRax, hRetRunEq, hRetSpec]

/-- **Bridge Theorem 9b (`storeld_decoded_a64_call_agrees`, `[P2-26b]`, `[R2-P1-9]`):**
    When the target AArch64 entry satisfies `NstoDecodedBodyValid`, real byte-decoded execution
    `execStoreLinkedDecodedA64Call auth` (via permission-checked `Aarch64PureSem.execA64AbiAuth`)
    agrees IDENTICALLY with `execStoreLinkedCall` on `trampolineVa`, `resolvedBodyOff`,
    `resolvedBodyVa`, and `retVal`, preserves `post.mem = init.mem`, AND preserves ALL AAPCS64
    callee-saved registers (`Aarch64PureSem.a64CalleeSavedPreserved init post`)! -/
theorem storeld_decoded_a64_call_agrees
    (auth : Aarch64PureSem.MemAuth)
    (caller : StoreLinkedCaller)
    (tbl : ArtifactBaseTable)
    (hTbl : ArtifactBaseTableValid tbl)
    (hCompat : CallerCompatibleWithTable caller tbl)
    (hIsa : caller.callerIsa = .aarch64)
    (hDecBody :
      let dep := tbl.deps[caller.callSite.depIdx]'hCompat.depInBounds
      let entry := dep.entries[caller.callSite.slotIdx]'hCompat.slotInBounds
      NstoDecodedBodyValid dep entry)
    (in0 in1 : UInt64) (heapMem stackMem0 : NstoMem)
    (init : Aarch64PureSem.A64AbiInit)
    (hPre : Aarch64PureSem.a64AbiPrecond init)
    (hRead : Aarch64PureSem.MemReadableRange auth (init.regs Aarch64PureSem.regX1) 1)
    (hX0 : init.regs Aarch64PureSem.regX0 = (caller.prepArgs in0 in1).1.toBitVec)
    (hX1 : init.regs Aarch64PureSem.regX1 = (caller.prepArgs in0 in1).2.toBitVec)
    (hMem : ∀ addr : BitVec 64, init.mem addr = heapMem addr.toNat) :
    ∃ (fuel : Nat) (res : StoreLinkedCallResult) (dres : StoreLinkedDecodedCallResult)
      (post : Aarch64PureSem.A64State),
      execStoreLinkedCall caller tbl in0 in1 heapMem stackMem0 = some res ∧
      execStoreLinkedDecodedA64Call auth caller tbl fuel init = some (dres, post) ∧
      post.halted = true ∧
      post.mem = init.mem ∧
      Aarch64PureSem.a64CalleeSavedPreserved init post ∧
      dres.trampolineVa = res.trampolineVa ∧
      dres.resolvedBodyOff = res.resolvedBodyOff ∧
      dres.resolvedBodyVa = res.resolvedBodyVa ∧
      dres.retVal = res.retVal := by
  let dep := tbl.deps[caller.callSite.depIdx]'hCompat.depInBounds
  let entry := dep.entries[caller.callSite.slotIdx]'hCompat.slotInBounds
  have hDepIsa : dep.isa = .aarch64 := hCompat.isaMatch.symm.trans hIsa
  have hDepValid : NstoArtifactValid dep := hTbl.depsValid caller.callSite.depIdx hCompat.depInBounds
  have hEntryValid := hDepValid.entriesValid caller.callSite.slotIdx hCompat.slotInBounds
  change
    entry.slotIndex = caller.callSite.slotIdx ∧
    dep.entries.length * nstoTrampolineStride ≤ entry.bodyOffset ∧
    0 < entry.bodyLen ∧
    entry.bodyOffset + entry.bodyLen ≤ dep.codeLen ∧
    (dep.isa = .aarch64 → entry.bodyOffset % 4 = 0 ∧ entry.bodyLen % 4 = 0) ∧
    decodeNstoTrampoline dep.isa (caller.callSite.slotIdx * nstoTrampolineStride)
      (trampolineSlice dep.codeBytes caller.callSite.slotIdx) = some entry.bodyOffset ∧
    NstoEntrySound entry at hEntryValid
  rcases hEntryValid with ⟨_, _, _, hBodyEnd, _, hTrampDec, hEntrySound⟩
  have hTrampA64 :
      decodeA64NstoTrampoline (caller.callSite.slotIdx * nstoTrampolineStride)
        (trampolineSlice dep.codeBytes caller.callSite.slotIdx) = some entry.bodyOffset := by
    simpa [decodeNstoTrampoline, hDepIsa] using hTrampDec
  change NstoDecodedBodyValid dep entry at hDecBody
  unfold NstoDecodedBodyValid at hDecBody
  rw [hDepIsa] at hDecBody
  dsimp only at hDecBody
  rcases hDecBody with ⟨_, _, fuel, hA64Exec⟩
  obtain ⟨post, hExecA64, hHalted, hPostX0, hPostMem, hCsPres⟩ :=
    hA64Exec auth (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem stackMem0 init hPre hRead hX0 hX1 hMem
  obtain ⟨res, hExec, hTrampVa, hBodyOff, hBodyVa, _, _, hRetSpec, _, _, _, _, _⟩ :=
    storeld_base_offset_call_sound caller tbl hTbl hCompat in0 in1 heapMem stackMem0
  have hSpecRun := (hEntrySound (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem stackMem0).1
  have hRetRunEq :
      (entry.bodyExec.run (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem stackMem0).1 =
        (caller.callSite.expectedSpec (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem).1 := by
    have h1 :
        ((entry.bodyExec.run (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem stackMem0).1,
         (entry.bodyExec.run (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem stackMem0).2.1) =
        caller.callSite.expectedSpec (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem := by
      rw [hSpecRun]
      exact congrFun (congrFun (congrFun hCompat.specFnEq _) _) _
    exact congrArg Prod.fst h1
  have hDepGet : tbl.deps[caller.callSite.depIdx]? = some dep :=
    List.getElem?_eq_getElem hCompat.depInBounds
  have hEntryGet : dep.entries[caller.callSite.slotIdx]? = some entry :=
    List.getElem?_eq_getElem hCompat.slotInBounds
  have hU64Eq :
      UInt64.ofBitVec (post.regs Aarch64PureSem.regX0) =
        (entry.bodyExec.run (caller.prepArgs in0 in1).1 (caller.prepArgs in0 in1).2 heapMem stackMem0).1 := by
    rw [hPostX0]
  refine ⟨fuel, res, {
      trampolineVa    := dep.baseAddr + caller.callSite.slotIdx * nstoTrampolineStride
      resolvedBodyOff := entry.bodyOffset
      resolvedBodyVa  := dep.baseAddr + entry.bodyOffset
      retVal          := caller.postRet (UInt64.ofBitVec (post.regs Aarch64PureSem.regX0))
    }, post, hExec, ?_, hHalted, hPostMem, hCsPres, hTrampVa.symm, hBodyOff.symm, hBodyVa.symm, ?_⟩
  · unfold execStoreLinkedDecodedA64Call
    rw [hDepGet]
    simp only [hDepIsa, hIsa, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      hTrampA64, hEntryGet, hBodyEnd, decide_true, hExecA64, hHalted]
  · dsimp only
    rw [hU64Eq, hRetRunEq, hRetSpec]

/-- **Hot-Swap Decoded-Body Preservation Theorem (`storeld_hotswap_preserves_decoded_x86_call`, `[P2-26b]`, `[R2-P1-9]`):**
    Atomically hot-swapping `base[depIdx]` from `depOld` to `depNew` (both satisfying
    `NstoDecodedBodyValid` on real x86-64 machine bytes, even with DIFFERENT machine bytes,
    shifted `bodyOffset`, and new `baseAddr`!) preserves `execStoreLinkedDecodedX86Call`
    return values identically AND preserves callee-saved registers from ANY arbitrary `init : NstoX86State`! -/
theorem storeld_hotswap_preserves_decoded_x86_call
    (caller : StoreLinkedCaller)
    (tbl : ArtifactBaseTable)
    (depIdx : Nat)
    (depNew : NstoArtifact)
    (hTbl : ArtifactBaseTableValid tbl)
    (hCompat : CallerCompatibleWithTable caller tbl)
    (hIsa : caller.callerIsa = .x86_64)
    (hk : depIdx < tbl.deps.length)
    (hNewValid : NstoArtifactValid depNew)
    (hRetiringDisjoint : regionsDisjoint (tbl.deps[depIdx]'hk).vaRegion depNew.vaRegion)
    (hNewDisjoint :
      ∀ (j : Nat) (hj : j < tbl.deps.length), j ≠ depIdx →
        vaRangeDisjoint depNew.baseAddr depNew.codeLen
                        tbl.deps[j].baseAddr tbl.deps[j].codeLen)
    (hSubsume : nstoArtifactSubsumes depNew (tbl.deps[depIdx]'hk))
    (hDecOld :
      let dep := tbl.deps[caller.callSite.depIdx]'hCompat.depInBounds
      let entry := dep.entries[caller.callSite.slotIdx]'hCompat.slotInBounds
      NstoDecodedBodyValid dep entry)
    (hDecNew :
      let tbl' := hotSwapBaseTable tbl depIdx depNew
      ∀ (hCompat' : CallerCompatibleWithTable caller tbl'),
        let dep' := tbl'.deps[caller.callSite.depIdx]'hCompat'.depInBounds
        let entry' := dep'.entries[caller.callSite.slotIdx]'hCompat'.slotInBounds
        NstoDecodedBodyValid dep' entry')
    (in0 in1 : UInt64) (heapMem stackMem0 : NstoMem) (init : NstoX86State) :
    let tbl' := hotSwapBaseTable tbl depIdx depNew
    ∃ (dOld dNew : StoreLinkedDecodedCallResult) (pOld pNew : NstoX86State),
      execStoreLinkedDecodedX86Call caller tbl in0 in1 init = some (dOld, pOld) ∧
      execStoreLinkedDecodedX86Call caller tbl' in0 in1 init = some (dNew, pNew) ∧
      x86CalleeSavedPreserved init pOld ∧
      x86CalleeSavedPreserved init pNew ∧
      dNew.retVal = dOld.retVal := by
  intro tbl'
  have hSwap := storeld_hotswap_preserves_caller_soundness caller tbl depIdx depNew
    hTbl hCompat hk hNewValid hRetiringDisjoint hNewDisjoint hSubsume
  rcases hSwap with ⟨hTbl', hCompat', _, hExecSwap⟩
  obtain ⟨resOld, dOld, pOld, hEO1, hDO, hCsO, _, _, _, hRetDO⟩ :=
    storeld_decoded_x86_call_agrees caller tbl hTbl hCompat hIsa hDecOld in0 in1 heapMem stackMem0 init
  obtain ⟨resNew, dNew, pNew, hEN1, hDN, hCsN, _, _, _, hRetDN⟩ :=
    storeld_decoded_x86_call_agrees caller tbl' hTbl' hCompat' hIsa (hDecNew hCompat') in0 in1 heapMem stackMem0 init
  obtain ⟨resOld2, resNew2, hEO2, hEN2, hRetSwap, _, _, _⟩ := hExecSwap in0 in1 heapMem stackMem0
  have hEqO : resOld = resOld2 := Option.some.inj (hEO1.symm.trans hEO2)
  have hEqN : resNew = resNew2 := Option.some.inj (hEN1.symm.trans hEN2)
  refine ⟨dOld, dNew, pOld, pNew, hDO, hDN, hCsO, hCsN, ?_⟩
  rw [hRetDN, hRetDO, hEqO, hEqN, hRetSwap]

/-- **Hot-Swap Decoded-Body Preservation Theorem (`storeld_hotswap_preserves_decoded_a64_call`, `[P2-26b]`, `[R2-P1-9]`):**
    Atomically hot-swapping `base[depIdx]` from `depOld` to `depNew` (both satisfying
    `NstoDecodedBodyValid` on real AArch64 machine bytes under `execA64AbiAuth auth`) preserves
    return values identically AND preserves ALL AAPCS64 callee-saved registers & memory authority! -/
theorem storeld_hotswap_preserves_decoded_a64_call
    (auth : Aarch64PureSem.MemAuth)
    (caller : StoreLinkedCaller)
    (tbl : ArtifactBaseTable)
    (depIdx : Nat)
    (depNew : NstoArtifact)
    (hTbl : ArtifactBaseTableValid tbl)
    (hCompat : CallerCompatibleWithTable caller tbl)
    (hIsa : caller.callerIsa = .aarch64)
    (hk : depIdx < tbl.deps.length)
    (hNewValid : NstoArtifactValid depNew)
    (hRetiringDisjoint : regionsDisjoint (tbl.deps[depIdx]'hk).vaRegion depNew.vaRegion)
    (hNewDisjoint :
      ∀ (j : Nat) (hj : j < tbl.deps.length), j ≠ depIdx →
        vaRangeDisjoint depNew.baseAddr depNew.codeLen
                        tbl.deps[j].baseAddr tbl.deps[j].codeLen)
    (hSubsume : nstoArtifactSubsumes depNew (tbl.deps[depIdx]'hk))
    (hDecOld :
      let dep := tbl.deps[caller.callSite.depIdx]'hCompat.depInBounds
      let entry := dep.entries[caller.callSite.slotIdx]'hCompat.slotInBounds
      NstoDecodedBodyValid dep entry)
    (hDecNew :
      let tbl' := hotSwapBaseTable tbl depIdx depNew
      ∀ (hCompat' : CallerCompatibleWithTable caller tbl'),
        let dep' := tbl'.deps[caller.callSite.depIdx]'hCompat'.depInBounds
        let entry' := dep'.entries[caller.callSite.slotIdx]'hCompat'.slotInBounds
        NstoDecodedBodyValid dep' entry')
    (in0 in1 : UInt64) (heapMem stackMem0 : NstoMem)
    (init : Aarch64PureSem.A64AbiInit)
    (hPre : Aarch64PureSem.a64AbiPrecond init)
    (hRead : Aarch64PureSem.MemReadableRange auth (init.regs Aarch64PureSem.regX1) 1)
    (hX0 : init.regs Aarch64PureSem.regX0 = (caller.prepArgs in0 in1).1.toBitVec)
    (hX1 : init.regs Aarch64PureSem.regX1 = (caller.prepArgs in0 in1).2.toBitVec)
    (hMem : ∀ addr : BitVec 64, init.mem addr = heapMem addr.toNat) :
    let tbl' := hotSwapBaseTable tbl depIdx depNew
    ∃ (fOld fNew : Nat) (dOld dNew : StoreLinkedDecodedCallResult)
      (pOld pNew : Aarch64PureSem.A64State),
      execStoreLinkedDecodedA64Call auth caller tbl fOld init = some (dOld, pOld) ∧
      execStoreLinkedDecodedA64Call auth caller tbl' fNew init = some (dNew, pNew) ∧
      Aarch64PureSem.a64CalleeSavedPreserved init pOld ∧
      Aarch64PureSem.a64CalleeSavedPreserved init pNew ∧
      dNew.retVal = dOld.retVal := by
  intro tbl'
  have hSwap := storeld_hotswap_preserves_caller_soundness caller tbl depIdx depNew
    hTbl hCompat hk hNewValid hRetiringDisjoint hNewDisjoint hSubsume
  rcases hSwap with ⟨hTbl', hCompat', _, hExecSwap⟩
  obtain ⟨fOld, resOld, dOld, pOld, hEO1, hDO, _, _, hCsO, _, _, _, hRetDO⟩ :=
    storeld_decoded_a64_call_agrees auth caller tbl hTbl hCompat hIsa hDecOld in0 in1 heapMem stackMem0
      init hPre hRead hX0 hX1 hMem
  obtain ⟨fNew, resNew, dNew, pNew, hEN1, hDN, _, _, hCsN, _, _, _, hRetDN⟩ :=
    storeld_decoded_a64_call_agrees auth caller tbl' hTbl' hCompat' hIsa (hDecNew hCompat') in0 in1 heapMem stackMem0
      init hPre hRead hX0 hX1 hMem
  obtain ⟨resOld2, resNew2, hEO2, hEN2, hRetSwap, _, _, _⟩ := hExecSwap in0 in1 heapMem stackMem0
  have hEqO : resOld = resOld2 := Option.some.inj (hEO1.symm.trans hEO2)
  have hEqN : resNew = resNew2 := Option.some.inj (hEN1.symm.trans hEN2)
  refine ⟨fOld, fNew, dOld, dNew, pOld, pNew, hDO, hDN, hCsO, hCsN, ?_⟩
  rw [hRetDN, hRetDO, hEqO, hEqN, hRetSwap]

/-! ### Concrete Non-Vacuous Real-Machine-Byte Witnesses (x86-64 & AArch64 FNV-1a) + Trap Negative Control -/

/-- Real x86-64 machine bytes (NOT `0xCC` traps!):
    - `x86AddBodyV1` (7 B): `mov rax, rdi; add rax, rsi; ret` (`48 89 F8 48 01 F0 C3`)
    - `x86XorBodyV1` (7 B): `mov rax, rdi; xor rax, rsi; ret` (`48 89 F8 48 31 F0 C3`)
    - `x86AddBodyV2` (5 B): `lea rax, [rdi + rsi]; ret`       (`48 8D 04 37 C3`)
    - `x86XorBodyV2` (7 B): `mov rax, rsi; xor rax, rdi; ret` (`48 89 F0 48 31 F8 C3`) -/
def x86AddBodyV1 : List UInt8 := [0x48, 0x89, 0xF8, 0x48, 0x01, 0xF0, 0xC3]
def x86XorBodyV1 : List UInt8 := [0x48, 0x89, 0xF8, 0x48, 0x31, 0xF0, 0xC3]
def x86AddBodyV2 : List UInt8 := [0x48, 0x8D, 0x04, 0x37, 0xC3]
def x86XorBodyV2 : List UInt8 := [0x48, 0x89, 0xF0, 0x48, 0x31, 0xF8, 0xC3]

/-- Concrete x86-64 `NSTO` v1 artifact carrying REAL decoded x86-64 bodies at offsets `16` and `24`. -/
def decodedDepX86V1 : NstoArtifact :=
  let t0 := encodeX86NstoTrampoline 0 16
  let t1 := encodeX86NstoTrampoline 8 24
  { artifactId := 0xD001#256
    abiId      := 0xAB01#256
    isa        := .x86_64
    baseAddr   := 0x110000
    codeLen    := 32
    entries    := [
      { contractId := 0xC001#256, slotIndex := 0, bodyOffset := 16, bodyLen := 7,
        stackBound := 32, capMask := 0x03, specFn := addSpec, bodyExec := addExecV1 },
      { contractId := 0xC002#256, slotIndex := 1, bodyOffset := 24, bodyLen := 7,
        stackBound := 32, capMask := 0x03, specFn := xorSpec, bodyExec := xorExecV1 }
    ]
    codeBytes  := t0 ++ t1 ++ x86AddBodyV1 ++ [x86NopByte] ++ x86XorBodyV1 ++ [x86NopByte]
    wxRxOnly   := true }

/-- Concrete x86-64 `NSTO` v2 replacement artifact at `0x310000` with DIFFERENT real machine bytes
    (`lea` for add, commuted `mov rsi; xor rdi` for xor) and shifted offsets (`16 -> 20`, `24 -> 28`)! -/
def decodedDepX86V2 : NstoArtifact :=
  let t0 := encodeX86NstoTrampoline 0 20
  let t1 := encodeX86NstoTrampoline 8 28
  { artifactId := 0xD002#256
    abiId      := 0xAB01#256
    isa        := .x86_64
    baseAddr   := 0x310000
    codeLen    := 36
    entries    := [
      { contractId := 0xC001#256, slotIndex := 0, bodyOffset := 20, bodyLen := 5,
        stackBound := 16, capMask := 0x01, specFn := addSpec, bodyExec := addExecV2 },
      { contractId := 0xC002#256, slotIndex := 1, bodyOffset := 28, bodyLen := 7,
        stackBound := 16, capMask := 0x01, specFn := xorSpec, bodyExec := xorExecV2 }
    ]
    codeBytes  := t0 ++ t1 ++ [x86NopByte, x86NopByte, x86NopByte, x86NopByte] ++
                  x86AddBodyV2 ++ [x86NopByte, x86NopByte, x86NopByte] ++
                  x86XorBodyV2 ++ [x86NopByte]
    wxRxOnly   := true }

def decodedTableX86V1 : ArtifactBaseTable := { deps := [decodedDepX86V1] }

private theorem nstoBodySlice_extract_exact (pre body suf : List UInt8) :
    nstoBodySlice (pre ++ body ++ suf) pre.length body.length = body := by
  unfold nstoBodySlice
  rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_refl _),
      List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append,
      List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private theorem checkNstoGapValidB_empty (isa : NstoIsa) (bs : List UInt8) (lo : Nat)
    (hle : lo ≤ bs.length) (halign : isa = .aarch64 → lo % 4 = 0) :
    checkNstoGapValidB isa bs lo lo = true := by
  unfold checkNstoGapValidB
  have h1 : (lo > lo || lo > bs.length || lo - lo > nstoMaxGapBytes) = false := by
    simp [nstoMaxGapBytes]; omega
  rw [h1]
  cases isa with
  | x86_64 => simp
  | aarch64 =>
    have ha := halign rfl
    simp [ha, checkA64GapWordsB]

private theorem checkNstoGapValidB_a64_4 (bs : List UInt8) (lo : Nat)
    (hlo : lo + 4 ≤ bs.length) (halign : lo % 4 = 0)
    (hslice : (bs.drop lo).take 4 = [0x1F, 0x20, 0x03, 0xD5]) :
    checkNstoGapValidB .aarch64 bs lo (lo + 4) = true := by
  unfold checkNstoGapValidB
  have h1 : (lo > lo + 4 || lo + 4 > bs.length || lo + 4 - lo > nstoMaxGapBytes) = false := by
    simp [nstoMaxGapBytes]; omega
  rw [h1, show lo + 4 - lo = 4 by omega, hslice]
  simp [halign, checkA64GapWordsB, leBytesToU32, a64NopWord]

private theorem decodedDepX86V1_valid : NstoArtifactValid decodedDepX86V1 := by
  refine {
    wxRxOnly := rfl
    baseAddrPos := by dsimp [decodedDepX86V1]; omega
    baseAddrPageAligned := by decide
    entryCountPos := by decide
    entryCountMax := by decide
    codeBytesLen := by decide
    trampolinesFit := by decide
    noVaWrap := by dsimp [decodedDepX86V1]; omega
    aarch64CodeLenAligned := fun h => nomatch h
    entriesValid := ?_
    bodiesAscendingDisjoint := ?_
    uniqueContractIds := ?_
    leadingGapValid := fun _ => rfl
    interBodyGapsValid := ?_
    trailingGapValid := fun _ => rfl
  }
  · intro i hi
    match i with
    | 0 =>
      refine ⟨rfl, by simp [decodedDepX86V1, nstoTrampolineStride],
              by simp [decodedDepX86V1], by simp [decodedDepX86V1],
              (fun h => nomatch h), ?_, ?_⟩
      · dsimp [decodedDepX86V1, decodeNstoTrampoline]
        simp only [List.append_assoc]
        rw [trampolineSlice_slot0 _ _ (encodeX86NstoTrampoline_length 0 16)]
        exact decodeX86NstoTrampoline_encode_exact 0 16 (by omega) (by omega)
      · intro a0 a1 h s; exact ⟨rfl, by simp [addExecV1, decodedDepX86V1], cap_01_sub_03⟩
    | 1 =>
      refine ⟨rfl, by simp [decodedDepX86V1, nstoTrampolineStride],
              by simp [decodedDepX86V1], by simp [decodedDepX86V1],
              (fun h => nomatch h), ?_, ?_⟩
      · dsimp [decodedDepX86V1, decodeNstoTrampoline]
        rw [List.append_assoc (encodeX86NstoTrampoline 0 16 ++ encodeX86NstoTrampoline 8 24),
            List.append_assoc (encodeX86NstoTrampoline 0 16 ++ encodeX86NstoTrampoline 8 24),
            List.append_assoc (encodeX86NstoTrampoline 0 16 ++ encodeX86NstoTrampoline 8 24),
            trampolineSlice_slot1 _ _ _ (encodeX86NstoTrampoline_length 0 16)
              (encodeX86NstoTrampoline_length 8 24)]
        exact decodeX86NstoTrampoline_encode_exact 8 24 (by omega) (by omega)
      · intro a0 a1 h s; exact ⟨rfl, by simp [xorExecV1, decodedDepX86V1], cap_03_sub_03⟩
    | _ + 2 => dsimp [decodedDepX86V1] at hi; omega
  · intro i j hi hj hij
    match i, j with
    | 0, 1 => simp [decodedDepX86V1]
    | 0, 0 | 1, 0 | 1, 1 => omega
    | _ + 2, _ => dsimp [decodedDepX86V1] at hi; omega
    | _, _ + 2 => dsimp [decodedDepX86V1] at hj; omega
  · intro i j hi hj hne
    match i, j with
    | 0, 1 | 1, 0 => simp only [decodedDepX86V1, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 0, 0 | 1, 1 => exact absurd rfl hne
    | _ + 2, _ => dsimp [decodedDepX86V1] at hi; omega
    | _, _ + 2 => dsimp [decodedDepX86V1] at hj; omega
  · intro i hi
    match i with
    | 0 => rfl
    | _ + 1 => dsimp [decodedDepX86V1] at hi; omega

private theorem decodedDepX86V2_valid : NstoArtifactValid decodedDepX86V2 := by
  refine {
    wxRxOnly := rfl
    baseAddrPos := by dsimp [decodedDepX86V2]; omega
    baseAddrPageAligned := by decide
    entryCountPos := by decide
    entryCountMax := by decide
    codeBytesLen := by decide
    trampolinesFit := by decide
    noVaWrap := by dsimp [decodedDepX86V2]; omega
    aarch64CodeLenAligned := fun h => nomatch h
    entriesValid := ?_
    bodiesAscendingDisjoint := ?_
    uniqueContractIds := ?_
    leadingGapValid := fun _ => rfl
    interBodyGapsValid := ?_
    trailingGapValid := fun _ => rfl
  }
  · intro i hi
    match i with
    | 0 =>
      refine ⟨rfl, by simp [decodedDepX86V2, nstoTrampolineStride],
              by simp [decodedDepX86V2], by simp [decodedDepX86V2],
              (fun h => nomatch h), ?_, ?_⟩
      · dsimp [decodedDepX86V2, decodeNstoTrampoline]
        simp only [List.append_assoc]
        rw [trampolineSlice_slot0 _ _ (encodeX86NstoTrampoline_length 0 20)]
        exact decodeX86NstoTrampoline_encode_exact 0 20 (by omega) (by omega)
      · intro a0 a1 h s; exact ⟨rfl, by simp [addExecV2, decodedDepX86V2], cap_01_sub_01⟩
    | 1 =>
      refine ⟨rfl, by simp [decodedDepX86V2, nstoTrampolineStride],
              by simp [decodedDepX86V2], by simp [decodedDepX86V2],
              (fun h => nomatch h), ?_, ?_⟩
      · dsimp [decodedDepX86V2, decodeNstoTrampoline]
        rw [List.append_assoc (encodeX86NstoTrampoline 0 20 ++ encodeX86NstoTrampoline 8 28),
            List.append_assoc (encodeX86NstoTrampoline 0 20 ++ encodeX86NstoTrampoline 8 28),
            List.append_assoc (encodeX86NstoTrampoline 0 20 ++ encodeX86NstoTrampoline 8 28),
            List.append_assoc (encodeX86NstoTrampoline 0 20 ++ encodeX86NstoTrampoline 8 28),
            trampolineSlice_slot1 _ _ _ (encodeX86NstoTrampoline_length 0 20)
              (encodeX86NstoTrampoline_length 8 28)]
        exact decodeX86NstoTrampoline_encode_exact 8 28 (by omega) (by omega)
      · intro a0 a1 h s; exact ⟨rfl, by simp [xorExecV2, decodedDepX86V2], cap_01_sub_01⟩
    | _ + 2 => dsimp [decodedDepX86V2] at hi; omega
  · intro i j hi hj hij
    match i, j with
    | 0, 1 => simp [decodedDepX86V2]
    | 0, 0 | 1, 0 | 1, 1 => omega
    | _ + 2, _ => dsimp [decodedDepX86V2] at hi; omega
    | _, _ + 2 => dsimp [decodedDepX86V2] at hj; omega
  · intro i j hi hj hne
    match i, j with
    | 0, 1 | 1, 0 => simp only [decodedDepX86V2, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    | 0, 0 | 1, 1 => exact absurd rfl hne
    | _ + 2, _ => dsimp [decodedDepX86V2] at hi; omega
    | _, _ + 2 => dsimp [decodedDepX86V2] at hj; omega
  · intro i hi
    match i with
    | 0 => rfl
    | _ + 1 => dsimp [decodedDepX86V2] at hi; omega

private theorem decodedDepX86V1_xor_body_valid :
    NstoDecodedBodyValid decodedDepX86V1 (decodedDepX86V1.entries[1]'(by decide)) := by
  refine ⟨[.movRaxRdi, .xorRaxRsi, .ret], rfl, fun a0 a1 h s init hrdi hrsi => ?_⟩
  refine ⟨{ init with rax := init.rdi ^^^ init.rsi }, rfl, by rw [hrdi, hrsi]; rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem uint64_xor_comm (a b : UInt64) : (b ^^^ a) = (a ^^^ b) := by
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.xor_comm b.toBitVec a.toBitVec

private theorem decodedDepX86V2_xor_body_valid :
    NstoDecodedBodyValid decodedDepX86V2 (decodedDepX86V2.entries[1]'(by decide)) := by
  refine ⟨[.movRaxRsi, .xorRaxRdi, .ret], rfl, fun a0 a1 h s init hrdi hrsi => ?_⟩
  refine ⟨{ init with rax := init.rsi ^^^ init.rdi }, rfl, by rw [hrdi, hrsi]; exact uint64_xor_comm a0 a1,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem decodedDepX86V1_add_body_valid :
    NstoDecodedBodyValid decodedDepX86V1 (decodedDepX86V1.entries[0]'(by decide)) := by
  refine ⟨[.movRaxRdi, .addRaxRsi, .ret], rfl, fun a0 a1 h s init hrdi hrsi => ?_⟩
  refine ⟨{ init with rax := init.rdi + init.rsi }, rfl, by rw [hrdi, hrsi]; rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem decodedDepX86V2_add_body_valid :
    NstoDecodedBodyValid decodedDepX86V2 (decodedDepX86V2.entries[0]'(by decide)) := by
  refine ⟨[.leaRaxRdiRsi, .ret], rfl, fun a0 a1 h s init hrdi hrsi => ?_⟩
  refine ⟨{ init with rax := init.rdi + init.rsi }, rfl, by rw [hrdi, hrsi]; rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- **Concrete End-to-End x86-64 Decoded-Body + Hot-Swap Witness (`witness_decoded_x86_hotswap_e2e`, `[P2-26b]`, `[R2-P1-9]`):**
    Instantiates BOTH `storeld_decoded_x86_call_agrees` and `storeld_hotswap_preserves_decoded_x86_call`
    on REAL x86-64 machine bytes (`48 89 F8 48 31 F0 C3` -> hot-swapped to DIFFERENT bytes
    `48 89 F0 48 31 F8 C3` at shifted offset `24 -> 28` and new base `0x110000 -> 0x310000`)
    from **ARBITRARY `init : NstoX86State`** (arbitrary `rax0` and callee-saved registers!),
    proving exact agreement AND System V callee-saved preservation! -/
theorem witness_decoded_x86_hotswap_e2e
    (in0 in1 : UInt64) (heapMem stackMem0 : NstoMem) (init : NstoX86State) :
    let tbl' := hotSwapBaseTable decodedTableX86V1 0 decodedDepX86V2
    x86XorBodyV1 ≠ x86XorBodyV2 ∧
    NstoDecodedBodyValid decodedDepX86V1 (decodedDepX86V1.entries[0]'(by decide)) ∧
    NstoDecodedBodyValid decodedDepX86V2 (decodedDepX86V2.entries[0]'(by decide)) ∧
    ∃ (resOld : StoreLinkedCallResult) (dOld dNew : StoreLinkedDecodedCallResult)
      (pOld pNew : NstoX86State),
      execStoreLinkedCall witnessCaller decodedTableX86V1 in0 in1 heapMem stackMem0 = some resOld ∧
      execStoreLinkedDecodedX86Call witnessCaller decodedTableX86V1 in0 in1 init = some (dOld, pOld) ∧
      execStoreLinkedDecodedX86Call witnessCaller tbl' in0 in1 init = some (dNew, pNew) ∧
      x86CalleeSavedPreserved init pOld ∧
      x86CalleeSavedPreserved init pNew ∧
      dOld.resolvedBodyVa = 0x110018 ∧
      dNew.resolvedBodyVa = 0x31001C ∧
      dOld.retVal = (in0 ^^^ in1) ∧
      dNew.retVal = dOld.retVal ∧
      dOld.retVal = resOld.retVal := by
  have hTbl1 : ArtifactBaseTableValid decodedTableX86V1 := by
    refine ⟨by decide, ?_, ?_⟩
    · intro k hk
      match k with
      | 0 => exact decodedDepX86V1_valid
      | _ + 1 => dsimp [decodedTableX86V1] at hk; omega
    · intro i j hi hj hne
      match i, j with
      | 0, 0 => exact absurd rfl hne
      | _ + 1, _ => dsimp [decodedTableX86V1] at hi; omega
      | _, _ + 1 => dsimp [decodedTableX86V1] at hj; omega
  have hCompat1 : CallerCompatibleWithTable witnessCaller decodedTableX86V1 :=
    { depInBounds := by decide, isaMatch := rfl, slotInBounds := by decide,
      contractIdEq := rfl, specFnEq := rfl, capSubsumed := cap_03_sub_03, stackSubsumed := by decide }
  have hSub : nstoArtifactSubsumes decodedDepX86V2 decodedDepX86V1 := by
    refine ⟨rfl, by decide, ?_⟩
    intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl, cap_01_sub_03, by simp [decodedDepX86V2, decodedDepX86V1]⟩
    | 1 => exact ⟨rfl, rfl, cap_01_sub_03, by simp [decodedDepX86V2, decodedDepX86V1]⟩
    | _ + 2 => dsimp [decodedDepX86V1] at hi; omega
  have hRetDisj : regionsDisjoint (decodedTableX86V1.deps[0]'(by decide)).vaRegion decodedDepX86V2.vaRegion :=
    Or.inl (by decide)
  have hNewDisj : ∀ (j : Nat) (hj : j < decodedTableX86V1.deps.length), j ≠ 0 →
      vaRangeDisjoint decodedDepX86V2.baseAddr decodedDepX86V2.codeLen
                      decodedTableX86V1.deps[j].baseAddr decodedTableX86V1.deps[j].codeLen := by
    intro j hj hne
    match j with
    | 0 => exact absurd rfl hne
    | _ + 1 => dsimp [decodedTableX86V1] at hj; omega
  obtain ⟨resOld, dOld, pOld, hEO, hDO, hCsO, _, _, hVaO, hRetO⟩ :=
    storeld_decoded_x86_call_agrees witnessCaller decodedTableX86V1 hTbl1 hCompat1 rfl
      decodedDepX86V1_xor_body_valid in0 in1 heapMem stackMem0 init
  obtain ⟨dOld2, dNew, pOld2, pNew, hDO2, hDN, _, hCsN, hSwapRet⟩ :=
    storeld_hotswap_preserves_decoded_x86_call witnessCaller decodedTableX86V1 0 decodedDepX86V2
      hTbl1 hCompat1 rfl (by decide) decodedDepX86V2_valid hRetDisj hNewDisj hSub
      decodedDepX86V1_xor_body_valid (fun _ => decodedDepX86V2_xor_body_valid) in0 in1 heapMem stackMem0 init
  have hOldEq : dOld2 = dOld := congrArg Prod.fst (Option.some.inj (hDO2.symm.trans hDO))
  rw [hOldEq] at hSwapRet
  have hSound := storeld_base_offset_call_sound witnessCaller decodedTableX86V1 hTbl1 hCompat1
    in0 in1 heapMem stackMem0
  rcases hSound with ⟨resS, hES, _, _, hBodyS, _, _, hRetS, _, _, _, _, _⟩
  have hResEq : resOld = resS := Option.some.inj (hEO.symm.trans hES)
  have hTbl2 := hotswap_preserves_table_valid decodedTableX86V1 0 decodedDepX86V2
    hTbl1 (by decide) decodedDepX86V2_valid hNewDisj
  have hCompat2 := hotswap_preserves_caller_compat witnessCaller decodedTableX86V1 0 decodedDepX86V2
    hCompat1 (by decide) hSub
  obtain ⟨resN, dNew2, pNew2, hEN2, hDN2, _, _, _, hVaN, _⟩ :=
    storeld_decoded_x86_call_agrees witnessCaller (hotSwapBaseTable decodedTableX86V1 0 decodedDepX86V2)
      hTbl2 hCompat2 rfl decodedDepX86V2_xor_body_valid in0 in1 heapMem stackMem0 init
  have hNewEq : dNew = dNew2 := congrArg Prod.fst (Option.some.inj (hDN.symm.trans hDN2))
  have hSoundN := storeld_base_offset_call_sound witnessCaller
    (hotSwapBaseTable decodedTableX86V1 0 decodedDepX86V2) hTbl2 hCompat2 in0 in1 heapMem stackMem0
  rcases hSoundN with ⟨resNS, hENS, _, _, hBodyNS, _, _, _, _, _, _, _, _⟩
  have hResNEq : resN = resNS := Option.some.inj (hEN2.symm.trans hENS)
  have hVaOVal : dOld.resolvedBodyVa = 0x110018 := by
    rw [hVaO, hResEq, hBodyS]; rfl
  have hVaNVal : dNew.resolvedBodyVa = 0x31001C := by
    rw [hNewEq, hVaN, hResNEq, hBodyNS]; rfl
  refine ⟨by decide, decodedDepX86V1_add_body_valid, decodedDepX86V2_add_body_valid,
    resOld, dOld, dNew, pOld, pNew, hEO, hDO, hDN, hCsO, hCsN, hVaOVal, hVaNVal, ?_, hSwapRet, hRetO⟩
  rw [hRetO, hResEq, hRetS]; rfl

/-- Real AArch64 FNV-1a specification wrapper matching `Aarch64LowerRefinement.fnv1aStep64Spec`. -/
private def a64Fnv1aSpec (a0 a1 : UInt64) (h : NstoMem) : UInt64 × NstoMem :=
  (UInt64.ofBitVec (Aarch64LowerRefinement.fnv1aStep64Spec a0.toBitVec (h a1.toNat)), h)

private def a64Fnv1aExecV1 : NstoBodyExec :=
  { run := fun a0 a1 h s =>
      (UInt64.ofBitVec (Aarch64LowerRefinement.fnv1aStep64Spec a0.toBitVec (h a1.toNat)), h, s, 0, 0x01) }

private def a64Nop4 : List UInt8 := [0x1F, 0x20, 0x03, 0xD5]

/-- Concrete AArch64 `NSTO` v1 artifact carrying the REAL 56-byte `a64_fnv1a_step_u64_bytes`
    kernel from `Aarch64LowerRefinement` at offset `8` (ZERO `BRK #0` traps in body!). -/
def decodedDepA64Fnv1aV1 : NstoArtifact :=
  let t0 := encodeA64NstoTrampoline 0 8
  { artifactId := 0xAF01#256
    abiId      := 0xAB02#256
    isa        := .aarch64
    baseAddr   := 0x500000
    codeLen    := 64
    entries    := [
      { contractId := 0xCF01#256, slotIndex := 0, bodyOffset := 8, bodyLen := 56,
        stackBound := 16, capMask := 0x01, specFn := a64Fnv1aSpec, bodyExec := a64Fnv1aExecV1 }
    ]
    codeBytes  := t0 ++ Aarch64LowerRefinement.a64_fnv1a_step_u64_bytes
    wxRxOnly   := true }

/-- Concrete AArch64 `NSTO` v2 replacement artifact at `0x600000` with shifted `bodyOffset` (`8 -> 12`)
    carrying the REAL 56-byte `a64_fnv1a_step_u64_bytes` kernel! -/
def decodedDepA64Fnv1aV2 : NstoArtifact :=
  let t0 := encodeA64NstoTrampoline 0 12
  { artifactId := 0xAF02#256
    abiId      := 0xAB02#256
    isa        := .aarch64
    baseAddr   := 0x600000
    codeLen    := 68
    entries    := [
      { contractId := 0xCF01#256, slotIndex := 0, bodyOffset := 12, bodyLen := 56,
        stackBound := 0, capMask := 0x01, specFn := a64Fnv1aSpec, bodyExec := a64Fnv1aExecV1 }
    ]
    codeBytes  := t0 ++ a64Nop4 ++ Aarch64LowerRefinement.a64_fnv1a_step_u64_bytes
    wxRxOnly   := true }

def decodedTableA64V1 : ArtifactBaseTable := { deps := [decodedDepA64Fnv1aV1] }

def witnessA64Fnv1aCaller : StoreLinkedCaller :=
  { callerIsa := .aarch64
    callerBytes := [0xC0, 0x03, 0x5F, 0xD6]
    callerOwnStack := 16
    callSite := {
      depIdx := 0
      slotIdx := 0
      expectedContractId := 0xCF01#256
      expectedSpec := a64Fnv1aSpec
      callerCapBudget := 0x01
      callerCalleeStackBudget := 16
    }
    prepArgs := fun a b => (a, b)
    postRet := fun r => r }

private theorem a64_fnv1a_bytes_len :
    Aarch64LowerRefinement.a64_fnv1a_step_u64_bytes.length = 56 := by
  unfold Aarch64LowerRefinement.a64_fnv1a_step_u64_bytes
  have hlen : ∀ ws : List UInt32, (Aarch64PureSem.wordsToLeBytes ws).length = ws.length * 4 := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w rest ih =>
      simp only [Aarch64PureSem.wordsToLeBytes, List.length_append, List.length_cons, ih]
      have h4 : (Aarch64PureSem.word32ToLeBytes w).length = 4 := rfl
      rw [h4]; omega
  rw [hlen]; rfl

private theorem decodedDepA64Fnv1aV1_bodySlice :
    nstoBodySlice decodedDepA64Fnv1aV1.codeBytes 8 56 =
      Aarch64LowerRefinement.a64_fnv1a_step_u64_bytes := by
  have h := nstoBodySlice_extract_exact (encodeA64NstoTrampoline 0 8)
    Aarch64LowerRefinement.a64_fnv1a_step_u64_bytes []
  simpa only [decodedDepA64Fnv1aV1, encodeA64NstoTrampoline_length, a64_fnv1a_bytes_len,
    List.append_nil] using h

private theorem decodedDepA64Fnv1aV2_bodySlice :
    nstoBodySlice decodedDepA64Fnv1aV2.codeBytes 12 56 =
      Aarch64LowerRefinement.a64_fnv1a_step_u64_bytes := by
  have h := nstoBodySlice_extract_exact (encodeA64NstoTrampoline 0 12 ++ a64Nop4)
    Aarch64LowerRefinement.a64_fnv1a_step_u64_bytes []
  have hpre : (encodeA64NstoTrampoline 0 12 ++ a64Nop4).length = 12 := by
    simp [encodeA64NstoTrampoline_length, a64Nop4]
  simpa only [decodedDepA64Fnv1aV2, hpre, a64_fnv1a_bytes_len, List.append_nil] using h

private theorem decodedDepA64Fnv1aV1_valid : NstoArtifactValid decodedDepA64Fnv1aV1 := by
  have hcbLen : decodedDepA64Fnv1aV1.codeBytes.length = 64 := by
    simp [decodedDepA64Fnv1aV1, encodeA64NstoTrampoline_length, a64_fnv1a_bytes_len]
  refine {
    wxRxOnly := rfl
    baseAddrPos := by dsimp [decodedDepA64Fnv1aV1]; omega
    baseAddrPageAligned := by decide
    entryCountPos := by decide
    entryCountMax := by decide
    codeBytesLen := hcbLen
    trampolinesFit := by decide
    noVaWrap := by dsimp [decodedDepA64Fnv1aV1]; omega
    aarch64CodeLenAligned := fun _ => by decide
    entriesValid := ?_
    bodiesAscendingDisjoint := ?_
    uniqueContractIds := ?_
    leadingGapValid := fun _ => by
      change checkNstoGapValidB .aarch64 decodedDepA64Fnv1aV1.codeBytes 8 8 = true
      exact checkNstoGapValidB_empty .aarch64 _ 8 (by omega) (fun _ => rfl)
    interBodyGapsValid := fun i hi => by dsimp [decodedDepA64Fnv1aV1] at hi; omega
    trailingGapValid := fun _ => by
      change checkNstoGapValidB .aarch64 decodedDepA64Fnv1aV1.codeBytes 64 64 = true
      exact checkNstoGapValidB_empty .aarch64 _ 64 (by omega) (fun _ => rfl)
  }
  · intro i hi
    match i with
    | 0 =>
      refine ⟨rfl, by simp [decodedDepA64Fnv1aV1, nstoTrampolineStride],
              by simp [decodedDepA64Fnv1aV1], by simp [decodedDepA64Fnv1aV1],
              (fun _ => ⟨by simp [decodedDepA64Fnv1aV1], by simp [decodedDepA64Fnv1aV1]⟩), ?_, ?_⟩
      · dsimp [decodedDepA64Fnv1aV1, decodeNstoTrampoline]
        rw [trampolineSlice_slot0 _ _ (encodeA64NstoTrampoline_length 0 8)]
        exact decodeA64NstoTrampoline_encode_exact 0 8 (by decide) (by decide) (by decide)
      · intro a0 a1 h s; exact ⟨rfl, by simp [a64Fnv1aExecV1, decodedDepA64Fnv1aV1], cap_01_sub_01⟩
    | _ + 1 => dsimp [decodedDepA64Fnv1aV1] at hi; omega
  · intro i j hi hj hij
    match i, j with
    | 0, 0 => omega
    | _ + 1, _ => dsimp [decodedDepA64Fnv1aV1] at hi; omega
    | _, _ + 1 => dsimp [decodedDepA64Fnv1aV1] at hj; omega
  · intro i j hi hj hne
    match i, j with
    | 0, 0 => exact absurd rfl hne
    | _ + 1, _ => dsimp [decodedDepA64Fnv1aV1] at hi; omega
    | _, _ + 1 => dsimp [decodedDepA64Fnv1aV1] at hj; omega

private theorem decodedDepA64Fnv1aV2_valid : NstoArtifactValid decodedDepA64Fnv1aV2 := by
  have hcbLen : decodedDepA64Fnv1aV2.codeBytes.length = 68 := by
    simp [decodedDepA64Fnv1aV2, encodeA64NstoTrampoline_length, a64Nop4, a64_fnv1a_bytes_len]
  refine {
    wxRxOnly := rfl
    baseAddrPos := by dsimp [decodedDepA64Fnv1aV2]; omega
    baseAddrPageAligned := by decide
    entryCountPos := by decide
    entryCountMax := by decide
    codeBytesLen := hcbLen
    trampolinesFit := by decide
    noVaWrap := by dsimp [decodedDepA64Fnv1aV2]; omega
    aarch64CodeLenAligned := fun _ => by decide
    entriesValid := ?_
    bodiesAscendingDisjoint := ?_
    uniqueContractIds := ?_
    leadingGapValid := fun _ => by
      have hgap : (decodedDepA64Fnv1aV2.codeBytes.drop 8).take 4 = [0x1F, 0x20, 0x03, 0xD5] := by
        have h := nstoBodySlice_extract_exact (encodeA64NstoTrampoline 0 12) a64Nop4
          Aarch64LowerRefinement.a64_fnv1a_step_u64_bytes
        have h4 : a64Nop4.length = 4 := rfl
        rw [encodeA64NstoTrampoline_length, h4] at h
        exact h
      change checkNstoGapValidB .aarch64 decodedDepA64Fnv1aV2.codeBytes 8 (8 + 4) = true
      exact checkNstoGapValidB_a64_4 _ 8 (by omega) rfl hgap
    interBodyGapsValid := fun i hi => by dsimp [decodedDepA64Fnv1aV2] at hi; omega
    trailingGapValid := fun _ => by
      change checkNstoGapValidB .aarch64 decodedDepA64Fnv1aV2.codeBytes 68 68 = true
      exact checkNstoGapValidB_empty .aarch64 _ 68 (by omega) (fun _ => rfl)
  }
  · intro i hi
    match i with
    | 0 =>
      refine ⟨rfl, by simp [decodedDepA64Fnv1aV2, nstoTrampolineStride],
              by simp [decodedDepA64Fnv1aV2], by simp [decodedDepA64Fnv1aV2],
              (fun _ => ⟨by simp [decodedDepA64Fnv1aV2], by simp [decodedDepA64Fnv1aV2]⟩), ?_, ?_⟩
      · dsimp [decodedDepA64Fnv1aV2, decodeNstoTrampoline]
        rw [List.append_assoc, trampolineSlice_slot0 _ _ (encodeA64NstoTrampoline_length 0 12)]
        exact decodeA64NstoTrampoline_encode_exact 0 12 (by decide) (by decide) (by decide)
      · intro a0 a1 h s; exact ⟨rfl, by simp [a64Fnv1aExecV1, decodedDepA64Fnv1aV2], cap_01_sub_01⟩
    | _ + 1 => dsimp [decodedDepA64Fnv1aV2] at hi; omega
  · intro i j hi hj hij
    match i, j with
    | 0, 0 => omega
    | _ + 1, _ => dsimp [decodedDepA64Fnv1aV2] at hi; omega
    | _, _ + 1 => dsimp [decodedDepA64Fnv1aV2] at hj; omega
  · intro i j hi hj hne
    match i, j with
    | 0, 0 => exact absurd rfl hne
    | _ + 1, _ => dsimp [decodedDepA64Fnv1aV2] at hi; omega
    | _, _ + 1 => dsimp [decodedDepA64Fnv1aV2] at hj; omega

private theorem decodedDepA64Fnv1aV1_body_valid :
    NstoDecodedBodyValid decodedDepA64Fnv1aV1 (decodedDepA64Fnv1aV1.entries[0]'(by decide)) := by
  dsimp only [NstoDecodedBodyValid, decodedDepA64Fnv1aV1, List.getElem_cons_zero]
  change 0 < (nstoBodySlice decodedDepA64Fnv1aV1.codeBytes 8 56).length ∧
    (nstoBodySlice decodedDepA64Fnv1aV1.codeBytes 8 56).length % 4 = 0 ∧ _
  rw [decodedDepA64Fnv1aV1_bodySlice, a64_fnv1a_bytes_len]
  refine ⟨by decide, by decide, 14, ?_⟩
  intro auth a0 a1 h s init hPre hRead hX0 hX1 hMem
  obtain ⟨post, hExec, hHalt, hRetX0, _, hPostMem, hCsPres⟩ :=
    Aarch64LowerRefinement.a64_fnv1a_step_u64_sound_auth auth init 14 hPre hRead (Nat.le_refl 14)
  refine ⟨post, hExec, hHalt, ?_, hPostMem, hCsPres⟩
  rw [hRetX0, hX0, hX1, hMem a1.toBitVec]
  rfl

private theorem decodedDepA64Fnv1aV2_body_valid :
    NstoDecodedBodyValid decodedDepA64Fnv1aV2 (decodedDepA64Fnv1aV2.entries[0]'(by decide)) := by
  dsimp only [NstoDecodedBodyValid, decodedDepA64Fnv1aV2, List.getElem_cons_zero]
  change 0 < (nstoBodySlice decodedDepA64Fnv1aV2.codeBytes 12 56).length ∧
    (nstoBodySlice decodedDepA64Fnv1aV2.codeBytes 12 56).length % 4 = 0 ∧ _
  rw [decodedDepA64Fnv1aV2_bodySlice, a64_fnv1a_bytes_len]
  refine ⟨by decide, by decide, 14, ?_⟩
  intro auth a0 a1 h s init hPre hRead hX0 hX1 hMem
  obtain ⟨post, hExec, hHalt, hRetX0, _, hPostMem, hCsPres⟩ :=
    Aarch64LowerRefinement.a64_fnv1a_step_u64_sound_auth auth init 14 hPre hRead (Nat.le_refl 14)
  refine ⟨post, hExec, hHalt, ?_, hPostMem, hCsPres⟩
  rw [hRetX0, hX0, hX1, hMem a1.toBitVec]
  rfl

/-- **Concrete End-to-End AArch64 Real-FNV1a Decoded-Body + Hot-Swap Witness
    (`witness_decoded_a64_fnv1a_hotswap_e2e`, `[P2-26b]`, `[R2-P1-9]`):**
    Dispatches through real AArch64 `B imm26; BRK #0` trampolines to the REAL 56-byte
    `Aarch64LowerRefinement.a64_fnv1a_step_u64_bytes` kernel, executes it via permission-checked
    **`Aarch64PureSem.execA64AbiAuth auth1`** (strict 1R/0W authority at `in1`, `PROT_NONE`
    everywhere else!), proves exact agreement with `execStoreLinkedCall`, proves ALL AAPCS64
    callee-saved registers are preserved (`a64CalleeSavedPreserved`), and proves atomic hot-swap
    (`base 0x500000, bodyOff 8 -> base 0x600000, bodyOff 12`) preserves decoded AArch64 execution
    identically! -/
theorem witness_decoded_a64_fnv1a_hotswap_e2e
    (in0 in1 : UInt64) (heapMem stackMem0 : NstoMem)
    (init : Aarch64PureSem.A64AbiInit)
    (hPre : Aarch64PureSem.a64AbiPrecond init)
    (hX0 : init.regs Aarch64PureSem.regX0 = in0.toBitVec)
    (hX1 : init.regs Aarch64PureSem.regX1 = in1.toBitVec)
    (hMem : ∀ addr : BitVec 64, init.mem addr = heapMem addr.toNat) :
    let auth1 : Aarch64PureSem.MemAuth := { canRead := fun a => a == in1.toBitVec, canWrite := fun _ => false }
    let tbl' := hotSwapBaseTable decodedTableA64V1 0 decodedDepA64Fnv1aV2
    Aarch64PureSem.MemReadableRange auth1 (init.regs Aarch64PureSem.regX1) 1 ∧
    Aarch64PureSem.MemWritableRange auth1 (init.regs Aarch64PureSem.regX1) 0 ∧
    ∃ (fOld fNew : Nat) (resOld : StoreLinkedCallResult)
      (dOld dNew : StoreLinkedDecodedCallResult) (pOld pNew : Aarch64PureSem.A64State),
      execStoreLinkedCall witnessA64Fnv1aCaller decodedTableA64V1 in0 in1 heapMem stackMem0 = some resOld ∧
      execStoreLinkedDecodedA64Call auth1 witnessA64Fnv1aCaller decodedTableA64V1 fOld init = some (dOld, pOld) ∧
      execStoreLinkedDecodedA64Call auth1 witnessA64Fnv1aCaller tbl' fNew init = some (dNew, pNew) ∧
      Aarch64PureSem.a64CalleeSavedPreserved init pOld ∧
      Aarch64PureSem.a64CalleeSavedPreserved init pNew ∧
      dOld.retVal = resOld.retVal ∧
      dNew.retVal = dOld.retVal := by
  intro auth1 tbl'
  have hRead1 : Aarch64PureSem.MemReadableRange auth1 (init.regs Aarch64PureSem.regX1) 1 := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [auth1, hX1, BitVec.add_zero]
  have hWrite0 : Aarch64PureSem.MemWritableRange auth1 (init.regs Aarch64PureSem.regX1) 0 :=
    fun _ hk => nomatch hk
  have hTbl1 : ArtifactBaseTableValid decodedTableA64V1 := by
    refine ⟨by decide, ?_, ?_⟩
    · intro k hk
      match k with
      | 0 => exact decodedDepA64Fnv1aV1_valid
      | _ + 1 => dsimp [decodedTableA64V1] at hk; omega
    · intro i j hi hj hne
      match i, j with
      | 0, 0 => exact absurd rfl hne
      | _ + 1, _ => dsimp [decodedTableA64V1] at hi; omega
      | _, _ + 1 => dsimp [decodedTableA64V1] at hj; omega
  have hCompat1 : CallerCompatibleWithTable witnessA64Fnv1aCaller decodedTableA64V1 :=
    { depInBounds := by decide, isaMatch := rfl, slotInBounds := by decide,
      contractIdEq := rfl, specFnEq := rfl, capSubsumed := cap_01_sub_01, stackSubsumed := by decide }
  have hSub : nstoArtifactSubsumes decodedDepA64Fnv1aV2 decodedDepA64Fnv1aV1 := by
    refine ⟨rfl, by decide, ?_⟩
    intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl, cap_01_sub_01, by simp [decodedDepA64Fnv1aV2, decodedDepA64Fnv1aV1]⟩
    | _ + 1 => dsimp [decodedDepA64Fnv1aV1] at hi; omega
  have hRetDisj : regionsDisjoint (decodedTableA64V1.deps[0]'(by decide)).vaRegion decodedDepA64Fnv1aV2.vaRegion :=
    Or.inl (by decide)
  have hNewDisj : ∀ (j : Nat) (hj : j < decodedTableA64V1.deps.length), j ≠ 0 →
      vaRangeDisjoint decodedDepA64Fnv1aV2.baseAddr decodedDepA64Fnv1aV2.codeLen
                      decodedTableA64V1.deps[j].baseAddr decodedTableA64V1.deps[j].codeLen := by
    intro j hj hne
    match j with
    | 0 => exact absurd rfl hne
    | _ + 1 => dsimp [decodedTableA64V1] at hj; omega
  have hSwap := storeld_hotswap_preserves_caller_soundness witnessA64Fnv1aCaller decodedTableA64V1 0
    decodedDepA64Fnv1aV2 hTbl1 hCompat1 (by decide) decodedDepA64Fnv1aV2_valid hRetDisj hNewDisj hSub
  rcases hSwap with ⟨hTbl2, hCompat2, _, hExecSwap⟩
  obtain ⟨fOld, resOld, dOld, pOld, hEO, hDO, _, _, hCsO, _, _, _, hRetO⟩ :=
    storeld_decoded_a64_call_agrees auth1 witnessA64Fnv1aCaller decodedTableA64V1 hTbl1 hCompat1 rfl
      decodedDepA64Fnv1aV1_body_valid in0 in1 heapMem stackMem0 init hPre hRead1 hX0 hX1 hMem
  obtain ⟨fNew, resNew, dNew, pNew, hEN, hDN, _, _, hCsN, _, _, _, hRetN⟩ :=
    storeld_decoded_a64_call_agrees auth1 witnessA64Fnv1aCaller
      (hotSwapBaseTable decodedTableA64V1 0 decodedDepA64Fnv1aV2) hTbl2 hCompat2 rfl
      decodedDepA64Fnv1aV2_body_valid in0 in1 heapMem stackMem0 init hPre hRead1 hX0 hX1 hMem
  obtain ⟨resOld2, resNew2, hEO2, hEN2, hRetSwap, _, _, _⟩ := hExecSwap in0 in1 heapMem stackMem0
  have hEqO : resOld = resOld2 := Option.some.inj (hEO.symm.trans hEO2)
  have hEqN : resNew = resNew2 := Option.some.inj (hEN.symm.trans hEN2)
  refine ⟨hRead1, hWrite0, fOld, fNew, resOld, dOld, dNew, pOld, pNew, hEO, hDO, hDN, hCsO, hCsN, hRetO, ?_⟩
  rw [hRetN, hRetO, hEqO, hEqN, hRetSwap]

/-- **Fail-Closed Negative Control (`neg_trap_body_fails_decoded_bridge`, `[P2-26b]`, `[R2-P1-9]`):**
    Proves that:
    1. `witnessDepX86V1`'s legacy `0xCC` (`INT3`) trap-padded body FAILS `decodeNstoX86Prog` (`= none`)
       and FAILS `execStoreLinkedDecodedX86Call` (`= none`) for ALL `(in0, in1, init)`, AND
    2. An uninitialized-`rax0` x86-64 body (`add rax, rsi; ret`) produces DIFFERENT results for
       `rax0 = 0` vs `rax0 = 0xDEADBEEF` (proving `execNstoX86Prog` is NOT a vacuous `rax := 0` stub!). -/
theorem neg_trap_body_fails_decoded_bridge (in0 in1 : UInt64) (init : NstoX86State) :
    decodeNstoX86Prog (nstoBodySlice witnessDepX86V1.codeBytes 32 24) = none ∧
    execStoreLinkedDecodedX86Call witnessCaller witnessTableV1 in0 in1 init = none ∧
    (execNstoX86Prog [.addRaxRsi, .ret] { init with rdi := 1, rsi := 2, rax := 0 } ≠
     execNstoX86Prog [.addRaxRsi, .ret] { init with rdi := 1, rsi := 2, rax := 0xDEADBEEF }) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have hrax := congrArg (fun o => match o with | some s => s.rax | none => 0) h
  dsimp only [execNstoX86Prog] at hrax
  exact absurd hrax (by decide)

end StoreLinkedBaseSem

#print axioms StoreLinkedBaseSem.neg_nsto_tightened_invariants_rejected
#print axioms StoreLinkedBaseSem.storeld_decoded_x86_call_agrees
#print axioms StoreLinkedBaseSem.storeld_decoded_a64_call_agrees
#print axioms StoreLinkedBaseSem.storeld_hotswap_preserves_decoded_x86_call
#print axioms StoreLinkedBaseSem.storeld_hotswap_preserves_decoded_a64_call
#print axioms StoreLinkedBaseSem.witness_decoded_x86_hotswap_e2e
#print axioms StoreLinkedBaseSem.witness_decoded_a64_fnv1a_hotswap_e2e
#print axioms StoreLinkedBaseSem.neg_trap_body_fails_decoded_bridge
