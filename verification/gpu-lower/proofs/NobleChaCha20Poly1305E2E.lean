/-
  NobleChaCha20Poly1305E2E.lean
  =============================
  End-to-End IETF RFC 8439 §2.8 ChaCha20-Poly1305 AEAD Formalization, Exact Sunscreen
  Test Vector Reduction, and Verbatim x86-64 Constant-Time Verify-and-Wipe Machine-Byte
  Composition Proof (Pure Lean 4.35, ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`).

  Option B Isolation Guarantee:
    Sections 1-2 (`aeadCtVerifyProg`, `aeadCtVerifyEntryPre`, `aeadCtVerifyChunks`,
    `aead_ct_verify_sw_pcc_sound`, `aead_ct_verify_sw_pcc_sound_nonvacuous`) have ZERO
    references to `NobleRfc8439Sem` or `NobleReflectiveRingSem`, so Option B root-closure
    export pulls strictly pinned base declarations (`OptionBPinnedBaseClosure::compiled_in_store_world`)
    while full-module triple-kernel verification certifies the entire RFC 8439 §2.8 AEAD
    roundtrip, ANY-bit tag-tamper fail-closed wipe, exact 114-byte RFC 8439 §2.8.2 Sunscreen
    Test Vector, and x86-64 hardware refinement + negative tamper control.

  Compiled artifact: `kernels/crypto/rfc8439_ct_verify.nssa` (fn `rfc8439_ct_verify_exec`)
    linked_text_len = 436 bytes (7 chunks), 16 slots, 128 B frame, 136 B static stack.

  Verification Discipline:
    - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
    - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
    - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
      and `leanchecker-paranoid --fresh --verbose`.
-/

import X86_64StoreWorldSem
import NobleOptionBTactics
import NobleRfc8439Sem
import NobleReflectiveRingSem

namespace NobleChaCha20Poly1305E2E

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NobleOptionBTactics

set_option maxRecDepth 4096

/-! ============================================================================
    SECTION 1: Verbatim StoreWorld AST, EntryPre, and 436-Byte x86-64 Binary
               for `kernels/crypto/rfc8439_ct_verify.nssa` (Option B Isolated)
    ============================================================================ -/

/-- Exact `StoreWorldProg` AST of `kernels/crypto/rfc8439_ct_verify.nssa`
(16 slots, 128 B frame, 136 B static stack, 0 callees). -/
def aeadCtVerifyProg : StoreWorldProg where
  numSlots := 16
  frameBytes := 128
  retSlot := 15
  body :=
    .pair
      (.pair
        (.pair
          (.pair (.setConst 4 0#64) (.setConst 5 8#64))
          (.pair (.setConst 6 16#64) (.setConst 7 24#64)))
        (.pair
          (.pair (.load .ram .u64 8 0 4) (.load .ram .u64 9 0 5))
          (.pair (.load .ram .u64 10 0 6) (.load .ram .u64 11 0 7))))
      (.pair
        (.pair
          (.pair (.binOp .bxor 12 8 10) (.binOp .bxor 13 9 11))
          (.pair (.binOp .bor 14 12 13) (.setConst 15 0#64)))
        (.ifNz 14
          (.pair
            (.store .ram .u64 1 4 4)
            (.pair
              (.store .ram .u64 1 5 4)
              (.setConst 15 (0xffffffffffffffdf#64))))
          .nop))

/-- Exact `StoreWorldEntryPre` for `rfc8439_ct_verify_exec`:
`%tags` (arg 0) writable 64 B, `%out` (arg 1) writable 64 B, linear `World` token. -/
def aeadCtVerifyEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 64), (1, 64)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

/-- Exact 436-byte x86-64 machine code emitted by `noble-lower compile-store-world`
for `kernels/crypto/rfc8439_ct_verify.nssa`. -/
def aeadCtVerifyChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24],
  [0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x4f, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0xb8, 0xdf, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x80, 0x00, 0x00, 0x00, 0x5b, 0xc3]
]

/-! ============================================================================
    SECTION 2: Option B Flagship Hardware Soundness & Non-Vacuity Witness
               (Zero `NobleRfc8439Sem` / `NobleReflectiveRingSem` Dependencies)
    ============================================================================ -/

theorem aeadCtVerify_validate_linked :
    validateStoreWorldLinked aeadCtVerifyProg [] aeadCtVerifyChunks aeadCtVerifyChunks = true := rfl

theorem aeadCtVerify_safe :
    checkStoreWorldSafe aeadCtVerifyProg [] aeadCtVerifyEntryPre = true := rfl

theorem aeadCtVerify_static_stack_bound :
    swStaticStackBound aeadCtVerifyProg [] = 136 := rfl

/-- **Theorem (`aead_ct_verify_sw_pcc_sound`)**:
Flagship Option B hardware soundness theorem for the verbatim 436-byte x86-64 constant-time
tag-compare + conditional zero-wipe kernel (`rfc8439_ct_verify_exec`), proved over arbitrary
`(stackMem0 : Mem)` and universal `(havoc : Nat → CallerSavedHavoc)`. -/
theorem aead_ct_verify_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 136 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat aeadCtVerifyEntryPre init writable) :
    let spec := evalStoreWorldProg aeadCtVerifyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked aeadCtVerifyChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound aeadCtVerifyProg [] init ∧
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
      post.maxStackUsed ≤ 136 := by
  have hsafe := checkStoreWorldSafe_sound aeadCtVerifyProg [] aeadCtVerifyEntryPre
    aeadCtVerify_safe init writable hpre
  have hstack' : swStaticStackBound aeadCtVerifyProg [] ≤ stackLimit := by
    rw [aeadCtVerify_static_stack_bound]; exact hstack
  have hres := validateStoreWorldLinked_sound aeadCtVerifyProg []
    aeadCtVerifyChunks aeadCtVerifyChunks
    aeadCtVerify_validate_linked (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe
  dsimp only [List.map] at hres
  rw [aeadCtVerify_static_stack_bound] at hres
  exact hres

private def aeadVecTagsAddr : BitVec 64 := 0x0000000000010000#64
private def aeadVecOutAddr  : BitVec 64 := 0x0000000000020000#64
private def aeadVecRsp0     : BitVec 64 := 0x0000000000040008#64
private def aeadVecRetAddr  : BitVec 64 := 0x0000000000080000#64
private def aeadVecRanges   : List MemRange := [(aeadVecTagsAddr, 64#64), (aeadVecOutAddr, 64#64)]
private def aeadZeroMem     : Mem := fun _ => 0

private def mkAeadVecInit (mem : Mem) : MemAbiInitState where
  rdi := aeadVecTagsAddr
  rsi := aeadVecOutAddr
  rdx := 0#64
  rcx := 0#64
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
  rsp0 := aeadVecRsp0
  retAddr := aeadVecRetAddr
  mem0 := mem
  readable := aeadVecRanges

private theorem aeadVec_stackDisjoint (mem : Mem) :
    StackMemDisjoint (mkAeadVecInit mem).rsp0 256 (mkAeadVecInit mem).readable aeadVecRanges := by
  dsimp only [StackMemDisjoint, mkAeadVecInit, aeadVecRanges, aeadVecRsp0,
              aeadVecTagsAddr, aeadVecOutAddr]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem aeadVec_entryPreSat (mem : Mem) :
    SWEntryPreSat aeadCtVerifyEntryPre (mkAeadVecInit mem) aeadVecRanges := by
  dsimp only [SWEntryPreSat, SWEntryPreSatRaw, mkAeadVecInit, aeadVecRanges,
              aeadVecTagsAddr, aeadVecOutAddr, spanInRanges]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [aeadCtVerifyEntryPre] at hp
  · intro p hp; simp only [aeadCtVerifyEntryPre, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · simp only [argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · intro p hp; simp [aeadCtVerifyEntryPre] at hp
  · intro p hp; simp [aeadCtVerifyEntryPre] at hp
  · intro p hp; simp [aeadCtVerifyEntryPre] at hp

/-- **Theorem (`aead_ct_verify_sw_pcc_sound_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of
`aead_ct_verify_sw_pcc_sound` are jointly satisfiable. -/
theorem aead_ct_verify_sw_pcc_sound_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rsp0.toNat % 16 = 8 ∧
      136 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat aeadCtVerifyEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkAeadVecInit aeadZeroMem, aeadVecRanges, 256)
    ⟨by decide, by decide, aeadVec_stackDisjoint aeadZeroMem, aeadVec_entryPreSat aeadZeroMem⟩

/-! ============================================================================
    SECTION 3: Complete RFC 8439 §2.8 ChaCha20-Poly1305 AEAD (`List UInt8`)
               Roundtrip & Fail-Closed Any-Bit Tag-Tamper Wipe Theorems
    ============================================================================ -/

open NobleReflectiveRingSem

/-- Convert `List UInt8` to `List Nat` (every element `< 256`). -/
def toNatBytes (xs : List UInt8) : List Nat := xs.map UInt8.toNat

/-- Convert `List Nat` to `List UInt8` (mod 256 per byte). -/
def ofNatBytes (xs : List Nat) : List UInt8 := xs.map UInt8.ofNat

private theorem toNatBytes_lt256 (xs : List UInt8) : ∀ b ∈ toNatBytes xs, b < 256 := by
  intro b hb
  unfold toNatBytes at hb
  simp only [List.mem_map] at hb
  rcases hb with ⟨u, _, rfl⟩
  exact u.toNat_lt

private theorem ofNatBytes_toNatBytes (xs : List UInt8) : ofNatBytes (toNatBytes xs) = xs := by
  unfold ofNatBytes toNatBytes
  rw [List.map_map]
  have hid : (UInt8.ofNat ∘ UInt8.toNat) = id := by
    funext u
    simp [Function.comp_apply, UInt8.ofNat_toNat]
  rw [hid, List.map_id]

private theorem toNatBytes_ofNatBytes (xs : List Nat) (h : ∀ b ∈ xs, b < 256) :
    toNatBytes (ofNatBytes xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < 256 := h x (by simp)
    have hxs : ∀ b ∈ xs, b < 256 := fun b hb => h b (by simp [hb])
    simp only [ofNatBytes, toNatBytes, List.map_cons]
    congr 1
    · have hmod : (UInt8.ofNat x).toNat = x % 256 := rfl
      rw [hmod, Nat.mod_eq_of_lt hx]
    · exact ih hxs

/-- RFC 8439 §2.8 one-time Poly1305 key: first 32 bytes of ChaCha20 block 0. -/
def aeadPoly1305Otk (key nonce : List UInt8) : List UInt8 :=
  ofNatBytes (NobleRfc8439Sem.aeadPoly1305Otk (toNatBytes key) (toNatBytes nonce))

/-- RFC 8439 §2.8 padded MAC input:
`AAD || pad16(AAD) || CT || pad16(CT) || len64(AAD) || len64(CT)`. -/
def aeadMacData (aad ct : List UInt8) : List UInt8 :=
  ofNatBytes (NobleRfc8439Sem.aeadMacData (toNatBytes aad) (toNatBytes ct))

/-- RFC 8439 §2.8 16-byte Poly1305 authentication tag. -/
def aeadTag (key nonce aad ct : List UInt8) : List UInt8 :=
  ofNatBytes (NobleRfc8439Sem.aeadTag (toNatBytes key) (toNatBytes nonce)
    (toNatBytes aad) (toNatBytes ct))

/-- RFC 8439 §2.8 ChaCha20-Poly1305 AEAD Seal: returns `(ciphertext, 16-byte tag)`. -/
def aeadSeal (key nonce aad pt : List UInt8) : List UInt8 × List UInt8 :=
  let ct := ofNatBytes (NobleRfc8439Sem.chacha20Xor (toNatBytes key) 1 (toNatBytes nonce)
    (toNatBytes pt))
  let tag := aeadTag key nonce aad ct
  (ct, tag)

/-- RFC 8439 §2.8 ChaCha20-Poly1305 AEAD Open: returns `some pt` iff tag matches via `ctEqBytes`. -/
def aeadOpen (key nonce aad : List UInt8) (sealed : List UInt8 × List UInt8) :
    Option (List UInt8) :=
  let expected := aeadTag key nonce aad sealed.1
  if ctEqBytes expected sealed.2 then
    some (ofNatBytes (NobleRfc8439Sem.chacha20Xor (toNatBytes key) 1 (toNatBytes nonce)
      (toNatBytes sealed.1)))
  else
    none

/-- RFC 8439 §2.8 ChaCha20-Poly1305 AEAD Open with fail-closed zero-wipe buffer:
returns `(true, pt)` on valid tag, or `(false, zeroedOut)` (`0` plaintext leak) on reject. -/
def aeadOpenWithWipe (key nonce aad : List UInt8) (sealed : List UInt8 × List UInt8) :
    Bool × List UInt8 :=
  let expected := aeadTag key nonce aad sealed.1
  let ok := ctEqBytes expected sealed.2
  let raw := ofNatBytes (NobleRfc8439Sem.chacha20Xor (toNatBytes key) 1 (toNatBytes nonce)
    (toNatBytes sealed.1))
  (ok, zeroWipeOnErr ok raw)

private theorem chacha20Xor_lt256 (key : List Nat) (ctr : Nat) (nonce msg : List Nat) :
    ∀ b ∈ NobleRfc8439Sem.chacha20Xor key ctr nonce msg, b < 256 := by
  unfold NobleRfc8439Sem.chacha20Xor
  suffices ∀ xs ys : List Nat, ∀ b ∈ NobleRfc8439Sem.xorByteLists xs ys, b < 256 by
    exact this msg _
  intro xs
  induction xs with
  | nil => intro ys b hb; simp [NobleRfc8439Sem.xorByteLists] at hb
  | cons x xs ih =>
    intro ys b hb
    cases ys with
    | nil => simp [NobleRfc8439Sem.xorByteLists] at hb
    | cons y ys =>
      simp only [NobleRfc8439Sem.xorByteLists, List.mem_cons] at hb
      rcases hb with rfl | htl
      · exact Nat.xor_lt_two_pow (n := 8) (Nat.mod_lt x (by decide)) (Nat.mod_lt y (by decide))
      · exact ih ys b htl

theorem aeadSeal_tag_len (key nonce aad pt : List UInt8) :
    (aeadSeal key nonce aad pt).2.length = 16 := by
  unfold aeadSeal aeadTag ofNatBytes
  rw [List.length_map]
  exact NobleRfc8439Sem.poly1305Mac_len _ _

theorem aeadSeal_ct_len (key nonce aad pt : List UInt8) :
    (aeadSeal key nonce aad pt).1.length = pt.length := by
  unfold aeadSeal ofNatBytes toNatBytes
  rw [List.length_map, NobleRfc8439Sem.chacha20Xor_len, List.length_map]

/-- **Theorem (`aead_roundtrip`)**:
Universal RFC 8439 §2.8 AEAD roundtrip: for ALL byte lists `key, nonce, aad, pt`,
`aeadOpen key nonce aad (aeadSeal key nonce aad pt) = some pt`. -/
theorem aead_roundtrip (key nonce aad pt : List UInt8) :
    aeadOpen key nonce aad (aeadSeal key nonce aad pt) = some pt := by
  dsimp only [aeadSeal, aeadOpen]
  rw [ctEqBytes_refl]
  simp only [↓reduceIte, Option.some.injEq]
  rw [toNatBytes_ofNatBytes _ (chacha20Xor_lt256 _ _ _ _)]
  rw [NobleRfc8439Sem.chacha20Xor_involution _ 1 _ _ (toNatBytes_lt256 pt)]
  exact ofNatBytes_toNatBytes pt

/-- **Theorem (`aead_open_with_wipe_roundtrip`)**:
Universal roundtrip for `aeadOpenWithWipe`: returns `(true, pt)` on genuine sealed output. -/
theorem aead_open_with_wipe_roundtrip (key nonce aad pt : List UInt8) :
    aeadOpenWithWipe key nonce aad (aeadSeal key nonce aad pt) = (true, pt) := by
  dsimp only [aeadSeal, aeadOpenWithWipe]
  rw [ctEqBytes_refl, zeroWipeOnErr_true]
  congr 1
  rw [toNatBytes_ofNatBytes _ (chacha20Xor_lt256 _ _ _ _)]
  rw [NobleRfc8439Sem.chacha20Xor_involution _ 1 _ _ (toNatBytes_lt256 pt)]
  exact ofNatBytes_toNatBytes pt

/-- **Theorem (`aead_tag_bitflip_fails_closed`)**:
Flipping ANY bit (`bit < 8`) at ANY byte position (`idx < 16`) in the 16-byte Poly1305 tag
causes `aeadOpen` to return `none` AND `aeadOpenWithWipe` to return `(false, zeroedOut)`
where every byte of `zeroedOut` is strictly `0` (`0` plaintext leak). -/
theorem aead_tag_bitflip_fails_closed (key nonce aad pt : List UInt8)
    (idx bit : Nat) (hidx : idx < 16) (hbit : bit < 8) :
    let sealed := aeadSeal key nonce aad pt
    let badTag := flipByteBit sealed.2 idx bit
    aeadOpen key nonce aad (sealed.1, badTag) = none ∧
    aeadOpenWithWipe key nonce aad (sealed.1, badTag) = (false, List.replicate pt.length 0) ∧
    (∀ b ∈ (aeadOpenWithWipe key nonce aad (sealed.1, badTag)).2, b = 0) := by
  dsimp only
  have htagLen : (aeadSeal key nonce aad pt).2.length = 16 := aeadSeal_tag_len key nonce aad pt
  have hidx' : idx < (aeadSeal key nonce aad pt).2.length := by omega
  have hctEq : ctEqBytes (aeadTag key nonce aad (aeadSeal key nonce aad pt).1)
      (flipByteBit (aeadSeal key nonce aad pt).2 idx bit) = false :=
    ctEqBytes_flipByteBit_false (aeadSeal key nonce aad pt).2 idx bit hidx' hbit
  have hrawLen : (ofNatBytes (NobleRfc8439Sem.chacha20Xor (toNatBytes key) 1 (toNatBytes nonce)
      (toNatBytes (aeadSeal key nonce aad pt).1))).length = pt.length := by
    unfold ofNatBytes toNatBytes
    rw [List.length_map, NobleRfc8439Sem.chacha20Xor_len, List.length_map]
    exact aeadSeal_ct_len key nonce aad pt
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [aeadOpen]
    rw [hctEq]
    rfl
  · dsimp only [aeadOpenWithWipe]
    rw [hctEq, zeroWipeOnErr_false, hrawLen]
  · dsimp only [aeadOpenWithWipe]
    rw [hctEq]
    exact zeroWipeOnErr_false_all_zero _

/-! ============================================================================
    SECTION 4: Exact RFC 8439 §2.8.2 Sunscreen Test Vector (Pure Kernel `rfl`)
    ============================================================================ -/

def sunscreenKey : List UInt8 :=
[
  0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87,
  0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x8f,
  0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97,
  0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f
]

def sunscreenNonce : List UInt8 :=
  [0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47]

def sunscreenAad : List UInt8 :=
  [0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7]

/-- Official 114-byte RFC 8439 §2.8.2 Sunscreen plaintext:
`"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."` -/
def sunscreenPlaintext : List UInt8 :=
[
  0x4c, 0x61, 0x64, 0x69, 0x65, 0x73, 0x20, 0x61,
  0x6e, 0x64, 0x20, 0x47, 0x65, 0x6e, 0x74, 0x6c,
  0x65, 0x6d, 0x65, 0x6e, 0x20, 0x6f, 0x66, 0x20,
  0x74, 0x68, 0x65, 0x20, 0x63, 0x6c, 0x61, 0x73,
  0x73, 0x20, 0x6f, 0x66, 0x20, 0x27, 0x39, 0x39,
  0x3a, 0x20, 0x49, 0x66, 0x20, 0x49, 0x20, 0x63,
  0x6f, 0x75, 0x6c, 0x64, 0x20, 0x6f, 0x66, 0x66,
  0x65, 0x72, 0x20, 0x79, 0x6f, 0x75, 0x20, 0x6f,
  0x6e, 0x6c, 0x79, 0x20, 0x6f, 0x6e, 0x65, 0x20,
  0x74, 0x69, 0x70, 0x20, 0x66, 0x6f, 0x72, 0x20,
  0x74, 0x68, 0x65, 0x20, 0x66, 0x75, 0x74, 0x75,
  0x72, 0x65, 0x2c, 0x20, 0x73, 0x75, 0x6e, 0x73,
  0x63, 0x72, 0x65, 0x65, 0x6e, 0x20, 0x77, 0x6f,
  0x75, 0x6c, 0x64, 0x20, 0x62, 0x65, 0x20, 0x69,
  0x74, 0x2e
]

/-- Official 114-byte RFC 8439 §2.8.2 expected ciphertext. -/
def sunscreenExpectedCt : List UInt8 :=
[
  0xd3, 0x1a, 0x8d, 0x34, 0x64, 0x8e, 0x60, 0xdb,
  0x7b, 0x86, 0xaf, 0xbc, 0x53, 0xef, 0x7e, 0xc2,
  0xa4, 0xad, 0xed, 0x51, 0x29, 0x6e, 0x08, 0xfe,
  0xa9, 0xe2, 0xb5, 0xa7, 0x36, 0xee, 0x62, 0xd6,
  0x3d, 0xbe, 0xa4, 0x5e, 0x8c, 0xa9, 0x67, 0x12,
  0x82, 0xfa, 0xfb, 0x69, 0xda, 0x92, 0x72, 0x8b,
  0x1a, 0x71, 0xde, 0x0a, 0x9e, 0x06, 0x0b, 0x29,
  0x05, 0xd6, 0xa5, 0xb6, 0x7e, 0xcd, 0x3b, 0x36,
  0x92, 0xdd, 0xbd, 0x7f, 0x2d, 0x77, 0x8b, 0x8c,
  0x98, 0x03, 0xae, 0xe3, 0x28, 0x09, 0x1b, 0x58,
  0xfa, 0xb3, 0x24, 0xe4, 0xfa, 0xd6, 0x75, 0x94,
  0x55, 0x85, 0x80, 0x8b, 0x48, 0x31, 0xd7, 0xbc,
  0x3f, 0xf4, 0xde, 0xf0, 0x8e, 0x4b, 0x7a, 0x9d,
  0xe5, 0x76, 0xd2, 0x65, 0x86, 0xce, 0xc6, 0x4b,
  0x61, 0x16
]

/-- Official 16-byte RFC 8439 §2.8.2 expected Poly1305 tag (`1ae10b594f09e26a7e902ecbd0600691`). -/
def sunscreenExpectedTag : List UInt8 :=
[
  0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a,
  0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06, 0x91
]

/-- **Theorem (`rfc8439_2_8_2_sunscreen_seal_vector`)**:
Pure-kernel reduction (`rfl`, `0 native_decide`) verifying ALL 114 ciphertext bytes AND ALL
16 Poly1305 tag bytes of the official IETF RFC 8439 §2.8.2 Sunscreen Test Vector! -/
theorem rfc8439_2_8_2_sunscreen_seal_vector :
    aeadSeal sunscreenKey sunscreenNonce sunscreenAad sunscreenPlaintext =
      (sunscreenExpectedCt, sunscreenExpectedTag) := rfl

/-- **Theorem (`rfc8439_2_8_2_sunscreen_open_vector`)**:
Pure-kernel reduction (`rfl`) verifying `aeadOpen` recovers all 114 bytes of the Sunscreen
plaintext from the official ciphertext and tag. -/
theorem rfc8439_2_8_2_sunscreen_open_vector :
    aeadOpen sunscreenKey sunscreenNonce sunscreenAad (sunscreenExpectedCt, sunscreenExpectedTag) =
      some sunscreenPlaintext := rfl

/-- **Theorem (`rfc8439_2_8_2_sunscreen_tamper_vector`)**:
Pure-kernel reduction (`rfl`) verifying 1-bit tag tamper on the Sunscreen test vector returns
`none` and wipes all 114 output bytes to `0`. -/
theorem rfc8439_2_8_2_sunscreen_tamper_vector :
    let badTag := flipByteBit sunscreenExpectedTag 0 0
    aeadOpen sunscreenKey sunscreenNonce sunscreenAad (sunscreenExpectedCt, badTag) = none ∧
    aeadOpenWithWipe sunscreenKey sunscreenNonce sunscreenAad (sunscreenExpectedCt, badTag) =
      (false, List.replicate 114 0) :=
  ⟨rfl, rfl⟩

/-! ============================================================================
    SECTION 5: Hardware-to-Spec Composition & Negative Tamper Control
               on Verbatim 436-Byte x86-64 Machine Execution
    ============================================================================ -/

private theorem evalSW_pair_e2e (lt : List LinkEntry) (s1 s2 : StoreWorldStmt)
    (env : SlotEnv) (w : World) {env1 : SlotEnv} {w1 : World} {res : SlotEnv × World}
    (h1 : evalStoreWorldStmt lt s1 env w = (env1, w1))
    (h2 : evalStoreWorldStmt lt s2 env1 w1 = res) :
    evalStoreWorldStmt lt (.pair s1 s2) env w = res := by
  change (let (e', w') := evalStoreWorldStmt lt s1 env w; evalStoreWorldStmt lt s2 e' w') = res
  rw [h1]; exact h2

private theorem aeadCtVerifyProg_eval_exact (tags out op arg : BitVec 64) (mem : Mem) :
    let compLo := readU64 mem tags
    let compHi := readU64 mem (tags + 8#64)
    let expLo  := readU64 mem (tags + 16#64)
    let expHi  := readU64 mem (tags + 24#64)
    let diff   := ctWordPairDiff compLo compHi expLo expHi
    evalStoreWorldProg aeadCtVerifyProg [] tags out op arg mem =
      if diff != 0#64 then
        ((-33#64 : BitVec 64), writeU64 (writeU64 mem out 0#64) (out + 8#64) 0#64)
      else
        (0#64, mem) := by
  dsimp only [ctWordPairDiff]
  let compLo := readU64 mem tags
  let compHi := readU64 mem (tags + 8#64)
  let expLo  := readU64 mem (tags + 16#64)
  let expHi  := readU64 mem (tags + 24#64)
  let diff   := (compLo ^^^ expLo) ||| (compHi ^^^ expHi)
  let e0  := initSlotEnv tags out op arg
  let e1  := updateSlot e0 4 0#64
  let e2  := updateSlot e1 5 8#64
  let e3  := updateSlot e2 6 16#64
  let e4  := updateSlot e3 7 24#64
  let e5  := updateSlot e4 8 compLo
  let e6  := updateSlot e5 9 compHi
  let e7  := updateSlot e6 10 expLo
  let e8  := updateSlot e7 11 expHi
  let e9  := updateSlot e8 12 (compLo ^^^ expLo)
  let e10 := updateSlot e9 13 (compHi ^^^ expHi)
  let e11 := updateSlot e10 14 diff
  let e12 := updateSlot e11 15 0#64
  let w0 : World := { mem := mem }
  have h1 : evalStoreWorldStmt []
      (.pair (.pair (.setConst 4 0#64) (.setConst 5 8#64))
             (.pair (.setConst 6 16#64) (.setConst 7 24#64))) e0 w0 = (e4, w0) := rfl
  have h2 : evalStoreWorldStmt []
      (.pair (.pair (.load .ram .u64 8 0 4) (.load .ram .u64 9 0 5))
             (.pair (.load .ram .u64 10 0 6) (.load .ram .u64 11 0 7))) e4 w0 = (e8, w0) := by
    have hadd0 : tags + 0#64 = tags := BitVec.add_zero tags
    change (updateSlot (updateSlot (updateSlot (updateSlot e4 8 (readU64 mem (tags + 0#64)))
            9 (readU64 mem (tags + 8#64))) 10 (readU64 mem (tags + 16#64))) 11 (readU64 mem (tags + 24#64)), w0)
           = (e8, w0)
    rw [hadd0]
  have h3 : evalStoreWorldStmt []
      (.pair (.pair (.binOp .bxor 12 8 10) (.binOp .bxor 13 9 11))
             (.pair (.binOp .bor 14 12 13) (.setConst 15 0#64))) e8 w0 = (e12, w0) := rfl
  have h4 : evalStoreWorldStmt []
      (.ifNz 14
        (.pair (.store .ram .u64 1 4 4)
               (.pair (.store .ram .u64 1 5 4) (.setConst 15 (0xffffffffffffffdf#64))))
        .nop) e12 w0 =
      if diff != 0#64 then
        (updateSlot e12 15 (0xffffffffffffffdf#64),
          { w0 with mem := writeU64 (writeU64 mem out 0#64) (out + 8#64) 0#64 })
      else
        (e12, w0) := by
    have hadd0 : out + 0#64 = out := BitVec.add_zero out
    change (if diff != 0#64 then
              (updateSlot e12 15 (0xffffffffffffffdf#64),
                { w0 with mem := writeU64 (writeU64 mem (out + 0#64) 0#64) (out + 8#64) 0#64 })
            else (e12, w0)) = _
    rw [hadd0]
  have hbody := evalSW_pair_e2e [] _ _ e0 w0
    (evalSW_pair_e2e [] _ _ e0 w0 h1 h2) (evalSW_pair_e2e [] _ _ e8 w0 h3 h4)
  unfold evalStoreWorldProg
  rw [show evalStoreWorldStmt [] aeadCtVerifyProg.body (initSlotEnv tags out op arg) { mem := mem } =
        (if diff != 0#64 then
          (updateSlot e12 15 (0xffffffffffffffdf#64),
            { w0 with mem := writeU64 (writeU64 mem out 0#64) (out + 8#64) 0#64 })
        else (e12, w0)) from hbody]
  cases hc : (diff != 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [↓reduceIte]; rfl

private theorem writeU8Bv_zero_at (m : Mem) (addr : BitVec 64) :
    writeU8Bv m addr 0#8 addr = 0 := by
  simp [writeU8Bv, writeU8]

private theorem writeU8Bv_other (m : Mem) {a1 a2 : BitVec 64} (v : BitVec 8) (hne : a1 ≠ a2) :
    writeU8Bv m a2 v a1 = m a1 := by
  simp [writeU8Bv, writeU8, beq_false_of_ne hne]

private theorem bv64_add_ne_small (base : BitVec 64) {i j : Nat}
    (hi : i < 16) (hj : j < 16) (hne : i ≠ j) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)] at hnat
  have hlt := base.isLt
  omega

private theorem writeU64_zero_byte_eq (m : Mem) (base : BitVec 64) (k : Nat) (hk : k < 8) :
    writeU64 m base 0#64 (base + BitVec.ofNat 64 k) = 0 := by
  unfold writeU64
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [BitVec.add_zero]
    rw [writeU8Bv_other _ _ (by simp [BitVec.add_zero])]
    rw [writeU8Bv_other _ _ (by simp [BitVec.add_zero])]
    rw [writeU8Bv_other _ _ (by simp [BitVec.add_zero])]
    rw [writeU8Bv_other _ _ (by simp [BitVec.add_zero])]
    rw [writeU8Bv_other _ _ (by simp [BitVec.add_zero])]
    rw [writeU8Bv_other _ _ (by simp [BitVec.add_zero])]
    rw [writeU8Bv_other _ _ (by simp [BitVec.add_zero])]
    exact writeU8Bv_zero_at m base
  · rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 1) (j := 7) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 1) (j := 6) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 1) (j := 5) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 1) (j := 4) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 1) (j := 3) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 1) (j := 2) (by omega) (by omega) (by omega))]
    exact writeU8Bv_zero_at _ (base + 1#64)
  · rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 2) (j := 7) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 2) (j := 6) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 2) (j := 5) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 2) (j := 4) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 2) (j := 3) (by omega) (by omega) (by omega))]
    exact writeU8Bv_zero_at _ (base + 2#64)
  · rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 3) (j := 7) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 3) (j := 6) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 3) (j := 5) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 3) (j := 4) (by omega) (by omega) (by omega))]
    exact writeU8Bv_zero_at _ (base + 3#64)
  · rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 4) (j := 7) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 4) (j := 6) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 4) (j := 5) (by omega) (by omega) (by omega))]
    exact writeU8Bv_zero_at _ (base + 4#64)
  · rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 5) (j := 7) (by omega) (by omega) (by omega))]
    rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 5) (j := 6) (by omega) (by omega) (by omega))]
    exact writeU8Bv_zero_at _ (base + 5#64)
  · rw [writeU8Bv_other _ _ (bv64_add_ne_small base (i := 6) (j := 7) (by omega) (by omega) (by omega))]
    exact writeU8Bv_zero_at _ (base + 6#64)
  · exact writeU8Bv_zero_at _ (base + 7#64)

private theorem writeU64_hi_preserves_lo (m : Mem) (base : BitVec 64) (k : Nat) (hk : k < 8) :
    writeU64 m (base + 8#64) 0#64 (base + BitVec.ofNat 64 k) = m (base + BitVec.ofNat 64 k) := by
  have hassoc : ∀ j : Nat, (base + 8#64) + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (8 + j) := by
    intro j
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold writeU64
  rw [writeU8Bv_other _ _ (by rw [hassoc 7]; exact bv64_add_ne_small base (by omega) (by omega) (by omega))]
  rw [writeU8Bv_other _ _ (by rw [hassoc 6]; exact bv64_add_ne_small base (by omega) (by omega) (by omega))]
  rw [writeU8Bv_other _ _ (by rw [hassoc 5]; exact bv64_add_ne_small base (by omega) (by omega) (by omega))]
  rw [writeU8Bv_other _ _ (by rw [hassoc 4]; exact bv64_add_ne_small base (by omega) (by omega) (by omega))]
  rw [writeU8Bv_other _ _ (by rw [hassoc 3]; exact bv64_add_ne_small base (by omega) (by omega) (by omega))]
  rw [writeU8Bv_other _ _ (by rw [hassoc 2]; exact bv64_add_ne_small base (by omega) (by omega) (by omega))]
  rw [writeU8Bv_other _ _ (by rw [hassoc 1]; exact bv64_add_ne_small base (by omega) (by omega) (by omega))]
  rw [writeU8Bv_other _ _ (by exact bv64_add_ne_small base (i := k) (j := 8) (by omega) (by omega) (by omega))]

private theorem writeU64_pair_wipes_all_16 (m : Mem) (base : BitVec 64) (k : Nat) (hk : k < 16) :
    writeU64 (writeU64 m base 0#64) (base + 8#64) 0#64 (base + BitVec.ofNat 64 k) = 0 := by
  by_cases hlo : k < 8
  · rw [writeU64_hi_preserves_lo _ base k hlo]
    exact writeU64_zero_byte_eq m base k hlo
  · have hEq : base + BitVec.ofNat 64 k = (base + 8#64) + BitVec.ofNat 64 (k - 8) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hEq]
    exact writeU64_zero_byte_eq _ (base + 8#64) (k - 8) (by omega)

/-- **Theorem (`aead_ct_verify_x86_refines_spec`)**:
End-to-end hardware refinement connecting the verbatim 436-byte x86-64 machine code
(`aeadCtVerifyChunks.flatten`) over arbitrary `(stackMem0 : Mem)` and universal `havoc`
directly to constant-time 128-bit tag comparison (`ctWordPairDiff`) and byte-for-byte
16-byte hardware output zero-wipe on ANY tag mismatch! -/
theorem aead_ct_verify_x86_refines_spec
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 136 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat aeadCtVerifyEntryPre init writable) :
    let compLo := readU64 init.mem0 init.rdi
    let compHi := readU64 init.mem0 (init.rdi + 8#64)
    let expLo  := readU64 init.mem0 (init.rdi + 16#64)
    let expHi  := readU64 init.mem0 (init.rdi + 24#64)
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked aeadCtVerifyChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound aeadCtVerifyProg [] init ∧
      post.halted = true ∧
      ((compLo = expLo ∧ compHi = expHi) →
        post.rax = 0#64 ∧ post.mem = init.mem0) ∧
      (¬(compLo = expLo ∧ compHi = expHi) →
        post.rax = (-33#64) ∧
        (∀ k : Nat, k < 16 → post.mem (init.rsi + BitVec.ofNat 64 k) = 0)) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.maxStackUsed ≤ 136 := by
  dsimp only
  intro havoc
  have hsound := aead_ct_verify_sw_pcc_sound init writable stackLimit stackMem0
    halign hstack hdisj hpre havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      _, _, _, _, _, _, _, _, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg aeadCtVerifyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  have hast := aeadCtVerifyProg_eval_exact init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hast
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, hframe, hstk⟩
  · intro heq
    have hdiff0 : ctWordPairDiff (readU64 init.mem0 init.rdi) (readU64 init.mem0 (init.rdi + 8#64))
        (readU64 init.mem0 (init.rdi + 16#64)) (readU64 init.mem0 (init.rdi + 24#64)) = 0#64 :=
      (ctWordPairDiff_eq_zero_iff _ _ _ _).mpr heq
    rw [hdiff0] at hast
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hast
    rw [hast] at hrax hmemEq
    exact ⟨hrax, hmemEq⟩
  · intro hne
    have hdiffNe : ctWordPairDiff (readU64 init.mem0 init.rdi) (readU64 init.mem0 (init.rdi + 8#64))
        (readU64 init.mem0 (init.rdi + 16#64)) (readU64 init.mem0 (init.rdi + 24#64)) ≠ 0#64 :=
      fun h0 => hne ((ctWordPairDiff_eq_zero_iff _ _ _ _).mp h0)
    have hcond : (ctWordPairDiff (readU64 init.mem0 init.rdi) (readU64 init.mem0 (init.rdi + 8#64))
        (readU64 init.mem0 (init.rdi + 16#64)) (readU64 init.mem0 (init.rdi + 24#64)) != 0#64) = true :=
      bne_iff_ne.mpr hdiffNe
    rw [hcond] at hast
    simp only [↓reduceIte] at hast
    rw [hast] at hrax hmemEq
    refine ⟨hrax, fun k hk => ?_⟩
    rw [hmemEq]
    exact writeU64_pair_wipes_all_16 init.mem0 init.rsi k hk

/-- Concrete negative tamper control memory: holds RFC 8439 §2.8.2 Sunscreen tag
(`0x6ae2094f590be11a#64`, `0x910660d0cb2e907e#64`) at `tags[0..16)`, a 1-bit flipped tag
at `tags[16..32)`, and non-zero plaintext bytes (`0x4c`) at `out[0..16)`. -/
def sunscreenTamperMem : Mem :=
  let m0 : Mem := fun _ => 0x4c
  let m1 := writeU64 m0 aeadVecTagsAddr 0x6ae2094f590be11a#64
  let m2 := writeU64 m1 (aeadVecTagsAddr + 8#64) 0x910660d0cb2e907e#64
  let m3 := writeU64 m2 (aeadVecTagsAddr + 16#64) (0x6ae2094f590be11a#64 ^^^ 1#64)
  writeU64 m3 (aeadVecTagsAddr + 24#64) 0x910660d0cb2e907e#64

/-- **Theorem (`aead_ct_verify_x86_sunscreen_tamper_control`)**:
Concrete x86-64 negative tamper control: running the verbatim 436-byte x86-64 binary on
the RFC 8439 §2.8.2 Sunscreen tag with 1 bit flipped halts with `post.rax = (-33#64)` and
wipes ALL 16 plaintext bytes at `out[0..16)` to `0` under arbitrary `(stackMem0 : Mem)` and
universal `havoc`! -/
theorem aead_ct_verify_x86_sunscreen_tamper_control (stackMem0 : Mem)
    (havoc : Nat → CallerSavedHavoc) :
    let init := mkAeadVecInit sunscreenTamperMem
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked aeadCtVerifyChunks.flatten [] havoc steps
        (initCallLinkState init aeadVecRanges 256 stackMem0) post ∧
      post.halted = true ∧
      post.rax = (-33#64) ∧
      (∀ k : Nat, k < 16 → post.mem (aeadVecOutAddr + BitVec.ofNat 64 k) = 0) := by
  dsimp only
  have h := aead_ct_verify_x86_refines_spec (mkAeadVecInit sunscreenTamperMem) aeadVecRanges 256
    stackMem0 (by decide) (by decide)
    (aeadVec_stackDisjoint sunscreenTamperMem) (aeadVec_entryPreSat sunscreenTamperMem) havoc
  rcases h with ⟨steps, post, hexec, _, hhalt, _, hrej, _, _⟩
  have hne : ¬(readU64 sunscreenTamperMem aeadVecTagsAddr =
      readU64 sunscreenTamperMem (aeadVecTagsAddr + 16#64) ∧
      readU64 sunscreenTamperMem (aeadVecTagsAddr + 8#64) =
      readU64 sunscreenTamperMem (aeadVecTagsAddr + 24#64)) := by
    decide
  rcases hrej hne with ⟨hrax, hwipe⟩
  exact ⟨steps, post, hexec, hhalt, hrax, hwipe⟩

end NobleChaCha20Poly1305E2E
