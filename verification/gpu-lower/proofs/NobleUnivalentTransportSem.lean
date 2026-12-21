/-
  NobleUnivalentTransportSem.lean — Idea #1: Univalent Proof Transport for
  Representation-Changing Recursive Self-Improvement (RSI).

  Pure standard Lean 4.35 module:
  - ZERO HoTT / Cubical / univalence axioms
  - `#print axioms` on EVERY exported theorem ⊆ ["propext", "Classical.choice", "Quot.sound"]
  - ZERO `sorry`, ZERO `admit`, ZERO `bv_decide`, ZERO `native_decide`, ZERO `partial`

  Provides:
  1. Constructive representation equivalences `RepEquiv α β` (isomorphisms with
     witnessed `left_inv` and `right_inv`) closed under `refl`, `symm`, `trans`, `prod`.
  2. Univalent-style transport combinators (`transportOp`, `transportPred`,
     `transportRel`, `transportBinary`) and soundness/commutation/refinement/frame
     preservation theorems connected directly to `NobleBaseDefs.memFramePreserved`.
  3. Concrete proved representation-changing RSI equivalences:
     - `aosSoaPairEquiv` (AoS ↔ SoA 2-lane vector layout + exact 2-lane dot product transport)
     - `packedU64PairU32Equiv` (`BitVec 32 × BitVec 32 ≃ BitVec 64` register-word packing)
     - `xorMaskRepEquiv` (constant-time XOR-masked lane representation)
     - `u16ByteLeEquiv` & `wordByteLeEquiv` (LE word ↔ byte tuples connected to
       `NobleBaseDefs.readU16` / `NobleBaseDefs.readU64`)
  4. Fail-closed negative control `neg_lossy_trunc64_to_32_no_equiv` proving that
     lossy 64→32 truncation admits NO `RepEquiv`.
-/

import NobleBaseDefs

namespace NobleUnivalentTransportSem

open NobleBaseDefs

/-! ============================================================================
    SECTION 1: Constructive Representation Equivalences (`RepEquiv`)
    ============================================================================ -/

/-- Witnessed two-sided representation equivalence `α ≃ β` without any univalence axiom. -/
structure RepEquiv (α β : Type) where
  toFun     : α → β
  invFun    : β → α
  left_inv  : ∀ a : α, invFun (toFun a) = a
  right_inv : ∀ b : β, toFun (invFun b) = b

/-- Identity representation equivalence on `α`. -/
def RepEquiv.refl (α : Type) : RepEquiv α α where
  toFun     := fun a => a
  invFun    := fun a => a
  left_inv  := fun _ => rfl
  right_inv := fun _ => rfl

/-- Symmetric inverse of a representation equivalence `α ≃ β`. -/
def RepEquiv.symm {α β : Type} (e : RepEquiv α β) : RepEquiv β α where
  toFun     := e.invFun
  invFun    := e.toFun
  left_inv  := e.right_inv
  right_inv := e.left_inv

/-- Transitive composition of representation equivalences `α ≃ β` and `β ≃ γ`. -/
def RepEquiv.trans {α β γ : Type} (e₁ : RepEquiv α β) (e₂ : RepEquiv β γ) : RepEquiv α γ where
  toFun     := fun a => e₂.toFun (e₁.toFun a)
  invFun    := fun c => e₁.invFun (e₂.invFun c)
  left_inv  := fun a => by
    rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun c => by
    rw [e₁.right_inv, e₂.right_inv]

/-- Product functor on representation equivalences `(α₁ × α₂) ≃ (β₁ × β₂)`. -/
def RepEquiv.prod {α₁ β₁ α₂ β₂ : Type}
    (e₁ : RepEquiv α₁ β₁) (e₂ : RepEquiv α₂ β₂) : RepEquiv (α₁ × α₂) (β₁ × β₂) where
  toFun     := fun p => (e₁.toFun p.1, e₂.toFun p.2)
  invFun    := fun q => (e₁.invFun q.1, e₂.invFun q.2)
  left_inv  := fun p => by
    cases p with
    | mk a₁ a₂ =>
      simp only [e₁.left_inv, e₂.left_inv]
  right_inv := fun q => by
    cases q with
    | mk b₁ b₂ =>
      simp only [e₁.right_inv, e₂.right_inv]

theorem repEquiv_toFun_injective {α β : Type} (e : RepEquiv α β)
    {a₁ a₂ : α} (h : e.toFun a₁ = e.toFun a₂) : a₁ = a₂ := by
  have h1 := congrArg e.invFun h
  rw [e.left_inv, e.left_inv] at h1
  exact h1

theorem repEquiv_invFun_injective {α β : Type} (e : RepEquiv α β)
    {b₁ b₂ : β} (h : e.invFun b₁ = e.invFun b₂) : b₁ = b₂ := by
  have h1 := congrArg e.toFun h
  rw [e.right_inv, e.right_inv] at h1
  exact h1

theorem repEquiv_symm_symm {α β : Type} (e : RepEquiv α β) :
    e.symm.symm = e := by
  cases e
  rfl

/-! ============================================================================
    SECTION 2: Univalent Transport Combinators & Soundness Theorems
    ============================================================================ -/

/-- Transport a unary endomorphism `f : α → α` along `e : RepEquiv α β`. -/
def transportOp {α β : Type} (e : RepEquiv α β) (f : α → α) : β → β :=
  fun b => e.toFun (f (e.invFun b))

/-- Transport a unary predicate `P : α → Prop` along `e : RepEquiv α β`. -/
def transportPred {α β : Type} (e : RepEquiv α β) (P : α → Prop) : β → Prop :=
  fun b => P (e.invFun b)

/-- Transport a binary relation `R : α → α → Prop` along `e : RepEquiv α β`. -/
def transportRel {α β : Type} (e : RepEquiv α β) (R : α → α → Prop) : β → β → Prop :=
  fun b₁ b₂ => R (e.invFun b₁) (e.invFun b₂)

/-- Transport a binary operator `f : α → α → α` along `e : RepEquiv α β`. -/
def transportBinary {α β : Type} (e : RepEquiv α β) (f : α → α → α) : β → β → β :=
  fun b₁ b₂ => e.toFun (f (e.invFun b₁) (e.invFun b₂))

/-- General pre/post specification transport soundness: any Hoare-style relational spec
    proved on representation `α` transfers automatically to the transported operator on `β`. -/
theorem transportSpec_sound {α β : Type} (e : RepEquiv α β)
    (specA : α → α) (Pre : α → Prop) (Post : α → α → Prop)
    (hSpec : ∀ a, Pre a → Post a (specA a)) :
    ∀ b, transportPred e Pre b → transportRel e Post b (transportOp e specA b) := by
  intro b hPre
  unfold transportRel transportOp
  rw [e.left_inv]
  exact hSpec (e.invFun b) hPre

/-- Commutation diagram: `transportOp e f ∘ e.toFun = e.toFun ∘ f`. -/
theorem transportOp_commutes {α β : Type} (e : RepEquiv α β) (f : α → α) (a : α) :
    transportOp e f (e.toFun a) = e.toFun (f a) := by
  unfold transportOp
  rw [e.left_inv]

/-- Binary commutation diagram: `transportBinary e f (e.toFun a₁) (e.toFun a₂) = e.toFun (f a₁ a₂)`. -/
theorem transportBinary_commutes {α β : Type} (e : RepEquiv α β) (f : α → α → α) (a₁ a₂ : α) :
    transportBinary e f (e.toFun a₁) (e.toFun a₂) = e.toFun (f a₁ a₂) := by
  unfold transportBinary
  rw [e.left_inv, e.left_inv]

/-- Functoriality of transport under transitive composition `e₁.trans e₂`. -/
theorem transportOp_trans {α β γ : Type}
    (e₁ : RepEquiv α β) (e₂ : RepEquiv β γ) (f : α → α) (c : γ) :
    transportOp (RepEquiv.trans e₁ e₂) f c = transportOp e₂ (transportOp e₁ f) c := by
  rfl

/-- Transporting forward by `e` and back by `e.symm` recovers `f` identically. -/
theorem transportOp_symm_inv {α β : Type} (e : RepEquiv α β) (f : α → α) (a : α) :
    transportOp e.symm (transportOp e f) a = f a := by
  unfold transportOp RepEquiv.symm
  dsimp only
  rw [e.left_inv, e.left_inv]

/-- Invariant preservation under representation transport. -/
theorem transport_invariant_preserved {α β : Type} (e : RepEquiv α β)
    (f : α → α) (Inv : α → Prop)
    (hInv : ∀ a, Inv a → Inv (f a)) :
    ∀ b, transportPred e Inv b → transportPred e Inv (transportOp e f b) := by
  intro b hb
  unfold transportPred transportOp
  rw [e.left_inv]
  exact hInv (e.invFun b) hb

/-- End-to-end refinement soundness: if `implB` refines `transportOp e specA` on `β`,
    conjugating `implB` back through `e` yields exact pointwise equality with `specA`. -/
theorem transport_refinement_sound {α β : Type} (e : RepEquiv α β)
    (specA : α → α) (implB : β → β)
    (hRef : ∀ b, implB b = transportOp e specA b) :
    ∀ a, e.invFun (implB (e.toFun a)) = specA a := by
  intro a
  rw [hRef (e.toFun a), transportOp_commutes, e.left_inv]

/-- Caller-memory frame preservation (`NobleBaseDefs.memFramePreserved`) is invariant
    under transporting the register/auxiliary state `α ≃ β` paired with byte-addressed `Mem`. -/
theorem transport_memFrame_preserved {α β : Type} (e : RepEquiv α β)
    (opA : α × Mem → α × Mem)
    (implB : β × Mem → β × Mem)
    (writableRanges : List MemRange)
    (hFrameA : ∀ a m, memFramePreserved m (opA (a, m)).2 writableRanges)
    (hRef : ∀ b m, implB (b, m) = transportOp (RepEquiv.prod e (RepEquiv.refl Mem)) opA (b, m)) :
    ∀ b m, memFramePreserved m (implB (b, m)).2 writableRanges := by
  intro b m addr hOutside
  rw [hRef b m]
  exact hFrameA (e.invFun b) m addr hOutside

/-- Stronger in-place memory layout transport: if a memory equivalence `eMem : RepEquiv Mem Mem`
    acts as the identity outside `writableRanges` in both directions, then transporting any
    frame-preserving memory transformer `opA` across `eMem` preserves `memFramePreserved`. -/
theorem transport_memFrame_preserved_localMem
    (eMem : RepEquiv Mem Mem)
    (opA : Mem → Mem)
    (writableRanges : List MemRange)
    (hLocalTo : ∀ m addr, (∀ r ∈ writableRanges, ¬ inRange addr r) → eMem.toFun m addr = m addr)
    (hLocalInv : ∀ m addr, (∀ r ∈ writableRanges, ¬ inRange addr r) → eMem.invFun m addr = m addr)
    (hFrameA : ∀ m, memFramePreserved m (opA m) writableRanges) :
    ∀ m, memFramePreserved m (transportOp eMem opA m) writableRanges := by
  intro m addr hOutside
  unfold transportOp
  rw [hLocalTo (opA (eMem.invFun m)) addr hOutside]
  rw [hFrameA (eMem.invFun m) addr hOutside]
  exact hLocalInv m addr hOutside

/-! ============================================================================
    SECTION 3: Concrete Proved Representation-Changing RSI Equivalences
    ============================================================================ -/

/-! ### 3.1 AoS ↔ SoA 2-Lane 64-Bit Vector Layout Equivalence -/

/-- Pair of 64-bit lanes. -/
abbrev LanePair64 := BitVec 64 × BitVec 64

/-- Array-of-Structures layout for two 2D points: `((x0, y0), (x1, y1))`. -/
abbrev AoSPair2 := LanePair64 × LanePair64

/-- Structure-of-Arrays layout for two 2D points: `((x0, x1), (y0, y1))`. -/
abbrev SoAPair2 := LanePair64 × LanePair64

/-- Constructive equivalence `((x0, y0), (x1, y1)) ↔ ((x0, x1), (y0, y1))`. -/
def aosSoaPairEquiv : RepEquiv AoSPair2 SoAPair2 where
  toFun     := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun    := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv  := fun p => by
    cases p with
    | mk p0 p1 =>
      cases p0
      cases p1
      rfl
  right_inv := fun q => by
    cases q with
    | mk xs ys =>
      cases xs
      cases ys
      rfl

theorem aosSoa_involution (p : AoSPair2) :
    aosSoaPairEquiv.toFun (aosSoaPairEquiv.toFun p) = p := by
  cases p with
  | mk p0 p1 =>
    cases p0
    cases p1
    rfl

/-- 2-lane dot product in AoS layout `((x0, y0), (x1, y1)) ↦ x0 * y0 + x1 * y1`. -/
def dot2AoS (p : AoSPair2) : BitVec 64 :=
  p.1.1 * p.1.2 + p.2.1 * p.2.2

/-- 2-lane dot product in SoA layout `((x0, x1), (y0, y1)) ↦ x0 * y0 + x1 * y1`. -/
def dot2SoA (q : SoAPair2) : BitVec 64 :=
  q.1.1 * q.2.1 + q.1.2 * q.2.2

/-- Exact 2-lane dot-product preservation across AoS ↔ SoA representation transport. -/
theorem aosSoa_dot2_transport_exact (p : AoSPair2) :
    dot2SoA (aosSoaPairEquiv.toFun p) = dot2AoS p := by
  cases p with
  | mk p0 p1 =>
    cases p0
    cases p1
    rfl

/-- Dual form: evaluating `dot2SoA` on any SoA value equals `dot2AoS` on its AoS inverse. -/
theorem aosSoa_dot2_inv_exact (q : SoAPair2) :
    dot2SoA q = dot2AoS (aosSoaPairEquiv.invFun q) := by
  cases q with
  | mk xs ys =>
    cases xs
    cases ys
    rfl

/-! ### 3.2 Register-Word Packing Equivalence: `BitVec 32 × BitVec 32 ≃ BitVec 64` -/

/-- Pack `(lo, hi) : BitVec 32 × BitVec 32` into a single 64-bit machine register word. -/
def packU32Pair (p : BitVec 32 × BitVec 32) : BitVec 64 :=
  BitVec.zeroExtend 64 p.1 ||| (BitVec.zeroExtend 64 p.2 <<< (32 : Nat))

/-- Unpack a 64-bit machine register word into `(lo, hi) : BitVec 32 × BitVec 32`. -/
def unpackU32Pair (w : BitVec 64) : BitVec 32 × BitVec 32 :=
  (BitVec.truncate 32 w, BitVec.truncate 32 (w >>> (32 : Nat)))

private theorem packU32Pair_left_inv_fst (lo hi : BitVec 32) :
    BitVec.truncate 32 (packU32Pair (lo, hi)) = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  simp [packU32Pair, hi_lt]

private theorem packU32Pair_left_inv_snd (lo hi : BitVec 32) :
    BitVec.truncate 32 (packU32Pair (lo, hi) >>> (32 : Nat)) = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  have hnot32 : ¬ (32 + i < 32) := by omega
  have hlt64 : 32 + i < 64 := by omega
  have hge32 : 32 ≤ 32 + i := by omega
  have hsub : 32 + i - 32 = i := by omega
  simp [packU32Pair, hi_lt, hnot32, hlt64, hge32, hsub]

private theorem packU32Pair_right_inv (w : BitVec 64) :
    packU32Pair (unpackU32Pair w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  by_cases h : i < 32
  · simp [packU32Pair, unpackU32Pair, h, hi_lt]
  · have hlt64 : i - 32 < 64 := by omega
    simp [packU32Pair, unpackU32Pair, h, hi_lt, hlt64,
      show 32 ≤ i by omega, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

/-- Proved equivalence packing two 32-bit lanes into one 64-bit register word (zero `bv_decide`). -/
def packedU64PairU32Equiv : RepEquiv (BitVec 32 × BitVec 32) (BitVec 64) where
  toFun     := packU32Pair
  invFun    := unpackU32Pair
  left_inv  := fun p => by
    cases p with
    | mk lo hi =>
      unfold unpackU32Pair
      exact Prod.ext (packU32Pair_left_inv_fst lo hi) (packU32Pair_left_inv_snd lo hi)
  right_inv := packU32Pair_right_inv

/-- Lane-wise XOR on `BitVec 32 × BitVec 32` transports to a single 64-bit `^^^` instruction. -/
theorem packedU64_xor_transport_exact (w₁ w₂ : BitVec 64) :
    transportBinary packedU64PairU32Equiv
      (fun a b => (a.1 ^^^ b.1, a.2 ^^^ b.2)) w₁ w₂ = w₁ ^^^ w₂ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  by_cases h : i < 32
  · simp [transportBinary, packedU64PairU32Equiv, packU32Pair, unpackU32Pair, h, hi_lt]
  · have hlt64 : i - 32 < 64 := by omega
    simp [transportBinary, packedU64PairU32Equiv, packU32Pair, unpackU32Pair,
      h, hi_lt, hlt64, show 32 ≤ i by omega, show i - 32 < 32 by omega,
      show 32 + (i - 32) = i by omega]

/-! ### 3.3 Constant-Time XOR-Masked Lane Representation Equivalence -/

private theorem bv64_xor_cancel_right (x mask : BitVec 64) :
    (x ^^^ mask) ^^^ mask = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases mask.getLsbD i <;> rfl

/-- Constant-time blinded/masked 64-bit lane equivalence `x ↦ x ^^^ mask`. -/
def xorMaskRepEquiv (mask : BitVec 64) : RepEquiv (BitVec 64) (BitVec 64) where
  toFun     := fun x => x ^^^ mask
  invFun    := fun y => y ^^^ mask
  left_inv  := fun x => bv64_xor_cancel_right x mask
  right_inv := fun y => bv64_xor_cancel_right y mask

theorem xorMask_involution (mask x : BitVec 64) :
    (xorMaskRepEquiv mask).toFun ((xorMaskRepEquiv mask).toFun x) = x :=
  bv64_xor_cancel_right x mask

/-- Exact transported binary XOR law on masked lanes:
    `transportBinary (xorMaskRepEquiv mask) (· ^^^ ·) a b = (a ^^^ b) ^^^ mask`. -/
theorem xorMask_xor_transport_exact (mask a b : BitVec 64) :
    transportBinary (xorMaskRepEquiv mask) (fun x y => x ^^^ y) a b = (a ^^^ b) ^^^ mask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  unfold transportBinary xorMaskRepEquiv
  dsimp only
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases mask.getLsbD i <;> rfl

/-- Unary XOR with a public constant `c` commutes directly across `xorMaskRepEquiv mask`. -/
theorem xorMask_xorConst_transport_exact (mask c b : BitVec 64) :
    transportOp (xorMaskRepEquiv mask) (fun x => x ^^^ c) b = b ^^^ c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  unfold transportOp xorMaskRepEquiv
  dsimp only
  simp only [BitVec.getLsbD_xor]
  cases b.getLsbD i <;> cases c.getLsbD i <;> cases mask.getLsbD i <;> rfl

/-! ### 3.4 Little-Endian Byte-Tuple Equivalences Connected to `NobleBaseDefs.readU16` / `readU64` -/

/-- Unpack a 16-bit word into little-endian bytes `(b0, b1)`. -/
def u16ToLeBytes (v : BitVec 16) : UInt8 × UInt8 :=
  (UInt8.ofBitVec (BitVec.extractLsb' 0 8 v),
   UInt8.ofBitVec (BitVec.extractLsb' 8 8 v))

/-- Reassemble a little-endian 16-bit word from `(b0, b1)` matching `NobleBaseDefs.readU16`. -/
def u16OfLeBytes (p : UInt8 × UInt8) : BitVec 16 :=
  BitVec.zeroExtend 16 p.1.toBitVec ||| (BitVec.zeroExtend 16 p.2.toBitVec <<< 8#16)

private theorem u16Le_left_inv (v : BitVec 16) :
    u16OfLeBytes (u16ToLeBytes v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  by_cases h : i < 8
  · simp [u16OfLeBytes, u16ToLeBytes, h, hi_lt]
  · simp [u16OfLeBytes, u16ToLeBytes, h, hi_lt, show 8 ≤ i by omega,
      show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]

private theorem u16Le_right_inv_fst (b0 b1 : UInt8) :
    UInt8.ofBitVec (BitVec.extractLsb' 0 8 (u16OfLeBytes (b0, b1))) = b0 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  simp [u16OfLeBytes, hi_lt, show i < 16 by omega]

private theorem u16Le_right_inv_snd (b0 b1 : UInt8) :
    UInt8.ofBitVec (BitVec.extractLsb' 8 8 (u16OfLeBytes (b0, b1))) = b1 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  simp [u16OfLeBytes, hi_lt, show 8 + i < 16 by omega, show ¬ (8 + i < 8) by omega,
    show 8 ≤ 8 + i by omega, show 8 + i - 8 = i by omega]

/-- Proved little-endian byte-tuple equivalence `BitVec 16 ≃ UInt8 × UInt8`. -/
def u16ByteLeEquiv : RepEquiv (BitVec 16) (UInt8 × UInt8) where
  toFun     := u16ToLeBytes
  invFun    := u16OfLeBytes
  left_inv  := u16Le_left_inv
  right_inv := fun p => by
    cases p with
    | mk b0 b1 =>
      unfold u16ToLeBytes
      exact Prod.ext (u16Le_right_inv_fst b0 b1) (u16Le_right_inv_snd b0 b1)

/-- Direct semantic bridge to `NobleBaseDefs.readU16`: decoding memory bytes `(m addr, m (addr+1))`
    via `u16ByteLeEquiv.invFun` is definitionally equal to `NobleBaseDefs.readU16 m addr`. -/
theorem u16ByteLeEquiv_readU16_exact (m : Mem) (addr : BitVec 64) :
    u16ByteLeEquiv.invFun (m addr, m (addr + 1#64)) = readU16 m addr :=
  rfl

/-- Exact round-trip between `NobleBaseDefs.writeU16`, `NobleBaseDefs.readU16`, and `u16ByteLeEquiv`. -/
theorem u16ByteLeEquiv_writeU16_readU16 (m : Mem) (addr : BitVec 64) (v : BitVec 16) :
    readU16 (writeU16 m addr v) addr = v := by
  have hne : addr ≠ addr + 1#64 := by
    intro hEq
    have h := congrArg BitVec.toNat hEq
    simp [BitVec.toNat_add] at h
    omega
  have hbeq : (addr == addr + 1#64) = false := beq_false_of_ne hne
  have hEqBytes :
      (writeU16 m addr v addr, writeU16 m addr v (addr + 1#64)) = u16ByteLeEquiv.toFun v := by
    unfold writeU16 writeU8Bv writeU8 u16ByteLeEquiv u16ToLeBytes
    dsimp only
    simp [hbeq]
  rw [← u16ByteLeEquiv_readU16_exact, hEqBytes, u16ByteLeEquiv.left_inv]

/-- 8-byte little-endian tuple alias for 64-bit machine words. -/
abbrev Bytes8 := UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8

/-- Unpack a 64-bit word into 8 little-endian bytes. -/
def word64ToLeBytes (v : BitVec 64) : Bytes8 :=
  (UInt8.ofBitVec (BitVec.extractLsb' 0 8 v),
   UInt8.ofBitVec (BitVec.extractLsb' 8 8 v),
   UInt8.ofBitVec (BitVec.extractLsb' 16 8 v),
   UInt8.ofBitVec (BitVec.extractLsb' 24 8 v),
   UInt8.ofBitVec (BitVec.extractLsb' 32 8 v),
   UInt8.ofBitVec (BitVec.extractLsb' 40 8 v),
   UInt8.ofBitVec (BitVec.extractLsb' 48 8 v),
   UInt8.ofBitVec (BitVec.extractLsb' 56 8 v))

/-- Reassemble a 64-bit word from 8 little-endian bytes matching `NobleBaseDefs.readU64`. -/
def word64OfLeBytes (bs : Bytes8) : BitVec 64 :=
  let (b0, b1, b2, b3, b4, b5, b6, b7) := bs
  BitVec.zeroExtend 64 b0.toBitVec |||
  (BitVec.zeroExtend 64 b1.toBitVec <<< 8#64) |||
  (BitVec.zeroExtend 64 b2.toBitVec <<< 16#64) |||
  (BitVec.zeroExtend 64 b3.toBitVec <<< 24#64) |||
  (BitVec.zeroExtend 64 b4.toBitVec <<< 32#64) |||
  (BitVec.zeroExtend 64 b5.toBitVec <<< 40#64) |||
  (BitVec.zeroExtend 64 b6.toBitVec <<< 48#64) |||
  (BitVec.zeroExtend 64 b7.toBitVec <<< 56#64)

private theorem bv8_getLsbD_ge (x : BitVec 8) (j : Nat) (hj : 8 ≤ j) :
    x.getLsbD j = false := by
  have hlt : x.toNat < 2 ^ j :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hj)
  simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

private theorem bv64_byte_lane_bit (b : UInt8) (sh i : Nat) (hhi : i < 64) (hsh : sh < 64) :
    (BitVec.zeroExtend 64 b.toBitVec <<< BitVec.ofNat 64 sh).getLsbD i =
      (decide (sh ≤ i ∧ i - sh < 8) && b.toBitVec.getLsbD (i - sh)) := by
  have hmod : sh % 2 ^ 64 = sh := Nat.mod_eq_of_lt (by omega)
  by_cases h1 : sh ≤ i
  · by_cases h2 : i - sh < 8
    · simp [hhi, hmod, h1, h2]
    · simp [hhi, hmod, h1, h2, bv8_getLsbD_ge b.toBitVec (i - sh) (by omega)]
  · simp [hhi, hmod, h1]

private theorem bv64_byte0_bit (b : UInt8) (i : Nat) (hhi : i < 64) :
    (BitVec.zeroExtend 64 b.toBitVec).getLsbD i = (decide (i < 8) && b.toBitVec.getLsbD i) := by
  by_cases h : i < 8
  · simp [hhi, h]
  · simp [hhi, h, bv8_getLsbD_ge b.toBitVec i (by omega)]

private theorem word64OfLeBytes_getLsbD (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (i : Nat) (hi : i < 64) :
    (word64OfLeBytes (b0, b1, b2, b3, b4, b5, b6, b7)).getLsbD i =
      if i < 8 then b0.toBitVec.getLsbD i
      else if i < 16 then b1.toBitVec.getLsbD (i - 8)
      else if i < 24 then b2.toBitVec.getLsbD (i - 16)
      else if i < 32 then b3.toBitVec.getLsbD (i - 24)
      else if i < 40 then b4.toBitVec.getLsbD (i - 32)
      else if i < 48 then b5.toBitVec.getLsbD (i - 40)
      else if i < 56 then b6.toBitVec.getLsbD (i - 48)
      else b7.toBitVec.getLsbD (i - 56) := by
  unfold word64OfLeBytes
  dsimp only
  simp only [BitVec.getLsbD_or]
  rw [bv64_byte0_bit b0 i hi,
      bv64_byte_lane_bit b1 8 i hi (by omega),
      bv64_byte_lane_bit b2 16 i hi (by omega),
      bv64_byte_lane_bit b3 24 i hi (by omega),
      bv64_byte_lane_bit b4 32 i hi (by omega),
      bv64_byte_lane_bit b5 40 i hi (by omega),
      bv64_byte_lane_bit b6 48 i hi (by omega),
      bv64_byte_lane_bit b7 56 i hi (by omega)]
  by_cases h0 : i < 8
  · simp [h0, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
      show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
      show ¬ (56 ≤ i) by omega]
  · by_cases h1 : i < 16
    · simp [h0, h1, show 8 ≤ i ∧ i - 8 < 8 by omega, show ¬ (16 ≤ i) by omega,
        show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega,
        show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
    · by_cases h2 : i < 24
      · simp [h0, h1, h2, show ¬ (i - 8 < 8) by omega, show 16 ≤ i ∧ i - 16 < 8 by omega,
          show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega,
          show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
      · by_cases h3 : i < 32
        · simp [h0, h1, h2, h3, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
            show 24 ≤ i ∧ i - 24 < 8 by omega, show ¬ (32 ≤ i) by omega,
            show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
        · by_cases h4 : i < 40
          · simp [h0, h1, h2, h3, h4, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show ¬ (i - 24 < 8) by omega, show 32 ≤ i ∧ i - 32 < 8 by omega,
              show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
          · by_cases h5 : i < 48
            · simp [h0, h1, h2, h3, h4, h5, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
                show ¬ (i - 24 < 8) by omega, show ¬ (i - 32 < 8) by omega,
                show 40 ≤ i ∧ i - 40 < 8 by omega, show ¬ (48 ≤ i) by omega,
                show ¬ (56 ≤ i) by omega]
            · by_cases h6 : i < 56
              · simp [h0, h1, h2, h3, h4, h5, h6, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show 48 ≤ i ∧ i - 48 < 8 by omega, show ¬ (56 ≤ i) by omega]
              · simp [h0, h1, h2, h3, h4, h5, h6, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show ¬ (i - 48 < 8) by omega, show 56 ≤ i ∧ i - 56 < 8 by omega]

private theorem word64Le_left_inv (v : BitVec 64) :
    word64OfLeBytes (word64ToLeBytes v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  unfold word64ToLeBytes
  rw [word64OfLeBytes_getLsbD _ _ _ _ _ _ _ _ i hi_lt]
  split
  · simp [show i < 8 by omega]
  · split
    · simp [show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · split
      · simp [show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
      · split
        · simp [show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
        · split
          · simp [show i - 32 < 8 by omega, show 32 + (i - 32) = i by omega]
          · split
            · simp [show i - 40 < 8 by omega, show 40 + (i - 40) = i by omega]
            · split
              · simp [show i - 48 < 8 by omega, show 48 + (i - 48) = i by omega]
              · simp [show i - 56 < 8 by omega, show 56 + (i - 56) = i by omega]

private theorem word64Le_extract_lane (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (k : Nat) (hk : k < 8) :
    UInt8.ofBitVec (BitVec.extractLsb' (8 * k) 8 (word64OfLeBytes (b0, b1, b2, b3, b4, b5, b6, b7))) =
      match k with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  simp only [BitVec.getLsbD_extractLsb', hi_lt, decide_true, Bool.true_and]
  rw [word64OfLeBytes_getLsbD _ _ _ _ _ _ _ _ (8 * k + i) (by omega)]
  match k with
  | 0 => simp [show i < 8 by omega]
  | 1 => simp [show ¬ (8 + i < 8) by omega, show 8 + i < 16 by omega]
  | 2 => simp [show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega]
  | 3 => simp [show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega, show 24 + i < 32 by omega]
  | 4 => simp [show ¬ (32 + i < 8) by omega, show ¬ (32 + i < 16) by omega, show ¬ (32 + i < 24) by omega, show ¬ (32 + i < 32) by omega, show 32 + i < 40 by omega]
  | 5 => simp [show ¬ (40 + i < 8) by omega, show ¬ (40 + i < 16) by omega, show ¬ (40 + i < 24) by omega, show ¬ (40 + i < 32) by omega, show ¬ (40 + i < 40) by omega, show 40 + i < 48 by omega]
  | 6 => simp [show ¬ (48 + i < 8) by omega, show ¬ (48 + i < 16) by omega, show ¬ (48 + i < 24) by omega, show ¬ (48 + i < 32) by omega, show ¬ (48 + i < 40) by omega, show ¬ (48 + i < 48) by omega, show 48 + i < 56 by omega]
  | 7 => simp [show ¬ (56 + i < 8) by omega, show ¬ (56 + i < 16) by omega, show ¬ (56 + i < 24) by omega, show ¬ (56 + i < 32) by omega, show ¬ (56 + i < 40) by omega, show ¬ (56 + i < 48) by omega, show ¬ (56 + i < 56) by omega]
  | k + 8 => omega

/-- Proved 64-bit little-endian byte-tuple equivalence `BitVec 64 ≃ Bytes8`. -/
def wordByteLeEquiv : RepEquiv (BitVec 64) Bytes8 where
  toFun     := word64ToLeBytes
  invFun    := word64OfLeBytes
  left_inv  := word64Le_left_inv
  right_inv := fun bs => by
    rcases bs with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    unfold word64ToLeBytes
    have h0 := word64Le_extract_lane b0 b1 b2 b3 b4 b5 b6 b7 0 (by omega)
    have h1 := word64Le_extract_lane b0 b1 b2 b3 b4 b5 b6 b7 1 (by omega)
    have h2 := word64Le_extract_lane b0 b1 b2 b3 b4 b5 b6 b7 2 (by omega)
    have h3 := word64Le_extract_lane b0 b1 b2 b3 b4 b5 b6 b7 3 (by omega)
    have h4 := word64Le_extract_lane b0 b1 b2 b3 b4 b5 b6 b7 4 (by omega)
    have h5 := word64Le_extract_lane b0 b1 b2 b3 b4 b5 b6 b7 5 (by omega)
    have h6 := word64Le_extract_lane b0 b1 b2 b3 b4 b5 b6 b7 6 (by omega)
    have h7 := word64Le_extract_lane b0 b1 b2 b3 b4 b5 b6 b7 7 (by omega)
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rfl

/-- Direct semantic bridge to `NobleBaseDefs.readU64`. -/
theorem wordByteLeEquiv_readU64_exact (m : Mem) (addr : BitVec 64) :
    wordByteLeEquiv.invFun
      (m addr, m (addr + 1#64), m (addr + 2#64), m (addr + 3#64),
       m (addr + 4#64), m (addr + 5#64), m (addr + 6#64), m (addr + 7#64)) =
      readU64 m addr :=
  rfl

/-! ============================================================================
    SECTION 4: Fail-Closed Negative Control (Lossy Representation Rejected)
    ============================================================================ -/

/-- Fail-closed negative control: lossy 64→32 truncation admits NO `RepEquiv`,
    because distinct 64-bit words `0#64` and `1#64 <<< 32` collide under `BitVec.truncate 32`. -/
theorem neg_lossy_trunc64_to_32_no_equiv :
    ¬ ∃ e : RepEquiv (BitVec 64) (BitVec 32), e.toFun = BitVec.truncate 32 := by
  rintro ⟨e, hEq⟩
  have hCollide : e.toFun 0#64 = e.toFun (1#64 <<< (32 : Nat)) := by
    rw [hEq]
    decide
  have hSame : (0#64 : BitVec 64) = (1#64 <<< (32 : Nat)) :=
    repEquiv_toFun_injective e hCollide
  exact absurd hSame (by decide)

end NobleUnivalentTransportSem
