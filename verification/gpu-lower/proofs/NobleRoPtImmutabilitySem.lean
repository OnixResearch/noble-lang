/-
  NobleRoPtImmutabilitySem.lean
  =============================
  Track 4 (`[P1-7]`): Formal Immutability of Read-Only Page-Table Frames Under
  Arbitrary Ring-0 Memory Stores (`audit_static_pvh_boot_image_strict_ro_pt` in
  `crates/noble-pcc-core/src/pvh_pt_audit.rs`).

  Imports `NoblePtBootInitBridge` strictly read-only (zero modification to any pinned
  file) and builds a byte-addressed physical RAM model (`PhysMem := UInt64 → UInt8`)
  with hardware 4-level x86-64 page walks (`walk4Level`), visited PT frame reachability,
  and permitted Ring-0 store sequences.

  Core Deliverables:
  1. Strict RO-PT audit invariant (`StrictRoPtAuditInv pm cr3 guardVa`):
     - 4 KiB alignment of all visited `PML4`/`PDPT`/`PD`/`PT` frames + 2 MiB alignment
       of huge leaves,
     - zero recursive / self-referential PT entries (`NoRecursivePtEntries`),
     - zero writable leaves overlapping ANY visited `PML4`/`PDPT`/`PD`/`PT` physical frame,
     - strict W^X across all mapped virtual addresses, and unmapped `P = 0` stack guard page.
  2. Main Theorem **`ro_pt_frames_immutable_under_ring0_writes`**:
     under `StrictRoPtAuditInv pm0 cr3 guardVa`, ANY sequence of Ring-0 memory stores
     permitted by the active page tables:
     - leaves every byte of every visited PT frame byte-for-byte unchanged,
     - leaves every active PTE and hardware translation identical for ALL virtual addresses
       (`translate pm1 cr3 va = translate pm0 cr3 va`), and
     - preserves `StrictRoPtAuditInv` (including W^X and guard-page unmappedness)
       inductively forever!
  3. Constructive Counterexample **`neg_writable_pt_frame_breaks_wx`**:
     constructs a concrete 4-level page table that initially satisfies W^X everywhere
     except for a SINGLE writable leaf mapping its own `PT` frame (`0x212000`), executes
     a permitted Ring-0 store clearing `PTE_NX` on `PT[1]` (`0x201000`), and proves that
     in the resulting memory `0x201000` is simultaneously writable AND executable
     (`res.effWrite = true ∧ res.effExec = true`), breaking W^X!

  Architectural Assumptions & Trust Boundary (`[R2-P1-5]`, `[R2-P2-11]`):
  - Hardware enforces `CR0.WP = 1` (Ring-0 writes respect `PTE_WRITABLE = 0`) and
    `EFER.NXE = 1` (instruction fetches respect `PTE_NX = 1`), matching PVH boot setup.
  - `CR3` is 4 KiB-aligned (`cr3.toNat % 4096 = 0`) and remains fixed (no privileged
    `MOV CR3`, `MOV CR0`, `WRMSR EFER`, DMA/IOMMU bypass, or SMM/hypervisor remapping).
  - Page-table frames are static and TLB-coherent across Ring-0 stores modeled by
    `execRing0Stores`.
  - Positive Non-Vacuity Witness **`pos_valid_pvh_ro_pt_nonvacuous`**: constructs a concrete
    4-level PVH page-table hierarchy (`validPvhInitPhysMem`, `posCr3 % 4096 = 0`), proves ALL
    fields of `StrictRoPtAuditInv` are jointly inhabited, executes a concrete permitted Ring-0
    data write, and proves PT-frame immutability + invariant preservation!

  Verification Discipline:
  - Imports ONLY `NoblePtBootInitBridge` (zero modifications to pinned files).
  - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`,
    ZERO `bv_decide`.
  - `#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified under `nanoda_bin` (strict 8 MiB stack),
    `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`.
-/

import NoblePtBootInitBridge

set_option autoImplicit false

namespace NobleRoPtImmutabilitySem

open NoblePtBootInitBridge (
  PTE_PRESENT PTE_WRITABLE PTE_USER PTE_PS_2M PTE_NX PTE_ADDR_MASK PAGE_SIZE
  ptePresent pteWritable pteUser pteHuge2M pteNX pteFrameAddr
  vaPml4Idx vaPdptIdx vaPdIdx vaPtIdx vaPageOff vaHuge2MOff
  PageTableMem WalkResult walk4Level
  mkRxPte mkRwNxPte mkGuardPte mkHuge2mRwNxPte mkTablePtrPte
  pageSizeOf coveredPhysRange inPhysRange)

/-! ============================================================================
    SECTION 1: Byte-Addressed Physical RAM, PTE Read/Write & Hardware Walk
    ============================================================================ -/

/-- Byte-addressed 64-bit physical memory (`PhysMem`). -/
abbrev PhysMem := UInt64 → UInt8

/-- Single-byte physical RAM update. -/
def writeU8Phys (pm : PhysMem) (paddr : UInt64) (v : UInt8) : PhysMem :=
  fun a => if a == paddr then v else pm a

/-- Little-endian 64-bit word read from physical RAM (used by hardware MMU to fetch PTEs). -/
def readU64Phys (pm : PhysMem) (paddr : UInt64) : UInt64 :=
  let b0 := (pm paddr).toUInt64
  let b1 := (pm (paddr + 1)).toUInt64
  let b2 := (pm (paddr + 2)).toUInt64
  let b3 := (pm (paddr + 3)).toUInt64
  let b4 := (pm (paddr + 4)).toUInt64
  let b5 := (pm (paddr + 5)).toUInt64
  let b6 := (pm (paddr + 6)).toUInt64
  let b7 := (pm (paddr + 7)).toUInt64
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
  (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

/-- View of physical RAM as a 4-level page-table entry lookup function (`tableBase + idx * 8`). -/
def ptMemOfPhys (pm : PhysMem) : PageTableMem :=
  fun tableBase idx => readU64Phys pm (tableBase + UInt64.ofNat (idx * 8))

/-- Hardware 4-level x86-64 virtual-to-physical translation over byte-addressed `PhysMem`. -/
def translate (pm : PhysMem) (cr3 va : UInt64) : Option WalkResult :=
  walk4Level (ptMemOfPhys pm) cr3 va

/-! ============================================================================
    SECTION 2: Visited Page-Table Frames & Strict RO-PT Audit Invariant
    ============================================================================ -/

/-- A physical byte address `p` lies inside the 4 KiB frame rooted at `frameBase`. -/
def inFrame4k (p frameBase : UInt64) : Prop :=
  frameBase.toNat ≤ p.toNat ∧ p.toNat < frameBase.toNat + 4096

/-- Exact set of 4 KiB physical frames visited by hardware 4-level walks from `cr3`:
- Level 4: `cr3` (`PML4`)
- Level 3: every present `PML4[i4]` target (`PDPT`)
- Level 2: every present `PDPT[i3]` target (`PD`)
- Level 1: every present non-huge `PD[i2]` target (`PT`) -/
def IsVisitedPml4 (cr3 f : UInt64) : Prop :=
  f = cr3

def IsVisitedPdpt (pm : PhysMem) (cr3 f : UInt64) : Prop :=
  ∃ i4 : Nat, i4 < 512 ∧
    let e4 := ptMemOfPhys pm cr3 i4
    ptePresent e4 = true ∧ f = pteFrameAddr e4

def IsVisitedPd (pm : PhysMem) (cr3 f : UInt64) : Prop :=
  ∃ pdpt : UInt64, IsVisitedPdpt pm cr3 pdpt ∧
    ∃ i3 : Nat, i3 < 512 ∧
      let e3 := ptMemOfPhys pm pdpt i3
      ptePresent e3 = true ∧ f = pteFrameAddr e3

def IsVisitedPt (pm : PhysMem) (cr3 f : UInt64) : Prop :=
  ∃ pd : UInt64, IsVisitedPd pm cr3 pd ∧
    ∃ i2 : Nat, i2 < 512 ∧
      let e2 := ptMemOfPhys pm pd i2
      ptePresent e2 = true ∧ pteHuge2M e2 = false ∧ f = pteFrameAddr e2

/-- Union of all visited `PML4`/`PDPT`/`PD`/`PT` physical frames reachable from `cr3`. -/
def IsVisitedPtFrame (pm : PhysMem) (cr3 f : UInt64) : Prop :=
  IsVisitedPml4 cr3 f ∨ IsVisitedPdpt pm cr3 f ∨ IsVisitedPd pm cr3 f ∨ IsVisitedPt pm cr3 f

/-- Zero recursive / self-referential page-table entries: strictly layered acyclic hierarchy
matching `audit_static_pvh_boot_image_strict_ro_pt` (`PML4`, `PDPT`, `PD`, `PT` disjoint). -/
def NoRecursivePtEntries (pm : PhysMem) (cr3 : UInt64) : Prop :=
  (∀ f, IsVisitedPdpt pm cr3 f → f ≠ cr3) ∧
  (∀ f, IsVisitedPd pm cr3 f → f ≠ cr3 ∧ ¬ IsVisitedPdpt pm cr3 f) ∧
  (∀ f, IsVisitedPt pm cr3 f → f ≠ cr3 ∧ ¬ IsVisitedPdpt pm cr3 f ∧ ¬ IsVisitedPd pm cr3 f)

/-- Strict W^X invariant across ALL 64-bit virtual addresses. -/
def WxHolds (pm : PhysMem) (cr3 : UInt64) : Prop :=
  ∀ (va : UInt64) (res : WalkResult),
    translate pm cr3 va = some res → ¬ (res.effWrite = true ∧ res.effExec = true)

/-- **Strict RO-PT Audit Invariant (`StrictRoPtAuditInv`)**:
Exact formalization of the postcondition established by `audit_static_pvh_boot_image_strict_ro_pt`:
1. `cr3` and every visited PT frame are 4 KiB-aligned (`f.toNat % 4096 = 0`) and non-wrapping
   in 64-bit physical address space (`f.toNat + 4096 ≤ 2^64`).
2. Every mapped 2 MiB huge leaf has a 2 MiB-aligned physical base (`base % 2^21 = 0`).
3. Zero recursive / self-referential PT entries (`NoRecursivePtEntries`).
4. **Zero writable leaves overlap ANY visited PT frame** (neither 4 KiB nor 2 MiB writable leaf
   maps any byte inside any visited `PML4`, `PDPT`, `PD`, or `PT` frame!).
5. Strict W^X holds across all virtual addresses (`WxHolds`).
6. The stack guard virtual address `guardVa` is unmapped (`translate pm cr3 guardVa = none`). -/
structure StrictRoPtAuditInv (pm : PhysMem) (cr3 guardVa : UInt64) : Prop where
  cr3Aligned :
    cr3.toNat % 4096 = 0
  ptFramesAligned :
    ∀ f : UInt64, IsVisitedPtFrame pm cr3 f → f.toNat % 4096 = 0 ∧ f.toNat + 4096 ≤ 2 ^ 64
  hugeLeavesAligned :
    ∀ (va : UInt64) (res : WalkResult),
      translate pm cr3 va = some res → res.isHuge2M = true → res.physAddr.toNat % 2097152 = 0
  noRecursive :
    NoRecursivePtEntries pm cr3
  zeroWritablePtOverlap :
    ∀ (va : UInt64) (res : WalkResult),
      translate pm cr3 va = some res →
      res.effWrite = true →
      ∀ (f p : UInt64), IsVisitedPtFrame pm cr3 f → inPhysRange p.toNat res → ¬ inFrame4k p f
  wx :
    WxHolds pm cr3
  guardUnmapped :
    translate pm cr3 guardVa = none

/-! ============================================================================
    SECTION 3: Permitted Ring-0 Memory Store Execution Semantics
    ============================================================================ -/

/-- A single Ring-0 byte store (`va := byteVal`). Multi-byte (16/32/64-bit) stores
decompose cleanly into lists of `Ring0Store`s (`storeU64AsBytes`). -/
structure Ring0Store where
  va      : UInt64
  byteVal : UInt8
  deriving DecidableEq, Repr

/-- Hardware-checked single Ring-0 byte store:
succeeds ONLY when `translate pm cr3 st.va = some res` with `res.effWrite = true`,
writing `st.byteVal` to physical address `res.physByte` (otherwise `#PF` -> `none`). -/
def execRing0Store (cr3 : UInt64) (st : Ring0Store) (pm : PhysMem) : Option PhysMem :=
  match translate pm cr3 st.va with
  | none => none
  | some res =>
    if res.effWrite then
      some (writeU8Phys pm res.physByte st.byteVal)
    else
      none

/-- Execute an arbitrary finite sequence of Ring-0 stores sequentially against the live MMU. -/
def execRing0Stores (cr3 : UInt64) : List Ring0Store → PhysMem → Option PhysMem
  | [], pm => some pm
  | st :: rest, pm =>
    match execRing0Store cr3 st pm with
    | none => none
    | some pm' => execRing0Stores cr3 rest pm'

/-- Decompose a little-endian 64-bit Ring-0 store into 8 byte stores at `va + 0 .. va + 7`. -/
def storeU64AsBytes (va v : UInt64) : List Ring0Store :=
  [ ⟨va,     v.toUInt8⟩,
    ⟨va + 1, (v >>> 8).toUInt8⟩,
    ⟨va + 2, (v >>> 16).toUInt8⟩,
    ⟨va + 3, (v >>> 24).toUInt8⟩,
    ⟨va + 4, (v >>> 32).toUInt8⟩,
    ⟨va + 5, (v >>> 40).toUInt8⟩,
    ⟨va + 6, (v >>> 48).toUInt8⟩,
    ⟨va + 7, (v >>> 56).toUInt8⟩ ]

/-! ============================================================================
    SECTION 4: Bit-Level Alignment & Frame-Preservation Lemmas
    ============================================================================ -/

private theorem uint64_toNat_lt_pow64 (x : UInt64) : x.toNat < 2 ^ 64 :=
  x.toBitVec.isLt

private theorem vaIdx_lt_512 (x : UInt64) : (x &&& 0x1FF).toNat < 512 := by
  have h : (x &&& 0x1FF).toNat = x.toNat &&& 511 := by rfl
  rw [h]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem vaPml4Idx_lt (va : UInt64) : vaPml4Idx va < 512 := vaIdx_lt_512 _
private theorem vaPdptIdx_lt (va : UInt64) : vaPdptIdx va < 512 := vaIdx_lt_512 _
private theorem vaPdIdx_lt   (va : UInt64) : vaPdIdx va < 512   := vaIdx_lt_512 _
private theorem vaPtIdx_lt   (va : UInt64) : vaPtIdx va < 512   := vaIdx_lt_512 _

private theorem vaPageOff_lt_4096 (va : UInt64) : (vaPageOff va).toNat < 4096 := by
  have h : (vaPageOff va).toNat = va.toNat &&& 4095 := by rfl
  rw [h]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem vaHuge2MOff_lt (va : UInt64) : (vaHuge2MOff va).toNat < 2097152 := by
  have h : (vaHuge2MOff va).toNat = va.toNat &&& 2097151 := by rfl
  rw [h]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- Helper: when `base % 2^k = 0`, `off < 2^k`, and `base + 2^k ≤ 2^64`, `UInt64` bitwise OR
equals exact `Nat` addition (`(base ||| off).toNat = base.toNat + off.toNat`). -/
private theorem uint64_lor_toNat_eq_add (k : Nat) (base off : UInt64)
    (hdiv : base.toNat % 2 ^ k = 0) (hoff : off.toNat < 2 ^ k)
    (hnoWrap : base.toNat + 2 ^ k ≤ 2 ^ 64) :
    (base ||| off).toNat = base.toNat + off.toNat := by
  have hdisjNat : base.toNat &&& off.toNat = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < k
    · have hq : base.toNat = 2 ^ k * (base.toNat / 2 ^ k) := by
        have := Nat.div_add_mod base.toNat (2 ^ k)
        rw [hdiv, Nat.add_zero] at this
        exact this.symm
      rw [hq, Nat.testBit_two_pow_mul]
      have hge : ¬ (i ≥ k) := Nat.not_le_of_lt hi
      simp only [decide_eq_false hge, Bool.false_and]
    · have ho : off.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hoff (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
      rw [ho, Bool.and_false]
  have hdisjBv : base.toBitVec &&& off.toBitVec = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    exact hdisjNat
  have horEq : base.toBitVec + off.toBitVec = base.toBitVec ||| off.toBitVec :=
    BitVec.add_eq_or_of_and_eq_zero base.toBitVec off.toBitVec hdisjBv
  have htoNat : (base ||| off).toNat = (base + off).toNat :=
    congrArg BitVec.toNat horEq.symm
  rw [htoNat]
  change (base.toNat + off.toNat) % 2 ^ 64 = base.toNat + off.toNat
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff base.toNat) hnoWrap)

private theorem nat_add_pow_le_of_mod_zero (k m : Nat) (x : Nat)
    (hdiv : x % 2 ^ k = 0) (hlt : x < 2 ^ m) (hkm : k ≤ m) :
    x + 2 ^ k ≤ 2 ^ m := by
  have hq : x = 2 ^ k * (x / 2 ^ k) := by
    have := Nat.div_add_mod x (2 ^ k)
    rw [hdiv, Nat.add_zero] at this
    exact this.symm
  have hm : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hkm]
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hqLt : x / 2 ^ k < 2 ^ (m - k) := by
    rw [hq, hm] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hqSucc : x / 2 ^ k + 1 ≤ 2 ^ (m - k) := hqLt
  calc x + 2 ^ k = 2 ^ k * (x / 2 ^ k) + 2 ^ k * 1 := by rw [← hq, Nat.mul_one]
    _ = 2 ^ k * (x / 2 ^ k + 1) := (Nat.mul_add ..).symm
    _ ≤ 2 ^ k * 2 ^ (m - k) := Nat.mul_le_mul_left _ hqSucc
    _ = 2 ^ m := hm.symm

private theorem pteFrameAddr_mod_4096 (e : UInt64) : (pteFrameAddr e).toNat % 4096 = 0 := by
  unfold pteFrameAddr
  have h : (e &&& PTE_ADDR_MASK).toNat = e.toNat &&& PTE_ADDR_MASK.toNat := rfl
  rw [h]
  change (e.toNat &&& PTE_ADDR_MASK.toNat) % 2 ^ 12 = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 12
  · have hm : PTE_ADDR_MASK.toNat.testBit i = false := by
      have hall : ∀ j : Fin 12, PTE_ADDR_MASK.toNat.testBit j.val = false := by decide
      exact hall ⟨i, hi⟩
    rw [hm, Bool.and_false, Bool.and_false]
  · simp only [decide_eq_false hi, Bool.false_and]

private theorem walk4Level_physByte_inPhysRange
    (pm : PhysMem) (cr3 va : UInt64) (res : WalkResult)
    (hw : translate pm cr3 va = some res)
    (hhuge : res.isHuge2M = true → res.physAddr.toNat % 2097152 = 0) :
    inPhysRange res.physByte.toNat res := by
  unfold translate walk4Level at hw
  dsimp only at hw
  split at hw
  · cases hw
  · split at hw
    · cases hw
    · split at hw
      · cases hw
      · split at hw
        · injection hw with hres
          rw [← hres] at hhuge ⊢
          have hmod : (pteFrameAddr (ptMemOfPhys pm (pteFrameAddr (ptMemOfPhys pm
              (pteFrameAddr (ptMemOfPhys pm cr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va))).toNat % 2 ^ 21 = 0 :=
            hhuge rfl
          have hoff : (vaHuge2MOff va).toNat < 2 ^ 21 := vaHuge2MOff_lt va
          have hnw := nat_add_pow_le_of_mod_zero 21 64 _ hmod (uint64_toNat_lt_pow64 _) (by decide)
          have hlor := uint64_lor_toNat_eq_add 21 _ (vaHuge2MOff va) hmod hoff hnw
          unfold inPhysRange coveredPhysRange pageSizeOf
          dsimp only
          rw [hlor]
          exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hoff _⟩
        · split at hw
          · cases hw
          · injection hw with hres
            rw [← hres]
            have hmod : (pteFrameAddr (ptMemOfPhys pm (pteFrameAddr (ptMemOfPhys pm
                (pteFrameAddr (ptMemOfPhys pm (pteFrameAddr (ptMemOfPhys pm cr3 (vaPml4Idx va))) (vaPdptIdx va)))
                (vaPdIdx va))) (vaPtIdx va))).toNat % 2 ^ 12 = 0 :=
              pteFrameAddr_mod_4096 _
            have hoff : (vaPageOff va).toNat < 2 ^ 12 := vaPageOff_lt_4096 va
            have hnw := nat_add_pow_le_of_mod_zero 12 64 _ hmod (uint64_toNat_lt_pow64 _) (by decide)
            have hlor := uint64_lor_toNat_eq_add 12 _ (vaPageOff va) hmod hoff hnw
            unfold inPhysRange coveredPhysRange pageSizeOf
            dsimp only
            rw [hlor]
            exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hoff _⟩

/-- Every byte read by `ptMemOfPhys pm f idx` (`idx < 512`) lies inside the 4 KiB frame `f`
(when `f.toNat + 4096 ≤ 2^64`). -/
private theorem pteByte_inFrame4k (f : UInt64) (idx k : Nat)
    (hf : f.toNat + 4096 ≤ 2 ^ 64) (hidx : idx < 512) (hk : k < 8) :
    inFrame4k (f + UInt64.ofNat (idx * 8) + UInt64.ofNat k) f := by
  have hoff : idx * 8 + k < 4096 := by
    have h1 : idx * 8 + 8 ≤ 512 * 8 := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right 8 hidx
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (idx * 8)) h1
  have hlt1 : idx * 8 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hoff)
    (Nat.le_trans (Nat.le_add_left 4096 f.toNat) hf)
  have hlt2 : k < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hoff)
    (Nat.le_trans (Nat.le_add_left 4096 f.toNat) hf)
  have hof1 : (UInt64.ofNat (idx * 8)).toNat = idx * 8 := Nat.mod_eq_of_lt hlt1
  have hof2 : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt hlt2
  have hsum1 : f.toNat + idx * 8 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hoff) f.toNat) hf
  have hadd1 : (f + UInt64.ofNat (idx * 8)).toNat = f.toNat + idx * 8 := by
    change (f.toNat + (UInt64.ofNat (idx * 8)).toNat) % 2 ^ 64 = f.toNat + idx * 8
    rw [hof1, Nat.mod_eq_of_lt hsum1]
  have hsum2 : f.toNat + idx * 8 + k < 2 ^ 64 := by
    rw [Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff f.toNat) hf
  have hadd2 : (f + UInt64.ofNat (idx * 8) + UInt64.ofNat k).toNat = f.toNat + idx * 8 + k := by
    change ((f + UInt64.ofNat (idx * 8)).toNat + (UInt64.ofNat k).toNat) % 2 ^ 64 = _
    rw [hadd1, hof2, Nat.mod_eq_of_lt hsum2]
  unfold inFrame4k
  rw [hadd2, Nat.add_assoc]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hoff f.toNat⟩

/-- If `pm1` and `pm0` agree on every byte in 4 KiB frame `f`, then every PTE in `f` (`idx < 512`)
is identical in `pm1` and `pm0`. -/
private theorem ptMemOfPhys_eq_of_frame_eq (pm0 pm1 : PhysMem) (f : UInt64)
    (hf : f.toNat + 4096 ≤ 2 ^ 64)
    (heq : ∀ p : UInt64, inFrame4k p f → pm1 p = pm0 p) :
    ∀ idx : Nat, idx < 512 → ptMemOfPhys pm1 f idx = ptMemOfPhys pm0 f idx := by
  intro idx hidx
  unfold ptMemOfPhys readU64Phys
  have h0 : pm1 (f + UInt64.ofNat (idx * 8)) = pm0 (f + UInt64.ofNat (idx * 8)) := by
    have h := pteByte_inFrame4k f idx 0 hf hidx (by decide)
    have hadd0 : f + UInt64.ofNat (idx * 8) + UInt64.ofNat 0 = f + UInt64.ofNat (idx * 8) := by
      apply UInt64.eq_of_toBitVec_eq; exact BitVec.add_zero _
    rw [hadd0] at h
    exact heq _ h
  have h1 : pm1 (f + UInt64.ofNat (idx * 8) + 1) = pm0 (f + UInt64.ofNat (idx * 8) + 1) :=
    heq _ (pteByte_inFrame4k f idx 1 hf hidx (by decide))
  have h2 : pm1 (f + UInt64.ofNat (idx * 8) + 2) = pm0 (f + UInt64.ofNat (idx * 8) + 2) :=
    heq _ (pteByte_inFrame4k f idx 2 hf hidx (by decide))
  have h3 : pm1 (f + UInt64.ofNat (idx * 8) + 3) = pm0 (f + UInt64.ofNat (idx * 8) + 3) :=
    heq _ (pteByte_inFrame4k f idx 3 hf hidx (by decide))
  have h4 : pm1 (f + UInt64.ofNat (idx * 8) + 4) = pm0 (f + UInt64.ofNat (idx * 8) + 4) :=
    heq _ (pteByte_inFrame4k f idx 4 hf hidx (by decide))
  have h5 : pm1 (f + UInt64.ofNat (idx * 8) + 5) = pm0 (f + UInt64.ofNat (idx * 8) + 5) :=
    heq _ (pteByte_inFrame4k f idx 5 hf hidx (by decide))
  have h6 : pm1 (f + UInt64.ofNat (idx * 8) + 6) = pm0 (f + UInt64.ofNat (idx * 8) + 6) :=
    heq _ (pteByte_inFrame4k f idx 6 hf hidx (by decide))
  have h7 : pm1 (f + UInt64.ofNat (idx * 8) + 7) = pm0 (f + UInt64.ofNat (idx * 8) + 7) :=
    heq _ (pteByte_inFrame4k f idx 7 hf hidx (by decide))
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- If `pm1` agrees with `pm0` on all visited PT frames of `pm0`, then `pm1` has the EXACT SAME
visited PT frames and EXACT SAME `translate` result for EVERY virtual address `va : UInt64`! -/
private theorem visited_and_translate_eq_of_pt_frames_eq (pm0 pm1 : PhysMem) (cr3 : UInt64)
    (hAlign : ∀ f, IsVisitedPtFrame pm0 cr3 f → f.toNat + 4096 ≤ 2 ^ 64)
    (hFrameEq : ∀ f, IsVisitedPtFrame pm0 cr3 f → ∀ p, inFrame4k p f → pm1 p = pm0 p) :
    (∀ f, IsVisitedPdpt pm1 cr3 f ↔ IsVisitedPdpt pm0 cr3 f) ∧
    (∀ f, IsVisitedPd pm1 cr3 f ↔ IsVisitedPd pm0 cr3 f) ∧
    (∀ f, IsVisitedPt pm1 cr3 f ↔ IsVisitedPt pm0 cr3 f) ∧
    (∀ f, IsVisitedPtFrame pm1 cr3 f ↔ IsVisitedPtFrame pm0 cr3 f) ∧
    (∀ va : UInt64, translate pm1 cr3 va = translate pm0 cr3 va) := by
  have hCr3Eq : ∀ i4, i4 < 512 → ptMemOfPhys pm1 cr3 i4 = ptMemOfPhys pm0 cr3 i4 :=
    ptMemOfPhys_eq_of_frame_eq pm0 pm1 cr3 (hAlign cr3 (Or.inl rfl)) (hFrameEq cr3 (Or.inl rfl))
  have hPdpt : ∀ f, IsVisitedPdpt pm1 cr3 f ↔ IsVisitedPdpt pm0 cr3 f := by
    intro f
    constructor
    · rintro ⟨i4, hi4, hp, hf⟩
      rw [hCr3Eq i4 hi4] at hp hf
      exact ⟨i4, hi4, hp, hf⟩
    · rintro ⟨i4, hi4, hp, hf⟩
      refine ⟨i4, hi4, ?_, ?_⟩
      · rw [hCr3Eq i4 hi4]; exact hp
      · rw [hCr3Eq i4 hi4]; exact hf
  have hPd : ∀ f, IsVisitedPd pm1 cr3 f ↔ IsVisitedPd pm0 cr3 f := by
    intro f
    constructor
    · rintro ⟨pdpt, hpdpt1, i3, hi3, hp, hf⟩
      have hpdpt0 := (hPdpt pdpt).mp hpdpt1
      have hE3 := ptMemOfPhys_eq_of_frame_eq pm0 pm1 pdpt
        (hAlign pdpt (Or.inr (Or.inl hpdpt0))) (hFrameEq pdpt (Or.inr (Or.inl hpdpt0))) i3 hi3
      rw [hE3] at hp hf
      exact ⟨pdpt, hpdpt0, i3, hi3, hp, hf⟩
    · rintro ⟨pdpt, hpdpt0, i3, hi3, hp, hf⟩
      have hE3 := ptMemOfPhys_eq_of_frame_eq pm0 pm1 pdpt
        (hAlign pdpt (Or.inr (Or.inl hpdpt0))) (hFrameEq pdpt (Or.inr (Or.inl hpdpt0))) i3 hi3
      refine ⟨pdpt, (hPdpt pdpt).mpr hpdpt0, i3, hi3, ?_, ?_⟩
      · rw [hE3]; exact hp
      · rw [hE3]; exact hf
  have hPt : ∀ f, IsVisitedPt pm1 cr3 f ↔ IsVisitedPt pm0 cr3 f := by
    intro f
    constructor
    · rintro ⟨pd, hpd1, i2, hi2, hp, hnh, hf⟩
      have hpd0 := (hPd pd).mp hpd1
      have hE2 := ptMemOfPhys_eq_of_frame_eq pm0 pm1 pd
        (hAlign pd (Or.inr (Or.inr (Or.inl hpd0)))) (hFrameEq pd (Or.inr (Or.inr (Or.inl hpd0)))) i2 hi2
      rw [hE2] at hp hnh hf
      exact ⟨pd, hpd0, i2, hi2, hp, hnh, hf⟩
    · rintro ⟨pd, hpd0, i2, hi2, hp, hnh, hf⟩
      have hE2 := ptMemOfPhys_eq_of_frame_eq pm0 pm1 pd
        (hAlign pd (Or.inr (Or.inr (Or.inl hpd0)))) (hFrameEq pd (Or.inr (Or.inr (Or.inl hpd0)))) i2 hi2
      refine ⟨pd, (hPd pd).mpr hpd0, i2, hi2, ?_, ?_, ?_⟩
      · rw [hE2]; exact hp
      · rw [hE2]; exact hnh
      · rw [hE2]; exact hf
  have hVisited : ∀ f, IsVisitedPtFrame pm1 cr3 f ↔ IsVisitedPtFrame pm0 cr3 f := by
    intro f
    unfold IsVisitedPtFrame
    rw [hPdpt f, hPd f, hPt f]
  have hTrans : ∀ va : UInt64, translate pm1 cr3 va = translate pm0 cr3 va := by
    intro va
    unfold translate walk4Level
    have he4 := hCr3Eq (vaPml4Idx va) (vaPml4Idx_lt va)
    dsimp only
    rw [he4]
    cases hp4 : ptePresent (ptMemOfPhys pm0 cr3 (vaPml4Idx va)) with
    | false => rfl
    | true =>
      have hpdpt0 : IsVisitedPdpt pm0 cr3 (pteFrameAddr (ptMemOfPhys pm0 cr3 (vaPml4Idx va))) :=
        ⟨vaPml4Idx va, vaPml4Idx_lt va, hp4, rfl⟩
      have he3 := ptMemOfPhys_eq_of_frame_eq pm0 pm1 _
        (hAlign _ (Or.inr (Or.inl hpdpt0))) (hFrameEq _ (Or.inr (Or.inl hpdpt0)))
        (vaPdptIdx va) (vaPdptIdx_lt va)
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [he3]
      cases hp3 : ptePresent (ptMemOfPhys pm0 (pteFrameAddr (ptMemOfPhys pm0 cr3 (vaPml4Idx va))) (vaPdptIdx va)) with
      | false => rfl
      | true =>
        have hpd0 : IsVisitedPd pm0 cr3
            (pteFrameAddr (ptMemOfPhys pm0 (pteFrameAddr (ptMemOfPhys pm0 cr3 (vaPml4Idx va))) (vaPdptIdx va))) :=
          ⟨_, hpdpt0, vaPdptIdx va, vaPdptIdx_lt va, hp3, rfl⟩
        have he2 := ptMemOfPhys_eq_of_frame_eq pm0 pm1 _
          (hAlign _ (Or.inr (Or.inr (Or.inl hpd0)))) (hFrameEq _ (Or.inr (Or.inr (Or.inl hpd0))))
          (vaPdIdx va) (vaPdIdx_lt va)
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [he2]
        cases hp2 : ptePresent (ptMemOfPhys pm0 _ (vaPdIdx va)) with
        | false => rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hh2 : pteHuge2M (ptMemOfPhys pm0 _ (vaPdIdx va)) with
          | true => rfl
          | false =>
            have hpt0 : IsVisitedPt pm0 cr3 (pteFrameAddr (ptMemOfPhys pm0 _ (vaPdIdx va))) :=
              ⟨_, hpd0, vaPdIdx va, vaPdIdx_lt va, hp2, hh2, rfl⟩
            have he1 := ptMemOfPhys_eq_of_frame_eq pm0 pm1 _
              (hAlign _ (Or.inr (Or.inr (Or.inr hpt0)))) (hFrameEq _ (Or.inr (Or.inr (Or.inr hpt0))))
              (vaPtIdx va) (vaPtIdx_lt va)
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [he1]
  exact ⟨hPdpt, hPd, hPt, hVisited, hTrans⟩

/-! ============================================================================
    SECTION 5: Main Theorem — `ro_pt_frames_immutable_under_ring0_writes`
    ============================================================================ -/

/-- Single-step preservation lemma: any permitted Ring-0 store preserves every visited PT frame
byte-for-byte, preserves `translate` on all virtual addresses, and preserves `StrictRoPtAuditInv`. -/
theorem ro_pt_frames_immutable_single_store
    (pm0 pm1 : PhysMem) (cr3 guardVa : UInt64) (st : Ring0Store)
    (hInv : StrictRoPtAuditInv pm0 cr3 guardVa)
    (hStep : execRing0Store cr3 st pm0 = some pm1) :
    (∀ f : UInt64, IsVisitedPtFrame pm0 cr3 f → ∀ p : UInt64, inFrame4k p f → pm1 p = pm0 p) ∧
    (∀ va : UInt64, translate pm1 cr3 va = translate pm0 cr3 va) ∧
    StrictRoPtAuditInv pm1 cr3 guardVa := by
  unfold execRing0Store at hStep
  cases hTr : translate pm0 cr3 st.va with
  | none => rw [hTr] at hStep; cases hStep
  | some res =>
    rw [hTr] at hStep
    dsimp only at hStep
    cases hW : res.effWrite with
    | false => rw [hW] at hStep; cases hStep
    | true =>
      rw [hW] at hStep
      simp only [↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      have hInRange : inPhysRange res.physByte.toNat res :=
        walk4Level_physByte_inPhysRange pm0 cr3 st.va res hTr (hInv.hugeLeavesAligned st.va res hTr)
      have hFrameEq : ∀ f : UInt64, IsVisitedPtFrame pm0 cr3 f →
          ∀ p : UInt64, inFrame4k p f → writeU8Phys pm0 res.physByte st.byteVal p = pm0 p := by
        intro f hf p hp
        have hNotIn : ¬ inFrame4k res.physByte f :=
          hInv.zeroWritablePtOverlap st.va res hTr hW f res.physByte hf hInRange
        have hne : p ≠ res.physByte := fun heq => by subst heq; exact hNotIn hp
        unfold writeU8Phys
        simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
      have ⟨hPdpt, hPd, hPt, hVis, hTrans⟩ :=
        visited_and_translate_eq_of_pt_frames_eq pm0 _ cr3 (fun f hf => (hInv.ptFramesAligned f hf).2) hFrameEq
      refine ⟨hFrameEq, hTrans, ?_⟩
      refine {
        cr3Aligned := hInv.cr3Aligned
        ptFramesAligned := fun f hf => hInv.ptFramesAligned f ((hVis f).mp hf)
        hugeLeavesAligned := fun va r hr => hInv.hugeLeavesAligned va r (by rw [← hTrans va]; exact hr)
        noRecursive := ⟨
          fun f hf => hInv.noRecursive.1 f ((hPdpt f).mp hf),
          fun f hf =>
            let h0 := hInv.noRecursive.2.1 f ((hPd f).mp hf)
            ⟨h0.1, fun h => h0.2 ((hPdpt f).mp h)⟩,
          fun f hf =>
            let h0 := hInv.noRecursive.2.2 f ((hPt f).mp hf)
            ⟨h0.1, fun h => h0.2.1 ((hPdpt f).mp h), fun h => h0.2.2 ((hPd f).mp h)⟩⟩
        zeroWritablePtOverlap := fun va r hr hw f p hf hp =>
          hInv.zeroWritablePtOverlap va r (by rw [← hTrans va]; exact hr) hw f p ((hVis f).mp hf) hp
        wx := fun va r hr => hInv.wx va r (by rw [← hTrans va]; exact hr)
        guardUnmapped := by rw [hTrans guardVa]; exact hInv.guardUnmapped
      }

/-- **Main Inductive Theorem (`ro_pt_frames_immutable_under_ring0_writes`)**:
Under the strict RO-PT audit invariant (`StrictRoPtAuditInv pm0 cr3 guardVa`), ANY finite
sequence `stores : List Ring0Store` of Ring-0 memory stores permitted by the active page tables:
1. Leaves EVERY byte of EVERY visited `PML4`/`PDPT`/`PD`/`PT` physical frame byte-for-byte
   unchanged (`pm1 p = pm0 p`),
2. Leaves EVERY active PTE and hardware translation identical across ALL 64-bit virtual
   addresses (`∀ va, translate pm1 cr3 va = translate pm0 cr3 va`),
3. Preserves `StrictRoPtAuditInv pm1 cr3 guardVa` (including strict W^X `WxHolds pm1 cr3`
   and guard-page unmappedness `translate pm1 cr3 guardVa = none`) inductively forever! -/
theorem ro_pt_frames_immutable_under_ring0_writes
    (cr3 guardVa : UInt64) (stores : List Ring0Store) :
    ∀ (pm0 pm1 : PhysMem),
      StrictRoPtAuditInv pm0 cr3 guardVa →
      execRing0Stores cr3 stores pm0 = some pm1 →
      (∀ f : UInt64, IsVisitedPtFrame pm0 cr3 f → ∀ p : UInt64, inFrame4k p f → pm1 p = pm0 p) ∧
      (∀ va : UInt64, translate pm1 cr3 va = translate pm0 cr3 va) ∧
      StrictRoPtAuditInv pm1 cr3 guardVa := by
  induction stores with
  | nil =>
    intro pm0 pm1 hInv hExec
    cases hExec
    exact ⟨fun _ _ _ _ => rfl, fun _ => rfl, hInv⟩
  | cons st rest ih =>
    intro pm0 pm1 hInv hExec
    unfold execRing0Stores at hExec
    cases hStep : execRing0Store cr3 st pm0 with
    | none => rw [hStep] at hExec; cases hExec
    | some pmMid =>
      rw [hStep] at hExec
      have ⟨hFrame1, hTrans1, hInvMid⟩ :=
        ro_pt_frames_immutable_single_store pm0 pmMid cr3 guardVa st hInv hStep
      have ⟨_, _, _, hVis1, _⟩ :=
        visited_and_translate_eq_of_pt_frames_eq pm0 pmMid cr3 (fun f hf => (hInv.ptFramesAligned f hf).2) hFrame1
      have ⟨hFrame2, hTrans2, hInvFinal⟩ := ih pmMid pm1 hInvMid hExec
      refine ⟨fun f hf p hp => ?_, fun va => (hTrans2 va).trans (hTrans1 va), hInvFinal⟩
      exact (hFrame2 f ((hVis1 f).mpr hf) p hp).trans (hFrame1 f hf p hp)

/-! ============================================================================
    SECTION 6: Constructive Counterexample — `neg_writable_pt_frame_breaks_wx`
    ============================================================================ -/

/-- Concrete R5-style physical addresses for the negative control. -/
def negCr3     : UInt64 := 0x0020f000
def negPdpt    : UInt64 := 0x00210000
def negPd      : UInt64 := 0x00211000
def negPt      : UInt64 := 0x00212000
def negCodeVa  : UInt64 := 0x00200000 -- PT[0]: R+X code page
def negDataVa  : UInt64 := 0x00201000 -- PT[1]: initially RW+NX data page
def negPtAlias : UInt64 := 0x00212000 -- PT[18]: WRITABLE mapping of the PT frame itself!

/-- Write a 64-bit little-endian PTE into `PhysMem`. -/
def writeU64Phys (pm : PhysMem) (paddr v : UInt64) : PhysMem :=
  let m0 := writeU8Phys pm paddr       v.toUInt8
  let m1 := writeU8Phys m0 (paddr + 1) (v >>> 8).toUInt8
  let m2 := writeU8Phys m1 (paddr + 2) (v >>> 16).toUInt8
  let m3 := writeU8Phys m2 (paddr + 3) (v >>> 24).toUInt8
  let m4 := writeU8Phys m3 (paddr + 4) (v >>> 32).toUInt8
  let m5 := writeU8Phys m4 (paddr + 5) (v >>> 40).toUInt8
  let m6 := writeU8Phys m5 (paddr + 6) (v >>> 48).toUInt8
  writeU8Phys m6 (paddr + 7) (v >>> 56).toUInt8

/-- Initial buggy physical memory:
- `PML4[0] = mkTablePtrPte negPdpt`
- `PDPT[0] = mkTablePtrPte negPd`
- `PD[1]   = mkTablePtrPte negPt` (covers VA `0x200000 .. 0x3fffff`)
- `PT[0]   = mkRxPte   negCodeVa`  (`0x200000`: R+X)
- `PT[1]   = mkRwNxPte negDataVa`  (`0x201000`: RW+NX — W^X holds initially!)
- `PT[18]  = mkRwNxPte negPt`      (`0x212000`: RW+NX mapping of the active `PT` frame!) -/
def buggyInitPhysMem : PhysMem :=
  let pm0 : PhysMem := fun _ => 0
  let pm1 := writeU64Phys pm0 negCr3             (mkTablePtrPte negPdpt)
  let pm2 := writeU64Phys pm1 negPdpt            (mkTablePtrPte negPd)
  let pm3 := writeU64Phys pm2 (negPd + 8)        (mkTablePtrPte negPt)
  let pm4 := writeU64Phys pm3 negPt              (mkRxPte negCodeVa)
  let pm5 := writeU64Phys pm4 (negPt + 8)        (mkRwNxPte negDataVa)
  writeU64Phys pm5 (negPt + 144) (mkRwNxPte negPt)

/-- Malicious RWX PTE (`P=1, RW=1, NX=0`) for `negDataVa = 0x201000`. -/
def evilRwxPte : UInt64 :=
  (negDataVa &&& PTE_ADDR_MASK) ||| (PTE_PRESENT ||| PTE_WRITABLE)

/-- Single-byte Ring-0 store targeting byte 7 of `PT[1]` (`va = negPtAlias + 15 = 0x21200f`),
clearing bit 63 (`PTE_NX`) from `0x80` to `0x00` so writable page `0x201000` becomes RWX! -/
def evilPtClearNxStores : List Ring0Store :=
  [ ⟨negPtAlias + 15, 0⟩ ]

/-- **Constructive Counterexample (`neg_writable_pt_frame_breaks_wx`)**:
Demonstrates how a SINGLE writable leaf (`PT[18]`) overlapping the active `PT` frame (`0x212000`)
allows a permitted Ring-0 store to clear `PTE_NX` on writable page `0x201000`, completely
destroying W^X:
1. Initially, `negDataVa` (`0x201000`) is strictly RW+NX (`effWrite = true ∧ effExec = false`),
2. `buggyInitPhysMem` VIOLATES `StrictRoPtAuditInv` (because `negPtAlias` is a writable leaf
   overlapping visited PT frame `negPt`),
3. The Ring-0 store `evilPtClearNxStores` (`[⟨0x21200f, 0⟩]`) is **PERMITTED** by the active
   page tables (`execRing0Stores negCr3 evilPtClearNxStores buggyInitPhysMem = some pmAfter`),
4. In `pmAfter`, `translate pmAfter negCr3 negDataVa = some res` with
   **`res.effWrite = true ∧ res.effExec = true`** (`¬ WxHolds pmAfter negCr3`)! -/
theorem neg_writable_pt_frame_breaks_wx :
    (∃ res0, translate buggyInitPhysMem negCr3 negDataVa = some res0 ∧
      res0.effWrite = true ∧ res0.effExec = false) ∧
    (∀ guardVa, ¬ StrictRoPtAuditInv buggyInitPhysMem negCr3 guardVa) ∧
    (∃ pmAfter,
      execRing0Stores negCr3 evilPtClearNxStores buggyInitPhysMem = some pmAfter ∧
      (∃ resAfter,
        translate pmAfter negCr3 negDataVa = some resAfter ∧
        resAfter.effWrite = true ∧ resAfter.effExec = true) ∧
      ¬ WxHolds pmAfter negCr3) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{ physAddr := negDataVa, physByte := negDataVa,
              effWrite := true, effUser := false, effExec := false, isHuge2M := false },
            by decide, rfl, rfl⟩
  · intro guardVa hInv
    have hPtVisited : IsVisitedPtFrame buggyInitPhysMem negCr3 negPt := by
      right; right; right
      refine ⟨negPd, ?_, 1, by decide, by decide, by decide, by decide⟩
      refine ⟨negPdpt, ?_, 0, by decide, by decide, by decide⟩
      exact ⟨0, by decide, by decide, by decide⟩
    have hTrAlias : translate buggyInitPhysMem negCr3 negPtAlias =
        some { physAddr := negPt, physByte := negPt,
               effWrite := true, effUser := false, effExec := false, isHuge2M := false } := by
      decide
    have hInPhys : inPhysRange negPt.toNat
        { physAddr := negPt, physByte := negPt,
          effWrite := true, effUser := false, effExec := false, isHuge2M := false } := by
      unfold inPhysRange coveredPhysRange pageSizeOf
      dsimp only
      exact ⟨Nat.le_refl _, by decide⟩
    have hInFrame : inFrame4k negPt negPt := by
      unfold inFrame4k
      exact ⟨Nat.le_refl _, by decide⟩
    exact hInv.zeroWritablePtOverlap negPtAlias _ hTrAlias rfl negPt negPt hPtVisited hInPhys hInFrame
  · let pmAfter := writeU8Phys buggyInitPhysMem (negPt + 15) 0
    have hTrTarget : translate buggyInitPhysMem negCr3 (negPtAlias + 15) =
        some { physAddr := negPt, physByte := negPt + 15,
               effWrite := true, effUser := false, effExec := false, isHuge2M := false } := by
      decide
    have hExec : execRing0Stores negCr3 evilPtClearNxStores buggyInitPhysMem = some pmAfter := by
      simp only [execRing0Stores, evilPtClearNxStores, execRing0Store, hTrTarget, ↓reduceIte]
      rfl
    have hTrAfter : translate pmAfter negCr3 negDataVa =
        some { physAddr := negDataVa, physByte := negDataVa,
               effWrite := true, effUser := false, effExec := true, isHuge2M := false } := by
      decide
    refine ⟨pmAfter, hExec, ⟨_, hTrAfter, rfl, rfl⟩, fun hWx => hWx negDataVa _ hTrAfter ⟨rfl, rfl⟩⟩

/-! ============================================================================
    SECTION 7: Positive Non-Vacuity Witness (`pos_valid_pvh_ro_pt_nonvacuous`, `[R2-P1-5]`)
    ============================================================================ -/

/-- Concrete valid PVH physical addresses (4 KiB-aligned, strictly disjoint PT & data frames). -/
def posCr3     : UInt64 := 0x0020f000
def posPdpt    : UInt64 := 0x00210000
def posPd      : UInt64 := 0x00211000
def posPt      : UInt64 := 0x00212000
def posCodeVa  : UInt64 := 0x00200000 -- PT[0]: R+X code page
def posDataVa  : UInt64 := 0x00201000 -- PT[1]: RW+NX data page (disjoint from all 4 PT frames)
def posGuardVa : UInt64 := 0x00202000 -- PT[2]: P=0 unmapped stack guard page

/-- Valid 4-level PVH page table hierarchy:
- `PML4[0] = mkTablePtrPte posPdpt`
- `PDPT[0] = mkTablePtrPte posPd`
- `PD[1]   = mkTablePtrPte posPt` (covers VA `0x200000 .. 0x3fffff`)
- `PT[0]   = mkRxPte   posCodeVa` (`0x200000`: R+X)
- `PT[1]   = mkRwNxPte posDataVa` (`0x201000`: RW+NX)
- ALL other entries `= 0` (`P = 0`), including `PT[2]` (`posGuardVa`) and all PT-frame aliases! -/
def validPvhInitPhysMem : PhysMem :=
  let pm0 : PhysMem := fun _ => 0
  let pm1 := writeU64Phys pm0 posCr3       (mkTablePtrPte posPdpt)
  let pm2 := writeU64Phys pm1 posPdpt      (mkTablePtrPte posPd)
  let pm3 := writeU64Phys pm2 (posPd + 8)  (mkTablePtrPte posPt)
  let pm4 := writeU64Phys pm3 posPt        (mkRxPte posCodeVa)
  writeU64Phys pm4 (posPt + 8) (mkRwNxPte posDataVa)

private theorem writeU8Phys_eq (pm : PhysMem) (a : UInt64) (v : UInt8) :
    writeU8Phys pm a v a = v := by
  unfold writeU8Phys
  simp

private theorem writeU8Phys_ne (pm : PhysMem) (a p : UInt64) (v : UInt8) (hne : p ≠ a) :
    writeU8Phys pm a v p = pm p := by
  unfold writeU8Phys
  simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]

private theorem u64_add_small_ne (base k1 k2 : UInt64)
    (hNoWrap : base.toNat + 8 ≤ 2 ^ 64)
    (hk1 : k1.toNat < 8) (hk2 : k2.toNat < 8) (hne : k1.toNat ≠ k2.toNat) :
    base + k1 ≠ base + k2 := by
  intro heq
  have h := congrArg UInt64.toNat heq
  have h1 : (base + k1).toNat = base.toNat + k1.toNat := by
    change (base.toNat + k1.toNat) % 2 ^ 64 = base.toNat + k1.toNat
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (base + k2).toNat = base.toNat + k2.toNat := by
    change (base.toNat + k2.toNat) % 2 ^ 64 = base.toNat + k2.toNat
    exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem u64_add_zero (base : UInt64) : base + 0 = base := by
  apply UInt64.eq_of_toBitVec_eq; exact BitVec.add_zero _

private theorem u64_byte_slice_getLsbD (v : UInt64) (s : UInt64) (hs : s.toNat ≤ 56)
    (i : Nat) (hi : i < 64) :
    (((v >>> s).toUInt8.toUInt64 <<< s).toBitVec).getLsbD i =
      if s.toNat ≤ i ∧ i < s.toNat + 8 then v.toBitVec.getLsbD i else false := by
  have hmod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
  have h1 : (((v >>> s).toUInt8.toUInt64 <<< s).toBitVec) =
      (((v.toBitVec >>> (s.toNat % 64)).setWidth 8).setWidth 64) <<< (s.toNat % 64) := rfl
  rw [h1, hmod]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
    decide_true, Bool.true_and]
  by_cases hlo : s.toNat ≤ i
  · by_cases hhi : i < s.toNat + 8
    · have hsub : i - s.toNat < 8 := by omega
      have hsub64 : i - s.toNat < 64 := by omega
      have hadd : s.toNat + (i - s.toNat) = i := by omega
      have hnot : ¬ (i < s.toNat) := by omega
      simp [hlo, hhi, hnot, hsub, hsub64, hadd]
    · have hnsub : ¬ (i - s.toNat < 8) := by omega
      simp [hlo, hhi, hnsub]
  · have hlt : i < s.toNat := by omega
    simp [hlo, hlt]

private theorem u64_reassemble_le (v : UInt64) :
    v.toUInt8.toUInt64 |||
    ((v >>> 8).toUInt8.toUInt64 <<< 8) |||
    ((v >>> 16).toUInt8.toUInt64 <<< 16) |||
    ((v >>> 24).toUInt8.toUInt64 <<< 24) |||
    ((v >>> 32).toUInt8.toUInt64 <<< 32) |||
    ((v >>> 40).toUInt8.toUInt64 <<< 40) |||
    ((v >>> 48).toUInt8.toUInt64 <<< 48) |||
    ((v >>> 56).toUInt8.toUInt64 <<< 56) = v := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h0 : v.toUInt8.toUInt64.toBitVec.getLsbD i = if i < 8 then v.toBitVec.getLsbD i else false := by
    change ((v.toBitVec.setWidth 8).setWidth 64).getLsbD i = _
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h : i < 8 <;> simp [h]
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, h0,
    u64_byte_slice_getLsbD v 8 (by decide) i hi,
    u64_byte_slice_getLsbD v 16 (by decide) i hi,
    u64_byte_slice_getLsbD v 24 (by decide) i hi,
    u64_byte_slice_getLsbD v 32 (by decide) i hi,
    u64_byte_slice_getLsbD v 40 (by decide) i hi,
    u64_byte_slice_getLsbD v 48 (by decide) i hi,
    u64_byte_slice_getLsbD v 56 (by decide) i hi]
  have hs8 : (8 : UInt64).toNat = 8 := rfl
  have hs16 : (16 : UInt64).toNat = 16 := rfl
  have hs24 : (24 : UInt64).toNat = 24 := rfl
  have hs32 : (32 : UInt64).toNat = 32 := rfl
  have hs40 : (40 : UInt64).toNat = 40 := rfl
  have hs48 : (48 : UInt64).toNat = 48 := rfl
  have hs56 : (56 : UInt64).toNat = 56 := rfl
  rw [hs8, hs16, hs24, hs32, hs40, hs48, hs56]
  by_cases h1 : i < 8
  · simp [show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
          show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
          show ¬(56 ≤ i) by omega, h1]
  by_cases h2 : i < 16
  · simp [h1, h2, show 8 ≤ i by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
          show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
          show ¬(56 ≤ i) by omega]
  by_cases h3 : i < 24
  · simp [h1, h2, h3, show 16 ≤ i by omega, show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
          show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
  by_cases h4 : i < 32
  · simp [h1, h2, h3, h4, show 24 ≤ i by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
          show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
  by_cases h5 : i < 40
  · simp [h1, h2, h3, h4, h5, show 32 ≤ i by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
          show ¬(56 ≤ i) by omega]
  by_cases h6 : i < 48
  · simp [h1, h2, h3, h4, h5, h6, show 40 ≤ i by omega, show ¬(48 ≤ i) by omega,
          show ¬(56 ≤ i) by omega]
  by_cases h7 : i < 56
  · simp [h1, h2, h3, h4, h5, h6, h7, show 48 ≤ i by omega, show ¬(56 ≤ i) by omega]
  · simp [h1, h2, h3, h4, h5, h6, h7, show 56 ≤ i by omega, hi]

private theorem readU64Phys_writeU64Phys_eq (pm : PhysMem) (base v : UInt64)
    (hNoWrap : base.toNat + 8 ≤ 2 ^ 64) :
    readU64Phys (writeU64Phys pm base v) base = v := by
  have hne : ∀ k1 k2 : UInt64, k1.toNat < 8 → k2.toNat < 8 → k1.toNat ≠ k2.toNat →
      base + k1 ≠ base + k2 :=
    fun k1 k2 h1 h2 h => u64_add_small_ne base k1 k2 hNoWrap h1 h2 h
  have h0ne : ∀ k : UInt64, 0 < k.toNat → k.toNat < 8 → base ≠ base + k := by
    intro k hk1 hk2
    have hz : (0 : UInt64).toNat = 0 := rfl
    have h := hne 0 k (by decide) hk2 (by rw [hz]; omega)
    rwa [u64_add_zero] at h
  unfold readU64Phys writeU64Phys
  dsimp only
  rw [writeU8Phys_ne _ _ _ _ (h0ne 7 (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (h0ne 6 (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (h0ne 5 (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (h0ne 4 (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (h0ne 3 (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (h0ne 2 (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (h0ne 1 (by decide) (by decide)),
      writeU8Phys_eq]
  rw [writeU8Phys_ne _ _ _ _ (hne 1 7 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 1 6 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 1 5 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 1 4 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 1 3 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 1 2 (by decide) (by decide) (by decide)),
      writeU8Phys_eq]
  rw [writeU8Phys_ne _ _ _ _ (hne 2 7 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 2 6 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 2 5 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 2 4 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 2 3 (by decide) (by decide) (by decide)),
      writeU8Phys_eq]
  rw [writeU8Phys_ne _ _ _ _ (hne 3 7 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 3 6 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 3 5 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 3 4 (by decide) (by decide) (by decide)),
      writeU8Phys_eq]
  rw [writeU8Phys_ne _ _ _ _ (hne 4 7 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 4 6 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 4 5 (by decide) (by decide) (by decide)),
      writeU8Phys_eq]
  rw [writeU8Phys_ne _ _ _ _ (hne 5 7 (by decide) (by decide) (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 5 6 (by decide) (by decide) (by decide)),
      writeU8Phys_eq]
  rw [writeU8Phys_ne _ _ _ _ (hne 6 7 (by decide) (by decide) (by decide)),
      writeU8Phys_eq]
  rw [writeU8Phys_eq]
  exact u64_reassemble_le v

private theorem writeU64Phys_outside (pm : PhysMem) (base v p : UInt64)
    (hNoWrap : base.toNat + 8 ≤ 2 ^ 64)
    (hout : p.toNat < base.toNat ∨ base.toNat + 8 ≤ p.toNat) :
    writeU64Phys pm base v p = pm p := by
  have hne : ∀ k : UInt64, k.toNat < 8 → p ≠ base + k := by
    intro k hk heq
    have hto := congrArg UInt64.toNat heq
    have hadd : (base + k).toNat = base.toNat + k.toNat := by
      change (base.toNat + k.toNat) % 2 ^ 64 = base.toNat + k.toNat
      exact Nat.mod_eq_of_lt (by omega)
    rw [hadd] at hto
    omega
  have h0 : p ≠ base := by
    have h := hne 0 (by decide)
    have hadd0 : base + 0 = base := by
      apply UInt64.eq_of_toBitVec_eq; exact BitVec.add_zero _
    rw [hadd0] at h
    exact h
  unfold writeU64Phys
  rw [writeU8Phys_ne _ _ _ _ (hne 7 (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 6 (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 5 (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 4 (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 3 (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 2 (by decide)),
      writeU8Phys_ne _ _ _ _ (hne 1 (by decide)),
      writeU8Phys_ne _ _ _ _ h0]

private theorem readU64Phys_zero_of_all_zero (pm : PhysMem) (base : UInt64)
    (hNoWrap : base.toNat + 8 ≤ 2 ^ 64)
    (hz : ∀ p : UInt64, base.toNat ≤ p.toNat → p.toNat < base.toNat + 8 → pm p = 0) :
    readU64Phys pm base = 0 := by
  have hb : ∀ k : UInt64, k.toNat < 8 → pm (base + k) = 0 := by
    intro k hk
    have hadd : (base + k).toNat = base.toNat + k.toNat := by
      change (base.toNat + k.toNat) % 2 ^ 64 = base.toNat + k.toNat
      exact Nat.mod_eq_of_lt (by omega)
    exact hz _ (by omega) (by omega)
  have h0 : pm base = 0 := by
    have h := hb 0 (by decide)
    have hadd0 : base + 0 = base := by
      apply UInt64.eq_of_toBitVec_eq; exact BitVec.add_zero _
    rw [hadd0] at h
    exact h
  unfold readU64Phys
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  rfl

private theorem validPvh_outside_writes (p : UInt64)
    (h1 : p.toNat < posCr3.toNat ∨ posCr3.toNat + 8 ≤ p.toNat)
    (h2 : p.toNat < posPdpt.toNat ∨ posPdpt.toNat + 8 ≤ p.toNat)
    (h3 : p.toNat < (posPd + 8).toNat ∨ (posPd + 8).toNat + 8 ≤ p.toNat)
    (h4 : p.toNat < posPt.toNat ∨ posPt.toNat + 8 ≤ p.toNat)
    (h5 : p.toNat < (posPt + 8).toNat ∨ (posPt + 8).toNat + 8 ≤ p.toNat) :
    validPvhInitPhysMem p = 0 := by
  unfold validPvhInitPhysMem
  rw [writeU64Phys_outside _ (posPt + 8) _ p (by decide) h5,
      writeU64Phys_outside _ posPt _ p (by decide) h4,
      writeU64Phys_outside _ (posPd + 8) _ p (by decide) h3,
      writeU64Phys_outside _ posPdpt _ p (by decide) h2,
      writeU64Phys_outside _ posCr3 _ p (by decide) h1]

private theorem ptEntryAddr_toNat (base : UInt64) (idx : Nat)
    (hbase : base.toNat + 4096 ≤ 2 ^ 64) (hidx : idx < 512) :
    (base + UInt64.ofNat (idx * 8)).toNat = base.toNat + idx * 8 := by
  have h1 : idx * 8 < 4096 := by omega
  have hof : (UInt64.ofNat (idx * 8)).toNat = idx * 8 := Nat.mod_eq_of_lt (by omega)
  change (base.toNat + (UInt64.ofNat (idx * 8)).toNat) % 2 ^ 64 = base.toNat + idx * 8
  rw [hof, Nat.mod_eq_of_lt (by omega)]

private theorem validPvh_pml4_eq_zero (i : Nat) (hi : i < 512) (hne : i ≠ 0) :
    ptMemOfPhys validPvhInitPhysMem posCr3 i = 0 := by
  unfold ptMemOfPhys
  have haddr := ptEntryAddr_toNat posCr3 i (by decide) hi
  apply readU64Phys_zero_of_all_zero
  · rw [haddr]; have : posCr3.toNat = 0x0020f000 := rfl; omega
  · intro p hlo hhi
    rw [haddr] at hlo hhi
    have hcr3 : posCr3.toNat = 0x0020f000 := rfl
    have hpdpt : posPdpt.toNat = 0x00210000 := rfl
    have hpd8 : (posPd + 8).toNat = 0x00211008 := rfl
    have hpt : posPt.toNat = 0x00212000 := rfl
    have hpt8 : (posPt + 8).toNat = 0x00212008 := rfl
    exact validPvh_outside_writes p (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem validPvh_pdpt_eq_zero (i : Nat) (hi : i < 512) (hne : i ≠ 0) :
    ptMemOfPhys validPvhInitPhysMem posPdpt i = 0 := by
  unfold ptMemOfPhys
  have haddr := ptEntryAddr_toNat posPdpt i (by decide) hi
  apply readU64Phys_zero_of_all_zero
  · rw [haddr]; have : posPdpt.toNat = 0x00210000 := rfl; omega
  · intro p hlo hhi
    rw [haddr] at hlo hhi
    have hcr3 : posCr3.toNat = 0x0020f000 := rfl
    have hpdpt : posPdpt.toNat = 0x00210000 := rfl
    have hpd8 : (posPd + 8).toNat = 0x00211008 := rfl
    have hpt : posPt.toNat = 0x00212000 := rfl
    have hpt8 : (posPt + 8).toNat = 0x00212008 := rfl
    exact validPvh_outside_writes p (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem validPvh_pd_eq_zero (i : Nat) (hi : i < 512) (hne : i ≠ 1) :
    ptMemOfPhys validPvhInitPhysMem posPd i = 0 := by
  unfold ptMemOfPhys
  have haddr := ptEntryAddr_toNat posPd i (by decide) hi
  apply readU64Phys_zero_of_all_zero
  · rw [haddr]; have : posPd.toNat = 0x00211000 := rfl; omega
  · intro p hlo hhi
    rw [haddr] at hlo hhi
    have hcr3 : posCr3.toNat = 0x0020f000 := rfl
    have hpdpt : posPdpt.toNat = 0x00210000 := rfl
    have hpd : posPd.toNat = 0x00211000 := rfl
    have hpd8 : (posPd + 8).toNat = 0x00211008 := rfl
    have hpt : posPt.toNat = 0x00212000 := rfl
    have hpt8 : (posPt + 8).toNat = 0x00212008 := rfl
    exact validPvh_outside_writes p (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem validPvh_pt_eq_zero (i : Nat) (hi : i < 512) (hne0 : i ≠ 0) (hne1 : i ≠ 1) :
    ptMemOfPhys validPvhInitPhysMem posPt i = 0 := by
  unfold ptMemOfPhys
  have haddr := ptEntryAddr_toNat posPt i (by decide) hi
  apply readU64Phys_zero_of_all_zero
  · rw [haddr]; have : posPt.toNat = 0x00212000 := rfl; omega
  · intro p hlo hhi
    rw [haddr] at hlo hhi
    have hcr3 : posCr3.toNat = 0x0020f000 := rfl
    have hpdpt : posPdpt.toNat = 0x00210000 := rfl
    have hpd8 : (posPd + 8).toNat = 0x00211008 := rfl
    have hpt : posPt.toNat = 0x00212000 := rfl
    have hpt8 : (posPt + 8).toNat = 0x00212008 := rfl
    exact validPvh_outside_writes p (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem readU64Phys_writeU64Phys_outside (pm : PhysMem) (wBase rBase v : UInt64)
    (hwNoWrap : wBase.toNat + 8 ≤ 2 ^ 64)
    (hrNoWrap : rBase.toNat + 8 ≤ 2 ^ 64)
    (hDisj : rBase.toNat + 8 ≤ wBase.toNat ∨ wBase.toNat + 8 ≤ rBase.toNat) :
    readU64Phys (writeU64Phys pm wBase v) rBase = readU64Phys pm rBase := by
  have hb : ∀ k : UInt64, k.toNat < 8 →
      writeU64Phys pm wBase v (rBase + k) = pm (rBase + k) := by
    intro k hk
    have hadd : (rBase + k).toNat = rBase.toNat + k.toNat := by
      change (rBase.toNat + k.toNat) % 2 ^ 64 = rBase.toNat + k.toNat
      exact Nat.mod_eq_of_lt (by omega)
    exact writeU64Phys_outside pm wBase v (rBase + k) hwNoWrap (by omega)
  have h0 : writeU64Phys pm wBase v rBase = pm rBase := by
    have h := hb 0 (by decide)
    rwa [u64_add_zero] at h
  unfold readU64Phys
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

-- Factored per-entry concrete PTE reads (using algebraic `writeU64Phys` lemmas — ZERO
-- monolithic `by decide` over `validPvhInitPhysMem`, strictly < 8 MiB `nanoda_bin` stack!).
private theorem validPvh_pml4_0 :
    ptMemOfPhys validPvhInitPhysMem posCr3 0 = mkTablePtrPte posPdpt := by
  unfold ptMemOfPhys validPvhInitPhysMem
  rw [show posCr3 + UInt64.ofNat (0 * 8) = posCr3 from by decide]
  rw [readU64Phys_writeU64Phys_outside _ (posPt + 8) posCr3 _ (by decide) (by decide) (by decide),
      readU64Phys_writeU64Phys_outside _ posPt posCr3 _ (by decide) (by decide) (by decide),
      readU64Phys_writeU64Phys_outside _ (posPd + 8) posCr3 _ (by decide) (by decide) (by decide),
      readU64Phys_writeU64Phys_outside _ posPdpt posCr3 _ (by decide) (by decide) (by decide),
      readU64Phys_writeU64Phys_eq _ posCr3 _ (by decide)]

private theorem validPvh_pdpt_0 :
    ptMemOfPhys validPvhInitPhysMem posPdpt 0 = mkTablePtrPte posPd := by
  unfold ptMemOfPhys validPvhInitPhysMem
  rw [show posPdpt + UInt64.ofNat (0 * 8) = posPdpt from by decide]
  rw [readU64Phys_writeU64Phys_outside _ (posPt + 8) posPdpt _ (by decide) (by decide) (by decide),
      readU64Phys_writeU64Phys_outside _ posPt posPdpt _ (by decide) (by decide) (by decide),
      readU64Phys_writeU64Phys_outside _ (posPd + 8) posPdpt _ (by decide) (by decide) (by decide),
      readU64Phys_writeU64Phys_eq _ posPdpt _ (by decide)]

private theorem validPvh_pd_1 :
    ptMemOfPhys validPvhInitPhysMem posPd 1 = mkTablePtrPte posPt := by
  unfold ptMemOfPhys validPvhInitPhysMem
  rw [show posPd + UInt64.ofNat (1 * 8) = posPd + 8 from by decide]
  rw [readU64Phys_writeU64Phys_outside _ (posPt + 8) (posPd + 8) _ (by decide) (by decide) (by decide),
      readU64Phys_writeU64Phys_outside _ posPt (posPd + 8) _ (by decide) (by decide) (by decide),
      readU64Phys_writeU64Phys_eq _ (posPd + 8) _ (by decide)]

private theorem validPvh_pt_0 :
    ptMemOfPhys validPvhInitPhysMem posPt 0 = mkRxPte posCodeVa := by
  unfold ptMemOfPhys validPvhInitPhysMem
  rw [show posPt + UInt64.ofNat (0 * 8) = posPt from by decide]
  rw [readU64Phys_writeU64Phys_outside _ (posPt + 8) posPt _ (by decide) (by decide) (by decide),
      readU64Phys_writeU64Phys_eq _ posPt _ (by decide)]

private theorem validPvh_pt_1 :
    ptMemOfPhys validPvhInitPhysMem posPt 1 = mkRwNxPte posDataVa := by
  unfold ptMemOfPhys validPvhInitPhysMem
  rw [show posPt + UInt64.ofNat (1 * 8) = posPt + 8 from by decide]
  exact readU64Phys_writeU64Phys_eq _ (posPt + 8) _ (by decide)

private theorem validPvh_pt_2 :
    ptMemOfPhys validPvhInitPhysMem posPt 2 = 0 :=
  validPvh_pt_eq_zero 2 (by decide) (by decide) (by decide)

private theorem validPvh_visited_pdpt_eq (f : UInt64) :
    IsVisitedPdpt validPvhInitPhysMem posCr3 f → f = posPdpt := by
  rintro ⟨i4, hi4, hp, hf⟩
  by_cases h0 : i4 = 0
  · subst h0
    rw [validPvh_pml4_0] at hf
    exact hf.trans (by decide)
  · rw [validPvh_pml4_eq_zero i4 hi4 h0] at hp
    exact absurd hp (by decide)

private theorem validPvh_visited_pd_eq (f : UInt64) :
    IsVisitedPd validPvhInitPhysMem posCr3 f → f = posPd := by
  rintro ⟨pdpt, hpdpt, i3, hi3, hp, hf⟩
  have hpdptEq := validPvh_visited_pdpt_eq pdpt hpdpt
  subst hpdptEq
  by_cases h0 : i3 = 0
  · subst h0
    rw [validPvh_pdpt_0] at hf
    exact hf.trans (by decide)
  · rw [validPvh_pdpt_eq_zero i3 hi3 h0] at hp
    exact absurd hp (by decide)

private theorem validPvh_visited_pt_eq (f : UInt64) :
    IsVisitedPt validPvhInitPhysMem posCr3 f → f = posPt := by
  rintro ⟨pd, hpd, i2, hi2, hp, _, hf⟩
  have hpdEq := validPvh_visited_pd_eq pd hpd
  subst hpdEq
  by_cases h1 : i2 = 1
  · subst h1
    rw [validPvh_pd_1] at hf
    exact hf.trans (by decide)
  · rw [validPvh_pd_eq_zero i2 hi2 h1] at hp
    exact absurd hp (by decide)

-- Factored per-level `walk4Level` reductions (keeps every proof term tiny for strict 8 MiB `nanoda_bin`!)
private theorem validPvh_walk_l4_none (va : UInt64) (h4 : vaPml4Idx va ≠ 0) :
    translate validPvhInitPhysMem posCr3 va = none := by
  unfold translate walk4Level
  dsimp only
  rw [validPvh_pml4_eq_zero (vaPml4Idx va) (vaPml4Idx_lt va) h4]
  rfl

private theorem validPvh_walk_step4 (va : UInt64) (h4 : vaPml4Idx va = 0) :
    translate validPvhInitPhysMem posCr3 va =
      let e3 := ptMemOfPhys validPvhInitPhysMem posPdpt (vaPdptIdx va)
      if !ptePresent e3 then none
      else
        let e2 := ptMemOfPhys validPvhInitPhysMem (pteFrameAddr e3) (vaPdIdx va)
        if !ptePresent e2 then none
        else if pteHuge2M e2 then
          some { physAddr := pteFrameAddr e2,
                 physByte := pteFrameAddr e2 ||| vaHuge2MOff va,
                 effWrite := pteWritable e3 && pteWritable e2,
                 effUser := false,
                 effExec := !pteNX e3 && !pteNX e2,
                 isHuge2M := true }
        else
          let e1 := ptMemOfPhys validPvhInitPhysMem (pteFrameAddr e2) (vaPtIdx va)
          if !ptePresent e1 then none
          else
            some { physAddr := pteFrameAddr e1,
                   physByte := pteFrameAddr e1 ||| vaPageOff va,
                   effWrite := pteWritable e3 && pteWritable e2 && pteWritable e1,
                   effUser := false,
                   effExec := !pteNX e3 && !pteNX e2 && !pteNX e1,
                   isHuge2M := false } := by
  unfold translate walk4Level
  dsimp only
  rw [h4, validPvh_pml4_0]
  have hp4 : ptePresent (mkTablePtrPte posPdpt) = true := by decide
  have hw4 : pteWritable (mkTablePtrPte posPdpt) = true := by decide
  have hu4 : pteUser (mkTablePtrPte posPdpt) = false := by decide
  have hnx4 : pteNX (mkTablePtrPte posPdpt) = false := by decide
  have hf4 : pteFrameAddr (mkTablePtrPte posPdpt) = posPdpt := by decide
  simp only [hp4, hw4, hu4, hnx4, hf4, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, Bool.true_and, Bool.false_and]

private theorem validPvh_walk_l3_none (va : UInt64) (h4 : vaPml4Idx va = 0) (h3 : vaPdptIdx va ≠ 0) :
    translate validPvhInitPhysMem posCr3 va = none := by
  rw [validPvh_walk_step4 va h4]
  dsimp only
  rw [validPvh_pdpt_eq_zero (vaPdptIdx va) (vaPdptIdx_lt va) h3]
  rfl

private theorem validPvh_walk_step3 (va : UInt64) (h4 : vaPml4Idx va = 0) (h3 : vaPdptIdx va = 0) :
    translate validPvhInitPhysMem posCr3 va =
      let e2 := ptMemOfPhys validPvhInitPhysMem posPd (vaPdIdx va)
      if !ptePresent e2 then none
      else if pteHuge2M e2 then
        some { physAddr := pteFrameAddr e2,
               physByte := pteFrameAddr e2 ||| vaHuge2MOff va,
               effWrite := pteWritable e2,
               effUser := false,
               effExec := !pteNX e2,
               isHuge2M := true }
      else
        let e1 := ptMemOfPhys validPvhInitPhysMem (pteFrameAddr e2) (vaPtIdx va)
        if !ptePresent e1 then none
        else
          some { physAddr := pteFrameAddr e1,
                 physByte := pteFrameAddr e1 ||| vaPageOff va,
                 effWrite := pteWritable e2 && pteWritable e1,
                 effUser := false,
                 effExec := !pteNX e2 && !pteNX e1,
                 isHuge2M := false } := by
  rw [validPvh_walk_step4 va h4]
  dsimp only
  rw [h3, validPvh_pdpt_0]
  have hp3 : ptePresent (mkTablePtrPte posPd) = true := by decide
  have hw3 : pteWritable (mkTablePtrPte posPd) = true := by decide
  have hnx3 : pteNX (mkTablePtrPte posPd) = false := by decide
  have hf3 : pteFrameAddr (mkTablePtrPte posPd) = posPd := by decide
  simp only [hp3, hw3, hnx3, hf3, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, Bool.true_and]

private theorem validPvh_walk_l2_none (va : UInt64)
    (h4 : vaPml4Idx va = 0) (h3 : vaPdptIdx va = 0) (h2 : vaPdIdx va ≠ 1) :
    translate validPvhInitPhysMem posCr3 va = none := by
  rw [validPvh_walk_step3 va h4 h3]
  dsimp only
  rw [validPvh_pd_eq_zero (vaPdIdx va) (vaPdIdx_lt va) h2]
  rfl

private theorem validPvh_walk_step2 (va : UInt64)
    (h4 : vaPml4Idx va = 0) (h3 : vaPdptIdx va = 0) (h2 : vaPdIdx va = 1) :
    translate validPvhInitPhysMem posCr3 va =
      let e1 := ptMemOfPhys validPvhInitPhysMem posPt (vaPtIdx va)
      if !ptePresent e1 then none
      else
        some { physAddr := pteFrameAddr e1,
               physByte := pteFrameAddr e1 ||| vaPageOff va,
               effWrite := pteWritable e1,
               effUser := false,
               effExec := !pteNX e1,
               isHuge2M := false } := by
  rw [validPvh_walk_step3 va h4 h3]
  dsimp only
  rw [h2, validPvh_pd_1]
  have hp2 : ptePresent (mkTablePtrPte posPt) = true := by decide
  have hh2 : pteHuge2M (mkTablePtrPte posPt) = false := by decide
  have hw2 : pteWritable (mkTablePtrPte posPt) = true := by decide
  have hnx2 : pteNX (mkTablePtrPte posPt) = false := by decide
  have hf2 : pteFrameAddr (mkTablePtrPte posPt) = posPt := by decide
  simp only [hp2, hh2, hw2, hnx2, hf2, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, Bool.true_and]

private theorem validPvh_translate_cases (va : UInt64) (res : WalkResult)
    (hw : translate validPvhInitPhysMem posCr3 va = some res) :
    (res.physAddr = posCodeVa ∧ res.effWrite = false ∧ res.effExec = true ∧ res.isHuge2M = false) ∨
    (res.physAddr = posDataVa ∧ res.effWrite = true ∧ res.effExec = false ∧ res.isHuge2M = false) := by
  by_cases h4 : vaPml4Idx va = 0
  · by_cases h3 : vaPdptIdx va = 0
    · by_cases h2 : vaPdIdx va = 1
      · rw [validPvh_walk_step2 va h4 h3 h2] at hw
        dsimp only at hw
        by_cases h10 : vaPtIdx va = 0
        · rw [h10, validPvh_pt_0] at hw
          have hp1 : ptePresent (mkRxPte posCodeVa) = true := by decide
          rw [hp1] at hw
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hw
          subst hw
          left; dsimp only
          exact ⟨by decide, by decide, by decide, rfl⟩
        · by_cases h11 : vaPtIdx va = 1
          · rw [h11, validPvh_pt_1] at hw
            have hp1 : ptePresent (mkRwNxPte posDataVa) = true := by decide
            rw [hp1] at hw
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hw
            subst hw
            right; dsimp only
            exact ⟨by decide, by decide, by decide, rfl⟩
          · rw [validPvh_pt_eq_zero (vaPtIdx va) (vaPtIdx_lt va) h10 h11] at hw
            simp only [show ptePresent 0 = false from rfl, Bool.not_false, ↓reduceIte] at hw
            cases hw
      · rw [validPvh_walk_l2_none va h4 h3 h2] at hw; cases hw
    · rw [validPvh_walk_l3_none va h4 h3] at hw; cases hw
  · rw [validPvh_walk_l4_none va h4] at hw; cases hw

private theorem validPvh_guard_unmapped :
    translate validPvhInitPhysMem posCr3 posGuardVa = none := by
  rw [validPvh_walk_step2 posGuardVa (by decide) (by decide) (by decide)]
  dsimp only
  rw [show vaPtIdx posGuardVa = 2 from by decide, validPvh_pt_2]
  rfl

private theorem validPvh_translate_data :
    translate validPvhInitPhysMem posCr3 posDataVa =
      some { physAddr := posDataVa, physByte := posDataVa,
             effWrite := true, effUser := false, effExec := false, isHuge2M := false } := by
  rw [validPvh_walk_step2 posDataVa (by decide) (by decide) (by decide)]
  dsimp only
  rw [show vaPtIdx posDataVa = 1 from by decide, validPvh_pt_1]
  decide

private theorem validPvh_inv : StrictRoPtAuditInv validPvhInitPhysMem posCr3 posGuardVa := by
  refine {
    cr3Aligned := by decide
    ptFramesAligned := ?_
    hugeLeavesAligned := ?_
    noRecursive := ?_
    zeroWritablePtOverlap := ?_
    wx := ?_
    guardUnmapped := validPvh_guard_unmapped
  }
  · intro f hf
    rcases hf with rfl | hpdpt | hpd | hpt
    · exact ⟨by decide, by decide⟩
    · rw [validPvh_visited_pdpt_eq f hpdpt]; exact ⟨by decide, by decide⟩
    · rw [validPvh_visited_pd_eq f hpd]; exact ⟨by decide, by decide⟩
    · rw [validPvh_visited_pt_eq f hpt]; exact ⟨by decide, by decide⟩
  · intro va res hw hhuge
    rcases validPvh_translate_cases va res hw with ⟨_, _, _, hnh⟩ | ⟨_, _, _, hnh⟩
    · rw [hnh] at hhuge; cases hhuge
    · rw [hnh] at hhuge; cases hhuge
  · refine ⟨?_, ?_, ?_⟩
    · intro f hf; rw [validPvh_visited_pdpt_eq f hf]; decide
    · intro f hf
      rw [validPvh_visited_pd_eq f hf]
      refine ⟨by decide, fun hpdpt => ?_⟩
      have h := validPvh_visited_pdpt_eq posPd hpdpt
      exact absurd h (by decide)
    · intro f hf
      rw [validPvh_visited_pt_eq f hf]
      refine ⟨by decide, fun hpdpt => ?_, fun hpd => ?_⟩
      · exact absurd (validPvh_visited_pdpt_eq posPt hpdpt) (by decide)
      · exact absurd (validPvh_visited_pd_eq posPt hpd) (by decide)
  · intro va res hw hwr f p hf hinPhys hinFrame
    rcases validPvh_translate_cases va res hw with ⟨_, hnw, _, _⟩ | ⟨hpa, _, _, hnh⟩
    · rw [hnw] at hwr; cases hwr
    · unfold inPhysRange coveredPhysRange pageSizeOf at hinPhys
      rw [hnh, hpa] at hinPhys
      simp only [Bool.false_eq_true, ↓reduceIte] at hinPhys
      unfold inFrame4k at hinFrame
      have hdata : posDataVa.toNat = 0x00201000 := rfl
      rw [hdata] at hinPhys
      rcases hf with rfl | hpdpt | hpd | hpt
      · have : posCr3.toNat = 0x0020f000 := rfl; omega
      · rw [validPvh_visited_pdpt_eq f hpdpt] at hinFrame
        have : posPdpt.toNat = 0x00210000 := rfl; omega
      · rw [validPvh_visited_pd_eq f hpd] at hinFrame
        have : posPd.toNat = 0x00211000 := rfl; omega
      · rw [validPvh_visited_pt_eq f hpt] at hinFrame
        have : posPt.toNat = 0x00212000 := rfl; omega
  · intro va res hw ⟨hwr, hex⟩
    rcases validPvh_translate_cases va res hw with ⟨_, hnw, _, _⟩ | ⟨_, _, hne, _⟩
    · rw [hnw] at hwr; cases hwr
    · rw [hne] at hex; cases hex

def validPvhAfterDataStore : PhysMem :=
  writeU8Phys validPvhInitPhysMem posDataVa 0x42

private theorem execRing0Stores_single_of_translate (cr3 va : UInt64) (val : UInt8) (pm : PhysMem)
    (res : WalkResult) (htr : translate pm cr3 va = some res) (hwr : res.effWrite = true) :
    execRing0Stores cr3 [⟨va, val⟩] pm = some (writeU8Phys pm res.physByte val) := by
  unfold execRing0Stores execRing0Store
  rw [htr]
  simp only [hwr, ↓reduceIte]
  rfl

private theorem validPvh_exec_data :
    execRing0Stores posCr3 [⟨posDataVa, 0x42⟩] validPvhInitPhysMem = some validPvhAfterDataStore :=
  execRing0Stores_single_of_translate posCr3 posDataVa 0x42 validPvhInitPhysMem _
    validPvh_translate_data rfl

/-- **Positive Non-Vacuity Witness (`pos_valid_pvh_ro_pt_nonvacuous`, `[R2-P1-5]`)**:
Constructively proves that `StrictRoPtAuditInv` is NON-VACUOUSLY inhabited by a real 4-level
PVH page-table hierarchy (`validPvhInitPhysMem`, `posCr3 % 4096 = 0`) with:
- an R+X code page (`0x200000`),
- an RW+NX data page (`0x201000`, disjoint from all 4 visited PT frames `0x20f000..0x212000`),
- an unmapped `P = 0` stack guard page (`0x202000`),
AND demonstrates a permitted Ring-0 store `[⟨posDataVa, 0x42⟩]` executing cleanly to `pm1`
with `pm1 posDataVa = 0x42`, leaving every visited PT frame byte-for-byte unchanged,
preserving `translate pm1 posCr3 va = translate validPvhInitPhysMem posCr3 va` for ALL `va`,
and preserving `StrictRoPtAuditInv pm1 posCr3 posGuardVa`! -/
theorem pos_valid_pvh_ro_pt_nonvacuous :
    posCr3.toNat % 4096 = 0 ∧
    StrictRoPtAuditInv validPvhInitPhysMem posCr3 posGuardVa ∧
    ∃ pm1 : PhysMem,
      execRing0Stores posCr3 [⟨posDataVa, 0x42⟩] validPvhInitPhysMem = some pm1 ∧
      pm1 posDataVa = 0x42 ∧
      (∀ f : UInt64, IsVisitedPtFrame validPvhInitPhysMem posCr3 f →
        ∀ p : UInt64, inFrame4k p f → pm1 p = validPvhInitPhysMem p) ∧
      (∀ va : UInt64, translate pm1 posCr3 va = translate validPvhInitPhysMem posCr3 va) ∧
      StrictRoPtAuditInv pm1 posCr3 posGuardVa := by
  have ⟨hFrame, hTrans, hInv1⟩ :=
    ro_pt_frames_immutable_under_ring0_writes posCr3 posGuardVa [⟨posDataVa, 0x42⟩]
      validPvhInitPhysMem validPvhAfterDataStore validPvh_inv validPvh_exec_data
  have hVal : validPvhAfterDataStore posDataVa = 0x42 :=
    writeU8Phys_eq validPvhInitPhysMem posDataVa 0x42
  exact ⟨by decide, validPvh_inv, validPvhAfterDataStore, validPvh_exec_data, hVal, hFrame, hTrans, hInv1⟩

end NobleRoPtImmutabilitySem
