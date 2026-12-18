/-
  X86_64PageTableTsoSem.lean

  Round 5 Track 6:
  - Part A: seL4-Grade 4-Level x86-64 Hardware Page-Table (`PML4 -> PDPT -> PD -> PT`)
    W^X, Guard-Page, CR3 Domain Isolation, and `LendMut` Exclusive Transfer Semantics,
    aligned directly with `crates/noble-lower/src/pure_noble_os.rs`.
  - Part B: Multi-Core x86-TSO Store-Buffer Machine & ARMv8 Release-Acquire
    Cross-Core SPSC Lock-Free Ring-Buffer Soundness (`os_linear_ring` / `os_smp_sched`).
  - Part C: AMD Zen 3–5 Page-Walk, Split-TLB & Shootdown Weak-Memory Disclosure
    (Apache-2.0 attribution to `anthropics/rattle` `x86-model`, `MEMORY.md` #33/#34/#36,
    `ERRATA.md` 1617/1621/1718, `X86/Chip/Standing.lean`): explicitly models
    `loadPassesWalk` (bypassing `LFENCE`), split I-TLB/D-TLB stale entries surviving
    `#PF`, and Zen 5 erratum 1718 (`INVLPGB`/`TLBSYNC`) without ever assuming
    `withOrderedShootdowns`.

  Verification invariants:
  - Pure Lean 4.35 kernel, 0 `sorryAx`, 0 `admit`, 0 custom `axiom`.
  - Axioms strictly a subset of `["propext", "Classical.choice", "Quot.sound"]`.
  - Modular, shallow proof terms for `nanoda_bin` under strict `ulimit -s 8192` (8 MiB stack)
    and `leanchecker-paranoid --fresh`.
-/

namespace X86_64PageTableTsoSem

-- ============================================================================
-- PART A: 4-Level x86-64 Hardware Page-Table W^X, Guard-Page & CR3 Isolation
-- ============================================================================

/-- Hardware 64-bit PTE flags (Intel SDM Vol. 3A / AMD64 APM Vol. 2). -/
def PTE_PRESENT   : UInt64 := 0x0000000000000001
def PTE_WRITABLE  : UInt64 := 0x0000000000000002
def PTE_USER      : UInt64 := 0x0000000000000004
def PTE_PS_2M     : UInt64 := 0x0000000000000080
def PTE_NX        : UInt64 := 0x8000000000000000
def PTE_ADDR_MASK : UInt64 := 0x000FFFFFFFFFF000
def PAGE_SIZE     : UInt64 := 0x0000000000001000

/-- Concrete Noble Pure OS PVH static 4-level page-table addresses
    matching `crates/noble-lower/src/pure_noble_os.rs`. -/
def RX_LOAD_VADDR     : UInt64 := 0x00200000
def PML4_VADDR        : UInt64 := 0x0020C000
def PDPT_VADDR        : UInt64 := 0x0020D000
def PD_VADDR          : UInt64 := 0x0020E000
def PT_VADDR          : UInt64 := 0x0020F000
def STACK_GUARD_VADDR : UInt64 := 0x0021B000

/-- PTE flag decoders. -/
def ptePresent   (e : UInt64) : Bool   := (e &&& PTE_PRESENT) != 0
def pteWritable  (e : UInt64) : Bool   := (e &&& PTE_WRITABLE) != 0
def pteUser      (e : UInt64) : Bool   := (e &&& PTE_USER) != 0
def pteHuge2M    (e : UInt64) : Bool   := (e &&& PTE_PS_2M) != 0
def pteNX        (e : UInt64) : Bool   := (e &&& PTE_NX) != 0
def pteFrameAddr (e : UInt64) : UInt64 := e &&& PTE_ADDR_MASK

/-- Canonical x86-64 4-level virtual address index extraction (9 bits per level). -/
def vaPml4Idx   (va : UInt64) : Nat    := ((va >>> 39) &&& 0x1FF).toNat
def vaPdptIdx   (va : UInt64) : Nat    := ((va >>> 30) &&& 0x1FF).toNat
def vaPdIdx     (va : UInt64) : Nat    := ((va >>> 21) &&& 0x1FF).toNat
def vaPtIdx     (va : UInt64) : Nat    := ((va >>> 12) &&& 0x1FF).toNat
def vaPageOff   (va : UInt64) : UInt64 := va &&& 0xFFF
def vaHuge2MOff (va : UInt64) : UInt64 := va &&& 0x1FFFFF

/-- Physical page-table memory: maps (table base physical address, entry index 0..511) -> 64-bit PTE. -/
abbrev PageTableMem := UInt64 → Nat → UInt64

/-- Result of a successful hardware 4-level page-table walk. -/
structure WalkResult where
  physAddr : UInt64
  physByte : UInt64
  effWrite : Bool
  effUser  : Bool
  effExec  : Bool
  isHuge2M : Bool
  deriving DecidableEq, Repr

/-- Exact x86-64 4-level hardware page-table walk (`PML4 -> PDPT -> PD -> PT`),
    supporting 2 MiB PD huge pages (`PS=1`) and 4 KiB PT leaf pages.
    Effective hardware permissions combine all visited levels:
    - `effWrite` = conjunction of `RW` bits across all levels
    - `effUser`  = conjunction of `US` bits across all levels
    - `effExec`  = conjunction of `¬NX` bits across all levels (with `EFER.NXE=1`)
    Returns `none` on any non-present (`P=0`) entry (hardware `#PF` Page Fault). -/
def walk4Level (mem : PageTableMem) (cr3 : UInt64) (va : UInt64) : Option WalkResult :=
  let e4 := mem cr3 (vaPml4Idx va)
  if !ptePresent e4 then
    none
  else
    let e3 := mem (pteFrameAddr e4) (vaPdptIdx va)
    if !ptePresent e3 then
      none
    else
      let e2 := mem (pteFrameAddr e3) (vaPdIdx va)
      if !ptePresent e2 then
        none
      else if pteHuge2M e2 then
        let base := pteFrameAddr e2
        some {
          physAddr := base
          physByte := base ||| vaHuge2MOff va
          effWrite := pteWritable e4 && pteWritable e3 && pteWritable e2
          effUser  := pteUser e4 && pteUser e3 && pteUser e2
          effExec  := !pteNX e4 && !pteNX e3 && !pteNX e2
          isHuge2M := true
        }
      else
        let e1 := mem (pteFrameAddr e2) (vaPtIdx va)
        if !ptePresent e1 then
          none
        else
          let base := pteFrameAddr e1
          some {
            physAddr := base
            physByte := base ||| vaPageOff va
            effWrite := pteWritable e4 && pteWritable e3 && pteWritable e2 && pteWritable e1
            effUser  := pteUser e4 && pteUser e3 && pteUser e2 && pteUser e1
            effExec  := !pteNX e4 && !pteNX e3 && !pteNX e2 && !pteNX e1
            isHuge2M := false
          }

/-- A leaf PTE satisfies strict W^X iff whenever `P=1`, it is NOT both `RW=1` and `NX=0`. -/
def validWxLeafPte (e : UInt64) : Prop :=
  ptePresent e = true → ¬ (pteWritable e = true ∧ pteNX e = false)

/-- Configuration of a Noble hardware page-table domain (CR3 root + declared guard pages). -/
structure NoblePageTableConfig where
  cr3        : UInt64
  guardPages : List UInt64
  deriving DecidableEq, Repr

/-- Hardware validity predicate for a Noble 4-level page-table root:
    1. Every reachable 2 MiB huge leaf PTE satisfies `validWxLeafPte`.
    2. Every reachable 4 KiB PT leaf PTE satisfies `validWxLeafPte`.
    3. Every declared guard page resolves to `none` (hardware `#PF`). -/
def validNoblePageTable (mem : PageTableMem) (cfg : NoblePageTableConfig) : Prop :=
  (∀ va : UInt64,
    let e4 := mem cfg.cr3 (vaPml4Idx va)
    let e3 := mem (pteFrameAddr e4) (vaPdptIdx va)
    let e2 := mem (pteFrameAddr e3) (vaPdIdx va)
    ptePresent e4 = true →
    ptePresent e3 = true →
    ptePresent e2 = true →
    if pteHuge2M e2 then
      validWxLeafPte e2
    else
      validWxLeafPte (mem (pteFrameAddr e2) (vaPtIdx va))) ∧
  (∀ g : UInt64, g ∈ cfg.guardPages → walk4Level mem cfg.cr3 g = none)

-- ----------------------------------------------------------------------------
-- Theorem A.1: Strict Hardware W^X (`pt_strict_wx`)
-- ----------------------------------------------------------------------------

/-- For every virtual address `va` mapped under a valid Noble page table,
    hardware effective permissions NEVER allow both Writable and Executable. -/
theorem pt_strict_wx
    (mem : PageTableMem) (cfg : NoblePageTableConfig) (va : UInt64) (res : WalkResult)
    (hValid : validNoblePageTable mem cfg)
    (hWalk : walk4Level mem cfg.cr3 va = some res) :
    ¬ (res.effWrite = true ∧ res.effExec = true) := by
  unfold walk4Level at hWalk
  dsimp only at hWalk
  have hLeaf := hValid.1 va
  dsimp only at hLeaf
  cases hP4 : ptePresent (mem cfg.cr3 (vaPml4Idx va)) with
  | false => simp [hP4] at hWalk
  | true =>
    simp only [hP4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
    cases hP3 : ptePresent (mem (pteFrameAddr (mem cfg.cr3 (vaPml4Idx va))) (vaPdptIdx va)) with
    | false => simp [hP3] at hWalk
    | true =>
      simp only [hP3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
      cases hP2 : ptePresent (mem (pteFrameAddr (mem (pteFrameAddr (mem cfg.cr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) with
      | false => simp [hP2] at hWalk
      | true =>
        simp only [hP2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
        have hLeaf2 := hLeaf hP4 hP3 hP2
        cases hHuge : pteHuge2M (mem (pteFrameAddr (mem (pteFrameAddr (mem cfg.cr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) with
        | true =>
          simp only [hHuge, ↓reduceIte, Option.some.injEq] at hWalk hLeaf2
          subst hWalk
          intro ⟨hW, hE⟩
          have hW2 : pteWritable (mem (pteFrameAddr (mem (pteFrameAddr (mem cfg.cr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) = true := by
            simp only [Bool.and_eq_true] at hW
            exact hW.2
          have hNX2 : pteNX (mem (pteFrameAddr (mem (pteFrameAddr (mem cfg.cr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) = false := by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hE
            exact hE.2
          exact hLeaf2 hP2 ⟨hW2, hNX2⟩
        | false =>
          simp only [hHuge, Bool.false_eq_true, ↓reduceIte] at hWalk hLeaf2
          cases hP1 : ptePresent (mem (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem cfg.cr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va))) (vaPtIdx va)) with
          | false => simp [hP1] at hWalk
          | true =>
            simp only [hP1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hWalk
            subst hWalk
            intro ⟨hW, hE⟩
            have hW1 : pteWritable (mem (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem cfg.cr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va))) (vaPtIdx va)) = true := by
              simp only [Bool.and_eq_true] at hW
              exact hW.2
            have hNX1 : pteNX (mem (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem cfg.cr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va))) (vaPtIdx va)) = false := by
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hE
              exact hE.2
            exact hLeaf2 hP1 ⟨hW1, hNX1⟩

-- ----------------------------------------------------------------------------
-- Theorem A.2: Guard Pages Always Unmapped (`pt_guard_pages_unmapped`)
-- ----------------------------------------------------------------------------

/-- Every declared guard page in a valid Noble page table resolves to hardware PageFault (`none`). -/
theorem pt_guard_pages_unmapped
    (mem : PageTableMem) (cfg : NoblePageTableConfig) (g : UInt64)
    (hValid : validNoblePageTable mem cfg)
    (hGuard : g ∈ cfg.guardPages) :
    walk4Level mem cfg.cr3 g = none :=
  hValid.2 g hGuard

-- ----------------------------------------------------------------------------
-- Concrete Noble OS 4 KiB Page-Table Builder (`pure_noble_os.rs`)
-- ----------------------------------------------------------------------------

/-- Concrete PTE constructors matching `crates/noble-lower/src/pure_noble_os.rs`. -/
def mkRxPte (paddr : UInt64) : UInt64 :=
  (paddr &&& PTE_ADDR_MASK) ||| PTE_PRESENT

def mkRwNxPte (paddr : UInt64) : UInt64 :=
  (paddr &&& PTE_ADDR_MASK) ||| (PTE_PRESENT ||| PTE_WRITABLE ||| PTE_NX)

def mkGuardPte : UInt64 := 0

def mkHuge2mRwNxPte (paddr : UInt64) : UInt64 :=
  (paddr &&& PTE_ADDR_MASK) ||| (PTE_PRESENT ||| PTE_WRITABLE ||| PTE_PS_2M ||| PTE_NX)

def mkTablePtrPte (tableAddr : UInt64) : UInt64 :=
  (tableAddr &&& PTE_ADDR_MASK) ||| (PTE_PRESENT ||| PTE_WRITABLE)

private theorem uint64_and_or_distrib (a b c : UInt64) :
    (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.and_or_distrib_right

private theorem uint64_and_assoc (a b c : UInt64) :
    (a &&& b) &&& c = a &&& (b &&& c) := by
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.and_assoc a.toBitVec b.toBitVec c.toBitVec

private theorem uint64_and_zero (a : UInt64) : a &&& 0 = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.and_zero

private theorem uint64_zero_or (a : UInt64) : 0 ||| a = a := by
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.zero_or

theorem validWxLeafPte_mkRxPte (paddr : UInt64) : validWxLeafPte (mkRxPte paddr) := by
  intro _ ⟨hW, _⟩
  unfold pteWritable mkRxPte at hW
  rw [uint64_and_or_distrib, uint64_and_assoc] at hW
  have h1 : PTE_ADDR_MASK &&& PTE_WRITABLE = 0 := by decide
  have h2 : PTE_PRESENT &&& PTE_WRITABLE = 0 := by decide
  rw [h1, h2, uint64_and_zero, uint64_zero_or] at hW
  exact Bool.false_ne_true hW

theorem validWxLeafPte_mkRwNxPte (paddr : UInt64) : validWxLeafPte (mkRwNxPte paddr) := by
  intro _ ⟨_, hNX⟩
  unfold pteNX mkRwNxPte at hNX
  rw [uint64_and_or_distrib, uint64_and_assoc] at hNX
  have h1 : PTE_ADDR_MASK &&& PTE_NX = 0 := by decide
  have h2 : (PTE_PRESENT ||| PTE_WRITABLE ||| PTE_NX) &&& PTE_NX = PTE_NX := by decide
  rw [h1, h2, uint64_and_zero, uint64_zero_or] at hNX
  have h3 : (PTE_NX != 0) = true := by decide
  rw [h3] at hNX
  exact Bool.false_ne_true hNX.symm

theorem validWxLeafPte_mkHuge2mRwNxPte (paddr : UInt64) : validWxLeafPte (mkHuge2mRwNxPte paddr) := by
  intro _ ⟨_, hNX⟩
  unfold pteNX mkHuge2mRwNxPte at hNX
  rw [uint64_and_or_distrib, uint64_and_assoc] at hNX
  have h1 : PTE_ADDR_MASK &&& PTE_NX = 0 := by decide
  have h2 : (PTE_PRESENT ||| PTE_WRITABLE ||| PTE_PS_2M ||| PTE_NX) &&& PTE_NX = PTE_NX := by decide
  rw [h1, h2, uint64_and_zero, uint64_zero_or] at hNX
  have h3 : (PTE_NX != 0) = true := by decide
  rw [h3] at hNX
  exact Bool.false_ne_true hNX.symm

theorem validWxLeafPte_mkGuardPte : validWxLeafPte mkGuardPte := by
  intro hP
  have h0 : ptePresent mkGuardPte = false := by decide
  rw [h0] at hP
  exact absurd hP Bool.false_ne_true

/-- Concrete 4-level Noble Pure OS static page tables matching
    `populate_static_wx_page_tables_and_gdt` in `crates/noble-lower/src/pure_noble_os.rs`:
    - `PML4[0]` -> `PDPT_VADDR` (P=1, RW=1, NX=0)
    - `PDPT[0]` -> `PD_VADDR` (P=1, RW=1, NX=0)
    - `PD[0]`   -> 2 MiB huge page at `0x0` (P=1, RW=1, PS=1, NX=1)
    - `PD[1]`   -> `PT_VADDR` (P=1, RW=1, NX=0)
    - `PT[0..11]`  (`0x0020_0000..0x0020_C000`): strict R+X (`P=1, RW=0, NX=0`)
    - `PT[12..26]` (`0x0020_C000..0x0021_B000`): strict R+W+NX (`P=1, RW=1, NX=1`)
    - `PT[27]`     (`0x0021_B000`): UNMAPPED `P=0` hardware stack guard page
    - `PT[28..31]` (`0x0021_C000..0x0022_0000`): 16 KiB Ring-0 stack, strict R+W+NX -/
def nobleOsPageTableMem : PageTableMem := fun tableBase idx =>
  if tableBase == PML4_VADDR then
    if idx == 0 then mkTablePtrPte PDPT_VADDR else 0
  else if tableBase == PDPT_VADDR then
    if idx == 0 then mkTablePtrPte PD_VADDR else 0
  else if tableBase == PD_VADDR then
    if idx == 0 then mkHuge2mRwNxPte 0
    else if idx == 1 then mkTablePtrPte PT_VADDR
    else 0
  else if tableBase == PT_VADDR then
    let paddr := RX_LOAD_VADDR + UInt64.ofNat (idx * 4096)
    if idx < 12 then mkRxPte paddr
    else if idx < 27 then mkRwNxPte paddr
    else if idx == 27 then mkGuardPte
    else if idx < 32 then mkRwNxPte paddr
    else 0
  else
    0

def nobleOsPageTableConfig : NoblePageTableConfig :=
  { cr3 := PML4_VADDR, guardPages := [STACK_GUARD_VADDR] }

theorem nobleOs_stack_guard_faults :
    walk4Level nobleOsPageTableMem PML4_VADDR STACK_GUARD_VADDR = none := by
  decide

private theorem nobleOs_pt_entry_valid (idx : Nat) :
    validWxLeafPte (nobleOsPageTableMem PT_VADDR idx) := by
  unfold nobleOsPageTableMem
  have h1 : (PT_VADDR == PML4_VADDR) = false := by decide
  have h2 : (PT_VADDR == PDPT_VADDR) = false := by decide
  have h3 : (PT_VADDR == PD_VADDR) = false := by decide
  simp only [h1, h2, h3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  split
  · exact validWxLeafPte_mkRxPte _
  · split
    · exact validWxLeafPte_mkRwNxPte _
    · split
      · exact validWxLeafPte_mkGuardPte
      · split
        · exact validWxLeafPte_mkRwNxPte _
        · exact validWxLeafPte_mkGuardPte

theorem nobleOsPageTable_valid :
    validNoblePageTable nobleOsPageTableMem nobleOsPageTableConfig := by
  constructor
  · intro va
    dsimp only [nobleOsPageTableConfig]
    by_cases h4 : vaPml4Idx va = 0
    · have hE4 : nobleOsPageTableMem PML4_VADDR (vaPml4Idx va) = mkTablePtrPte PDPT_VADDR := by
        unfold nobleOsPageTableMem; simp [h4]
      rw [hE4]
      have hFrame4 : pteFrameAddr (mkTablePtrPte PDPT_VADDR) = PDPT_VADDR := by decide
      rw [hFrame4]
      by_cases h3 : vaPdptIdx va = 0
      · have hE3 : nobleOsPageTableMem PDPT_VADDR (vaPdptIdx va) = mkTablePtrPte PD_VADDR := by
          unfold nobleOsPageTableMem
          have hNe : (PDPT_VADDR == PML4_VADDR) = false := by decide
          simp [hNe, h3]
        rw [hE3]
        have hFrame3 : pteFrameAddr (mkTablePtrPte PD_VADDR) = PD_VADDR := by decide
        rw [hFrame3]
        by_cases h20 : vaPdIdx va = 0
        · have hE2 : nobleOsPageTableMem PD_VADDR (vaPdIdx va) = mkHuge2mRwNxPte 0 := by
            unfold nobleOsPageTableMem
            have h1 : (PD_VADDR == PML4_VADDR) = false := by decide
            have h2 : (PD_VADDR == PDPT_VADDR) = false := by decide
            simp [h1, h2, h20]
          rw [hE2]
          intro _ _ _
          have hHuge0 : pteHuge2M (mkHuge2mRwNxPte 0) = true := by decide
          rw [hHuge0]
          exact validWxLeafPte_mkHuge2mRwNxPte 0
        · by_cases h21 : vaPdIdx va = 1
          · have hE2 : nobleOsPageTableMem PD_VADDR (vaPdIdx va) = mkTablePtrPte PT_VADDR := by
              unfold nobleOsPageTableMem
              have h1 : (PD_VADDR == PML4_VADDR) = false := by decide
              have h2 : (PD_VADDR == PDPT_VADDR) = false := by decide
              simp [h1, h2, h21]
            rw [hE2]
            intro _ _ _
            have hNotHuge : pteHuge2M (mkTablePtrPte PT_VADDR) = false := by decide
            have hFrame2 : pteFrameAddr (mkTablePtrPte PT_VADDR) = PT_VADDR := by decide
            rw [hNotHuge, hFrame2]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact nobleOs_pt_entry_valid (vaPtIdx va)
          · have hE2 : nobleOsPageTableMem PD_VADDR (vaPdIdx va) = 0 := by
              unfold nobleOsPageTableMem
              have h1 : (PD_VADDR == PML4_VADDR) = false := by decide
              have h2 : (PD_VADDR == PDPT_VADDR) = false := by decide
              simp [h1, h2, h20, h21]
            rw [hE2]
            intro _ _ hP2
            have h0 : ptePresent 0 = false := by decide
            rw [h0] at hP2
            exact absurd hP2 Bool.false_ne_true
      · have hE3 : nobleOsPageTableMem PDPT_VADDR (vaPdptIdx va) = 0 := by
          unfold nobleOsPageTableMem
          have hNe : (PDPT_VADDR == PML4_VADDR) = false := by decide
          simp [hNe, h3]
        rw [hE3]
        intro _ hP3 _
        have h0 : ptePresent 0 = false := by decide
        rw [h0] at hP3
        exact absurd hP3 Bool.false_ne_true
    · have hE4 : nobleOsPageTableMem PML4_VADDR (vaPml4Idx va) = 0 := by
        unfold nobleOsPageTableMem; simp [h4]
      rw [hE4]
      intro hP4 _ _
      have h0 : ptePresent 0 = false := by decide
      rw [h0] at hP4
      exact absurd hP4 Bool.false_ne_true
  · intro g hg
    dsimp only [nobleOsPageTableConfig] at hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact nobleOs_stack_guard_faults

-- ----------------------------------------------------------------------------
-- Theorem A.3: CR3 Domain Isolation & `LendMut` Exclusive Transfer
-- (Mixed 4 KiB / 2 MiB Physical Byte-Range Disjointness)
-- ----------------------------------------------------------------------------

/-- Size in bytes of a hardware page-table leaf mapping (2 MiB huge page vs 4 KiB page). -/
def pageSizeOf (res : WalkResult) : Nat :=
  if res.isHuge2M then 2097152 else 4096

/-- Half-open covered physical byte interval `[physAddr, physAddr + pageSize)` of a walk result. -/
def coveredPhysRange (res : WalkResult) : Nat × Nat :=
  (res.physAddr.toNat, res.physAddr.toNat + pageSizeOf res)

/-- Physical byte `p` is covered by the leaf mapping `res`. -/
def inPhysRange (p : Nat) (res : WalkResult) : Prop :=
  (coveredPhysRange res).1 ≤ p ∧ p < (coveredPhysRange res).2

/-- Two half-open physical byte intervals `[a1, b1)` and `[a2, b2)` are disjoint. -/
def rangesDisjoint (r1 r2 : Nat × Nat) : Prop :=
  r1.2 ≤ r2.1 ∨ r2.2 ≤ r1.1

/-- Two physical byte-set predicates are disjoint iff no physical byte belongs to both. -/
def DisjointPhysByteSets (r1 r2 : Nat → Prop) : Prop :=
  ∀ p : Nat, r1 p → ¬ r2 p

/-- Every writable mapping under `cr3` (whether 4 KiB or 2 MiB) covers only physical bytes
    within `range`. -/
def DomainWritableBytesIn (mem : PageTableMem) (cr3 : UInt64) (range : Nat → Prop) : Prop :=
  ∀ va res, walk4Level mem cr3 va = some res → res.effWrite = true →
    ∀ p : Nat, inPhysRange p res → range p

/-- Two distinct SIP CR3 roots built with disjoint physical byte sets share ZERO
    writable physical bytes across both 4 KiB and 2 MiB mappings. -/
theorem pt_cr3_domain_isolation
    (mem : PageTableMem) (cr3_1 cr3_2 : UInt64) (r1 r2 : Nat → Prop)
    (hBound1 : DomainWritableBytesIn mem cr3_1 r1)
    (hBound2 : DomainWritableBytesIn mem cr3_2 r2)
    (hDisj : DisjointPhysByteSets r1 r2)
    (va1 va2 : UInt64) (res1 res2 : WalkResult)
    (hWalk1 : walk4Level mem cr3_1 va1 = some res1)
    (hWalk2 : walk4Level mem cr3_2 va2 = some res2)
    (hW1 : res1.effWrite = true)
    (hW2 : res2.effWrite = true) :
    ∀ p : Nat, inPhysRange p res1 → inPhysRange p res2 → False := by
  intro p hp1 hp2
  have hr1 : r1 p := hBound1 va1 res1 hWalk1 hW1 p hp1
  have hr2 : r2 p := hBound2 va2 res2 hWalk2 hW2 p hp2
  exact hDisj p hr1 hr2

/-- Exclusive `LendMut` capability transfer between two SIP CR3 domains:
    revokes the donor's mapping at `donorVa` (setting its leaf PTE to `0`) and grants
    the recipient exclusive RW+NX access to `framePhys` at `recipVa`. -/
structure LendMutTransfer where
  donorCr3      : UInt64
  donorPtBase   : UInt64
  donorVa       : UInt64
  recipCr3      : UInt64
  recipPtBase   : UInt64
  recipVa       : UInt64
  framePhys     : UInt64
  deriving DecidableEq, Repr

/-- Apply a `LendMut` capability transfer to page-table memory:
    1. Revokes donor's leaf PTE (`mkGuardPte = 0`, `P=0`).
    2. Installs exclusive RW+NX leaf PTE (`mkRwNxPte framePhys`) in recipient's PT. -/
def applyLendMut (mem : PageTableMem) (t : LendMutTransfer) : PageTableMem :=
  fun tableBase idx =>
    if tableBase == t.donorPtBase && idx == vaPtIdx t.donorVa then
      mkGuardPte
    else if tableBase == t.recipPtBase && idx == vaPtIdx t.recipVa then
      mkRwNxPte t.framePhys
    else
      mem tableBase idx

private theorem applyLendMut_eq_of_ne (mem : PageTableMem) (t : LendMutTransfer)
    (tb : UInt64) (idx : Nat)
    (h1 : tb ≠ t.donorPtBase) (h2 : tb ≠ t.recipPtBase) :
    applyLendMut mem t tb idx = mem tb idx := by
  unfold applyLendMut
  have hb1 : (tb == t.donorPtBase) = false := beq_false_of_ne h1
  have hb2 : (tb == t.recipPtBase) = false := beq_false_of_ne h2
  simp [hb1, hb2]

private theorem ptePresent_mkGuardPte : ptePresent mkGuardPte = false := by decide

private theorem pteFrameAddr_mkRwNxPte (paddr : UInt64)
    (hAlign : paddr &&& PTE_ADDR_MASK = paddr) :
    pteFrameAddr (mkRwNxPte paddr) = paddr := by
  unfold pteFrameAddr mkRwNxPte
  rw [uint64_and_or_distrib, uint64_and_assoc]
  have hMask : PTE_ADDR_MASK &&& PTE_ADDR_MASK = PTE_ADDR_MASK := by decide
  have hFlags : (PTE_PRESENT ||| PTE_WRITABLE ||| PTE_NX) &&& PTE_ADDR_MASK = 0 := by decide
  rw [hMask, hFlags, hAlign]
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.or_zero

/-- Structural well-formedness of a `LendMut` transfer's page-table hierarchy:
    the two modified leaf PT bases are distinct from all upper-level tables (PML4/PDPT/PD)
    and from the opposite domain's leaf PTs. -/
def LendMutTablesDisjoint (mem : PageTableMem) (t : LendMutTransfer) : Prop :=
  t.donorPtBase ≠ t.recipPtBase ∧
  (∀ va : UInt64,
    let e4 := mem t.donorCr3 (vaPml4Idx va)
    let e3 := mem (pteFrameAddr e4) (vaPdptIdx va)
    let e2 := mem (pteFrameAddr e3) (vaPdIdx va)
    t.donorCr3 ≠ t.donorPtBase ∧ t.donorCr3 ≠ t.recipPtBase ∧
    pteFrameAddr e4 ≠ t.donorPtBase ∧ pteFrameAddr e4 ≠ t.recipPtBase ∧
    pteFrameAddr e3 ≠ t.donorPtBase ∧ pteFrameAddr e3 ≠ t.recipPtBase ∧
    pteFrameAddr e2 ≠ t.recipPtBase) ∧
  (∀ va : UInt64,
    let e4 := mem t.recipCr3 (vaPml4Idx va)
    let e3 := mem (pteFrameAddr e4) (vaPdptIdx va)
    let e2 := mem (pteFrameAddr e3) (vaPdIdx va)
    t.recipCr3 ≠ t.donorPtBase ∧ t.recipCr3 ≠ t.recipPtBase ∧
    pteFrameAddr e4 ≠ t.donorPtBase ∧ pteFrameAddr e4 ≠ t.recipPtBase ∧
    pteFrameAddr e3 ≠ t.donorPtBase ∧ pteFrameAddr e3 ≠ t.recipPtBase ∧
    pteFrameAddr e2 ≠ t.donorPtBase)

/-- Constructive donor revocation lemma: after `applyLendMut`, any successful walk in
    `t.donorCr3` CANNOT have traversed the revoked slot `(t.donorPtBase, vaPtIdx t.donorVa)`
    (because `applyLendMut` explicitly writes `mkGuardPte` with `P=0`), and therefore
    agrees identically with the pre-state walk `walk4Level mem t.donorCr3 va`. -/
private theorem walk4Level_applyLendMut_donor
    (mem : PageTableMem) (t : LendMutTransfer)
    (hTables : LendMutTablesDisjoint mem t)
    (va : UInt64) (res : WalkResult)
    (hWalk : walk4Level (applyLendMut mem t) t.donorCr3 va = some res) :
    walk4Level mem t.donorCr3 va = some res ∧
    ¬ (let e4 := mem t.donorCr3 (vaPml4Idx va)
       let e3 := mem (pteFrameAddr e4) (vaPdptIdx va)
       let e2 := mem (pteFrameAddr e3) (vaPdIdx va)
       pteHuge2M e2 = false ∧ pteFrameAddr e2 = t.donorPtBase ∧ vaPtIdx va = vaPtIdx t.donorVa) := by
  have hD := hTables.2.1 va
  dsimp only at hD
  obtain ⟨hCr3D, hCr3R, hE4D, hE4R, hE3D, hE3R, hE2R⟩ := hD
  unfold walk4Level at hWalk ⊢
  rw [applyLendMut_eq_of_ne mem t t.donorCr3 (vaPml4Idx va) hCr3D hCr3R] at hWalk
  cases hP4 : ptePresent (mem t.donorCr3 (vaPml4Idx va)) <;> simp [hP4] at hWalk ⊢
  rw [applyLendMut_eq_of_ne mem t _ (vaPdptIdx va) hE4D hE4R] at hWalk
  cases hP3 : ptePresent (mem (pteFrameAddr (mem t.donorCr3 (vaPml4Idx va))) (vaPdptIdx va)) <;>
    simp [hP3] at hWalk ⊢
  rw [applyLendMut_eq_of_ne mem t _ (vaPdIdx va) hE3D hE3R] at hWalk
  cases hP2 : ptePresent (mem (pteFrameAddr (mem (pteFrameAddr (mem t.donorCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) <;>
    simp [hP2] at hWalk ⊢
  cases hHuge : pteHuge2M (mem (pteFrameAddr (mem (pteFrameAddr (mem t.donorCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va))
  · simp [hHuge] at hWalk ⊢
    by_cases hSlot :
        pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem t.donorCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) = t.donorPtBase ∧
        vaPtIdx va = vaPtIdx t.donorVa
    · obtain ⟨hBaseEq, hIdxEq⟩ := hSlot
      have hSlotVal :
          applyLendMut mem t
            (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem t.donorCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)))
            (vaPtIdx va) = mkGuardPte := by
        unfold applyLendMut
        simp [hBaseEq, hIdxEq]
      rw [hSlotVal, ptePresent_mkGuardPte] at hWalk
      simp at hWalk
    · have hOther :
          applyLendMut mem t
            (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem t.donorCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)))
            (vaPtIdx va) =
          mem (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem t.donorCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)))
            (vaPtIdx va) := by
        unfold applyLendMut
        have hNot1 :
            (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem t.donorCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) == t.donorPtBase &&
              vaPtIdx va == vaPtIdx t.donorVa) = false := by
          cases hB : (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem t.donorCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) == t.donorPtBase)
          · rfl
          · cases hI : (vaPtIdx va == vaPtIdx t.donorVa)
            · rfl
            · exact absurd ⟨eq_of_beq hB, eq_of_beq hI⟩ hSlot
        have hNot2 :
            (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem t.donorCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) == t.recipPtBase) = false :=
          beq_false_of_ne hE2R
        simp [hNot1, hNot2]
      rw [hOther] at hWalk
      exact ⟨hWalk, fun hB hI => hSlot ⟨hB, hI⟩⟩
  · simp [hHuge] at hWalk ⊢
    exact hWalk

/-- Constructive recipient walk characterization: after `applyLendMut`, any successful walk
    in `t.recipCr3` either hits the newly installed 4 KiB PTE `(t.recipPtBase, vaPtIdx t.recipVa)`
    (covering `[t.framePhys, t.framePhys + 4096)`) or agrees with the pre-state walk. -/
private theorem walk4Level_applyLendMut_recip
    (mem : PageTableMem) (t : LendMutTransfer)
    (hTables : LendMutTablesDisjoint mem t)
    (hAlign : t.framePhys &&& PTE_ADDR_MASK = t.framePhys)
    (va : UInt64) (res : WalkResult)
    (hWalk : walk4Level (applyLendMut mem t) t.recipCr3 va = some res) :
    walk4Level mem t.recipCr3 va = some res ∨
    (res.physAddr = t.framePhys ∧ res.isHuge2M = false) := by
  have hR := hTables.2.2 va
  dsimp only at hR
  obtain ⟨hCr3D, hCr3R, hE4D, hE4R, hE3D, hE3R, hE2D⟩ := hR
  unfold walk4Level at hWalk ⊢
  rw [applyLendMut_eq_of_ne mem t t.recipCr3 (vaPml4Idx va) hCr3D hCr3R] at hWalk
  cases hP4 : ptePresent (mem t.recipCr3 (vaPml4Idx va)) <;> simp [hP4] at hWalk ⊢
  rw [applyLendMut_eq_of_ne mem t _ (vaPdptIdx va) hE4D hE4R] at hWalk
  cases hP3 : ptePresent (mem (pteFrameAddr (mem t.recipCr3 (vaPml4Idx va))) (vaPdptIdx va)) <;>
    simp [hP3] at hWalk ⊢
  rw [applyLendMut_eq_of_ne mem t _ (vaPdIdx va) hE3D hE3R] at hWalk
  cases hP2 : ptePresent (mem (pteFrameAddr (mem (pteFrameAddr (mem t.recipCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) <;>
    simp [hP2] at hWalk ⊢
  cases hHuge : pteHuge2M (mem (pteFrameAddr (mem (pteFrameAddr (mem t.recipCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va))
  · simp [hHuge] at hWalk ⊢
    by_cases hSlot :
        pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem t.recipCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) = t.recipPtBase ∧
        vaPtIdx va = vaPtIdx t.recipVa
    · obtain ⟨hBaseEq, hIdxEq⟩ := hSlot
      have hSlotVal :
          applyLendMut mem t
            (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem t.recipCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)))
            (vaPtIdx va) = mkRwNxPte t.framePhys := by
        unfold applyLendMut
        simp [hBaseEq, hIdxEq, hTables.1.symm]
      rw [hSlotVal] at hWalk
      cases hP1 : ptePresent (mkRwNxPte t.framePhys) <;> simp [hP1] at hWalk
      subst hWalk
      right
      exact ⟨pteFrameAddr_mkRwNxPte t.framePhys hAlign, rfl⟩
    · have hOther :
          applyLendMut mem t
            (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem t.recipCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)))
            (vaPtIdx va) =
          mem (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem t.recipCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)))
            (vaPtIdx va) := by
        unfold applyLendMut
        have hNot1 :
            (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem t.recipCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) == t.donorPtBase) = false :=
          beq_false_of_ne hE2D
        have hNot2 :
            (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem t.recipCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) == t.recipPtBase &&
              vaPtIdx va == vaPtIdx t.recipVa) = false := by
          cases hB : (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem t.recipCr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) == t.recipPtBase)
          · rfl
          · cases hI : (vaPtIdx va == vaPtIdx t.recipVa)
            · rfl
            · exact absurd ⟨eq_of_beq hB, eq_of_beq hI⟩ hSlot
        simp [hNot1, hNot2]
      rw [hOther] at hWalk
      exact Or.inl hWalk
  · simp [hHuge] at hWalk ⊢
    exact Or.inl hWalk

/-- After applying `applyLendMut` (which explicitly clears `P=0` on the donor's leaf PTE and
    installs a 4 KiB RW+NX PTE in the recipient), donor revocation is **derived constructively**
    from pure pre-state invariants, and ZERO physical bytes are writable by both domains
    across both 4 KiB and 2 MiB mappings. -/
theorem pt_lendMut_preserves_isolation
    (mem : PageTableMem) (t : LendMutTransfer) (r1 r2 : Nat → Prop)
    (hBound1 : DomainWritableBytesIn mem t.donorCr3 r1)
    (hBound2 : DomainWritableBytesIn mem t.recipCr3 r2)
    (hDisj : DisjointPhysByteSets r1 r2)
    (hTables : LendMutTablesDisjoint mem t)
    (hAlign : t.framePhys &&& PTE_ADDR_MASK = t.framePhys)
    (hUniqueDonor : ∀ va res,
      walk4Level mem t.donorCr3 va = some res →
      res.effWrite = true →
      (∃ p : Nat, inPhysRange p res ∧ t.framePhys.toNat ≤ p ∧ p < t.framePhys.toNat + 4096) →
      let e4 := mem t.donorCr3 (vaPml4Idx va)
      let e3 := mem (pteFrameAddr e4) (vaPdptIdx va)
      let e2 := mem (pteFrameAddr e3) (vaPdIdx va)
      pteHuge2M e2 = false ∧ pteFrameAddr e2 = t.donorPtBase ∧ vaPtIdx va = vaPtIdx t.donorVa)
    (va1 va2 : UInt64) (res1 res2 : WalkResult)
    (hWalk1 : walk4Level (applyLendMut mem t) t.donorCr3 va1 = some res1)
    (hWalk2 : walk4Level (applyLendMut mem t) t.recipCr3 va2 = some res2)
    (hW1 : res1.effWrite = true)
    (hW2 : res2.effWrite = true) :
    ∀ p : Nat, inPhysRange p res1 → inPhysRange p res2 → False := by
  intro p hp1 hp2
  obtain ⟨hPreWalk1, hNotRevoked⟩ := walk4Level_applyLendMut_donor mem t hTables va1 res1 hWalk1
  have hr1 : r1 p := hBound1 va1 res1 hPreWalk1 hW1 p hp1
  rcases walk4Level_applyLendMut_recip mem t hTables hAlign va2 res2 hWalk2 with hPreWalk2 | ⟨hPhysEq, hNotHuge⟩
  · have hr2 : r2 p := hBound2 va2 res2 hPreWalk2 hW2 p hp2
    exact hDisj p hr1 hr2
  · unfold inPhysRange coveredPhysRange pageSizeOf at hp2
    rw [hPhysEq, hNotHuge] at hp2
    simp only [Bool.false_eq_true, ↓reduceIte] at hp2
    exact hNotRevoked (hUniqueDonor va1 res1 hPreWalk1 hW1 ⟨p, hp1, hp2.1, hp2.2⟩)

-- ----------------------------------------------------------------------------
-- Theorem A.4: Fail-Closed Negative Controls
-- ----------------------------------------------------------------------------

/-- Fail-closed negative control (P1-7): a 4 KiB mapping at `0x0020_1000` inside a writable
    2 MiB huge page at `0x0020_0000` has overlapping covered physical bytes, proving that
    base-address inequality (`0x0020_0000 ≠ 0x0020_1000`) is insufficient and byte-range
    disjointness catches mixed-size aliasing. -/
theorem neg_mixed_4k_inside_2m_alias_detected :
    let res2M : WalkResult := {
      physAddr := 0x00200000
      physByte := 0x00200000
      effWrite := true
      effUser  := false
      effExec  := false
      isHuge2M := true
    }
    let res4K : WalkResult := {
      physAddr := 0x00201000
      physByte := 0x00201000
      effWrite := true
      effUser  := false
      effExec  := false
      isHuge2M := false
    }
    ∃ p : Nat, inPhysRange p res2M ∧ inPhysRange p res4K := by
  refine ⟨0x00201000, ?_, ?_⟩ <;> (unfold inPhysRange coveredPhysRange pageSizeOf; decide)

/-- Tampered page-table memory: page 0 (`0x0020_0000`) has W+X (`P=1, RW=1, NX=0`). -/
def badWxPageTableMem : PageTableMem := fun tableBase idx =>
  if tableBase == PT_VADDR && idx == 0 then
    (RX_LOAD_VADDR &&& PTE_ADDR_MASK) ||| (PTE_PRESENT ||| PTE_WRITABLE)
  else
    nobleOsPageTableMem tableBase idx

/-- Fail-closed negative control: a W+X leaf PTE (`RW=1, NX=0`) MUST fail `validNoblePageTable`. -/
theorem neg_wx_pte_rejected :
    ¬ validNoblePageTable badWxPageTableMem nobleOsPageTableConfig := by
  intro hValid
  have hWalk :
      walk4Level badWxPageTableMem PML4_VADDR RX_LOAD_VADDR =
      some {
        physAddr := RX_LOAD_VADDR
        physByte := RX_LOAD_VADDR
        effWrite := true
        effUser  := false
        effExec  := true
        isHuge2M := false
      } := by decide
  have hWx := pt_strict_wx badWxPageTableMem nobleOsPageTableConfig RX_LOAD_VADDR _ hValid hWalk
  exact hWx ⟨rfl, rfl⟩

/-- Tampered page-table memory: stack guard page (`0x0021_B000`, PT[27]) is mapped RW+NX (`P=1`). -/
def badGuardPageTableMem : PageTableMem := fun tableBase idx =>
  if tableBase == PT_VADDR && idx == 27 then
    mkRwNxPte STACK_GUARD_VADDR
  else
    nobleOsPageTableMem tableBase idx

/-- Fail-closed negative control: a mapped stack guard page MUST fail `validNoblePageTable`. -/
theorem neg_mapped_guard_page_rejected :
    ¬ validNoblePageTable badGuardPageTableMem nobleOsPageTableConfig := by
  intro hValid
  have hFault : walk4Level badGuardPageTableMem PML4_VADDR STACK_GUARD_VADDR = none :=
    hValid.2 STACK_GUARD_VADDR (by simp [nobleOsPageTableConfig])
  have hMapped : (walk4Level badGuardPageTableMem PML4_VADDR STACK_GUARD_VADDR).isSome = true := by
    decide
  rw [hFault] at hMapped
  exact Bool.false_ne_true hMapped


-- ============================================================================
-- PART B: x86-TSO & ARMv8 Release-Acquire Cross-Core SPSC Ring-Buffer Soundness
-- ============================================================================

/-- Two-core identifier (Core 0 = producer, Core 1 = consumer). -/
inductive CoreId where
  | core0
  | core1
  deriving DecidableEq, Repr

abbrev Addr := Nat

/-- Multi-core x86-TSO store-buffer machine state:
    - `mainMem`: globally visible coherent memory
    - `sb`: per-core FIFO store buffer (`head` = oldest entry to drain, `last` = newest store) -/
structure TsoState where
  mainMem : Addr → UInt64
  sb      : CoreId → List (Addr × UInt64)

/-- Scan a FIFO store buffer (oldest-first) for the NEWEST buffered write to address `a`
    (x86-TSO store-buffer forwarding). -/
def sbLookupNewest : List (Addr × UInt64) → Addr → Option UInt64
  | [], _ => none
  | (a', v) :: rest, a =>
    match sbLookupNewest rest a with
    | some vNew => some vNew
    | none => if a' == a then some v else none

/-- x86-TSO read: forwards from core `c`'s store buffer if present, else reads `mainMem`. -/
def tsoRead (s : TsoState) (c : CoreId) (a : Addr) : UInt64 :=
  match sbLookupNewest (s.sb c) a with
  | some v => v
  | none   => s.mainMem a

/-- x86-TSO store: appends `(a, v)` to the tail of core `c`'s FIFO store buffer. -/
def tsoStore (s : TsoState) (c : CoreId) (a : Addr) (v : UInt64) : TsoState :=
  { s with sb := fun c' => if c' == c then s.sb c' ++ [(a, v)] else s.sb c' }

/-- Update main memory at address `a`. -/
def memWrite (m : Addr → UInt64) (a : Addr) (v : UInt64) : Addr → UInt64 :=
  fun a' => if a' == a then v else m a'

/-- Nondeterministic x86-TSO store-buffer flush: pops the OLDEST entry from core `c`'s
    FIFO store buffer and commits it to `mainMem`. -/
def tsoFlushOne (s : TsoState) (c : CoreId) : TsoState :=
  match s.sb c with
  | [] => s
  | (a, v) :: rest =>
    { mainMem := memWrite s.mainMem a v
      sb := fun c' => if c' == c then rest else s.sb c' }

/-- Drain a FIFO store buffer completely into `mainMem` in FIFO order (`mfence` / `dmb`). -/
def drainBuf (m : Addr → UInt64) : List (Addr × UInt64) → (Addr → UInt64)
  | [] => m
  | (a, v) :: rest => drainBuf (memWrite m a v) rest

/-- Full core barrier (`mfence` on x86-64, `dmb ish` on ARMv8): drains `s.sb c` in FIFO order. -/
def tsoFence (s : TsoState) (c : CoreId) : TsoState :=
  { mainMem := drainBuf s.mainMem (s.sb c)
    sb := fun c' => if c' == c then [] else s.sb c' }

/-- ARMv8 Release-Store (`STLR`): drains all prior buffered stores on core `c` so they are
    globally visible BEFORE publishing `(a, v)` to `mainMem`. -/
def armReleaseStore (s : TsoState) (c : CoreId) (a : Addr) (v : UInt64) : TsoState :=
  let drained := tsoFence s c
  { drained with mainMem := memWrite drained.mainMem a v }

/-- ARMv8 Acquire-Load (`LDAR`): reads address `a` on core `c`. -/
def armAcquireLoad (s : TsoState) (c : CoreId) (a : Addr) : UInt64 :=
  tsoRead s c a

-- ----------------------------------------------------------------------------
-- SPSC Cross-Core Lock-Free Ring Layout (`os_linear_ring` / `os_smp_sched`)
-- ----------------------------------------------------------------------------

def HEAD_ADDR : Addr := 0
def TAIL_ADDR : Addr := 1
def slotAddr (i : Nat) : Addr := 2 + i

private theorem slotAddr_ne_head (i : Nat) : slotAddr i ≠ HEAD_ADDR := by
  change 2 + i ≠ 0; omega

private theorem slotAddr_ne_tail (i : Nat) : slotAddr i ≠ TAIL_ADDR := by
  change 2 + i ≠ 1; omega

private theorem head_ne_tail : HEAD_ADDR ≠ TAIL_ADDR := by
  change (0 : Nat) ≠ 1; omega

private theorem slotAddr_inj {i j : Nat} (h : slotAddr i = slotAddr j) : i = j := by
  change 2 + i = 2 + j at h; omega

/-- Full system state of a cross-core SPSC ring of capacity `N` running on `TsoState`. -/
structure SpscTsoSystem (N : Nat) where
  tso      : TsoState
  enqueued : List UInt64
  dequeued : List UInt64
  prodTail : Nat
  consHead : Nat

/-- Globally visible head/tail counters in `mainMem`. -/
def visHead {N : Nat} (s : SpscTsoSystem N) : Nat := (s.tso.mainMem HEAD_ADDR).toNat
def visTail {N : Nat} (s : SpscTsoSystem N) : Nat := (s.tso.mainMem TAIL_ADDR).toNat

/-- Initial empty SPSC ring state: `head = 0`, `tail = 0`, empty store buffers. -/
def spscInit (N : Nat) : SpscTsoSystem N :=
  { tso := { mainMem := fun _ => 0, sb := fun _ => [] }
    enqueued := []
    dequeued := []
    prodTail := 0
    consHead := 0 }

/-- Canonical FIFO write stream in Core 0's store buffer for indices `k ∈ [lo, hi)`:
    for each index `k`, payload write `slotAddr (k % N) := enqueued[k]` precedes
    tail release-store `TAIL_ADDR := k + 1`. -/
def canonicalProdWrites (N : Nat) (enq : List UInt64) (lo hi : Nat) : List (Addr × UInt64) :=
  if _ : lo < hi then
    (slotAddr (lo % N), enq.getD lo 0) ::
    (TAIL_ADDR, UInt64.ofNat (lo + 1)) ::
    canonicalProdWrites N enq (lo + 1) hi
  else
    []
termination_by hi - lo

/-- Canonical FIFO write stream in Core 1's store buffer for `HEAD_ADDR` updates
    for indices `k ∈ [lo, hi)`. -/
def canonicalConsWrites (lo hi : Nat) : List (Addr × UInt64) :=
  if _ : lo < hi then
    (HEAD_ADDR, UInt64.ofNat (lo + 1)) :: canonicalConsWrites (lo + 1) hi
  else
    []
termination_by hi - lo

/-- One atomic step of the multi-core x86-TSO / ARMv8 Release-Acquire SPSC ring system. -/
inductive SpscStep (N : Nat) : SpscTsoSystem N → SpscTsoSystem N → Prop where
  /-- Core 0 enqueues `msg` under x86-TSO:
      writes `slotAddr (prodTail % N) := msg` then `TAIL_ADDR := prodTail + 1`
      into Core 0's FIFO store buffer (zero `mfence` required on x86-TSO!). -/
  | prodEnqueue (s : SpscTsoSystem N) (msg : UInt64)
      (hSpace : s.prodTail - (tsoRead s.tso .core0 HEAD_ADDR).toNat < N)
      (hNoWrap : s.prodTail + 1 < UInt64.size) :
      SpscStep N s {
        tso := tsoStore (tsoStore s.tso .core0 (slotAddr (s.prodTail % N)) msg)
                        .core0 TAIL_ADDR (UInt64.ofNat (s.prodTail + 1))
        enqueued := s.enqueued ++ [msg]
        dequeued := s.dequeued
        prodTail := s.prodTail + 1
        consHead := s.consHead
      }
  /-- Core 0 enqueues `msg` under ARMv8 Release-Acquire (`STLR`):
      writes `slotAddr (prodTail % N) := msg` then release-stores `TAIL_ADDR := prodTail + 1`. -/
  | prodEnqueueArmRel (s : SpscTsoSystem N) (msg : UInt64)
      (hSpace : s.prodTail - (tsoRead s.tso .core0 HEAD_ADDR).toNat < N)
      (hNoWrap : s.prodTail + 1 < UInt64.size) :
      SpscStep N s {
        tso := armReleaseStore (tsoStore s.tso .core0 (slotAddr (s.prodTail % N)) msg)
                               .core0 TAIL_ADDR (UInt64.ofNat (s.prodTail + 1))
        enqueued := s.enqueued ++ [msg]
        dequeued := s.dequeued
        prodTail := s.prodTail + 1
        consHead := s.consHead
      }
  /-- Core 1 dequeues under x86-TSO / ARMv8 Acquire-Load (`LDAR`):
      observes `TAIL_ADDR > consHead`, reads `slotAddr (consHead % N)`,
      then stores `HEAD_ADDR := consHead + 1` into Core 1's store buffer. -/
  | consDequeue (s : SpscTsoSystem N)
      (hNonEmpty : s.consHead < (armAcquireLoad s.tso .core1 TAIL_ADDR).toNat) :
      SpscStep N s {
        tso := tsoStore s.tso .core1 HEAD_ADDR (UInt64.ofNat (s.consHead + 1))
        enqueued := s.enqueued
        dequeued := s.dequeued ++ [tsoRead s.tso .core1 (slotAddr (s.consHead % N))]
        prodTail := s.prodTail
        consHead := s.consHead + 1
      }
  /-- Nondeterministic x86-TSO store-buffer flush of oldest entry on Core 0. -/
  | flushCore0 (s : SpscTsoSystem N) :
      SpscStep N s { s with tso := tsoFlushOne s.tso .core0 }
  /-- Nondeterministic x86-TSO store-buffer flush of oldest entry on Core 1. -/
  | flushCore1 (s : SpscTsoSystem N) :
      SpscStep N s { s with tso := tsoFlushOne s.tso .core1 }

/-- Reflexive-transitive closure of `SpscStep` (arbitrary finite interleaved multi-core trace). -/
inductive SpscSteps (N : Nat) : SpscTsoSystem N → SpscTsoSystem N → Prop where
  | refl (s : SpscTsoSystem N) : SpscSteps N s s
  | step {s1 s2 s3 : SpscTsoSystem N} :
      SpscStep N s1 s2 → SpscSteps N s2 s3 → SpscSteps N s1 s3

-- ----------------------------------------------------------------------------
-- Helper Lemmas for Store-Buffer Lookups & Canonical Streams
-- ----------------------------------------------------------------------------

private theorem canonicalProdWrites_pos (N : Nat) (enq : List UInt64) (lo hi : Nat) (h : lo < hi) :
    canonicalProdWrites N enq lo hi =
    (slotAddr (lo % N), enq.getD lo 0) ::
    (TAIL_ADDR, UInt64.ofNat (lo + 1)) ::
    canonicalProdWrites N enq (lo + 1) hi := by
  rw [canonicalProdWrites]
  simp only [h, ↓reduceDIte]

private theorem canonicalProdWrites_neg (N : Nat) (enq : List UInt64) (lo hi : Nat) (h : ¬ lo < hi) :
    canonicalProdWrites N enq lo hi = [] := by
  rw [canonicalProdWrites]
  simp only [h, ↓reduceDIte]

private theorem canonicalConsWrites_pos (lo hi : Nat) (h : lo < hi) :
    canonicalConsWrites lo hi =
    (HEAD_ADDR, UInt64.ofNat (lo + 1)) :: canonicalConsWrites (lo + 1) hi := by
  rw [canonicalConsWrites]
  simp only [h, ↓reduceDIte]

private theorem canonicalConsWrites_neg (lo hi : Nat) (h : ¬ lo < hi) :
    canonicalConsWrites lo hi = [] := by
  rw [canonicalConsWrites]
  simp only [h, ↓reduceDIte]

private theorem sbLookupNewest_canonicalProdWrites_head
    (N : Nat) (enq : List UInt64) (lo hi : Nat) :
    sbLookupNewest (canonicalProdWrites N enq lo hi) HEAD_ADDR = none := by
  by_cases h : lo < hi
  · rw [canonicalProdWrites_pos N enq lo hi h]
    have ih := sbLookupNewest_canonicalProdWrites_head N enq (lo + 1) hi
    simp only [sbLookupNewest, ih]
    have h1 : (TAIL_ADDR == HEAD_ADDR) = false := by decide
    have h2 : (slotAddr (lo % N) == HEAD_ADDR) = false := by
      simp [slotAddr_ne_head]
    simp [h1, h2]
  · rw [canonicalProdWrites_neg N enq lo hi h]
    rfl
termination_by hi - lo

private theorem sbLookupNewest_canonicalConsWrites_ne
    (lo hi : Nat) (a : Addr) (hNe : a ≠ HEAD_ADDR) :
    sbLookupNewest (canonicalConsWrites lo hi) a = none := by
  by_cases h : lo < hi
  · rw [canonicalConsWrites_pos lo hi h]
    have ih := sbLookupNewest_canonicalConsWrites_ne (lo + 1) hi a hNe
    simp only [sbLookupNewest, ih]
    have h1 : (HEAD_ADDR == a) = false := by
      simp [Ne.symm hNe]
    simp [h1]
  · rw [canonicalConsWrites_neg lo hi h]
    rfl
termination_by hi - lo

private theorem canonicalProdWrites_append_one
    (N : Nat) (enq : List UInt64) (lo hi : Nat) (msg : UInt64)
    (hLen : enq.length = hi) (hLe : lo ≤ hi) :
    canonicalProdWrites N (enq ++ [msg]) lo (hi + 1) =
    canonicalProdWrites N enq lo hi ++ [(slotAddr (hi % N), msg), (TAIL_ADDR, UInt64.ofNat (hi + 1))] := by
  by_cases hLt : lo < hi
  · rw [canonicalProdWrites_pos N (enq ++ [msg]) lo (hi + 1) (by omega)]
    rw [canonicalProdWrites_pos N enq lo hi hLt]
    have hGet : (enq ++ [msg]).getD lo 0 = enq.getD lo 0 := by
      simp only [List.getD, List.getElem?_append_left (by omega : lo < enq.length)]
    rw [hGet]
    have ih := canonicalProdWrites_append_one N enq (lo + 1) hi msg hLen (by omega)
    rw [ih]
    rfl
  · have hEq : lo = hi := by omega
    subst hEq
    rw [canonicalProdWrites_pos N (enq ++ [msg]) lo (lo + 1) (by omega)]
    rw [canonicalProdWrites_neg N (enq ++ [msg]) (lo + 1) (lo + 1) (by omega)]
    rw [canonicalProdWrites_neg N enq lo lo (by omega)]
    have hGet : (enq ++ [msg]).getD lo 0 = msg := by
      simp [List.getD, hLen]
    rw [hGet]
    rfl
termination_by hi - lo

private theorem canonicalConsWrites_append_one (lo hi : Nat) (hLe : lo ≤ hi) :
    canonicalConsWrites lo (hi + 1) =
    canonicalConsWrites lo hi ++ [(HEAD_ADDR, UInt64.ofNat (hi + 1))] := by
  by_cases hLt : lo < hi
  · rw [canonicalConsWrites_pos lo (hi + 1) (by omega)]
    rw [canonicalConsWrites_pos lo hi hLt]
    rw [canonicalConsWrites_append_one (lo + 1) hi (by omega)]
    rfl
  · have hEq : lo = hi := by omega
    subst hEq
    rw [canonicalConsWrites_pos lo (lo + 1) (by omega)]
    rw [canonicalConsWrites_neg (lo + 1) (lo + 1) (by omega)]
    rw [canonicalConsWrites_neg lo lo (by omega)]
    rfl
termination_by hi - lo

private theorem mod_ne_of_sub_lt {a b N : Nat} (hLt : a < b) (hDiff : b - a < N) :
    a % N ≠ b % N := by
  intro hEq
  have h1 : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
  have h2 : b = N * (b / N) + b % N := (Nat.div_add_mod b N).symm
  cases Nat.lt_or_ge (a / N) (b / N) with
  | inl hDivLt =>
    have hStep : N * (a / N) + N ≤ N * (b / N) := by
      calc N * (a / N) + N = N * (a / N + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ N * (b / N) := Nat.mul_le_mul_left N hDivLt
    omega
  | inr hDivGe =>
    have hMul : N * (b / N) ≤ N * (a / N) := Nat.mul_le_mul_left N hDivGe
    omega

private theorem getD_append_left (l : List UInt64) (msg : UInt64) (k : Nat) (h : k < l.length) :
    (l ++ [msg]).getD k 0 = l.getD k 0 := by
  simp only [List.getD, List.getElem?_append_left h]

private theorem take_append_one_eq {l : List UInt64} {k : Nat} (h : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.getD k 0] := by
  have hGet : l.getD k 0 = l[k] := by
    simp [List.getD, List.getElem?_eq_getElem h]
  rw [hGet, List.take_succ_eq_append_getElem h]

private theorem take_append_of_le {l : List UInt64} {msg : UInt64} {k : Nat} (h : k ≤ l.length) :
    (l ++ [msg]).take k = l.take k := by
  rw [List.take_append_of_le_length h]

private theorem uint64_toNat_ofNat_lt {n : Nat} (h : n < UInt64.size) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

-- ----------------------------------------------------------------------------
-- Inductive Invariant (`SpscTsoInv`) for Arbitrary Multi-Core Interleavings
-- ----------------------------------------------------------------------------

/-- Core 0 store-buffer shape invariant:
    either `sb0` starts at a payload write for `visTail s`, OR the payload write for `visTail s`
    has ALREADY drained into `mainMem` and `sb0` starts with the corresponding `TAIL_ADDR` store! -/
def ProdSbShape (N : Nat) (s : SpscTsoSystem N) : Prop :=
  (s.tso.sb .core0 = canonicalProdWrites N s.enqueued (visTail s) s.prodTail) ∨
  (visTail s < s.prodTail ∧
   s.tso.mainMem (slotAddr (visTail s % N)) = s.enqueued.getD (visTail s) 0 ∧
   s.tso.sb .core0 =
     (TAIL_ADDR, UInt64.ofNat (visTail s + 1)) ::
     canonicalProdWrites N s.enqueued (visTail s + 1) s.prodTail)

/-- Complete pure-`Prop` inductive invariant of the x86-TSO / ARMv8 Release-Acquire SPSC ring. -/
structure SpscTsoInv (N : Nat) (s : SpscTsoSystem N) : Prop where
  hOrder     : visHead s ≤ s.consHead ∧ s.consHead ≤ visTail s ∧ visTail s ≤ s.prodTail
  hBounded   : s.prodTail - visHead s ≤ N
  hNoWrap    : s.prodTail < UInt64.size
  hEnqLen    : s.enqueued.length = s.prodTail
  hDeqPrefix : s.dequeued = s.enqueued.take s.consHead
  hMainSlots : ∀ k, s.consHead ≤ k → k < visTail s →
                 s.tso.mainMem (slotAddr (k % N)) = s.enqueued.getD k 0
  hProdSb    : ProdSbShape N s
  hConsSb    : s.tso.sb .core1 = canonicalConsWrites (visHead s) s.consHead

/-- Core 0 never buffers writes to `HEAD_ADDR`, so Core 0 reads `visHead s` from `mainMem`. -/
private theorem core0_reads_visHead {N : Nat} {s : SpscTsoSystem N} (hInv : SpscTsoInv N s) :
    (tsoRead s.tso .core0 HEAD_ADDR).toNat = visHead s := by
  unfold tsoRead visHead
  have hLookup : sbLookupNewest (s.tso.sb .core0) HEAD_ADDR = none := by
    cases hInv.hProdSb with
    | inl hEq =>
      rw [hEq]
      exact sbLookupNewest_canonicalProdWrites_head N s.enqueued (visTail s) s.prodTail
    | inr hCase =>
      rcases hCase with ⟨_, _, hEq⟩
      rw [hEq, sbLookupNewest, sbLookupNewest_canonicalProdWrites_head]
      have hNe : (TAIL_ADDR == HEAD_ADDR) = false := by decide
      simp [hNe]
  rw [hLookup]

/-- Core 1 never buffers writes to `TAIL_ADDR`, so Core 1 reads `visTail s` from `mainMem`. -/
private theorem core1_reads_visTail {N : Nat} {s : SpscTsoSystem N} (hInv : SpscTsoInv N s) :
    (armAcquireLoad s.tso .core1 TAIL_ADDR).toNat = visTail s := by
  unfold armAcquireLoad tsoRead visTail
  rw [hInv.hConsSb, sbLookupNewest_canonicalConsWrites_ne _ _ TAIL_ADDR (Ne.symm head_ne_tail)]

/-- Core 1 never buffers writes to any `slotAddr i`, so Core 1 reads `mainMem (slotAddr i)`. -/
private theorem core1_reads_slot {N : Nat} {s : SpscTsoSystem N} (hInv : SpscTsoInv N s) (i : Nat) :
    tsoRead s.tso .core1 (slotAddr i) = s.tso.mainMem (slotAddr i) := by
  unfold tsoRead
  rw [hInv.hConsSb, sbLookupNewest_canonicalConsWrites_ne _ _ (slotAddr i) (slotAddr_ne_head i)]

/-- Base case: `spscInit N` satisfies `SpscTsoInv N`. -/
theorem spscTsoInv_init (N : Nat) : SpscTsoInv N (spscInit N) :=
  { hOrder := ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0⟩
    hBounded := Nat.zero_le N
    hNoWrap := by change 0 < UInt64.size; decide
    hEnqLen := rfl
    hDeqPrefix := rfl
    hMainSlots := fun _ _ hLt => absurd hLt (Nat.not_lt_zero _)
    hProdSb := Or.inl (by simp [spscInit, visTail, canonicalProdWrites])
    hConsSb := by simp [spscInit, visHead, canonicalConsWrites] }

/-- Draining `canonicalProdWrites` into `mainMem` commits all slots `[lo, hi)` and sets `TAIL_ADDR = hi`. -/
private theorem drainBuf_canonicalProdWrites
    (N : Nat) (m : Addr → UInt64) (enq : List UInt64) (consHead vh lo hi : Nat)
    (hOrd : vh ≤ consHead ∧ consHead ≤ lo ∧ lo ≤ hi)
    (hBound : hi - vh ≤ N)
    (hNoWrap : hi < UInt64.size)
    (hMainHead : (m HEAD_ADDR).toNat = vh)
    (hMainTail : (m TAIL_ADDR).toNat = lo)
    (hMainSlots : ∀ k, consHead ≤ k → k < lo → m (slotAddr (k % N)) = enq.getD k 0) :
    let m' := drainBuf m (canonicalProdWrites N enq lo hi)
    (m' HEAD_ADDR).toNat = vh ∧
    (m' TAIL_ADDR).toNat = hi ∧
    (∀ k, consHead ≤ k → k < hi → m' (slotAddr (k % N)) = enq.getD k 0) := by
  by_cases hLt : lo < hi
  · rw [canonicalProdWrites_pos N enq lo hi hLt]
    dsimp only [drainBuf]
    let m1 := memWrite m (slotAddr (lo % N)) (enq.getD lo 0)
    let m2 := memWrite m1 TAIL_ADDR (UInt64.ofNat (lo + 1))
    have hHead2 : (m2 HEAD_ADDR).toNat = vh := by
      have hNe1 : (HEAD_ADDR == TAIL_ADDR) = false := by decide
      have hNe2 : (HEAD_ADDR == slotAddr (lo % N)) = false := by
        simp [Ne.symm (slotAddr_ne_head (lo % N))]
      simp only [m2, m1, memWrite, hNe1, hNe2, Bool.false_eq_true, ↓reduceIte]
      exact hMainHead
    have hTail2 : (m2 TAIL_ADDR).toNat = lo + 1 := by
      simp only [m2, memWrite, beq_self_eq_true, ↓reduceIte]
      exact uint64_toNat_ofNat_lt (by omega)
    have hSlots2 : ∀ k, consHead ≤ k → k < lo + 1 → m2 (slotAddr (k % N)) = enq.getD k 0 := by
      intro k hCk hKlt
      have hNeT : (slotAddr (k % N) == TAIL_ADDR) = false := by
        simp [slotAddr_ne_tail]
      simp only [m2, m1, memWrite, hNeT, Bool.false_eq_true, ↓reduceIte]
      by_cases hEq : k = lo
      · subst hEq
        simp
      · have hKltLo : k < lo := by omega
        have hModNe : k % N ≠ lo % N := mod_ne_of_sub_lt hKltLo (by omega)
        have hAddrNe : (slotAddr (k % N) == slotAddr (lo % N)) = false := by
          simp [beq_eq_false_iff_ne]
          intro h; exact hModNe (slotAddr_inj h)
        simp only [hAddrNe, Bool.false_eq_true, ↓reduceIte]
        exact hMainSlots k hCk hKltLo
    exact drainBuf_canonicalProdWrites N m2 enq consHead vh (lo + 1) hi
      (by omega) hBound hNoWrap hHead2 hTail2 hSlots2
  · have hEq : lo = hi := by omega
    subst hEq
    rw [canonicalProdWrites_neg N enq lo lo (by omega)]
    exact ⟨hMainHead, hMainTail, hMainSlots⟩
termination_by hi - lo

/-- Inductive preservation of `SpscTsoInv` under every single `SpscStep` transition. -/
theorem spscTsoInv_step {N : Nat} {s1 s2 : SpscTsoSystem N}
    (hInv : SpscTsoInv N s1) (hStep : SpscStep N s1 s2) :
    SpscTsoInv N s2 := by
  cases hStep with
  | prodEnqueue msg hSpace hNoWrap =>
    have hReadHead := core0_reads_visHead hInv
    rw [hReadHead] at hSpace
    have hProdSb' : ProdSbShape N
        { tso := tsoStore (tsoStore s1.tso .core0 (slotAddr (s1.prodTail % N)) msg) .core0
                    TAIL_ADDR (UInt64.ofNat (s1.prodTail + 1))
          enqueued := s1.enqueued ++ [msg]
          dequeued := s1.dequeued
          prodTail := s1.prodTail + 1
          consHead := s1.consHead } := by
      cases hInv.hProdSb with
      | inl hEq =>
        left
        dsimp only [tsoStore, visTail]
        simp only [beq_self_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append]
        rw [hEq]
        exact (canonicalProdWrites_append_one N s1.enqueued (visTail s1) s1.prodTail msg
          hInv.hEnqLen hInv.hOrder.2.2).symm
      | inr hCase =>
        rcases hCase with ⟨hLt, hSlot, hEq⟩
        right
        refine ⟨by change visTail s1 < s1.prodTail + 1; omega, ?_, ?_⟩
        · dsimp only [tsoStore, visTail]
          rw [getD_append_left _ _ _ (by rw [hInv.hEnqLen]; exact hLt)]
          exact hSlot
        · dsimp only [tsoStore, visTail]
          simp only [beq_self_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append]
          rw [hEq, List.cons_append]
          congr 1
          exact (canonicalProdWrites_append_one N s1.enqueued (visTail s1 + 1) s1.prodTail msg
            hInv.hEnqLen (by omega)).symm
    exact {
      hOrder := ⟨hInv.hOrder.1, hInv.hOrder.2.1, by change visTail s1 ≤ s1.prodTail + 1; have := hInv.hOrder; omega⟩
      hBounded := by change s1.prodTail + 1 - visHead s1 ≤ N; omega
      hNoWrap := hNoWrap
      hEnqLen := by simp [hInv.hEnqLen]
      hDeqPrefix := by
        dsimp only
        rw [take_append_of_le (by rw [hInv.hEnqLen]; have := hInv.hOrder; omega)]
        exact hInv.hDeqPrefix
      hMainSlots := fun k hCk hKv => by
        change s1.consHead ≤ k at hCk
        change k < visTail s1 at hKv
        dsimp only [tsoStore]
        rw [getD_append_left _ _ _ (by rw [hInv.hEnqLen]; have := hInv.hOrder; omega)]
        exact hInv.hMainSlots k hCk hKv
      hProdSb := hProdSb'
      hConsSb := by
        dsimp only [tsoStore, visHead]
        have hNe : (CoreId.core1 == CoreId.core0) = false := by decide
        simp only [hNe, Bool.false_eq_true, ↓reduceIte]
        exact hInv.hConsSb
    }
  | prodEnqueueArmRel msg hSpace hNoWrap =>
    have hReadHead := core0_reads_visHead hInv
    rw [hReadHead] at hSpace
    have hDrain :
        let tso1 := tsoStore s1.tso .core0 (slotAddr (s1.prodTail % N)) msg
        let tso2 := armReleaseStore tso1 .core0 TAIL_ADDR (UInt64.ofNat (s1.prodTail + 1))
        (tso2.mainMem HEAD_ADDR).toNat = visHead s1 ∧
        (tso2.mainMem TAIL_ADDR).toNat = s1.prodTail + 1 ∧
        (∀ k, s1.consHead ≤ k → k < s1.prodTail + 1 →
          tso2.mainMem (slotAddr (k % N)) = (s1.enqueued ++ [msg]).getD k 0) := by
      dsimp only [armReleaseStore, tsoFence, tsoStore]
      simp only [beq_self_eq_true, ↓reduceIte]
      have hDrainAppend : ∀ (m : Addr → UInt64) (l : List (Addr × UInt64)) (a : Addr) (v : UInt64),
          drainBuf m (l ++ [(a, v)]) = memWrite (drainBuf m l) a v := by
        intro m l a v
        induction l generalizing m with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨a', v'⟩
          exact ih (memWrite m a' v')
      rw [hDrainAppend]
      have hPreDrain :
          let m0 := drainBuf s1.tso.mainMem (s1.tso.sb .core0)
          (m0 HEAD_ADDR).toNat = visHead s1 ∧
          (m0 TAIL_ADDR).toNat = s1.prodTail ∧
          (∀ k, s1.consHead ≤ k → k < s1.prodTail → m0 (slotAddr (k % N)) = s1.enqueued.getD k 0) := by
        cases hInv.hProdSb with
        | inl hEq =>
          rw [hEq]
          exact drainBuf_canonicalProdWrites N s1.tso.mainMem s1.enqueued s1.consHead (visHead s1)
            (visTail s1) s1.prodTail hInv.hOrder hInv.hBounded hInv.hNoWrap rfl rfl hInv.hMainSlots
        | inr hCase =>
          rcases hCase with ⟨hLt, hSlot, hEq⟩
          rw [hEq]
          dsimp only [drainBuf]
          let m1 := memWrite s1.tso.mainMem TAIL_ADDR (UInt64.ofNat (visTail s1 + 1))
          have hH1 : (m1 HEAD_ADDR).toNat = visHead s1 := by
            have hNe : (HEAD_ADDR == TAIL_ADDR) = false := by decide
            simp only [m1, memWrite, hNe, Bool.false_eq_true, ↓reduceIte]; rfl
          have hT1 : (m1 TAIL_ADDR).toNat = visTail s1 + 1 := by
            simp only [m1, memWrite, beq_self_eq_true, ↓reduceIte]
            exact uint64_toNat_ofNat_lt (by have := hInv.hNoWrap; omega)
          have hS1 : ∀ k, s1.consHead ≤ k → k < visTail s1 + 1 →
              m1 (slotAddr (k % N)) = s1.enqueued.getD k 0 := by
            intro k hCk hKlt
            have hNeT : (slotAddr (k % N) == TAIL_ADDR) = false := by simp [slotAddr_ne_tail]
            simp only [m1, memWrite, hNeT, Bool.false_eq_true, ↓reduceIte]
            by_cases hEqK : k = visTail s1
            · subst hEqK; exact hSlot
            · exact hInv.hMainSlots k hCk (by omega)
          exact drainBuf_canonicalProdWrites N m1 s1.enqueued s1.consHead (visHead s1)
            (visTail s1 + 1) s1.prodTail (by have := hInv.hOrder; omega) hInv.hBounded hInv.hNoWrap hH1 hT1 hS1
      rcases hPreDrain with ⟨hH0, hT0, hS0⟩
      refine ⟨?_, ?_, ?_⟩
      · have hNe1 : (HEAD_ADDR == TAIL_ADDR) = false := by decide
        have hNe2 : (HEAD_ADDR == slotAddr (s1.prodTail % N)) = false := by
          simp [Ne.symm (slotAddr_ne_head _)]
        simp only [memWrite, hNe1, hNe2, Bool.false_eq_true, ↓reduceIte]
        exact hH0
      · simp only [memWrite, beq_self_eq_true, ↓reduceIte]
        exact uint64_toNat_ofNat_lt hNoWrap
      · intro k hCk hKlt
        have hNeT : (slotAddr (k % N) == TAIL_ADDR) = false := by simp [slotAddr_ne_tail]
        simp only [memWrite, hNeT, Bool.false_eq_true, ↓reduceIte]
        by_cases hEq : k = s1.prodTail
        · subst hEq
          simp [List.getD, hInv.hEnqLen]
        · have hKltP : k < s1.prodTail := by omega
          have hModNe : k % N ≠ s1.prodTail % N :=
            mod_ne_of_sub_lt hKltP (by have := hInv.hOrder; omega)
          have hAddrNe : (slotAddr (k % N) == slotAddr (s1.prodTail % N)) = false := by
            simp [beq_eq_false_iff_ne]
            intro h; exact hModNe (slotAddr_inj h)
          simp only [hAddrNe, Bool.false_eq_true, ↓reduceIte]
          rw [getD_append_left _ _ _ (by rw [hInv.hEnqLen]; exact hKltP)]
          exact hS0 k hCk hKltP
    rcases hDrain with ⟨hH', hT', hS'⟩
    exact {
      hOrder := by
        dsimp only [visHead, visTail]
        rw [hH', hT']
        have := hInv.hOrder; omega
      hBounded := by dsimp only [visHead]; rw [hH']; omega
      hNoWrap := hNoWrap
      hEnqLen := by simp [hInv.hEnqLen]
      hDeqPrefix := by
        dsimp only
        rw [take_append_of_le (by rw [hInv.hEnqLen]; have := hInv.hOrder; omega)]
        exact hInv.hDeqPrefix
      hMainSlots := fun k hCk hKv => by
        dsimp only [visTail] at hKv
        rw [hT'] at hKv
        exact hS' k hCk hKv
      hProdSb := Or.inl (by
        dsimp only [visTail]
        rw [hT']
        rw [canonicalProdWrites_neg _ _ _ _ (by omega)]
        dsimp only [armReleaseStore, tsoFence, tsoStore]
        simp)
      hConsSb := by
        dsimp only [visHead]
        rw [hH']
        dsimp only [armReleaseStore, tsoFence, tsoStore]
        have hNe : (CoreId.core1 == CoreId.core0) = false := by decide
        simp only [hNe, Bool.false_eq_true, ↓reduceIte]
        exact hInv.hConsSb
    }
  | consDequeue hNonEmpty =>
    have hReadTail := core1_reads_visTail hInv
    rw [hReadTail] at hNonEmpty
    have hMsgEq : tsoRead s1.tso .core1 (slotAddr (s1.consHead % N)) = s1.enqueued.getD s1.consHead 0 := by
      rw [core1_reads_slot hInv]
      exact hInv.hMainSlots s1.consHead (Nat.le_refl _) hNonEmpty
    have hDeq' : s1.dequeued ++ [tsoRead s1.tso .core1 (slotAddr (s1.consHead % N))] =
        s1.enqueued.take (s1.consHead + 1) := by
      rw [hMsgEq, hInv.hDeqPrefix]
      have hLenLt : s1.consHead < s1.enqueued.length := by
        rw [hInv.hEnqLen]; have := hInv.hOrder; omega
      exact (take_append_one_eq hLenLt).symm
    exact {
      hOrder := ⟨by change visHead s1 ≤ s1.consHead + 1; have := hInv.hOrder; omega,
                 by change s1.consHead + 1 ≤ visTail s1; omega,
                 hInv.hOrder.2.2⟩
      hBounded := hInv.hBounded
      hNoWrap := hInv.hNoWrap
      hEnqLen := hInv.hEnqLen
      hDeqPrefix := hDeq'
      hMainSlots := fun k hCk hKv => by
        change s1.consHead + 1 ≤ k at hCk
        change k < visTail s1 at hKv
        exact hInv.hMainSlots k (by omega) hKv
      hProdSb := by
        have hNe : (CoreId.core0 == CoreId.core1) = false := by decide
        cases hInv.hProdSb with
        | inl hEq =>
          left; dsimp only [tsoStore, visTail]; simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hEq
        | inr hCase =>
          right
          rcases hCase with ⟨hLt, hSlot, hEq⟩
          exact ⟨hLt, hSlot, by dsimp only [tsoStore, visTail]; simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hEq⟩
      hConsSb := by
        dsimp only [tsoStore, visHead]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [hInv.hConsSb]
        exact (canonicalConsWrites_append_one (visHead s1) s1.consHead hInv.hOrder.1).symm
    }
  | flushCore0 =>
    cases hInv.hProdSb with
    | inl hEq =>
      by_cases hLt : visTail s1 < s1.prodTail
      · have hUnfold : s1.tso.sb .core0 =
            (slotAddr (visTail s1 % N), s1.enqueued.getD (visTail s1) 0) ::
            (TAIL_ADDR, UInt64.ofNat (visTail s1 + 1)) ::
            canonicalProdWrites N s1.enqueued (visTail s1 + 1) s1.prodTail := by
          rw [hEq, canonicalProdWrites_pos N s1.enqueued (visTail s1) s1.prodTail hLt]
        have hVh' : visHead ({ s1 with tso := tsoFlushOne s1.tso .core0 } : SpscTsoSystem N) = visHead s1 := by
          dsimp only [visHead, tsoFlushOne]; rw [hUnfold]
          have hNe : (HEAD_ADDR == slotAddr (visTail s1 % N)) = false := by
            simp [Ne.symm (slotAddr_ne_head _)]
          simp only [memWrite, hNe, Bool.false_eq_true, ↓reduceIte]
        have hVt' : visTail ({ s1 with tso := tsoFlushOne s1.tso .core0 } : SpscTsoSystem N) = visTail s1 := by
          dsimp only [visTail, tsoFlushOne]; rw [hUnfold]
          have hNe : (TAIL_ADDR == slotAddr (visTail s1 % N)) = false := by
            simp [Ne.symm (slotAddr_ne_tail _)]
          simp only [memWrite, hNe, Bool.false_eq_true, ↓reduceIte]
        exact {
          hOrder := by rw [hVh', hVt']; exact hInv.hOrder
          hBounded := by rw [hVh']; exact hInv.hBounded
          hNoWrap := hInv.hNoWrap
          hEnqLen := hInv.hEnqLen
          hDeqPrefix := hInv.hDeqPrefix
          hMainSlots := fun k hCk hKv => by
            dsimp only at hCk
            rw [hVt'] at hKv
            dsimp only [tsoFlushOne]
            rw [hUnfold]
            have hModNe : k % N ≠ visTail s1 % N :=
              mod_ne_of_sub_lt hKv (by have := hInv.hOrder; have := hInv.hBounded; omega)
            have hAddrNe : (slotAddr (k % N) == slotAddr (visTail s1 % N)) = false := by
              simp [beq_eq_false_iff_ne]
              intro h; exact hModNe (slotAddr_inj h)
            simp only [memWrite, hAddrNe, Bool.false_eq_true, ↓reduceIte]
            exact hInv.hMainSlots k hCk hKv
          hProdSb := Or.inr ⟨by rw [hVt']; exact hLt,
            by rw [hVt']; dsimp only [tsoFlushOne]; rw [hUnfold]; simp [memWrite],
            by rw [hVt']; dsimp only [tsoFlushOne]; rw [hUnfold]; simp⟩
          hConsSb := by
            rw [hVh']
            dsimp only [tsoFlushOne]; rw [hUnfold]
            have hNe : (CoreId.core1 == CoreId.core0) = false := by decide
            simp only [hNe, Bool.false_eq_true, ↓reduceIte]
            exact hInv.hConsSb
        }
      · have hEmpty : s1.tso.sb .core0 = [] := by
          rw [hEq, canonicalProdWrites_neg N s1.enqueued (visTail s1) s1.prodTail hLt]
        have hId : tsoFlushOne s1.tso .core0 = s1.tso := by
          unfold tsoFlushOne; rw [hEmpty]
        simpa [hId] using hInv
    | inr hCase =>
      rcases hCase with ⟨hLt, hSlot, hEq⟩
      have hVh' : visHead ({ s1 with tso := tsoFlushOne s1.tso .core0 } : SpscTsoSystem N) = visHead s1 := by
        dsimp only [visHead, tsoFlushOne]; rw [hEq]
        have hNe : (HEAD_ADDR == TAIL_ADDR) = false := by decide
        simp only [memWrite, hNe, Bool.false_eq_true, ↓reduceIte]
      have hVt' : visTail ({ s1 with tso := tsoFlushOne s1.tso .core0 } : SpscTsoSystem N) = visTail s1 + 1 := by
        dsimp only [visTail, tsoFlushOne]; rw [hEq]
        simp only [memWrite, beq_self_eq_true, ↓reduceIte]
        exact uint64_toNat_ofNat_lt (by have := hInv.hNoWrap; omega)
      exact {
        hOrder := by rw [hVh', hVt']; dsimp only; have := hInv.hOrder; omega
        hBounded := by rw [hVh']; exact hInv.hBounded
        hNoWrap := hInv.hNoWrap
        hEnqLen := hInv.hEnqLen
        hDeqPrefix := hInv.hDeqPrefix
        hMainSlots := fun k hCk hKv => by
          rw [hVt'] at hKv
          dsimp only [tsoFlushOne]; rw [hEq]
          have hNeT : (slotAddr (k % N) == TAIL_ADDR) = false := by simp [slotAddr_ne_tail]
          simp only [memWrite, hNeT, Bool.false_eq_true, ↓reduceIte]
          by_cases hEqK : k = visTail s1
          · subst hEqK; exact hSlot
          · exact hInv.hMainSlots k hCk (by omega)
        hProdSb := Or.inl (by rw [hVt']; dsimp only [tsoFlushOne]; rw [hEq]; simp)
        hConsSb := by
          rw [hVh']
          dsimp only [tsoFlushOne]; rw [hEq]
          have hNe : (CoreId.core1 == CoreId.core0) = false := by decide
          simp only [hNe, Bool.false_eq_true, ↓reduceIte]
          exact hInv.hConsSb
      }
  | flushCore1 =>
    by_cases hLt : visHead s1 < s1.consHead
    · have hUnfold : s1.tso.sb .core1 =
          (HEAD_ADDR, UInt64.ofNat (visHead s1 + 1)) ::
          canonicalConsWrites (visHead s1 + 1) s1.consHead := by
        rw [hInv.hConsSb, canonicalConsWrites_pos (visHead s1) s1.consHead hLt]
      have hVh' : visHead ({ s1 with tso := tsoFlushOne s1.tso .core1 } : SpscTsoSystem N) = visHead s1 + 1 := by
        dsimp only [visHead, tsoFlushOne]; rw [hUnfold]
        simp only [memWrite, beq_self_eq_true, ↓reduceIte]
        exact uint64_toNat_ofNat_lt (by have := hInv.hOrder; have := hInv.hNoWrap; omega)
      have hVt' : visTail ({ s1 with tso := tsoFlushOne s1.tso .core1 } : SpscTsoSystem N) = visTail s1 := by
        dsimp only [visTail, tsoFlushOne]; rw [hUnfold]
        have hNe : (TAIL_ADDR == HEAD_ADDR) = false := by decide
        simp only [memWrite, hNe, Bool.false_eq_true, ↓reduceIte]
      exact {
        hOrder := by rw [hVh', hVt']; dsimp only; have := hInv.hOrder; omega
        hBounded := by rw [hVh']; dsimp only; have := hInv.hBounded; omega
        hNoWrap := hInv.hNoWrap
        hEnqLen := hInv.hEnqLen
        hDeqPrefix := hInv.hDeqPrefix
        hMainSlots := fun k hCk hKv => by
          rw [hVt'] at hKv
          dsimp only [tsoFlushOne]; rw [hUnfold]
          have hNeH : (slotAddr (k % N) == HEAD_ADDR) = false := by simp [slotAddr_ne_head]
          simp only [memWrite, hNeH, Bool.false_eq_true, ↓reduceIte]
          exact hInv.hMainSlots k hCk hKv
        hProdSb := by
          unfold ProdSbShape
          rw [hVt']
          have hNe : (CoreId.core0 == CoreId.core1) = false := by decide
          cases hInv.hProdSb with
          | inl hEq =>
            left; dsimp only [tsoFlushOne]; rw [hUnfold]
            simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hEq
          | inr hCase =>
            right
            rcases hCase with ⟨hLtP, hSlot, hEq⟩
            refine ⟨hLtP, ?_, ?_⟩
            · dsimp only [tsoFlushOne]; rw [hUnfold]
              have hNeH : (slotAddr (visTail s1 % N) == HEAD_ADDR) = false := by simp [slotAddr_ne_head]
              simp only [memWrite, hNeH, Bool.false_eq_true, ↓reduceIte]
              exact hSlot
            · dsimp only [tsoFlushOne]; rw [hUnfold]
              simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hEq
        hConsSb := by
          rw [hVh']
          dsimp only [tsoFlushOne]; rw [hUnfold]; simp
      }
    · have hEmpty : s1.tso.sb .core1 = [] := by
        rw [hInv.hConsSb, canonicalConsWrites_neg (visHead s1) s1.consHead hLt]
      have hId : tsoFlushOne s1.tso .core1 = s1.tso := by
        unfold tsoFlushOne; rw [hEmpty]
      simpa [hId] using hInv

/-- Multi-step preservation of `SpscTsoInv` over any finite interleaved execution trace. -/
theorem spscTsoInv_steps {N : Nat} {s1 s2 : SpscTsoSystem N}
    (hInv : SpscTsoInv N s1) (hSteps : SpscSteps N s1 s2) :
    SpscTsoInv N s2 := by
  induction hSteps with
  | refl _ => exact hInv
  | step h1 _ ih => exact ih (spscTsoInv_step hInv h1)

-- ----------------------------------------------------------------------------
-- Required Part B Main Theorems
-- ----------------------------------------------------------------------------

/-- Theorem B.1 (`tso_fifo_preserves_payload_before_tail`):
    Under arbitrary interleaved x86-TSO store-buffer flushes and ARMv8 release-acquire
    barriers, whenever Core 1 observes `TAIL_ADDR > consHead`, the payload write to
    `slotAddr (consHead % N)` has ALREADY drained to main memory, so Core 1 ALWAYS
    reads the exact committed message `enqueued[consHead]` (0 torn reads, 0 stale slots). -/
theorem tso_fifo_preserves_payload_before_tail
    (N : Nat) (s : SpscTsoSystem N)
    (hReach : SpscSteps N (spscInit N) s)
    (hObs : s.consHead < (armAcquireLoad s.tso .core1 TAIL_ADDR).toNat) :
    tsoRead s.tso .core1 (slotAddr (s.consHead % N)) = s.enqueued.getD s.consHead 0 := by
  have hInv := spscTsoInv_steps (spscTsoInv_init N) hReach
  rw [core1_reads_visTail hInv] at hObs
  rw [core1_reads_slot hInv]
  exact hInv.hMainSlots s.consHead (Nat.le_refl _) hObs

/-- Theorem B.2 (`tso_ring_fifo_exact_delivery`):
    In every reachable multi-core state, the sequence of messages dequeued by Core 1
    is the exact prefix `enqueued.take consHead` of the messages enqueued by Core 0
    (zero duplication, zero reordering, zero loss). -/
theorem tso_ring_fifo_exact_delivery
    (N : Nat) (s : SpscTsoSystem N)
    (hReach : SpscSteps N (spscInit N) s) :
    s.dequeued = s.enqueued.take s.consHead := by
  have hInv := spscTsoInv_steps (spscTsoInv_init N) hReach
  exact hInv.hDeqPrefix

/-- Theorem B.3 (`tso_ring_bounded_no_overflow`):
    In every reachable multi-core state, Core 0 never overflows the ring or overwrites
    an unread slot: `consHead ≤ prodTail` and `prodTail - consHead ≤ N`
    (and `prodTail - visHead ≤ N`). -/
theorem tso_ring_bounded_no_overflow
    (N : Nat) (s : SpscTsoSystem N)
    (hReach : SpscSteps N (spscInit N) s) :
    s.consHead ≤ s.prodTail ∧ s.prodTail - s.consHead ≤ N := by
  have hInv := spscTsoInv_steps (spscTsoInv_init N) hReach
  have hOrd := hInv.hOrder
  have hBnd := hInv.hBounded
  exact ⟨by omega, by omega⟩

-- ============================================================================
-- PART C: AMD Zen 3–5 Page-Walk, Split-TLB & Shootdown Weak-Memory Disclosure
-- ============================================================================
-- Empirical silicon hazards (Apache-2.0 attribution to `anthropics/rattle`
-- `x86-model`, `x86/docs/{MEMORY,ERRATA}.md` & `X86/Chip/Standing.lean`):
--   1. `loadPassesWalk` (`MEMORY.md` #34, `Standing.lean`: `onAmd`):
--      On AMD Zen 3–5, younger loads can execute ahead of an older access
--      waiting for a page walk (`y = 1; map a || store a; r = y` yields `r = 0`
--      with no fault). `LFENCE` does NOT stop `loadPassesWalk` in the AMD
--      architecture/model; `MFENCE` or a serializing instruction is required.
--   2. Stale Code TLB after Data `#PF` & Stale Data TLB after Fetch `#PF`
--      (`MEMORY.md` #33): a raised `#PF` evicts translations ONLY for the
--      faulting access kind (data vs fetch), leaving stale entries in the other
--      TLB intact until an explicit `INVLPG`/CR3 reload + serializing barrier.
--   3. Unordered `INVLPGB` & Zen 5 Erratum 1718 (`MEMORY.md` #36, `ERRATA.md`):
--      Noble NEVER assumes `withOrderedShootdowns` (`invlpgbSplits`,
--      `invlpgbPassesIssuer`, `invlpgbKeepsCode`, `invlpgbSkipsOtherAsid`).
--      On Zen 5 without CPUID `8000_0021h` EAX bit 4, a single `INVLPGB +
--      TLBSYNC` can leave a stale translation unless a second `TLBSYNC` or a
--      full serializing IPI shootdown is executed.

/-- Hardware TLB partition: split data TLB (D-TLB) vs instruction/code TLB (I-TLB). -/
inductive TlbAccessKind where
  | data
  | code
  deriving DecidableEq, Repr

/-- Explicit memory/TLB barrier kinds for dynamic page-table transitions on AMD Zen 3–5. -/
inductive AmdPageWalkBarrier where
  | none
  | lfence
  | mfence
  | serializingCr3Invlpg
  | invlpgbSingleTlbsync
  | invlpgbDoubleTlbsync
  deriving DecidableEq, Repr

/-- Whether `b` stops AMD `loadPassesWalk` read-ahead (`MEMORY.md` #34).
    Crucially, `LFENCE` alone returns `false`! Only `MFENCE` or a full
    serializing instruction (`CR3`/`INVLPG`/`CPUID`) stops `loadPassesWalk`. -/
def stopsLoadPassesWalk : AmdPageWalkBarrier → Bool
  | .none                 => false
  | .lfence               => false
  | .mfence               => true
  | .serializingCr3Invlpg => true
  | .invlpgbSingleTlbsync => false
  | .invlpgbDoubleTlbsync => false

/-- Whether `b` guarantees cross-core shootdown completion on AMD Zen 5 under
    erratum 1718 (`ERRATA.md`), parameterized by CPUID `8000_0021h` EAX bit 4
    (`cpuidInvLpgbFix`). Never assumes Rattle's unsound `withOrderedShootdowns`. -/
def shootdownCompleteZen5 (cpuidInvLpgbFix : Bool) : AmdPageWalkBarrier → Bool
  | .serializingCr3Invlpg => true
  | .invlpgbDoubleTlbsync => true
  | .invlpgbSingleTlbsync => cpuidInvLpgbFix
  | .mfence               => false
  | .lfence               => false
  | .none                 => false

/-- Split I-TLB / D-TLB state per core, explicitly separating data and code
    cached translations so `#PF` eviction cannot silently conflate them. -/
structure SplitTlbState where
  dataTlb : List (UInt64 × WalkResult)
  codeTlb : List (UInt64 × WalkResult)
  deriving DecidableEq, Repr

/-- Lookup a cached translation for virtual page `va` in a TLB list. -/
def tlbHasEntry (tlb : List (UInt64 × WalkResult)) (va : UInt64) : Bool :=
  tlb.any (fun p => p.1 == va)

/-- Evict all entries matching `va` from a single TLB partition. -/
def tlbEvictVa (tlb : List (UInt64 × WalkResult)) (va : UInt64) : List (UInt64 × WalkResult) :=
  tlb.filter (fun p => p.1 != va)

/-- Hardware `#PF` eviction semantics (`MEMORY.md` #33): a raised data `#PF` at
    `va` evicts `va` from `dataTlb` ONLY (leaving stale `codeTlb` entries intact);
    a raised fetch `#PF` at `va` evicts `va` from `codeTlb` ONLY (leaving stale
    `dataTlb` entries intact on Zen). -/
def splitTlbOnPageFault (st : SplitTlbState) (kind : TlbAccessKind) (va : UInt64) :
    SplitTlbState :=
  match kind with
  | .data => { st with dataTlb := tlbEvictVa st.dataTlb va }
  | .code => { st with codeTlb := tlbEvictVa st.codeTlb va }

/-- Full serializing `INVLPG` / `CR3` reload barrier evicts `va` from BOTH
    `dataTlb` and `codeTlb`. -/
def splitTlbOnSerializingInvlpg (st : SplitTlbState) (va : UInt64) : SplitTlbState :=
  { dataTlb := tlbEvictVa st.dataTlb va
    codeTlb := tlbEvictVa st.codeTlb va }

/-- Litmus machine for AMD `loadPassesWalk` (`MEMORY.md` #34):
    Models `y = 1; map a || store a; <barrier>; r = y` on AMD Zen 3–5.
    When `stopsLoadPassesWalk barrier = false`, the reader may observe `r = 0`
    even though `store a` did not fault (its page walk saw `map a` after `y = 1`,
    while the younger load `r = y` executed ahead of the walk!). -/
def amdLoadPassesWalkMayObserveStale (barrier : AmdPageWalkBarrier) : Bool :=
  !stopsLoadPassesWalk barrier

/-- Required non-default hardware disclosure structure for dynamic page-table
    transitions on AMD Zen 3–5 silicon. Every dynamic-PT proof MUST explicitly
    carry these hypotheses rather than silently assuming plain TSO or
    `withOrderedShootdowns`. -/
structure AmdZen5PageWalkHyp where
  /-- Barrier placed between page-walk-dependent access and subsequent load. -/
  walkBarrier       : AmdPageWalkBarrier
  /-- Shootdown barrier used across cores after PTE revocation/remap. -/
  shootdownBarrier  : AmdPageWalkBarrier
  /-- Observed CPUID `8000_0021h` EAX bit 4 (`false` if unknown/masked). -/
  cpuidInvLpgbFix   : Bool
  /-- Explicit proof obligation: barrier stops AMD `loadPassesWalk`. -/
  hStopsReadAhead   : stopsLoadPassesWalk walkBarrier = true
  /-- Explicit proof obligation: cross-core shootdown handles Zen 5 erratum 1718
      without assuming `withOrderedShootdowns`. -/
  hShootdownSound   : shootdownCompleteZen5 cpuidInvLpgbFix shootdownBarrier = true
  /-- Explicit proof obligation: code TLB invalidation is performed explicitly
      (never relying on a data `#PF` to flush I-TLB). -/
  hExplicitCodeFlush : shootdownBarrier = .serializingCr3Invlpg

private theorem tlbHasEntry_evict_false (tlb : List (UInt64 × WalkResult)) (va : UInt64) :
    tlbHasEntry (tlbEvictVa tlb va) va = false := by
  induction tlb with
  | nil => rfl
  | cons hd tl ih =>
    unfold tlbEvictVa tlbHasEntry at ih ⊢
    simp only [List.filter_cons]
    cases hne : (hd.1 != va) with
    | true =>
      simp only [↓reduceIte, List.any_cons, Bool.or_eq_false_iff]
      have hbeq : (hd.1 == va) = false := by
        cases hb : (hd.1 == va)
        · rfl
        · simp [bne, hb] at hne
      exact ⟨hbeq, ih⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Theorem C.1 (`pt_serializing_barrier_flushes_both_tlbs_and_stops_readahead`):
    Under any satisfied `AmdZen5PageWalkHyp`, the serializing shootdown barrier
    simultaneously evicts `va` from BOTH `dataTlb` and `codeTlb`, stops AMD
    `loadPassesWalk` stale read-ahead (`amdLoadPassesWalkMayObserveStale = false`),
    and guarantees Zen 5 erratum-1718-safe shootdown completion. -/
theorem pt_serializing_barrier_flushes_both_tlbs_and_stops_readahead
    (hyp : AmdZen5PageWalkHyp) (st : SplitTlbState) (va : UInt64) :
    let st' := splitTlbOnSerializingInvlpg st va
    tlbHasEntry st'.dataTlb va = false ∧
    tlbHasEntry st'.codeTlb va = false ∧
    amdLoadPassesWalkMayObserveStale hyp.walkBarrier = false ∧
    shootdownCompleteZen5 hyp.cpuidInvLpgbFix hyp.shootdownBarrier = true := by
  refine ⟨tlbHasEntry_evict_false st.dataTlb va,
          tlbHasEntry_evict_false st.codeTlb va,
          ?_, hyp.hShootdownSound⟩
  unfold amdLoadPassesWalkMayObserveStale
  rw [hyp.hStopsReadAhead]
  rfl

/-- Concrete stale executable walk result cached in both D-TLB and I-TLB. -/
def staleExecWalk : WalkResult :=
  { physAddr := RX_LOAD_VADDR
    physByte := RX_LOAD_VADDR
    effWrite := false
    effUser  := false
    effExec  := true
    isHuge2M := false }

/-- Concrete split TLB containing `RX_LOAD_VADDR` in both D-TLB and I-TLB. -/
def splitTlbWithBoth : SplitTlbState :=
  { dataTlb := [(RX_LOAD_VADDR, staleExecWalk)]
    codeTlb := [(RX_LOAD_VADDR, staleExecWalk)] }

/-- Fail-closed negative control C.1: a data `#PF` evicts `dataTlb` ONLY,
    leaving the stale executable `codeTlb` entry intact (`MEMORY.md` #33). -/
theorem neg_data_pf_retains_stale_code_tlb :
    let st' := splitTlbOnPageFault splitTlbWithBoth .data RX_LOAD_VADDR
    tlbHasEntry st'.dataTlb RX_LOAD_VADDR = false ∧
    tlbHasEntry st'.codeTlb RX_LOAD_VADDR = true := by
  decide

/-- Fail-closed negative control C.2: a fetch `#PF` evicts `codeTlb` ONLY,
    leaving the stale `dataTlb` entry intact on AMD Zen (`MEMORY.md` #33). -/
theorem neg_fetch_pf_retains_stale_data_tlb :
    let st' := splitTlbOnPageFault splitTlbWithBoth .code RX_LOAD_VADDR
    tlbHasEntry st'.codeTlb RX_LOAD_VADDR = false ∧
    tlbHasEntry st'.dataTlb RX_LOAD_VADDR = true := by
  decide

/-- Fail-closed negative control C.3: `LFENCE` alone does NOT stop AMD
    `loadPassesWalk` (`stopsLoadPassesWalk .lfence = false`, stale `r = 0`
    observable in `y = 1; map a || store a; lfence; r = y`), whereas `MFENCE`
    and serializing `CR3`/`INVLPG` DO stop it (`MEMORY.md` #34). -/
theorem neg_lfence_does_not_stop_load_passes_walk :
    stopsLoadPassesWalk .none = false ∧
    stopsLoadPassesWalk .lfence = false ∧
    amdLoadPassesWalkMayObserveStale .lfence = true ∧
    stopsLoadPassesWalk .mfence = true ∧
    stopsLoadPassesWalk .serializingCr3Invlpg = true := by
  decide

/-- Fail-closed negative control C.4 (AMD Zen 5 Erratum 1718): without confirmed
    CPUID `8000_0021h` EAX bit 4 (`cpuidInvLpgbFix = false`), a single
    `INVLPGB + TLBSYNC` does NOT guarantee shootdown completion; a second
    `TLBSYNC` or serializing `CR3`/`INVLPG` shootdown is required. -/
theorem neg_single_tlbsync_insufficient_erratum_1718 :
    shootdownCompleteZen5 false .invlpgbSingleTlbsync = false ∧
    shootdownCompleteZen5 false .invlpgbDoubleTlbsync = true ∧
    shootdownCompleteZen5 false .serializingCr3Invlpg = true ∧
    shootdownCompleteZen5 true .invlpgbSingleTlbsync = true := by
  decide

end X86_64PageTableTsoSem
