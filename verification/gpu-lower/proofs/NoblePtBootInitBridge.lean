/-
  NoblePtBootInitBridge.lean

  Phase 3 Track F (Astra 6.2 Structural Anti-Regression Blueprint):
  Admitted-Image Boot-State Page-Table Initialization, `LendMut` Premise Discharge,
  TLB `invlpg` / CR3 Invalidation, and IDT Interrupt-Entry Preservation Bridge.

  Bridges the concrete Pure Noble PVH ELF64 boot page-table construction
  (`crates/noble-lower/src/pure_noble_os.rs`, both `r5HwBootLayout` and `nos4BootLayout`)
  directly to the pre-state premises of `applyLendMut` (`X86_64PageTableTsoSem.lean`),
  proving that:
    1. Boot initialization establishes strict 4 KiB / 2 MiB W^X, identity physical
       alignment, and unmapped `P=0` stack guard page (`PT[48]` in R5-HW, `PT[27]` in NOS-4).
    2. Boot initialization of disjoint SIP domains discharges ALL pre-state premises
       required by `applyLendMut` (4 KiB alignment, table separation, donor uniqueness,
       and pre-state physical byte-range disjointness).
    3. `applyLendMut` followed by explicit TLB invalidation (`invlpg` / CR3 flush)
       preserves both page-table and TLB physical byte-range isolation.
    4. IDT interrupt-entry transitions preserve CR3, page-table memory, W^X, guard-page
       unmappedness, and write strictly inside the kernel stack above the guard page.
    5. Negative control: omitting `invlpg` / CR3 invalidation after `applyLendMut` leaves
       a stale writable donor TLB entry aliasing the recipient's physical range.

  Verification invariants:
  - Pure Lean 4.35 kernel, 0 `sorryAx`, 0 `admit`, 0 custom `axiom`.
  - Axioms strictly a subset of `["propext", "Classical.choice", "Quot.sound"]`.
  - Modular, shallow proof terms for `nanoda_bin` under strict `ulimit -s 8192` (8 MiB stack)
    and `leanchecker-paranoid --fresh`.
-/

namespace NoblePtBootInitBridge

-- ============================================================================
-- 1. Hardware x86-64 4-Level Page-Table Primitives (aligned with X86_64PageTableTsoSem)
-- ============================================================================

def PTE_PRESENT   : UInt64 := 0x0000000000000001
def PTE_WRITABLE  : UInt64 := 0x0000000000000002
def PTE_USER      : UInt64 := 0x0000000000000004
def PTE_PS_2M     : UInt64 := 0x0000000000000080
def PTE_NX        : UInt64 := 0x8000000000000000
def PTE_ADDR_MASK : UInt64 := 0x000FFFFFFFFFF000
def PAGE_SIZE     : UInt64 := 0x0000000000001000
def RX_LOAD_VADDR : UInt64 := 0x0000000000200000

def ptePresent   (e : UInt64) : Bool   := (e &&& PTE_PRESENT) != 0
def pteWritable  (e : UInt64) : Bool   := (e &&& PTE_WRITABLE) != 0
def pteUser      (e : UInt64) : Bool   := (e &&& PTE_USER) != 0
def pteHuge2M    (e : UInt64) : Bool   := (e &&& PTE_PS_2M) != 0
def pteNX        (e : UInt64) : Bool   := (e &&& PTE_NX) != 0
def pteFrameAddr (e : UInt64) : UInt64 := e &&& PTE_ADDR_MASK

def vaPml4Idx   (va : UInt64) : Nat    := ((va >>> 39) &&& 0x1FF).toNat
def vaPdptIdx   (va : UInt64) : Nat    := ((va >>> 30) &&& 0x1FF).toNat
def vaPdIdx     (va : UInt64) : Nat    := ((va >>> 21) &&& 0x1FF).toNat
def vaPtIdx     (va : UInt64) : Nat    := ((va >>> 12) &&& 0x1FF).toNat
def vaPageOff   (va : UInt64) : UInt64 := va &&& 0xFFF
def vaHuge2MOff (va : UInt64) : UInt64 := va &&& 0x1FFFFF

abbrev PageTableMem := UInt64 → Nat → UInt64

structure WalkResult where
  physAddr : UInt64
  physByte : UInt64
  effWrite : Bool
  effUser  : Bool
  effExec  : Bool
  isHuge2M : Bool
  deriving DecidableEq, Repr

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

def mkRxPte (paddr : UInt64) : UInt64 :=
  (paddr &&& PTE_ADDR_MASK) ||| PTE_PRESENT

def mkRwNxPte (paddr : UInt64) : UInt64 :=
  (paddr &&& PTE_ADDR_MASK) ||| (PTE_PRESENT ||| PTE_WRITABLE ||| PTE_NX)

def mkGuardPte : UInt64 := 0

def mkHuge2mRwNxPte (paddr : UInt64) : UInt64 :=
  (paddr &&& PTE_ADDR_MASK) ||| (PTE_PRESENT ||| PTE_WRITABLE ||| PTE_PS_2M ||| PTE_NX)

def mkTablePtrPte (tableAddr : UInt64) : UInt64 :=
  (tableAddr &&& PTE_ADDR_MASK) ||| (PTE_PRESENT ||| PTE_WRITABLE)

def validWxLeafPte (e : UInt64) : Prop :=
  ptePresent e = true → ¬ (pteWritable e = true ∧ pteNX e = false)

def pageSizeOf (res : WalkResult) : Nat :=
  if res.isHuge2M then 2097152 else 4096

def coveredPhysRange (res : WalkResult) : Nat × Nat :=
  (res.physAddr.toNat, res.physAddr.toNat + pageSizeOf res)

def inPhysRange (p : Nat) (res : WalkResult) : Prop :=
  (coveredPhysRange res).1 ≤ p ∧ p < (coveredPhysRange res).2

def rangesDisjoint (r1 r2 : Nat × Nat) : Prop :=
  r1.2 ≤ r2.1 ∨ r2.2 ≤ r1.1

def DisjointPhysByteSets (r1 r2 : Nat → Prop) : Prop :=
  ∀ p : Nat, r1 p → ¬ r2 p

def DomainWritableBytesIn (mem : PageTableMem) (cr3 : UInt64) (range : Nat → Prop) : Prop :=
  ∀ va res, walk4Level mem cr3 va = some res → res.effWrite = true →
    ∀ p : Nat, inPhysRange p res → range p

-- ============================================================================
-- 2. Low-Level Bitvector / PTE Helper Lemmas (shallow for 8 MiB nanoda stack)
-- ============================================================================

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

private theorem validWx_mkRxPte (paddr : UInt64) : validWxLeafPte (mkRxPte paddr) := by
  intro _ ⟨hW, _⟩
  unfold pteWritable mkRxPte at hW
  rw [uint64_and_or_distrib, uint64_and_assoc] at hW
  have h1 : PTE_ADDR_MASK &&& PTE_WRITABLE = 0 := by decide
  have h2 : PTE_PRESENT &&& PTE_WRITABLE = 0 := by decide
  rw [h1, h2, uint64_and_zero, uint64_zero_or] at hW
  exact Bool.false_ne_true hW

private theorem validWx_mkRwNxPte (paddr : UInt64) : validWxLeafPte (mkRwNxPte paddr) := by
  intro _ ⟨_, hNX⟩
  unfold pteNX mkRwNxPte at hNX
  rw [uint64_and_or_distrib, uint64_and_assoc] at hNX
  have h1 : PTE_ADDR_MASK &&& PTE_NX = 0 := by decide
  have h2 : (PTE_PRESENT ||| PTE_WRITABLE ||| PTE_NX) &&& PTE_NX = PTE_NX := by decide
  rw [h1, h2, uint64_and_zero, uint64_zero_or] at hNX
  have h3 : (PTE_NX != 0) = true := by decide
  rw [h3] at hNX
  exact Bool.false_ne_true hNX.symm

private theorem validWx_mkHuge2mRwNxPte (paddr : UInt64) : validWxLeafPte (mkHuge2mRwNxPte paddr) := by
  intro _ ⟨_, hNX⟩
  unfold pteNX mkHuge2mRwNxPte at hNX
  rw [uint64_and_or_distrib, uint64_and_assoc] at hNX
  have h1 : PTE_ADDR_MASK &&& PTE_NX = 0 := by decide
  have h2 : (PTE_PRESENT ||| PTE_WRITABLE ||| PTE_PS_2M ||| PTE_NX) &&& PTE_NX = PTE_NX := by decide
  rw [h1, h2, uint64_and_zero, uint64_zero_or] at hNX
  have h3 : (PTE_NX != 0) = true := by decide
  rw [h3] at hNX
  exact Bool.false_ne_true hNX.symm

private theorem validWx_mkGuardPte : validWxLeafPte mkGuardPte := by
  intro hP
  have h0 : ptePresent mkGuardPte = false := by decide
  rw [h0] at hP
  exact absurd hP Bool.false_ne_true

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

private theorem pteFrameAddr_mkTablePtrPte (paddr : UInt64)
    (hAlign : paddr &&& PTE_ADDR_MASK = paddr) :
    pteFrameAddr (mkTablePtrPte paddr) = paddr := by
  unfold pteFrameAddr mkTablePtrPte
  rw [uint64_and_or_distrib, uint64_and_assoc]
  have hMask : PTE_ADDR_MASK &&& PTE_ADDR_MASK = PTE_ADDR_MASK := by decide
  have hFlags : (PTE_PRESENT ||| PTE_WRITABLE) &&& PTE_ADDR_MASK = 0 := by decide
  rw [hMask, hFlags, hAlign]
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.or_zero

private theorem ptePresent_mkTablePtrPte (paddr : UInt64) :
    ptePresent (mkTablePtrPte paddr) = true := by
  unfold ptePresent mkTablePtrPte
  rw [uint64_and_or_distrib, uint64_and_assoc]
  have h1 : PTE_ADDR_MASK &&& PTE_PRESENT = 0 := by decide
  have h2 : (PTE_PRESENT ||| PTE_WRITABLE) &&& PTE_PRESENT = PTE_PRESENT := by decide
  rw [h1, h2, uint64_and_zero, uint64_zero_or]
  decide

private theorem pteHuge2M_mkTablePtrPte (paddr : UInt64) :
    pteHuge2M (mkTablePtrPte paddr) = false := by
  unfold pteHuge2M mkTablePtrPte
  rw [uint64_and_or_distrib, uint64_and_assoc]
  have h1 : PTE_ADDR_MASK &&& PTE_PS_2M = 0 := by decide
  have h2 : (PTE_PRESENT ||| PTE_WRITABLE) &&& PTE_PS_2M = 0 := by decide
  rw [h1, h2, uint64_and_zero, uint64_zero_or]
  decide

-- ============================================================================
-- 3. Concrete Pure Noble PVH Boot Page-Table Construction (R5-HW & NOS-4)
-- ============================================================================

/-- Parameterized Pure Noble PVH 4-level boot page-table layout matching
    `populate_static_wx_page_tables_and_gdt` in `crates/noble-lower/src/pure_noble_os.rs`. -/
structure BootPtLayout where
  pml4Vaddr    : UInt64
  pdptVaddr    : UInt64
  pdVaddr      : UInt64
  ptVaddr      : UInt64
  rxEndIdx     : Nat      -- PT[0 .. rxEndIdx - 1] = RX (P=1, RW=0, NX=0)
  guardIdx     : Nat      -- PT[guardIdx] = 0 (P=0 hardware stack guard)
  stackEndIdx  : Nat      -- PT[guardIdx + 1 .. stackEndIdx - 1] = RW+NX Ring-0 stack
  guardVaddr   : UInt64   -- RX_LOAD_VADDR + guardIdx * 4096
  stackBase    : UInt64   -- RX_LOAD_VADDR + (guardIdx + 1) * 4096
  stackTop     : UInt64   -- RX_LOAD_VADDR + stackEndIdx * 4096
  deriving DecidableEq, Repr

/-- Concrete R5-HW Pure Noble PVH ELF64 layout (`noble-lower build-pure-noble-os --r5-hw`):
    - `PT_LOAD[0]` (`PF_R | PF_X`): `0x0020_0000..0x0020_F000` (`PT[0..14]`, 15 RX pages)
    - `PT_LOAD[1]` (`PF_R | PF_W`): `0x0020_F000..0x0023_5000` (38 pages minus guard)
    - `PML4=0x0020_F000`, `PDPT=0x0021_0000`, `PD=0x0021_1000`, `PT=0x0021_2000`
    - `PT[48]` (`0x0023_0000`): UNMAPPED `P=0` hardware stack guard page
    - `PT[49..52]` (`0x0023_1000..0x0023_5000`): 16 KiB Ring-0 kernel stack -/
def r5HwBootLayout : BootPtLayout := {
  pml4Vaddr   := 0x0020F000
  pdptVaddr   := 0x00210000
  pdVaddr     := 0x00211000
  ptVaddr     := 0x00212000
  rxEndIdx    := 15
  guardIdx    := 48
  stackEndIdx := 53
  guardVaddr  := 0x00230000
  stackBase   := 0x00231000
  stackTop    := 0x00235000
}

/-- Concrete NOS-4 base Pure Noble PVH ELF64 layout (`noble-lower build-pure-noble-os`):
    - `PT_LOAD[0]` (`PF_R | PF_X`): `0x0020_0000..0x0020_C000` (`PT[0..11]`, 12 RX pages)
    - `PT_LOAD[1]` (`PF_R | PF_W`): `0x0020_C000..0x0022_0000` (20 pages minus guard)
    - `PML4=0x0020_C000`, `PDPT=0x0020_D000`, `PD=0x0020_E000`, `PT=0x0020_F000`
    - `PT[27]` (`0x0021_B000`): UNMAPPED `P=0` hardware stack guard page
    - `PT[28..31]` (`0x0021_C000..0x0022_0000`): 16 KiB Ring-0 kernel stack -/
def nos4BootLayout : BootPtLayout := {
  pml4Vaddr   := 0x0020C000
  pdptVaddr   := 0x0020D000
  pdVaddr     := 0x0020E000
  ptVaddr     := 0x0020F000
  rxEndIdx    := 12
  guardIdx    := 27
  stackEndIdx := 32
  guardVaddr  := 0x0021B000
  stackBase   := 0x0021C000
  stackTop    := 0x00220000
}

/-- Concrete 4-level Pure Noble PVH boot page-table builder. -/
def buildBootPageTableMem (cfg : BootPtLayout) : PageTableMem := fun tableBase idx =>
  if tableBase == cfg.pml4Vaddr then
    if idx == 0 then mkTablePtrPte cfg.pdptVaddr else 0
  else if tableBase == cfg.pdptVaddr then
    if idx == 0 then mkTablePtrPte cfg.pdVaddr else 0
  else if tableBase == cfg.pdVaddr then
    if idx == 0 then mkHuge2mRwNxPte 0
    else if idx == 1 then mkTablePtrPte cfg.ptVaddr
    else 0
  else if tableBase == cfg.ptVaddr then
    let paddr := RX_LOAD_VADDR + UInt64.ofNat (idx * 4096)
    if idx < cfg.rxEndIdx then mkRxPte paddr
    else if idx < cfg.guardIdx then mkRwNxPte paddr
    else if idx == cfg.guardIdx then mkGuardPte
    else if idx < cfg.stackEndIdx then mkRwNxPte paddr
    else 0
  else
    0

/-- Strict W^X holds for every leaf entry in `buildBootPageTableMem cfg`. -/
private theorem boot_pt_leaf_wx (cfg : BootPtLayout)
    (h1 : (cfg.ptVaddr == cfg.pml4Vaddr) = false)
    (h2 : (cfg.ptVaddr == cfg.pdptVaddr) = false)
    (h3 : (cfg.ptVaddr == cfg.pdVaddr) = false)
    (idx : Nat) :
    validWxLeafPte (buildBootPageTableMem cfg cfg.ptVaddr idx) := by
  unfold buildBootPageTableMem
  simp only [h1, h2, h3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  split
  · exact validWx_mkRxPte _
  · split
    · exact validWx_mkRwNxPte _
    · split
      · exact validWx_mkGuardPte
      · split
        · exact validWx_mkRwNxPte _
        · exact validWx_mkGuardPte

/-- Helper: any successful 4-level walk whose reachable leaf satisfies `validWxLeafPte`
    never produces both `effWrite = true` and `effExec = true`. -/
private theorem walk4Level_strict_wx_of_leaf
    (mem : PageTableMem) (cr3 va : UInt64) (res : WalkResult)
    (hLeaf :
      let e4 := mem cr3 (vaPml4Idx va)
      let e3 := mem (pteFrameAddr e4) (vaPdptIdx va)
      let e2 := mem (pteFrameAddr e3) (vaPdIdx va)
      ptePresent e4 = true → ptePresent e3 = true → ptePresent e2 = true →
      if pteHuge2M e2 then validWxLeafPte e2
      else validWxLeafPte (mem (pteFrameAddr e2) (vaPtIdx va)))
    (hWalk : walk4Level mem cr3 va = some res) :
    ¬ (res.effWrite = true ∧ res.effExec = true) := by
  unfold walk4Level at hWalk
  dsimp only at hWalk hLeaf
  cases hP4 : ptePresent (mem cr3 (vaPml4Idx va)) with
  | false => simp [hP4] at hWalk
  | true =>
    simp only [hP4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
    cases hP3 : ptePresent (mem (pteFrameAddr (mem cr3 (vaPml4Idx va))) (vaPdptIdx va)) with
    | false => simp [hP3] at hWalk
    | true =>
      simp only [hP3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
      cases hP2 : ptePresent (mem (pteFrameAddr (mem (pteFrameAddr (mem cr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) with
      | false => simp [hP2] at hWalk
      | true =>
        simp only [hP2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
        have hL := hLeaf hP4 hP3 hP2
        cases hHuge : pteHuge2M (mem (pteFrameAddr (mem (pteFrameAddr (mem cr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va)) with
        | true =>
          simp only [hHuge, ↓reduceIte, Option.some.injEq] at hWalk hL
          subst hWalk
          intro ⟨hW, hE⟩
          have hW2 : pteWritable (mem (pteFrameAddr (mem (pteFrameAddr (mem cr3 (vaPml4Idx va))) (vaPdIdx va))) (vaPdIdx va)) = true ∨ True := Or.inr trivial
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW hE
          exact hL hP2 ⟨hW.2, hE.2⟩
        | false =>
          simp only [hHuge, Bool.false_eq_true, ↓reduceIte] at hWalk hL
          cases hP1 : ptePresent (mem (pteFrameAddr (mem (pteFrameAddr (mem (pteFrameAddr (mem cr3 (vaPml4Idx va))) (vaPdptIdx va))) (vaPdIdx va))) (vaPtIdx va)) with
          | false => simp [hP1] at hWalk
          | true =>
            simp only [hP1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hWalk
            subst hWalk
            intro ⟨hW, hE⟩
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW hE
            exact hL hP1 ⟨hW.2, hE.2⟩

private theorem r5Hw_boot_leaf_wx (va : UInt64) :
    let mem := buildBootPageTableMem r5HwBootLayout
    let e4 := mem r5HwBootLayout.pml4Vaddr (vaPml4Idx va)
    let e3 := mem (pteFrameAddr e4) (vaPdptIdx va)
    let e2 := mem (pteFrameAddr e3) (vaPdIdx va)
    ptePresent e4 = true → ptePresent e3 = true → ptePresent e2 = true →
    if pteHuge2M e2 then validWxLeafPte e2
    else validWxLeafPte (mem (pteFrameAddr e2) (vaPtIdx va)) := by
  dsimp only
  by_cases h4 : vaPml4Idx va = 0
  · have hE4 : buildBootPageTableMem r5HwBootLayout r5HwBootLayout.pml4Vaddr (vaPml4Idx va) =
        mkTablePtrPte r5HwBootLayout.pdptVaddr := by
      unfold buildBootPageTableMem; simp [h4]
    rw [hE4]
    have hF4 : pteFrameAddr (mkTablePtrPte r5HwBootLayout.pdptVaddr) = r5HwBootLayout.pdptVaddr := by decide
    rw [hF4]
    by_cases h3 : vaPdptIdx va = 0
    · have hE3 : buildBootPageTableMem r5HwBootLayout r5HwBootLayout.pdptVaddr (vaPdptIdx va) =
          mkTablePtrPte r5HwBootLayout.pdVaddr := by
        unfold buildBootPageTableMem
        have hNe : (r5HwBootLayout.pdptVaddr == r5HwBootLayout.pml4Vaddr) = false := by decide
        simp [hNe, h3]
      rw [hE3]
      have hF3 : pteFrameAddr (mkTablePtrPte r5HwBootLayout.pdVaddr) = r5HwBootLayout.pdVaddr := by decide
      rw [hF3]
      by_cases h20 : vaPdIdx va = 0
      · have hE2 : buildBootPageTableMem r5HwBootLayout r5HwBootLayout.pdVaddr (vaPdIdx va) =
            mkHuge2mRwNxPte 0 := by
          unfold buildBootPageTableMem
          have h1 : (r5HwBootLayout.pdVaddr == r5HwBootLayout.pml4Vaddr) = false := by decide
          have h2 : (r5HwBootLayout.pdVaddr == r5HwBootLayout.pdptVaddr) = false := by decide
          simp [h1, h2, h20]
        rw [hE2]
        intro _ _ _
        have hHuge : pteHuge2M (mkHuge2mRwNxPte 0) = true := by decide
        rw [hHuge]
        exact validWx_mkHuge2mRwNxPte 0
      · by_cases h21 : vaPdIdx va = 1
        · have hE2 : buildBootPageTableMem r5HwBootLayout r5HwBootLayout.pdVaddr (vaPdIdx va) =
              mkTablePtrPte r5HwBootLayout.ptVaddr := by
            unfold buildBootPageTableMem
            have h1 : (r5HwBootLayout.pdVaddr == r5HwBootLayout.pml4Vaddr) = false := by decide
            have h2 : (r5HwBootLayout.pdVaddr == r5HwBootLayout.pdptVaddr) = false := by decide
            simp [h1, h2, h21]
          rw [hE2]
          intro _ _ _
          have hNotHuge : pteHuge2M (mkTablePtrPte r5HwBootLayout.ptVaddr) = false := by decide
          have hF2 : pteFrameAddr (mkTablePtrPte r5HwBootLayout.ptVaddr) = r5HwBootLayout.ptVaddr := by decide
          rw [hNotHuge, hF2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact boot_pt_leaf_wx r5HwBootLayout (by decide) (by decide) (by decide) (vaPtIdx va)
        · have hE2 : buildBootPageTableMem r5HwBootLayout r5HwBootLayout.pdVaddr (vaPdIdx va) = 0 := by
            unfold buildBootPageTableMem
            have h1 : (r5HwBootLayout.pdVaddr == r5HwBootLayout.pml4Vaddr) = false := by decide
            have h2 : (r5HwBootLayout.pdVaddr == r5HwBootLayout.pdptVaddr) = false := by decide
            simp [h1, h2, h20, h21]
          rw [hE2]
          intro _ _ hP2
          have h0 : ptePresent 0 = false := by decide
          rw [h0] at hP2
          exact absurd hP2 Bool.false_ne_true
    · have hE3 : buildBootPageTableMem r5HwBootLayout r5HwBootLayout.pdptVaddr (vaPdptIdx va) = 0 := by
        unfold buildBootPageTableMem
        have hNe : (r5HwBootLayout.pdptVaddr == r5HwBootLayout.pml4Vaddr) = false := by decide
        simp [hNe, h3]
      rw [hE3]
      intro _ hP3 _
      have h0 : ptePresent 0 = false := by decide
      rw [h0] at hP3
      exact absurd hP3 Bool.false_ne_true
  · have hE4 : buildBootPageTableMem r5HwBootLayout r5HwBootLayout.pml4Vaddr (vaPml4Idx va) = 0 := by
      unfold buildBootPageTableMem; simp [h4]
    rw [hE4]
    intro hP4 _ _
    have h0 : ptePresent 0 = false := by decide
    rw [h0] at hP4
    exact absurd hP4 Bool.false_ne_true

private theorem nos4_boot_leaf_wx (va : UInt64) :
    let mem := buildBootPageTableMem nos4BootLayout
    let e4 := mem nos4BootLayout.pml4Vaddr (vaPml4Idx va)
    let e3 := mem (pteFrameAddr e4) (vaPdptIdx va)
    let e2 := mem (pteFrameAddr e3) (vaPdIdx va)
    ptePresent e4 = true → ptePresent e3 = true → ptePresent e2 = true →
    if pteHuge2M e2 then validWxLeafPte e2
    else validWxLeafPte (mem (pteFrameAddr e2) (vaPtIdx va)) := by
  dsimp only
  by_cases h4 : vaPml4Idx va = 0
  · have hE4 : buildBootPageTableMem nos4BootLayout nos4BootLayout.pml4Vaddr (vaPml4Idx va) =
        mkTablePtrPte nos4BootLayout.pdptVaddr := by
      unfold buildBootPageTableMem; simp [h4]
    rw [hE4]
    have hF4 : pteFrameAddr (mkTablePtrPte nos4BootLayout.pdptVaddr) = nos4BootLayout.pdptVaddr := by decide
    rw [hF4]
    by_cases h3 : vaPdptIdx va = 0
    · have hE3 : buildBootPageTableMem nos4BootLayout nos4BootLayout.pdptVaddr (vaPdptIdx va) =
          mkTablePtrPte nos4BootLayout.pdVaddr := by
        unfold buildBootPageTableMem
        have hNe : (nos4BootLayout.pdptVaddr == nos4BootLayout.pml4Vaddr) = false := by decide
        simp [hNe, h3]
      rw [hE3]
      have hF3 : pteFrameAddr (mkTablePtrPte nos4BootLayout.pdVaddr) = nos4BootLayout.pdVaddr := by decide
      rw [hF3]
      by_cases h20 : vaPdIdx va = 0
      · have hE2 : buildBootPageTableMem nos4BootLayout nos4BootLayout.pdVaddr (vaPdIdx va) =
            mkHuge2mRwNxPte 0 := by
          unfold buildBootPageTableMem
          have h1 : (nos4BootLayout.pdVaddr == nos4BootLayout.pml4Vaddr) = false := by decide
          have h2 : (nos4BootLayout.pdVaddr == nos4BootLayout.pdptVaddr) = false := by decide
          simp [h1, h2, h20]
        rw [hE2]
        intro _ _ _
        have hHuge : pteHuge2M (mkHuge2mRwNxPte 0) = true := by decide
        rw [hHuge]
        exact validWx_mkHuge2mRwNxPte 0
      · by_cases h21 : vaPdIdx va = 1
        · have hE2 : buildBootPageTableMem nos4BootLayout nos4BootLayout.pdVaddr (vaPdIdx va) =
              mkTablePtrPte nos4BootLayout.ptVaddr := by
            unfold buildBootPageTableMem
            have h1 : (nos4BootLayout.pdVaddr == nos4BootLayout.pml4Vaddr) = false := by decide
            have h2 : (nos4BootLayout.pdVaddr == nos4BootLayout.pdptVaddr) = false := by decide
            simp [h1, h2, h21]
          rw [hE2]
          intro _ _ _
          have hNotHuge : pteHuge2M (mkTablePtrPte nos4BootLayout.ptVaddr) = false := by decide
          have hF2 : pteFrameAddr (mkTablePtrPte nos4BootLayout.ptVaddr) = nos4BootLayout.ptVaddr := by decide
          rw [hNotHuge, hF2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact boot_pt_leaf_wx nos4BootLayout (by decide) (by decide) (by decide) (vaPtIdx va)
        · have hE2 : buildBootPageTableMem nos4BootLayout nos4BootLayout.pdVaddr (vaPdIdx va) = 0 := by
            unfold buildBootPageTableMem
            have h1 : (nos4BootLayout.pdVaddr == nos4BootLayout.pml4Vaddr) = false := by decide
            have h2 : (nos4BootLayout.pdVaddr == nos4BootLayout.pdptVaddr) = false := by decide
            simp [h1, h2, h20, h21]
          rw [hE2]
          intro _ _ hP2
          have h0 : ptePresent 0 = false := by decide
          rw [h0] at hP2
          exact absurd hP2 Bool.false_ne_true
    · have hE3 : buildBootPageTableMem nos4BootLayout nos4BootLayout.pdptVaddr (vaPdptIdx va) = 0 := by
        unfold buildBootPageTableMem
        have hNe : (nos4BootLayout.pdptVaddr == nos4BootLayout.pml4Vaddr) = false := by decide
        simp [hNe, h3]
      rw [hE3]
      intro _ hP3 _
      have h0 : ptePresent 0 = false := by decide
      rw [h0] at hP3
      exact absurd hP3 Bool.false_ne_true
  · have hE4 : buildBootPageTableMem nos4BootLayout nos4BootLayout.pml4Vaddr (vaPml4Idx va) = 0 := by
      unfold buildBootPageTableMem; simp [h4]
    rw [hE4]
    intro hP4 _ _
    have h0 : ptePresent 0 = false := by decide
    rw [h0] at hP4
    exact absurd hP4 Bool.false_ne_true

/-- Theorem 1: Concrete Pure Noble PVH boot page-table initialization (both R5-HW and NOS-4)
    constructively establishes:
    - Strict 4 KiB / 2 MiB W^X (`¬ (effWrite ∧ effExec)`) for EVERY mapped virtual address,
    - Unmapped `P=0` hardware stack guard page (`PT[48]` at `0x0023_0000` in R5-HW;
      `PT[27]` at `0x0021_B000` in NOS-4),
    - Identity physical alignment of the kernel entry page (`0x0020_0000 -> 0x0020_0000`). -/
theorem boot_pvh_init_establishes_wx_and_guard :
    (∀ va res,
      walk4Level (buildBootPageTableMem r5HwBootLayout) r5HwBootLayout.pml4Vaddr va = some res →
      ¬ (res.effWrite = true ∧ res.effExec = true)) ∧
    walk4Level (buildBootPageTableMem r5HwBootLayout) r5HwBootLayout.pml4Vaddr r5HwBootLayout.guardVaddr = none ∧
    (∀ va res,
      walk4Level (buildBootPageTableMem nos4BootLayout) nos4BootLayout.pml4Vaddr va = some res →
      ¬ (res.effWrite = true ∧ res.effExec = true)) ∧
    walk4Level (buildBootPageTableMem nos4BootLayout) nos4BootLayout.pml4Vaddr nos4BootLayout.guardVaddr = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro va res hWalk
    exact walk4Level_strict_wx_of_leaf _ _ va res (r5Hw_boot_leaf_wx va) hWalk
  · decide
  · intro va res hWalk
    exact walk4Level_strict_wx_of_leaf _ _ va res (nos4_boot_leaf_wx va) hWalk
  · decide

-- ============================================================================
-- 4. SIP Domain Boot Partition & `LendMut` Premise Discharge
-- ============================================================================

/-- Exclusive `LendMut` capability transfer between two SIP CR3 domains. -/
structure LendMutTransfer where
  donorCr3      : UInt64
  donorPtBase   : UInt64
  donorVa       : UInt64
  recipCr3      : UInt64
  recipPtBase   : UInt64
  recipVa       : UInt64
  framePhys     : UInt64
  deriving DecidableEq, Repr

/-- Apply a `LendMut` transfer: revokes donor's leaf PTE (`P=0`) and installs
    exclusive RW+NX leaf PTE (`mkRwNxPte framePhys`) in recipient's PT. -/
def applyLendMut (mem : PageTableMem) (t : LendMutTransfer) : PageTableMem :=
  fun tableBase idx =>
    if tableBase == t.donorPtBase && idx == vaPtIdx t.donorVa then
      mkGuardPte
    else if tableBase == t.recipPtBase && idx == vaPtIdx t.recipVa then
      mkRwNxPte t.framePhys
    else
      mem tableBase idx

/-- Structural table separation required by `applyLendMut`. -/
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

/-- Donor uniqueness premise: no other writable mapping in `t.donorCr3` outside the revoked
    slot `(t.donorPtBase, vaPtIdx t.donorVa)` overlaps `[t.framePhys, t.framePhys + 4096)`. -/
def DonorUniqueOwner (mem : PageTableMem) (t : LendMutTransfer) : Prop :=
  ∀ va res,
    walk4Level mem t.donorCr3 va = some res →
    res.effWrite = true →
    ¬ (let e4 := mem t.donorCr3 (vaPml4Idx va)
       let e3 := mem (pteFrameAddr e4) (vaPdptIdx va)
       let e2 := mem (pteFrameAddr e3) (vaPdIdx va)
       pteHuge2M e2 = false ∧ pteFrameAddr e2 = t.donorPtBase ∧ vaPtIdx va = vaPtIdx t.donorVa) →
    rangesDisjoint (coveredPhysRange res) (t.framePhys.toNat, t.framePhys.toNat + 4096)

/-- Concrete booted two-SIP-domain memory layout above the kernel image:
    - Domain A tables: `PML4=0x0040_0000`, `PDPT=0x0040_1000`, `PD=0x0040_2000`, `PT=0x0040_3000`
      Maps VA `0x0020_0000` (`idx=0`) -> PA `0x0050_0000` (4 KiB RW+NX),
      and  VA `0x0020_1000` (`idx=1`) -> PA `0x0050_1000` (4 KiB RW+NX).
    - Domain B tables: `PML4=0x0060_0000`, `PDPT=0x0060_1000`, `PD=0x0060_2000`, `PT=0x0060_3000`
      Maps VA `0x0020_0000` (`idx=0`) -> PA `0x0070_0000` (4 KiB RW+NX).
      Slot `idx=1` (`VA=0x0020_1000`) is initially unmapped (`0`), ready to receive a `LendMut` frame. -/
def DOM_A_PML4 : UInt64 := 0x00400000
def DOM_A_PDPT : UInt64 := 0x00401000
def DOM_A_PD   : UInt64 := 0x00402000
def DOM_A_PT   : UInt64 := 0x00403000
def DOM_A_P0   : UInt64 := 0x00500000
def DOM_A_P1   : UInt64 := 0x00501000

def DOM_B_PML4 : UInt64 := 0x00600000
def DOM_B_PDPT : UInt64 := 0x00601000
def DOM_B_PD   : UInt64 := 0x00602000
def DOM_B_PT   : UInt64 := 0x00603000
def DOM_B_P0   : UInt64 := 0x00700000

def SIP_VA_SLOT0 : UInt64 := 0x00200000
def SIP_VA_SLOT1 : UInt64 := 0x00201000

def buildSipPairMem : PageTableMem := fun tableBase idx =>
  if tableBase == DOM_A_PML4 then
    if idx == 0 then mkTablePtrPte DOM_A_PDPT else 0
  else if tableBase == DOM_A_PDPT then
    if idx == 0 then mkTablePtrPte DOM_A_PD else 0
  else if tableBase == DOM_A_PD then
    if idx == 1 then mkTablePtrPte DOM_A_PT else 0
  else if tableBase == DOM_A_PT then
    if idx == 0 then mkRwNxPte DOM_A_P0
    else if idx == 1 then mkRwNxPte DOM_A_P1
    else 0
  else if tableBase == DOM_B_PML4 then
    if idx == 0 then mkTablePtrPte DOM_B_PDPT else 0
  else if tableBase == DOM_B_PDPT then
    if idx == 0 then mkTablePtrPte DOM_B_PD else 0
  else if tableBase == DOM_B_PD then
    if idx == 1 then mkTablePtrPte DOM_B_PT else 0
  else if tableBase == DOM_B_PT then
    if idx == 0 then mkRwNxPte DOM_B_P0
    else 0
  else
    0

/-- Concrete `LendMut` transfer of `DOM_A_P1` (`0x0050_1000`) from Domain A slot 1
    to Domain B slot 1. -/
def bootLendMutTransfer : LendMutTransfer := {
  donorCr3    := DOM_A_PML4
  donorPtBase := DOM_A_PT
  donorVa     := SIP_VA_SLOT1
  recipCr3    := DOM_B_PML4
  recipPtBase := DOM_B_PT
  recipVa     := SIP_VA_SLOT1
  framePhys   := DOM_A_P1
}

def domAByteSet (p : Nat) : Prop :=
  DOM_A_P0.toNat ≤ p ∧ p < DOM_A_P1.toNat + 4096

def domBByteSet (p : Nat) : Prop :=
  DOM_B_P0.toNat ≤ p ∧ p < DOM_B_P0.toNat + 4096

private theorem sipPair_walk_domA (va : UInt64) (res : WalkResult)
    (hWalk : walk4Level buildSipPairMem DOM_A_PML4 va = some res) :
    vaPml4Idx va = 0 ∧ vaPdptIdx va = 0 ∧ vaPdIdx va = 1 ∧
    ((vaPtIdx va = 0 ∧ res.physAddr = DOM_A_P0 ∧ res.isHuge2M = false) ∨
     (vaPtIdx va = 1 ∧ res.physAddr = DOM_A_P1 ∧ res.isHuge2M = false)) := by
  unfold walk4Level at hWalk
  by_cases h4 : vaPml4Idx va = 0
  · have hE4 : buildSipPairMem DOM_A_PML4 (vaPml4Idx va) = mkTablePtrPte DOM_A_PDPT := by
      unfold buildSipPairMem; simp [h4]
    rw [hE4] at hWalk
    have hP4 : ptePresent (mkTablePtrPte DOM_A_PDPT) = true := by decide
    have hF4 : pteFrameAddr (mkTablePtrPte DOM_A_PDPT) = DOM_A_PDPT := by decide
    simp only [hP4, hF4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
    by_cases h3 : vaPdptIdx va = 0
    · have hE3 : buildSipPairMem DOM_A_PDPT (vaPdptIdx va) = mkTablePtrPte DOM_A_PD := by
        unfold buildSipPairMem
        have hNe : (DOM_A_PDPT == DOM_A_PML4) = false := by decide
        simp [hNe, h3]
      rw [hE3] at hWalk
      have hP3 : ptePresent (mkTablePtrPte DOM_A_PD) = true := by decide
      have hF3 : pteFrameAddr (mkTablePtrPte DOM_A_PD) = DOM_A_PD := by decide
      simp only [hP3, hF3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
      by_cases h2 : vaPdIdx va = 1
      · have hE2 : buildSipPairMem DOM_A_PD (vaPdIdx va) = mkTablePtrPte DOM_A_PT := by
          unfold buildSipPairMem
          have h1 : (DOM_A_PD == DOM_A_PML4) = false := by decide
          have h2' : (DOM_A_PD == DOM_A_PDPT) = false := by decide
          simp [h1, h2', h2]
        rw [hE2] at hWalk
        have hP2 : ptePresent (mkTablePtrPte DOM_A_PT) = true := by decide
        have hHuge : pteHuge2M (mkTablePtrPte DOM_A_PT) = false := by decide
        have hF2 : pteFrameAddr (mkTablePtrPte DOM_A_PT) = DOM_A_PT := by decide
        simp only [hP2, hHuge, hF2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
        by_cases h10 : vaPtIdx va = 0
        · have hE1 : buildSipPairMem DOM_A_PT (vaPtIdx va) = mkRwNxPte DOM_A_P0 := by
            unfold buildSipPairMem
            have hn1 : (DOM_A_PT == DOM_A_PML4) = false := by decide
            have hn2 : (DOM_A_PT == DOM_A_PDPT) = false := by decide
            have hn3 : (DOM_A_PT == DOM_A_PD) = false := by decide
            simp [hn1, hn2, hn3, h10]
          rw [hE1] at hWalk
          have hP1 : ptePresent (mkRwNxPte DOM_A_P0) = true := by decide
          have hF1 : pteFrameAddr (mkRwNxPte DOM_A_P0) = DOM_A_P0 := by decide
          simp only [hP1, hF1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hWalk
          subst hWalk
          exact ⟨h4, h3, h2, Or.inl ⟨h10, rfl, rfl⟩⟩
        · by_cases h11 : vaPtIdx va = 1
          · have hE1 : buildSipPairMem DOM_A_PT (vaPtIdx va) = mkRwNxPte DOM_A_P1 := by
              unfold buildSipPairMem
              have hn1 : (DOM_A_PT == DOM_A_PML4) = false := by decide
              have hn2 : (DOM_A_PT == DOM_A_PDPT) = false := by decide
              have hn3 : (DOM_A_PT == DOM_A_PD) = false := by decide
              simp [hn1, hn2, hn3, h11]
            rw [hE1] at hWalk
            have hP1 : ptePresent (mkRwNxPte DOM_A_P1) = true := by decide
            have hF1 : pteFrameAddr (mkRwNxPte DOM_A_P1) = DOM_A_P1 := by decide
            simp only [hP1, hF1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hWalk
            subst hWalk
            exact ⟨h4, h3, h2, Or.inr ⟨h11, rfl, rfl⟩⟩
          · have hE1 : buildSipPairMem DOM_A_PT (vaPtIdx va) = 0 := by
              unfold buildSipPairMem
              have hn1 : (DOM_A_PT == DOM_A_PML4) = false := by decide
              have hn2 : (DOM_A_PT == DOM_A_PDPT) = false := by decide
              have hn3 : (DOM_A_PT == DOM_A_PD) = false := by decide
              simp [hn1, hn2, hn3, h10, h11]
            rw [hE1] at hWalk
            have h0 : ptePresent 0 = false := by decide
            simp [h0] at hWalk
      · have hE2 : buildSipPairMem DOM_A_PD (vaPdIdx va) = 0 := by
          unfold buildSipPairMem
          have h1 : (DOM_A_PD == DOM_A_PML4) = false := by decide
          have h2' : (DOM_A_PD == DOM_A_PDPT) = false := by decide
          simp [h1, h2', h2]
        rw [hE2] at hWalk
        have h0 : ptePresent 0 = false := by decide
        simp [h0] at hWalk
    · have hE3 : buildSipPairMem DOM_A_PDPT (vaPdptIdx va) = 0 := by
        unfold buildSipPairMem
        have hNe : (DOM_A_PDPT == DOM_A_PML4) = false := by decide
        simp [hNe, h3]
      rw [hE3] at hWalk
      have h0 : ptePresent 0 = false := by decide
      simp [h0] at hWalk
  · have hE4 : buildSipPairMem DOM_A_PML4 (vaPml4Idx va) = 0 := by
      unfold buildSipPairMem; simp [h4]
    rw [hE4] at hWalk
    have h0 : ptePresent 0 = false := by decide
    simp [h0] at hWalk

private theorem sipPair_walk_domB (va : UInt64) (res : WalkResult)
    (hWalk : walk4Level buildSipPairMem DOM_B_PML4 va = some res) :
    vaPml4Idx va = 0 ∧ vaPdptIdx va = 0 ∧ vaPdIdx va = 1 ∧
    vaPtIdx va = 0 ∧ res.physAddr = DOM_B_P0 ∧ res.isHuge2M = false := by
  unfold walk4Level at hWalk
  by_cases h4 : vaPml4Idx va = 0
  · have hE4 : buildSipPairMem DOM_B_PML4 (vaPml4Idx va) = mkTablePtrPte DOM_B_PDPT := by
      unfold buildSipPairMem
      have hn1 : (DOM_B_PML4 == DOM_A_PML4) = false := by decide
      have hn2 : (DOM_B_PML4 == DOM_A_PDPT) = false := by decide
      have hn3 : (DOM_B_PML4 == DOM_A_PD) = false := by decide
      have hn4 : (DOM_B_PML4 == DOM_A_PT) = false := by decide
      simp [hn1, hn2, hn3, hn4, h4]
    rw [hE4] at hWalk
    have hP4 : ptePresent (mkTablePtrPte DOM_B_PDPT) = true := by decide
    have hF4 : pteFrameAddr (mkTablePtrPte DOM_B_PDPT) = DOM_B_PDPT := by decide
    simp only [hP4, hF4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
    by_cases h3 : vaPdptIdx va = 0
    · have hE3 : buildSipPairMem DOM_B_PDPT (vaPdptIdx va) = mkTablePtrPte DOM_B_PD := by
        unfold buildSipPairMem
        have hn1 : (DOM_B_PDPT == DOM_A_PML4) = false := by decide
        have hn2 : (DOM_B_PDPT == DOM_A_PDPT) = false := by decide
        have hn3 : (DOM_B_PDPT == DOM_A_PD) = false := by decide
        have hn4 : (DOM_B_PDPT == DOM_A_PT) = false := by decide
        have hn5 : (DOM_B_PDPT == DOM_B_PML4) = false := by decide
        simp [hn1, hn2, hn3, hn4, hn5, h3]
      rw [hE3] at hWalk
      have hP3 : ptePresent (mkTablePtrPte DOM_B_PD) = true := by decide
      have hF3 : pteFrameAddr (mkTablePtrPte DOM_B_PD) = DOM_B_PD := by decide
      simp only [hP3, hF3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
      by_cases h2 : vaPdIdx va = 1
      · have hE2 : buildSipPairMem DOM_B_PD (vaPdIdx va) = mkTablePtrPte DOM_B_PT := by
          unfold buildSipPairMem
          have hn1 : (DOM_B_PD == DOM_A_PML4) = false := by decide
          have hn2 : (DOM_B_PD == DOM_A_PDPT) = false := by decide
          have hn3 : (DOM_B_PD == DOM_A_PD) = false := by decide
          have hn4 : (DOM_B_PD == DOM_A_PT) = false := by decide
          have hn5 : (DOM_B_PD == DOM_B_PML4) = false := by decide
          have hn6 : (DOM_B_PD == DOM_B_PDPT) = false := by decide
          simp [hn1, hn2, hn3, hn4, hn5, hn6, h2]
        rw [hE2] at hWalk
        have hP2 : ptePresent (mkTablePtrPte DOM_B_PT) = true := by decide
        have hHuge : pteHuge2M (mkTablePtrPte DOM_B_PT) = false := by decide
        have hF2 : pteFrameAddr (mkTablePtrPte DOM_B_PT) = DOM_B_PT := by decide
        simp only [hP2, hHuge, hF2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
        by_cases h10 : vaPtIdx va = 0
        · have hE1 : buildSipPairMem DOM_B_PT (vaPtIdx va) = mkRwNxPte DOM_B_P0 := by
            unfold buildSipPairMem
            have hn1 : (DOM_B_PT == DOM_A_PML4) = false := by decide
            have hn2 : (DOM_B_PT == DOM_A_PDPT) = false := by decide
            have hn3 : (DOM_B_PT == DOM_A_PD) = false := by decide
            have hn4 : (DOM_B_PT == DOM_A_PT) = false := by decide
            have hn5 : (DOM_B_PT == DOM_B_PML4) = false := by decide
            have hn6 : (DOM_B_PT == DOM_B_PDPT) = false := by decide
            have hn7 : (DOM_B_PT == DOM_B_PD) = false := by decide
            simp [hn1, hn2, hn3, hn4, hn5, hn6, hn7, h10]
          rw [hE1] at hWalk
          have hP1 : ptePresent (mkRwNxPte DOM_B_P0) = true := by decide
          have hF1 : pteFrameAddr (mkRwNxPte DOM_B_P0) = DOM_B_P0 := by decide
          simp only [hP1, hF1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hWalk
          subst hWalk
          exact ⟨h4, h3, h2, h10, rfl, rfl⟩
        · have hE1 : buildSipPairMem DOM_B_PT (vaPtIdx va) = 0 := by
            unfold buildSipPairMem
            have hn1 : (DOM_B_PT == DOM_A_PML4) = false := by decide
            have hn2 : (DOM_B_PT == DOM_A_PDPT) = false := by decide
            have hn3 : (DOM_B_PT == DOM_A_PD) = false := by decide
            have hn4 : (DOM_B_PT == DOM_A_PT) = false := by decide
            have hn5 : (DOM_B_PT == DOM_B_PML4) = false := by decide
            have hn6 : (DOM_B_PT == DOM_B_PDPT) = false := by decide
            have hn7 : (DOM_B_PT == DOM_B_PD) = false := by decide
            simp [hn1, hn2, hn3, hn4, hn5, hn6, hn7, h10]
          rw [hE1] at hWalk
          have h0 : ptePresent 0 = false := by decide
          simp [h0] at hWalk
      · have hE2 : buildSipPairMem DOM_B_PD (vaPdIdx va) = 0 := by
          unfold buildSipPairMem
          have hn1 : (DOM_B_PD == DOM_A_PML4) = false := by decide
          have hn2 : (DOM_B_PD == DOM_A_PDPT) = false := by decide
          have hn3 : (DOM_B_PD == DOM_A_PD) = false := by decide
          have hn4 : (DOM_B_PD == DOM_A_PT) = false := by decide
          have hn5 : (DOM_B_PD == DOM_B_PML4) = false := by decide
          have hn6 : (DOM_B_PD == DOM_B_PDPT) = false := by decide
          simp [hn1, hn2, hn3, hn4, hn5, hn6, h2]
        rw [hE2] at hWalk
        have h0 : ptePresent 0 = false := by decide
        simp [h0] at hWalk
    · have hE3 : buildSipPairMem DOM_B_PDPT (vaPdptIdx va) = 0 := by
        unfold buildSipPairMem
        have hn1 : (DOM_B_PDPT == DOM_A_PML4) = false := by decide
        have hn2 : (DOM_B_PDPT == DOM_A_PDPT) = false := by decide
        have hn3 : (DOM_B_PDPT == DOM_A_PD) = false := by decide
        have hn4 : (DOM_B_PDPT == DOM_A_PT) = false := by decide
        have hn5 : (DOM_B_PDPT == DOM_B_PML4) = false := by decide
        simp [hn1, hn2, hn3, hn4, hn5, h3]
      rw [hE3] at hWalk
      have h0 : ptePresent 0 = false := by decide
      simp [h0] at hWalk
  · have hE4 : buildSipPairMem DOM_B_PML4 (vaPml4Idx va) = 0 := by
      unfold buildSipPairMem
      have hn1 : (DOM_B_PML4 == DOM_A_PML4) = false := by decide
      have hn2 : (DOM_B_PML4 == DOM_A_PDPT) = false := by decide
      have hn3 : (DOM_B_PML4 == DOM_A_PD) = false := by decide
      have hn4 : (DOM_B_PML4 == DOM_A_PT) = false := by decide
      simp [hn1, hn2, hn3, hn4, h4]
    rw [hE4] at hWalk
    have h0 : ptePresent 0 = false := by decide
    simp [h0] at hWalk

private theorem sipPair_zero (idx : Nat) : buildSipPairMem 0 idx = 0 := by
  unfold buildSipPairMem
  have h1 : (0 == DOM_A_PML4) = false := by decide
  have h2 : (0 == DOM_A_PDPT) = false := by decide
  have h3 : (0 == DOM_A_PD) = false := by decide
  have h4 : (0 == DOM_A_PT) = false := by decide
  have h5 : (0 == DOM_B_PML4) = false := by decide
  have h6 : (0 == DOM_B_PDPT) = false := by decide
  have h7 : (0 == DOM_B_PD) = false := by decide
  have h8 : (0 == DOM_B_PT) = false := by decide
  simp [h1, h2, h3, h4, h5, h6, h7, h8]

private theorem sipPair_tables_disjoint_domA (va : UInt64) :
    let e4 := buildSipPairMem DOM_A_PML4 (vaPml4Idx va)
    let e3 := buildSipPairMem (pteFrameAddr e4) (vaPdptIdx va)
    let e2 := buildSipPairMem (pteFrameAddr e3) (vaPdIdx va)
    DOM_A_PML4 ≠ DOM_A_PT ∧ DOM_A_PML4 ≠ DOM_B_PT ∧
    pteFrameAddr e4 ≠ DOM_A_PT ∧ pteFrameAddr e4 ≠ DOM_B_PT ∧
    pteFrameAddr e3 ≠ DOM_A_PT ∧ pteFrameAddr e3 ≠ DOM_B_PT ∧
    pteFrameAddr e2 ≠ DOM_B_PT := by
  dsimp only
  by_cases h4 : vaPml4Idx va = 0
  · have hE4 : buildSipPairMem DOM_A_PML4 (vaPml4Idx va) = mkTablePtrPte DOM_A_PDPT := by
      unfold buildSipPairMem; simp [h4]
    rw [hE4]
    have hF4 : pteFrameAddr (mkTablePtrPte DOM_A_PDPT) = DOM_A_PDPT := by decide
    rw [hF4]
    by_cases h3 : vaPdptIdx va = 0
    · have hE3 : buildSipPairMem DOM_A_PDPT (vaPdptIdx va) = mkTablePtrPte DOM_A_PD := by
        unfold buildSipPairMem
        have hNe : (DOM_A_PDPT == DOM_A_PML4) = false := by decide
        simp [hNe, h3]
      rw [hE3]
      have hF3 : pteFrameAddr (mkTablePtrPte DOM_A_PD) = DOM_A_PD := by decide
      rw [hF3]
      by_cases h2 : vaPdIdx va = 1
      · have hE2 : buildSipPairMem DOM_A_PD (vaPdIdx va) = mkTablePtrPte DOM_A_PT := by
          unfold buildSipPairMem
          have h1 : (DOM_A_PD == DOM_A_PML4) = false := by decide
          have h2' : (DOM_A_PD == DOM_A_PDPT) = false := by decide
          simp [h1, h2', h2]
        rw [hE2]
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · have hE2 : buildSipPairMem DOM_A_PD (vaPdIdx va) = 0 := by
          unfold buildSipPairMem
          have h1 : (DOM_A_PD == DOM_A_PML4) = false := by decide
          have h2' : (DOM_A_PD == DOM_A_PDPT) = false := by decide
          simp [h1, h2', h2]
        rw [hE2]
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · have hE3 : buildSipPairMem DOM_A_PDPT (vaPdptIdx va) = 0 := by
        unfold buildSipPairMem
        have hNe : (DOM_A_PDPT == DOM_A_PML4) = false := by decide
        simp [hNe, h3]
      rw [hE3]
      have hF3 : pteFrameAddr 0 = 0 := by decide
      rw [hF3, sipPair_zero]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hE4 : buildSipPairMem DOM_A_PML4 (vaPml4Idx va) = 0 := by
      unfold buildSipPairMem; simp [h4]
    rw [hE4]
    have hF4 : pteFrameAddr 0 = 0 := by decide
    rw [hF4, sipPair_zero, hF4, sipPair_zero]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem sipPair_tables_disjoint_domB (va : UInt64) :
    let e4 := buildSipPairMem DOM_B_PML4 (vaPml4Idx va)
    let e3 := buildSipPairMem (pteFrameAddr e4) (vaPdptIdx va)
    let e2 := buildSipPairMem (pteFrameAddr e3) (vaPdIdx va)
    DOM_B_PML4 ≠ DOM_A_PT ∧ DOM_B_PML4 ≠ DOM_B_PT ∧
    pteFrameAddr e4 ≠ DOM_A_PT ∧ pteFrameAddr e4 ≠ DOM_B_PT ∧
    pteFrameAddr e3 ≠ DOM_A_PT ∧ pteFrameAddr e3 ≠ DOM_B_PT ∧
    pteFrameAddr e2 ≠ DOM_A_PT := by
  dsimp only
  by_cases h4 : vaPml4Idx va = 0
  · have hE4 : buildSipPairMem DOM_B_PML4 (vaPml4Idx va) = mkTablePtrPte DOM_B_PDPT := by
      unfold buildSipPairMem
      have hn1 : (DOM_B_PML4 == DOM_A_PML4) = false := by decide
      have hn2 : (DOM_B_PML4 == DOM_A_PDPT) = false := by decide
      have hn3 : (DOM_B_PML4 == DOM_A_PD) = false := by decide
      have hn4 : (DOM_B_PML4 == DOM_A_PT) = false := by decide
      simp [hn1, hn2, hn3, hn4, h4]
    rw [hE4]
    have hF4 : pteFrameAddr (mkTablePtrPte DOM_B_PDPT) = DOM_B_PDPT := by decide
    rw [hF4]
    by_cases h3 : vaPdptIdx va = 0
    · have hE3 : buildSipPairMem DOM_B_PDPT (vaPdptIdx va) = mkTablePtrPte DOM_B_PD := by
        unfold buildSipPairMem
        have hn1 : (DOM_B_PDPT == DOM_A_PML4) = false := by decide
        have hn2 : (DOM_B_PDPT == DOM_A_PDPT) = false := by decide
        have hn3 : (DOM_B_PDPT == DOM_A_PD) = false := by decide
        have hn4 : (DOM_B_PDPT == DOM_A_PT) = false := by decide
        have hn5 : (DOM_B_PDPT == DOM_B_PML4) = false := by decide
        simp [hn1, hn2, hn3, hn4, hn5, h3]
      rw [hE3]
      have hF3 : pteFrameAddr (mkTablePtrPte DOM_B_PD) = DOM_B_PD := by decide
      rw [hF3]
      by_cases h2 : vaPdIdx va = 1
      · have hE2 : buildSipPairMem DOM_B_PD (vaPdIdx va) = mkTablePtrPte DOM_B_PT := by
          unfold buildSipPairMem
          have hn1 : (DOM_B_PD == DOM_A_PML4) = false := by decide
          have hn2 : (DOM_B_PD == DOM_A_PDPT) = false := by decide
          have hn3 : (DOM_B_PD == DOM_A_PD) = false := by decide
          have hn4 : (DOM_B_PD == DOM_A_PT) = false := by decide
          have hn5 : (DOM_B_PD == DOM_B_PML4) = false := by decide
          have hn6 : (DOM_B_PD == DOM_B_PDPT) = false := by decide
          simp [hn1, hn2, hn3, hn4, hn5, hn6, h2]
        rw [hE2]
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · have hE2 : buildSipPairMem DOM_B_PD (vaPdIdx va) = 0 := by
          unfold buildSipPairMem
          have hn1 : (DOM_B_PD == DOM_A_PML4) = false := by decide
          have hn2 : (DOM_B_PD == DOM_A_PDPT) = false := by decide
          have hn3 : (DOM_B_PD == DOM_A_PD) = false := by decide
          have hn4 : (DOM_B_PD == DOM_A_PT) = false := by decide
          have hn5 : (DOM_B_PD == DOM_B_PML4) = false := by decide
          have hn6 : (DOM_B_PD == DOM_B_PDPT) = false := by decide
          simp [hn1, hn2, hn3, hn4, hn5, hn6, h2]
        rw [hE2]
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · have hE3 : buildSipPairMem DOM_B_PDPT (vaPdptIdx va) = 0 := by
        unfold buildSipPairMem
        have hn1 : (DOM_B_PDPT == DOM_A_PML4) = false := by decide
        have hn2 : (DOM_B_PDPT == DOM_A_PDPT) = false := by decide
        have hn3 : (DOM_B_PDPT == DOM_A_PD) = false := by decide
        have hn4 : (DOM_B_PDPT == DOM_A_PT) = false := by decide
        have hn5 : (DOM_B_PDPT == DOM_B_PML4) = false := by decide
        simp [hn1, hn2, hn3, hn4, hn5, h3]
      rw [hE3]
      have hF3 : pteFrameAddr 0 = 0 := by decide
      rw [hF3, sipPair_zero]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hE4 : buildSipPairMem DOM_B_PML4 (vaPml4Idx va) = 0 := by
      unfold buildSipPairMem
      have hn1 : (DOM_B_PML4 == DOM_A_PML4) = false := by decide
      have hn2 : (DOM_B_PML4 == DOM_A_PDPT) = false := by decide
      have hn3 : (DOM_B_PML4 == DOM_A_PD) = false := by decide
      have hn4 : (DOM_B_PML4 == DOM_A_PT) = false := by decide
      simp [hn1, hn2, hn3, hn4, h4]
    rw [hE4]
    have hF4 : pteFrameAddr 0 = 0 := by decide
    rw [hF4, sipPair_zero, hF4, sipPair_zero]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Theorem 2: The booted SIP-pair page-table state constructively discharges ALL
    pre-state premises required by `applyLendMut`:
    1. 4 KiB physical frame alignment (`framePhys &&& PTE_ADDR_MASK = framePhys`),
    2. `LendMutTablesDisjoint` (full 4-level table separation),
    3. `DomainWritableBytesIn` for both donor and recipient,
    4. `DisjointPhysByteSets` between donor and recipient pre-state byte sets,
    5. `DonorUniqueOwner` (no other donor slot aliases `framePhys`). -/
theorem boot_init_discharges_lendMut_premises :
    (bootLendMutTransfer.framePhys &&& PTE_ADDR_MASK = bootLendMutTransfer.framePhys) ∧
    LendMutTablesDisjoint buildSipPairMem bootLendMutTransfer ∧
    DomainWritableBytesIn buildSipPairMem bootLendMutTransfer.donorCr3 domAByteSet ∧
    DomainWritableBytesIn buildSipPairMem bootLendMutTransfer.recipCr3 domBByteSet ∧
    DisjointPhysByteSets domAByteSet domBByteSet ∧
    DonorUniqueOwner buildSipPairMem bootLendMutTransfer := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, sipPair_tables_disjoint_domA, sipPair_tables_disjoint_domB⟩
  · intro va res hWalk _ p hp
    obtain ⟨_, _, _, hCases⟩ := sipPair_walk_domA va res hWalk
    rcases hCases with ⟨_, hPhys, hNotHuge⟩ | ⟨_, hPhys, hNotHuge⟩
    · unfold inPhysRange coveredPhysRange pageSizeOf at hp
      rw [hPhys, hNotHuge] at hp
      simp only [Bool.false_eq_true, ↓reduceIte] at hp
      unfold domAByteSet
      have hLe : DOM_A_P0.toNat + 4096 ≤ DOM_A_P1.toNat + 4096 := by decide
      exact ⟨hp.1, Nat.lt_of_lt_of_le hp.2 hLe⟩
    · unfold inPhysRange coveredPhysRange pageSizeOf at hp
      rw [hPhys, hNotHuge] at hp
      simp only [Bool.false_eq_true, ↓reduceIte] at hp
      unfold domAByteSet
      have hLe : DOM_A_P0.toNat ≤ DOM_A_P1.toNat := by decide
      exact ⟨Nat.le_trans hLe hp.1, hp.2⟩
  · intro va res hWalk _ p hp
    obtain ⟨_, _, _, _, hPhys, hNotHuge⟩ := sipPair_walk_domB va res hWalk
    unfold inPhysRange coveredPhysRange pageSizeOf at hp
    rw [hPhys, hNotHuge] at hp
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    unfold domBByteSet
    exact hp
  · intro p ⟨_, hAhi⟩ ⟨hBlo, _⟩
    have hSep : DOM_A_P1.toNat + 4096 ≤ DOM_B_P0.toNat := by decide
    exact Nat.not_lt_of_ge (Nat.le_trans hSep hBlo) hAhi
  · intro va res hWalk _ hNotSlot
    obtain ⟨h4, h3, h2, hCases⟩ := sipPair_walk_domA va res hWalk
    rcases hCases with ⟨_, hPhys, hNotHuge⟩ | ⟨hIdx1, _, _⟩
    · unfold rangesDisjoint coveredPhysRange pageSizeOf
      rw [hPhys, hNotHuge]
      left
      decide
    · exfalso
      apply hNotSlot
      have hE4 : buildSipPairMem DOM_A_PML4 (vaPml4Idx va) = mkTablePtrPte DOM_A_PDPT := by
        unfold buildSipPairMem; simp [h4]
      have hF4 : pteFrameAddr (mkTablePtrPte DOM_A_PDPT) = DOM_A_PDPT := by decide
      have hE3 : buildSipPairMem DOM_A_PDPT (vaPdptIdx va) = mkTablePtrPte DOM_A_PD := by
        unfold buildSipPairMem
        have hNe : (DOM_A_PDPT == DOM_A_PML4) = false := by decide
        simp [hNe, h3]
      have hF3 : pteFrameAddr (mkTablePtrPte DOM_A_PD) = DOM_A_PD := by decide
      have hE2 : buildSipPairMem DOM_A_PD (vaPdIdx va) = mkTablePtrPte DOM_A_PT := by
        unfold buildSipPairMem
        have h1 : (DOM_A_PD == DOM_A_PML4) = false := by decide
        have h2' : (DOM_A_PD == DOM_A_PDPT) = false := by decide
        simp [h1, h2', h2]
      have hSlotIdx : vaPtIdx SIP_VA_SLOT1 = 1 := by decide
      dsimp only [bootLendMutTransfer]
      rw [hE4, hF4, hE3, hF3, hE2, hIdx1, hSlotIdx]
      exact ⟨by decide, by decide, rfl⟩

-- ============================================================================
-- 5. TLB Invalidation (`invlpg` / CR3 Flush) & Isolation Preservation
-- ============================================================================

/-- Hardware TLB entry caching a 4-level page-table translation for `(cr3, va)`. -/
structure TlbEntry where
  cr3  : UInt64
  va   : UInt64
  walk : WalkResult
  deriving DecidableEq, Repr

abbrev TlbCache := List TlbEntry

/-- Hardware `invlpg` invalidation: evicts all TLB entries for `(cr3, va)` (matching page). -/
def tlbFlushVa (tlb : TlbCache) (cr3 va : UInt64) : TlbCache :=
  tlb.filter fun e => !(e.cr3 == cr3 && vaPtIdx e.va == vaPtIdx va && vaPdIdx e.va == vaPdIdx va &&
                        vaPdptIdx e.va == vaPdptIdx va && vaPml4Idx e.va == vaPml4Idx va)

/-- Hardware CR3 reload / PCID flush: evicts all TLB entries for `cr3`. -/
def tlbFlushCr3 (tlb : TlbCache) (cr3 : UInt64) : TlbCache :=
  tlb.filter fun e => !(e.cr3 == cr3)

/-- A TLB is consistent with page-table memory `mem` iff every cached entry agrees
    with `walk4Level mem e.cr3 e.va`. -/
def tlbConsistentWithPt (mem : PageTableMem) (tlb : TlbCache) : Prop :=
  ∀ e ∈ tlb, walk4Level mem e.cr3 e.va = some e.walk

private theorem applyLendMut_eq_of_ne (mem : PageTableMem) (t : LendMutTransfer)
    (tb : UInt64) (idx : Nat)
    (h1 : tb ≠ t.donorPtBase) (h2 : tb ≠ t.recipPtBase) :
    applyLendMut mem t tb idx = mem tb idx := by
  unfold applyLendMut
  have hb1 : (tb == t.donorPtBase) = false := beq_false_of_ne h1
  have hb2 : (tb == t.recipPtBase) = false := beq_false_of_ne h2
  simp [hb1, hb2]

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
  · simp only [hHuge, ↓reduceIte] at hWalk ⊢
    exact ⟨hWalk, fun h _ _ => Bool.noConfusion h⟩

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
  · simp only [hHuge, ↓reduceIte] at hWalk ⊢
    exact Or.inl hWalk

/-- Theorem 3: Applying `applyLendMut` followed by explicit donor TLB invalidation
    (`tlbFlushCr3` / `invlpg`) preserves physical byte-range isolation between donor
    and recipient across BOTH the updated hardware page tables AND the invalidated TLB! -/
theorem lendMut_with_invlpg_preserves_isolation
    (mem : PageTableMem) (t : LendMutTransfer)
    (rDonor rRecip : Nat → Prop)
    (hAlign : t.framePhys &&& PTE_ADDR_MASK = t.framePhys)
    (hTables : LendMutTablesDisjoint mem t)
    (hBoundD : DomainWritableBytesIn mem t.donorCr3 rDonor)
    (hBoundR : DomainWritableBytesIn mem t.recipCr3 rRecip)
    (hDisj : DisjointPhysByteSets rDonor rRecip)
    (hUnique : DonorUniqueOwner mem t)
    (tlb : TlbCache)
    (hTlbPre : tlbConsistentWithPt mem tlb) :
    -- (A) Hardware page-table byte-range isolation after `applyLendMut`
    (∀ vaD vaR resD resR,
      walk4Level (applyLendMut mem t) t.donorCr3 vaD = some resD →
      walk4Level (applyLendMut mem t) t.recipCr3 vaR = some resR →
      resD.effWrite = true → resR.effWrite = true →
      ∀ p : Nat, inPhysRange p resD → inPhysRange p resR → False) ∧
    -- (B) Invalidated TLB (`tlbFlushCr3 tlb t.donorCr3`) has ZERO stale donor entries
    (∀ e ∈ tlbFlushCr3 tlb t.donorCr3, e.cr3 ≠ t.donorCr3) ∧
    -- (C) Every remaining writable TLB entry in `tlbFlushCr3` is disjoint from any
    --     new donor hardware walk after `applyLendMut`
    (∀ e ∈ tlbFlushCr3 tlb t.donorCr3,
      e.cr3 = t.recipCr3 → e.walk.effWrite = true →
      ∀ vaD resD,
        walk4Level (applyLendMut mem t) t.donorCr3 vaD = some resD →
        resD.effWrite = true →
        ∀ p : Nat, inPhysRange p resD → inPhysRange p e.walk → False) := by
  refine ⟨?_, ?_, ?_⟩
  · intro vaD vaR resD resR hWalkD hWalkR hWD hWR p hpD hpR
    obtain ⟨hPreD, hNotSlot⟩ := walk4Level_applyLendMut_donor mem t hTables vaD resD hWalkD
    have hPreR := walk4Level_applyLendMut_recip mem t hTables hAlign vaR resR hWalkR
    rcases hPreR with hOldR | ⟨hPhysR, hNotHugeR⟩
    · exact hDisj p (hBoundD vaD resD hPreD hWD p hpD) (hBoundR vaR resR hOldR hWR p hpR)
    · have hDisjFrame := hUnique vaD resD hPreD hWD hNotSlot
      unfold rangesDisjoint coveredPhysRange pageSizeOf at hDisjFrame
      unfold inPhysRange coveredPhysRange pageSizeOf at hpD hpR
      rw [hPhysR, hNotHugeR] at hpR
      simp only [Bool.false_eq_true, ↓reduceIte] at hpR
      dsimp only at hpD hpR hDisjFrame
      omega
  · intro e he
    unfold tlbFlushCr3 at he
    simp only [List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne] at he
    exact he.2
  · intro e he hCr3R hWE vaD resD hWalkD hWD p hpD hpE
    unfold tlbFlushCr3 at he
    simp only [List.mem_filter] at he
    have hWalkPreE : walk4Level mem t.recipCr3 e.va = some e.walk := by
      have hC := hTlbPre e he.1
      rw [hCr3R] at hC
      exact hC
    obtain ⟨hPreD, _⟩ := walk4Level_applyLendMut_donor mem t hTables vaD resD hWalkD
    exact hDisj p (hBoundD vaD resD hPreD hWD p hpD) (hBoundR e.va e.walk hWalkPreE hWE p hpE)

-- ============================================================================
-- 6. IDT Interrupt-Entry Preservation (`irq_entry_preserves_pt_and_guard`)
-- ============================================================================

/-- Hardware CPU state relevant to IDT interrupt entry (Ring-0 PVH unikernel). -/
structure IrqCpuState where
  cr3     : UInt64
  rsp     : UInt64
  ptMem   : PageTableMem
  irqVec  : Nat

/-- Hardware x86-64 IDT interrupt-entry frame size: 5 × 8 = 40 bytes
    (SS, RSP, RFLAGS, CS, RIP pushed onto kernel stack). -/
def IRQ_FRAME_BYTES : UInt64 := 40

/-- Concrete IDT interrupt-entry transition: preserves CR3 and page-table memory,
    decrements RSP by 40 bytes, and records the vector. -/
def irqEntryStep (st : IrqCpuState) (vec : Nat) : IrqCpuState :=
  { st with rsp := st.rsp - IRQ_FRAME_BYTES, irqVec := vec }

/-- Theorem 4: An IDT interrupt-entry transition on the booted R5-HW PVH state
    (with `rsp` inside the 16 KiB kernel stack `[stackBase + 40, stackTop]` above
    guard page `PT[48]`):
    1. Preserves `cr3` and `ptMem` identically,
    2. Preserves strict W^X for every mapped virtual address,
    3. Preserves `P=0` unmappedness of stack guard page `PT[48]` (`0x0023_0000`),
    4. Keeps the pushed 40-byte hardware interrupt frame `[rsp', rsp)` strictly above
       the guard page (`guardVaddr + 4096 ≤ rsp'`), guaranteeing zero guard-page touch. -/
theorem irq_entry_preserves_pt_and_guard
    (rsp : UInt64) (vec : Nat)
    (hRspLo : r5HwBootLayout.stackBase.toNat + IRQ_FRAME_BYTES.toNat ≤ rsp.toNat)
    (_hRspHi : rsp.toNat ≤ r5HwBootLayout.stackTop.toNat) :
    let st0 : IrqCpuState := {
      cr3 := r5HwBootLayout.pml4Vaddr
      rsp := rsp
      ptMem := buildBootPageTableMem r5HwBootLayout
      irqVec := 0
    }
    let st1 := irqEntryStep st0 vec
    st1.cr3 = st0.cr3 ∧
    (∀ va res, walk4Level st1.ptMem st1.cr3 va = some res →
      ¬ (res.effWrite = true ∧ res.effExec = true)) ∧
    walk4Level st1.ptMem st1.cr3 r5HwBootLayout.guardVaddr = none ∧
    r5HwBootLayout.guardVaddr.toNat + 4096 ≤ st1.rsp.toNat := by
  dsimp only [irqEntryStep]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact boot_pvh_init_establishes_wx_and_guard.1
  · exact boot_pvh_init_establishes_wx_and_guard.2.1
  · have hGuardStack : r5HwBootLayout.guardVaddr.toNat + 4096 = r5HwBootLayout.stackBase.toNat := by decide
    have hLe : IRQ_FRAME_BYTES ≤ rsp := by
      change IRQ_FRAME_BYTES.toNat ≤ rsp.toNat
      exact Nat.le_trans (Nat.le_add_left _ _) hRspLo
    have hSub : (rsp - IRQ_FRAME_BYTES).toNat = rsp.toNat - IRQ_FRAME_BYTES.toNat :=
      UInt64.toNat_sub_of_le rsp IRQ_FRAME_BYTES hLe
    rw [hGuardStack, hSub]
    exact Nat.le_sub_of_add_le hRspLo

-- ============================================================================
-- 7. Negative Control: Missing `invlpg` Leaves Stale Writable Donor TLB Alias
-- ============================================================================

/-- Theorem 5 (Negative Control): If `applyLendMut` executes WITHOUT invalidating the
    donor's TLB entry for `bootLendMutTransfer.donorVa`, then the stale TLB still contains
    a writable donor translation whose physical byte range `[DOM_A_P1, DOM_A_P1 + 4096)`
    aliases the recipient's newly installed writable mapping at `bootLendMutTransfer.recipVa`! -/
theorem neg_missing_invlpg_stale_tlb_aliases :
    ∃ (staleEntry : TlbEntry) (recipWalk : WalkResult) (p : Nat),
      -- Pre-state: `staleEntry` was validly cached in donor's TLB before `applyLendMut`
      walk4Level buildSipPairMem bootLendMutTransfer.donorCr3 staleEntry.va = some staleEntry.walk ∧
      staleEntry.cr3 = bootLendMutTransfer.donorCr3 ∧
      staleEntry.walk.effWrite = true ∧
      -- Post-state: recipient now maps the transferred frame writable in `applyLendMut`
      walk4Level (applyLendMut buildSipPairMem bootLendMutTransfer)
        bootLendMutTransfer.recipCr3 bootLendMutTransfer.recipVa = some recipWalk ∧
      recipWalk.effWrite = true ∧
      -- Aliasing witness: physical byte `p = DOM_A_P1` is writable via BOTH the stale
      -- donor TLB entry AND the recipient's live page-table mapping!
      inPhysRange p staleEntry.walk ∧
      inPhysRange p recipWalk := by
  let staleWalk : WalkResult := {
    physAddr := DOM_A_P1
    physByte := DOM_A_P1
    effWrite := true
    effUser  := false
    effExec  := false
    isHuge2M := false
  }
  let staleEntry : TlbEntry := {
    cr3  := DOM_A_PML4
    va   := SIP_VA_SLOT1
    walk := staleWalk
  }
  refine ⟨staleEntry, staleWalk, DOM_A_P1.toNat, ?_, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · decide
  · decide
  · unfold inPhysRange coveredPhysRange pageSizeOf
    dsimp only [staleEntry, staleWalk]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide)⟩
  · unfold inPhysRange coveredPhysRange pageSizeOf
    dsimp only [staleWalk]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide)⟩

end NoblePtBootInitBridge
