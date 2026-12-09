import NobleMemSem
import X86_64MemSem
import X86_64LoopInv

/-!
# Adversarial Volatile/DMA Memory Model & VirtIO 1.0 Split-Ring RX Hot-Path Formal Proof (`NSSA-3A`)

Pure Lean 4.35 kernel formalization and byte-exact x86_64 soundness proof for the VirtIO 1.0
split-virtqueue RX hot path (`QSIZE = 256`, `mask = 255`) under an **adversarial volatile/DMA
device memory model**:

1. **Adversarial Volatile/DMA Memory Model**:
   - Descriptor ownership map `owner : Fin 256 → DescOwner` (`cpu | device`) with algebraic
     conservation (`cpuOwnedCount owner + deviceOwnedCount owner = 256`).
   - Explicit **adversarial device oracle (`devOracle : Nat → BitVec 64 → UInt8`)**: EVERY read
     targeting device-writable DMA memory (`used.idx`, `used.ring[slot].id`, `used.ring[slot].len`)
     draws from a fresh adversarial byte snapshot indexed by `dmaReadSeq : Nat` — NEVER from
     sequential CPU RAM!
   - Explicit **observable DMA event trace (`List DmaEvent`)**: `readUsedIdx`, `dmaAcquire`
     (`lfence`), `readUsedElem`, `writeAvailRing`, `dmaReleaseBarrier` (`sfence`), `writeAvailIdx`,
     and `mmioNotify`.
   - Explicit **single-core poll-mode `IF=0` hypothesis** (`SingleCorePollModeHyp`) and fail-closed
     **zero red-zone enforcement** (`rsp` never addressed negatively; `stackAlloc = 0`).

2. **Real Standalone PIC x86_64 VirtIO 1.0 Split-Ring Kernels (0 `.rodata`, 0 relocs, 0 spills)**:
   - `virtio_rx_consume_validate` (**119 bytes**): reads `used->idx` once, issues `lfence`
     (`dmaAcquire`), reads `used->ring[slot].id` and `.len` ONCE each (copy-out → validate → use,
     zero double-fetch!), validates `id < 256`, `owner[id] == device`, `len ≤ max_pkt_len`,
     rejects malformed completions fail-closed (`-1`, `-2`, `-3`) without mutating `owner_table`
     or `state_out`, and on valid completion transitions `owner[id] : device → cpu` and advances
     `last_used_idx` with exact 16-bit wraparound (`65535 → 0`).
   - `virtio_rx_recycle_avail` (**84 bytes**): validates `desc_id < 256` (unsigned: rejects
     negative and `≥ 256`) and `owner[desc_id] == cpu`, transitions `owner[desc_id] : cpu → device`,
     writes `avail->ring[slot] = (u16)desc_id`, issues hardware **`sfence` (`0F AE F8`)**
     strictly before writing `avail->idx = (u16)(avail_idx + 1)` (exact 16-bit wraparound
     `65535 → 0`), and updates `*shadow_avail_idx`.

3. **Flagship Pure-Kernel Theorems (0 `sorryAx`, 0 native axioms, `nanoda_bin` 8 MB stack PASS)**:
   - `virtio_rx_consume_validate_sound`
   - `virtio_rx_recycle_avail_sound`
   - `virtio_rx_full_cycle_ownership_conserved`
   - `virtio_rx_full_cycle_device_mem_isolated` (packet-buffer footprint isolation & zero writes to
     any device-owned descriptor buffer or `used_ring` across all 3 stages)
   - `double_fetch_buggy_refuted` (124-byte real x86_64 double-fetch binary mathematically refuted
     under a concrete adversarial `devOracle` witnessing `out_len = 9000 > max_pkt_len = 1526`
     despite returning `1`!)
   - `recycle_missing_sfence_refuted` (84-byte `sfence -> nop;nop;nop` tamper refuted!)
-/

namespace X86_64VirtioDmaSem

open NobleMemSem X86_64MemSem X86_64LoopInv

/-! ## 1. VirtIO 1.0 Split-Virtqueue Constants, Ownership & Single-Core Poll Hypothesis -/

def QSIZE : Nat := 256
def QMASK : Nat := 255
def USED_RING_BYTES : BitVec 64 := 2052#64   -- u16 flags + u16 idx + 256 * {u32 id, u32 len}
def AVAIL_RING_BYTES : BitVec 64 := 516#64   -- u16 flags + u16 idx + 256 * u16
def OWNER_TABLE_BYTES : BitVec 64 := 256#64  -- 256 * u8 (0 = cpu, 1 = device)
def STATE_OUT_BYTES : BitVec 64 := 24#64     -- 3 * u64: [last_used_idx, out_id, out_len]
def SHADOW_IDX_BYTES : BitVec 64 := 8#64     -- 1 * u64: [shadow_avail_idx]

/-- Ownership state of a VirtIO split-ring descriptor buffer. -/
inductive DescOwner where
  | cpu
  | device
  deriving DecidableEq, Repr

/-- Explicit single-core poll-mode bare-metal hypothesis (`IF=0`, no concurrent core/IRQ mutating
CPU-owned rings/ownership table, no red-zone usage). -/
structure SingleCorePollModeHyp where
  interruptsDisabled  : Bool
  singleCoreExclusive : Bool
  noRedZoneAccess     : Bool
  deriving DecidableEq, Repr

/-- Canonical satisfied poll-mode Ring-0 hypothesis. -/
def pollModeIF0 : SingleCorePollModeHyp :=
  { interruptsDisabled := true, singleCoreExclusive := true, noRedZoneAccess := true }

def SingleCorePollModeHyp.valid (h : SingleCorePollModeHyp) : Prop :=
  h.interruptsDisabled = true ∧ h.singleCoreExclusive = true ∧ h.noRedZoneAccess = true

/-- Decode byte-encoded descriptor ownership (`0 = cpu`, `1 = device`) from `owner_table`. -/
def ownerOfByte (b : UInt8) : DescOwner :=
  if b == 1 then .device else .cpu

/-- Functional view `Fin 256 → DescOwner` of the 256-byte `owner_table` in memory `mem`. -/
def ownerTableOf (mem : Mem) (ownerBase : BitVec 64) : Fin 256 → DescOwner :=
  fun i => ownerOfByte (mem (ownerBase + BitVec.ofNat 64 i.val))

/-- Well-formedness of the 256-byte `owner_table` (every entry is strictly `0` or `1`). -/
def ownerTableWellFormed (mem : Mem) (ownerBase : BitVec 64) : Prop :=
  ∀ i : Fin 256,
    mem (ownerBase + BitVec.ofNat 64 i.val) = 0 ∨ mem (ownerBase + BitVec.ofNat 64 i.val) = 1

/-- Update one descriptor's ownership in a functional ownership map. -/
def updateOwner (owner : Fin 256 → DescOwner) (d : Fin 256) (v : DescOwner) : Fin 256 → DescOwner :=
  fun i => if i = d then v else owner i

/-- Count descriptors with ownership `target` in indices `[0, n)`. -/
def countOwnerBelow (owner : Fin 256 → DescOwner) (target : DescOwner) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      let prev := countOwnerBelow owner target n
      if h : n < 256 then
        prev + (if owner ⟨n, h⟩ = target then 1 else 0)
      else prev

def cpuOwnedCount (owner : Fin 256 → DescOwner) : Nat :=
  countOwnerBelow owner .cpu 256

def deviceOwnedCount (owner : Fin 256 → DescOwner) : Nat :=
  countOwnerBelow owner .device 256

private theorem countOwnerBelow_sum (owner : Fin 256 → DescOwner) :
    ∀ n ≤ 256, countOwnerBelow owner .cpu n + countOwnerBelow owner .device n = n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      have hlt : k < 256 := by omega
      simp only [countOwnerBelow, hlt, ↓reduceDIte]
      have hprev := ih (by omega)
      cases owner ⟨k, hlt⟩ <;> simp <;> omega

private theorem countOwnerBelow_ge_elem (owner : Fin 256 → DescOwner) (d : Fin 256)
    (target : DescOwner) :
    ∀ n ≤ 256, d.val < n →
      (if owner d = target then 1 else 0) ≤ countOwnerBelow owner target n := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ k ih =>
      intro hk hd
      have hlt : k < 256 := by omega
      simp only [countOwnerBelow, hlt, ↓reduceDIte]
      by_cases hdk : d.val = k
      · have hdeq : (⟨k, hlt⟩ : Fin 256) = d := Fin.ext hdk.symm
        rw [hdeq]; omega
      · have hprev := ih (by omega) (by omega)
        omega

private theorem countOwnerBelow_update_eq (owner : Fin 256 → DescOwner) (d : Fin 256)
    (v target : DescOwner) :
    ∀ n ≤ 256,
      countOwnerBelow (updateOwner owner d v) target n =
        if d.val < n then
          countOwnerBelow owner target n
            + (if v = target then 1 else 0)
            - (if owner d = target then 1 else 0)
        else
          countOwnerBelow owner target n := by
  intro n
  induction n with
  | zero =>
      intro _
      simp [countOwnerBelow]
  | succ k ih =>
      intro hk
      have hlt : k < 256 := by omega
      have hprev := ih (by omega)
      simp only [countOwnerBelow, hlt, ↓reduceDIte]
      by_cases hdk : d.val = k
      · have hdeq : (⟨k, hlt⟩ : Fin 256) = d := Fin.ext hdk.symm
        have hd_not_lt : ¬ (d.val < k) := by omega
        have hd_lt_succ : d.val < k + 1 := by omega
        simp only [hd_not_lt, ↓reduceIte] at hprev
        rw [hprev]
        simp only [hd_lt_succ, updateOwner, hdeq, ↓reduceIte]
        cases owner d <;> cases v <;> cases target <;> simp <;> omega
      · have hdne : (⟨k, hlt⟩ : Fin 256) ≠ d := fun h => hdk (congrArg Fin.val h).symm
        simp only [updateOwner, hdne, ↓reduceIte]
        by_cases hd_lt : d.val < k
        · have hd_lt_succ : d.val < k + 1 := by omega
          simp only [hd_lt, ↓reduceIte] at hprev
          rw [hprev]
          simp only [hd_lt_succ, ↓reduceIte]
          have hge := countOwnerBelow_ge_elem owner d target k (by omega) hd_lt
          omega
        · have hd_not_succ : ¬ (d.val < k + 1) := by omega
          simp only [hd_lt, ↓reduceIte] at hprev
          rw [hprev]
          simp only [hd_not_succ, ↓reduceIte]

theorem owner_count_conservation (owner : Fin 256 → DescOwner) :
    cpuOwnedCount owner + deviceOwnedCount owner = 256 :=
  countOwnerBelow_sum owner 256 (Nat.le_refl 256)

theorem owner_update_to_cpu_counts (owner : Fin 256 → DescOwner) (d : Fin 256)
    (hdev : owner d = .device) :
    cpuOwnedCount (updateOwner owner d .cpu) = cpuOwnedCount owner + 1 ∧
    deviceOwnedCount (updateOwner owner d .cpu) + 1 = deviceOwnedCount owner := by
  have h1 := countOwnerBelow_update_eq owner d .cpu .cpu 256 (Nat.le_refl 256)
  have h2 := countOwnerBelow_update_eq owner d .cpu .device 256 (Nat.le_refl 256)
  have hge := countOwnerBelow_ge_elem owner d .device 256 (Nat.le_refl 256) d.isLt
  simp only [hdev, ↓reduceIte] at hge
  have hdlt : d.val < 256 := d.isLt
  simp only [cpuOwnedCount, deviceOwnedCount, hdlt, hdev, ↓reduceIte,
    reduceCtorEq] at h1 h2 ⊢
  omega

theorem owner_update_to_device_counts (owner : Fin 256 → DescOwner) (d : Fin 256)
    (hcpu : owner d = .cpu) :
    deviceOwnedCount (updateOwner owner d .device) = deviceOwnedCount owner + 1 ∧
    cpuOwnedCount (updateOwner owner d .device) + 1 = cpuOwnedCount owner := by
  have h1 := countOwnerBelow_update_eq owner d .device .device 256 (Nat.le_refl 256)
  have h2 := countOwnerBelow_update_eq owner d .device .cpu 256 (Nat.le_refl 256)
  have hge := countOwnerBelow_ge_elem owner d .cpu 256 (Nat.le_refl 256) d.isLt
  simp only [hcpu, ↓reduceIte] at hge
  have hdlt : d.val < 256 := d.isLt
  simp only [cpuOwnedCount, deviceOwnedCount, hdlt, hcpu, ↓reduceIte,
    reduceCtorEq] at h1 h2 ⊢
  omega

/-! ## 2. Adversarial Volatile/DMA Memory Model & Observable Event Trace -/

/-- Field selector within a VirtIO `struct virtq_used_elem { u32 id; u32 len; }`. -/
inductive UsedField where
  | id
  | len
  deriving DecidableEq, Repr

/-- Observable hardware DMA/MMIO & barrier event trace emitted during x86_64 execution. -/
inductive DmaEvent where
  | readUsedIdx       (addr : BitVec 64) (val : BitVec 16)
  | dmaAcquire        -- hardware `lfence` (`0F AE E8`)
  | readUsedElem      (slot : Nat) (field : UsedField) (addr : BitVec 64) (val : BitVec 32)
  | writeAvailRing    (slot : Nat) (addr : BitVec 64) (descId : BitVec 16)
  | dmaReleaseBarrier -- hardware `sfence` (`0F AE F8`)
  | writeAvailIdx     (addr : BitVec 64) (newIdx : BitVec 16)
  | mmioNotify        (addr : BitVec 64) (queueIdx : BitVec 16)
  deriving DecidableEq, Repr

/-- Adversarial device oracle & DMA region configuration.
Every read from `usedRingBase` draws from `devOracle dmaReadSeq` (a fresh adversarial memory
snapshot per read event) rather than CPU RAM! -/
structure DmaConfig where
  usedRingBase   : Option (BitVec 64)
  availRingBase  : Option (BitVec 64)
  mmioNotifyAddr : Option (BitVec 64)
  devOracle      : Nat → BitVec 64 → UInt8

/-- Count how many times `used->idx` was read in trace `tr`. -/
def countReadUsedIdx : List DmaEvent → Nat
  | [] => 0
  | .readUsedIdx _ _ :: rest => 1 + countReadUsedIdx rest
  | _ :: rest => countReadUsedIdx rest

/-- Count how many times `used->ring[slot].id` was read in trace `tr`. -/
def countReadUsedId : List DmaEvent → Nat
  | [] => 0
  | .readUsedElem _ .id _ _ :: rest => 1 + countReadUsedId rest
  | _ :: rest => countReadUsedId rest

/-- Count how many times `used->ring[slot].len` was read in trace `tr`. -/
def countReadUsedLen : List DmaEvent → Nat
  | [] => 0
  | .readUsedElem _ .len _ _ :: rest => 1 + countReadUsedLen rest
  | _ :: rest => countReadUsedLen rest

/-- Zero double-fetch invariant: `used.idx`, `used.ring[slot].id`, and `used.ring[slot].len` are
each read AT MOST ONCE along the entire execution trace! -/
def zeroDoubleFetch (tr : List DmaEvent) : Prop :=
  countReadUsedIdx tr ≤ 1 ∧ countReadUsedId tr ≤ 1 ∧ countReadUsedLen tr ≤ 1

/-- DMA acquire ordering: every `readUsedElem` occurs strictly after a `dmaAcquire` (`lfence`),
which itself occurs strictly after `readUsedIdx`. -/
def dmaAcquireOrdered (tr : List DmaEvent) : Prop :=
  ∀ (k : Nat) (slot : Nat) (fld : UsedField) (addr : BitVec 64) (val : BitVec 32),
    tr[k]? = some (DmaEvent.readUsedElem slot fld addr val) →
    ∃ (i j : Nat) (aIdx : BitVec 64) (vIdx : BitVec 16),
      i < j ∧ j < k ∧
      tr[i]? = some (DmaEvent.readUsedIdx aIdx vIdx) ∧
      tr[j]? = some DmaEvent.dmaAcquire

/-- DMA release barrier ordering: `dmaReleaseBarrier` (`sfence`) occurs STRICTLY AFTER
`writeAvailRing` and STRICTLY BEFORE `writeAvailIdx`! -/
def dmaReleaseBarrierOrdered (tr : List DmaEvent) : Prop :=
  ∃ (i j k : Nat) (slot : Nat) (aRing : BitVec 64) (dId : BitVec 16)
    (aIdx : BitVec 64) (nIdx : BitVec 16),
    i < j ∧ j < k ∧
    tr[i]? = some (DmaEvent.writeAvailRing slot aRing dId) ∧
    tr[j]? = some DmaEvent.dmaReleaseBarrier ∧
    tr[k]? = some (DmaEvent.writeAvailIdx aIdx nIdx)

/-- Full x86_64 + Adversarial DMA execution state. -/
structure DmaState where
  memSt          : MemState
  dmaReadSeq     : Nat
  traceRev       : List DmaEvent
  redZoneClean   : Bool

/-- Post-execution state returned upon clean `ret` (`0xC3`). -/
structure DmaPostState where
  abi        : MemAbiPostState
  trace      : List DmaEvent
  dmaReadSeq : Nat

@[simp] def initDmaState (writable : List MemRange) (init : MemAbiInitState) : DmaState :=
  { memSt := initMemStateFromAbi writable init,
    dmaReadSeq := 0,
    traceRev := [],
    redZoneClean := true }

/-- Check if effective address `ea` uses `%rsp` or lands in the 128-byte red zone `[rsp0-128, rsp0)`. -/
@[simp] def isRedZoneAccess (st : DmaState) (ea : MemAddr) (addr : BitVec 64) (w : Nat) : Bool :=
  (match ea.base with | some .rsp => true | _ => false) ||
  (match ea.index with | some (.rsp, _) => true | _ => false) ||
  inRangeSpanB addr w (st.memSt.rsp0 - 128#64, 128#64)

/-- Check if a read of width `w` at `addr` targets device-writable `usedRingBase`. -/
@[simp] def targetsUsedRing (cfg : DmaConfig) (addr : BitVec 64) (w : Nat) : Bool :=
  match cfg.usedRingBase with
  | none => false
  | some ubase => inRangeSpanB addr w (ubase, USED_RING_BYTES)

/-- Read 1 byte with authorization, red-zone check, and adversarial DMA oracle dispatch. -/
def readMem8Dma (cfg : DmaConfig) (st : DmaState) (ea : MemAddr) : BitVec 8 × DmaState :=
  let addr := evalMemAddr st.memSt ea
  let rz := isRedZoneAccess st ea addr 1
  let inCaller := canReadCaller st.memSt addr 1
  let fault' := st.memSt.fault || !inCaller || rz
  if targetsUsedRing cfg addr 1 then
    let v := readU8Bv (cfg.devOracle st.dmaReadSeq) addr
    (v, { st with
          memSt := { st.memSt with fault := fault' },
          dmaReadSeq := st.dmaReadSeq + 1,
          redZoneClean := st.redZoneClean && !rz })
  else
    let v := readU8Bv st.memSt.mem addr
    (v, { st with
          memSt := { st.memSt with fault := fault' },
          redZoneClean := st.redZoneClean && !rz })

/-- Read 2 bytes (little-endian `u16`) with adversarial DMA oracle dispatch & `readUsedIdx` tracing. -/
def readMem16Dma (cfg : DmaConfig) (st : DmaState) (ea : MemAddr) : BitVec 16 × DmaState :=
  let addr := evalMemAddr st.memSt ea
  let rz := isRedZoneAccess st ea addr 2
  let inCaller := canReadCaller st.memSt addr 2
  let fault' := st.memSt.fault || !inCaller || rz
  match cfg.usedRingBase with
  | some ubase =>
      if inRangeSpanB addr 2 (ubase, USED_RING_BYTES) then
        let evMem := cfg.devOracle st.dmaReadSeq
        let v := readU16 evMem addr
        let off := (addr - ubase).toNat
        let tr' := if off == 2 then (.readUsedIdx addr v) :: st.traceRev else st.traceRev
        (v, { memSt := { st.memSt with fault := fault' },
              dmaReadSeq := st.dmaReadSeq + 1,
              traceRev := tr',
              redZoneClean := st.redZoneClean && !rz })
      else
        (readU16 st.memSt.mem addr,
         { st with
           memSt := { st.memSt with fault := fault' },
           redZoneClean := st.redZoneClean && !rz })
  | none =>
      (readU16 st.memSt.mem addr,
       { st with
         memSt := { st.memSt with fault := fault' },
         redZoneClean := st.redZoneClean && !rz })

/-- Read 4 bytes (little-endian `u32`) with adversarial DMA oracle dispatch & `readUsedElem` tracing. -/
def readMem32Dma (cfg : DmaConfig) (st : DmaState) (ea : MemAddr) : BitVec 32 × DmaState :=
  let addr := evalMemAddr st.memSt ea
  let rz := isRedZoneAccess st ea addr 4
  let inCaller := canReadCaller st.memSt addr 4
  let fault' := st.memSt.fault || !inCaller || rz
  match cfg.usedRingBase with
  | some ubase =>
      if inRangeSpanB addr 4 (ubase, USED_RING_BYTES) then
        let evMem := cfg.devOracle st.dmaReadSeq
        let v := readU32 evMem addr
        let off := (addr - ubase).toNat
        let tr' :=
          if 4 ≤ off && off < 2052 && (off - 4) % 8 == 0 then
            (.readUsedElem ((off - 4) / 8) .id addr v) :: st.traceRev
          else if 8 ≤ off && off < 2052 && (off - 8) % 8 == 0 then
            (.readUsedElem ((off - 8) / 8) .len addr v) :: st.traceRev
          else st.traceRev
        (v, { memSt := { st.memSt with fault := fault' },
              dmaReadSeq := st.dmaReadSeq + 1,
              traceRev := tr',
              redZoneClean := st.redZoneClean && !rz })
      else
        (readU32 st.memSt.mem addr,
         { st with
           memSt := { st.memSt with fault := fault' },
           redZoneClean := st.redZoneClean && !rz })
  | none =>
      (readU32 st.memSt.mem addr,
       { st with
         memSt := { st.memSt with fault := fault' },
         redZoneClean := st.redZoneClean && !rz })

/-- Write 1 byte with fail-closed frame authorization & zero red-zone check. -/
def writeMem8Dma (st : DmaState) (ea : MemAddr) (v : BitVec 8) : DmaState :=
  let addr := evalMemAddr st.memSt ea
  let rz := isRedZoneAccess st ea addr 1
  let inCaller := inAnyRangeSpanB addr 1 st.memSt.writable && !rz
  let mem' := writeU8BvCond inCaller st.memSt.mem addr v
  { st with
    memSt := { st.memSt with mem := mem', fault := st.memSt.fault || !inCaller },
    redZoneClean := st.redZoneClean && !rz }

/-- Write 2 bytes (little-endian `u16`) with frame authorization & observable `avail_ring`/MMIO tracing. -/
def writeMem16Dma (cfg : DmaConfig) (st : DmaState) (ea : MemAddr) (v : BitVec 16) : DmaState :=
  let addr := evalMemAddr st.memSt ea
  let rz := isRedZoneAccess st ea addr 2
  let inCaller := inAnyRangeSpanB addr 2 st.memSt.writable && !rz
  let mem' := writeU16Cond inCaller st.memSt.mem addr v
  let tr' :=
    if !inCaller then st.traceRev
    else
      match cfg.availRingBase with
      | some abase =>
          if inRangeSpanB addr 2 (abase, AVAIL_RING_BYTES) then
            let off := (addr - abase).toNat
            if off == 2 then (.writeAvailIdx addr v) :: st.traceRev
            else if 4 ≤ off && off < 516 && (off - 4) % 2 == 0 then
              (.writeAvailRing ((off - 4) / 2) addr v) :: st.traceRev
            else st.traceRev
          else
            match cfg.mmioNotifyAddr with
            | some maddr => if addr == maddr then (.mmioNotify addr v) :: st.traceRev else st.traceRev
            | none => st.traceRev
      | none =>
          match cfg.mmioNotifyAddr with
          | some maddr => if addr == maddr then (.mmioNotify addr v) :: st.traceRev else st.traceRev
          | none => st.traceRev
  { st with
    memSt := { st.memSt with mem := mem', fault := st.memSt.fault || !inCaller },
    traceRev := tr',
    redZoneClean := st.redZoneClean && !rz }

/-- Write 8 bytes (little-endian `u64`) with frame authorization & zero red-zone check. -/
def writeMem64Dma (st : DmaState) (ea : MemAddr) (v : BitVec 64) : DmaState :=
  let addr := evalMemAddr st.memSt ea
  let rz := isRedZoneAccess st ea addr 8
  let inCaller := inAnyRangeSpanB addr 8 st.memSt.writable && !rz
  let mem' := writeU64Cond inCaller st.memSt.mem addr v
  { st with
    memSt := { st.memSt with mem := mem', fault := st.memSt.fault || !inCaller },
    redZoneClean := st.redZoneClean && !rz }

/-! ## 3. Compact Byte-Level x86_64 VirtIO DMA Instruction Set, Decoder & Execution -/

/-- Decoded x86_64 instruction set for standalone PIC VirtIO 1.0 split-ring hot-path code,
including explicit hardware memory barriers `lfence` (`0F AE E8`) and `sfence` (`0F AE F8`). -/
inductive VirtioDmaInstr where
  | loadZx16  (dst : Reg) (ea : MemAddr)
  | loadZx8   (dst : Reg) (ea : MemAddr)
  | load32    (dst : Reg) (ea : MemAddr)
  | store8Imm (ea : MemAddr) (imm : BitVec 8)
  | store16   (ea : MemAddr) (src : Reg)
  | store64   (ea : MemAddr) (src : Reg)
  | mov32RR   (dst src : Reg)
  | mov32Imm  (dst : Reg) (imm : BitVec 32)
  | mov64Imm  (dst : Reg) (imm : BitVec 64)
  | xor32RR   (dst src : Reg)
  | and32Imm  (dst : Reg) (imm : BitVec 32)
  | inc32R    (dst : Reg)
  | cmp32RR   (lhs rhs : Reg)
  | cmp64RR   (lhs rhs : Reg)
  | cmp32Imm  (lhs : Reg) (imm : BitVec 32)
  | cmp64Imm  (lhs : Reg) (imm : BitVec 64)
  | test32RR  (lhs rhs : Reg)
  | jcc       (cc : CondCode) (targetPc : Nat)
  | lfence
  | sfence
  | nop
  | ret
  deriving DecidableEq, Repr

structure DecodedVirtioInstr where
  offset : Nat
  nextPc : Nat
  instr  : VirtioDmaInstr
  deriving DecidableEq, Repr

/-- Fail-closed raw x86_64 machine-byte decoder for VirtIO DMA hot-path instructions.
Rejects unknown opcodes, RIP-relative addressing, truncated immediates, and out-of-range branches. -/
def decodeVirtioDmaInstrAt (pc totalLen : Nat) (bs : List UInt8) :
    Option (DecodedVirtioInstr × List UInt8) :=
  match bs with
  | [] => none
  | b0 :: rest0 =>
      let b0n := b0.toNat
      if b0n == 0xC3 then
        some (⟨pc, pc + 1, .ret⟩, rest0)
      else if b0n == 0x90 then
        some (⟨pc, pc + 1, .nop⟩, rest0)
      else if b0n / 16 == 7 then
        match condCodeOfNat (b0n - 0x70), rest0 with
        | some cc, relB :: rest1 =>
            match addRel8 (pc + 2) relB.toNat totalLen with
            | some tgt => some (⟨pc, pc + 2, .jcc cc tgt⟩, rest1)
            | none => none
        | _, _ => none
      else
        let has66 := b0n == 0x66
        let after66 := if has66 then rest0 else b0 :: rest0
        let pfx66Len := if has66 then 1 else 0
        match after66 with
        | [] => none
        | b1 :: rest1 =>
            let b1n := b1.toNat
            let isRex := b1n / 16 == 4
            let rexW  := isRex && ((b1n / 8) % 2 == 1)
            let rexR  := isRex && ((b1n / 4) % 2 == 1)
            let rexX  := isRex && ((b1n / 2) % 2 == 1)
            let rexB  := isRex && (b1n % 2 == 1)
            let pfxLen := pfx66Len + (if isRex then 1 else 0)
            let body := if isRex then rest1 else b1 :: rest1
            let mkReg (rb : Bool) (c3 : Nat) : Reg := regOfNat ((if rb then 8 else 0) + c3)
            match body with
            | opB :: afterOp =>
                match opB.toNat with
                | 0x0F =>
                    if has66 then none
                    else
                      match afterOp with
                      | 0xAE :: 0xE8 :: rest2 =>
                          if isRex then none
                          else some (⟨pc, pc + 3, .lfence⟩, rest2)
                      | 0xAE :: 0xF8 :: rest2 =>
                          if isRex then none
                          else some (⟨pc, pc + 3, .sfence⟩, rest2)
                      | 0xB6 :: afterOp2 =>
                          match decodeModRM rexX rexB afterOp2 with
                          | some (reg3, .inr ea, m, r) =>
                              some (⟨pc, pc + pfxLen + 2 + m, .loadZx8 (mkReg rexR reg3) ea⟩, r)
                          | _ => none
                      | 0xB7 :: afterOp2 =>
                          match decodeModRM rexX rexB afterOp2 with
                          | some (reg3, .inr ea, m, r) =>
                              some (⟨pc, pc + pfxLen + 2 + m, .loadZx16 (mkReg rexR reg3) ea⟩, r)
                          | _ => none
                      | _ => none
                | 0x89 =>
                    match decodeModRM rexX rexB afterOp with
                    | some (reg3, .inl rm3, m, r) =>
                        if has66 || rexW then none
                        else some (⟨pc, pc + pfxLen + 1 + m,
                          .mov32RR (mkReg rexB rm3) (mkReg rexR reg3)⟩, r)
                    | some (reg3, .inr ea, m, r) =>
                        if has66 && !rexW then
                          some (⟨pc, pc + pfxLen + 1 + m, .store16 ea (mkReg rexR reg3)⟩, r)
                        else if !has66 && rexW then
                          some (⟨pc, pc + pfxLen + 1 + m, .store64 ea (mkReg rexR reg3)⟩, r)
                        else none
                    | none => none
                | 0x8B =>
                    if has66 || rexW then none
                    else
                      match decodeModRM rexX rexB afterOp with
                      | some (reg3, .inr ea, m, r) =>
                          some (⟨pc, pc + pfxLen + 1 + m, .load32 (mkReg rexR reg3) ea⟩, r)
                      | _ => none
                | 0xC6 =>
                    if has66 then none
                    else
                      match decodeModRM rexX rexB afterOp with
                      | some (0, .inr ea, m, immB :: r) =>
                          some (⟨pc, pc + pfxLen + 2 + m, .store8Imm ea immB.toBitVec⟩, r)
                      | _ => none
                | 0xC7 =>
                    if has66 || !rexW then none
                    else
                      match decodeModRM rexX rexB afterOp with
                      | some (0, .inl rm3, m, afterM) =>
                          match readU32Imm afterM with
                          | some (u32, r) =>
                              some (⟨pc, pc + pfxLen + 5 + m,
                                .mov64Imm (mkReg rexB rm3) (signExt32To64 u32)⟩, r)
                          | none => none
                      | _ => none
                | 0xB8 =>
                    if has66 || rexW then none
                    else
                      match readU32Imm afterOp with
                      | some (u32, r) =>
                          some (⟨pc, pc + pfxLen + 5,
                            .mov32Imm (mkReg rexB 0) (BitVec.ofNat 32 u32)⟩, r)
                      | none => none
                | 0x31 =>
                    if has66 || rexW then none
                    else
                      match decodeModRM rexX rexB afterOp with
                      | some (reg3, .inl rm3, m, r) =>
                          some (⟨pc, pc + pfxLen + 1 + m,
                            .xor32RR (mkReg rexB rm3) (mkReg rexR reg3)⟩, r)
                      | _ => none
                | 0x39 =>
                    if has66 then none
                    else
                      match decodeModRM rexX rexB afterOp with
                      | some (reg3, .inl rm3, m, r) =>
                          let ins :=
                            if rexW then .cmp64RR (mkReg rexB rm3) (mkReg rexR reg3)
                            else .cmp32RR (mkReg rexB rm3) (mkReg rexR reg3)
                          some (⟨pc, pc + pfxLen + 1 + m, ins⟩, r)
                      | _ => none
                | 0x85 =>
                    if has66 || rexW then none
                    else
                      match decodeModRM rexX rexB afterOp with
                      | some (reg3, .inl rm3, m, r) =>
                          some (⟨pc, pc + pfxLen + 1 + m,
                            .test32RR (mkReg rexB rm3) (mkReg rexR reg3)⟩, r)
                      | _ => none
                | 0x81 =>
                    if has66 then none
                    else
                      match decodeModRM rexX rexB afterOp with
                      | some (4, .inl rm3, m, afterM) =>
                          if rexW then none
                          else
                            match readU32Imm afterM with
                            | some (u32, r) =>
                                some (⟨pc, pc + pfxLen + 5 + m,
                                  .and32Imm (mkReg rexB rm3) (BitVec.ofNat 32 u32)⟩, r)
                            | none => none
                      | some (7, .inl rm3, m, afterM) =>
                          match readU32Imm afterM with
                          | some (u32, r) =>
                              let ins :=
                                if rexW then .cmp64Imm (mkReg rexB rm3) (signExt32To64 u32)
                                else .cmp32Imm (mkReg rexB rm3) (BitVec.ofNat 32 u32)
                              some (⟨pc, pc + pfxLen + 5 + m, ins⟩, r)
                          | none => none
                      | _ => none
                | 0x83 =>
                    if has66 || rexW then none
                    else
                      match decodeModRM rexX rexB afterOp with
                      | some (7, .inl rm3, m, immB :: r) =>
                          let imm32 := BitVec.extractLsb' 0 32 (signExt8To64 immB.toNat)
                          some (⟨pc, pc + pfxLen + 2 + m, .cmp32Imm (mkReg rexB rm3) imm32⟩, r)
                      | _ => none
                | 0xFF =>
                    if has66 || rexW then none
                    else
                      match decodeModRM rexX rexB afterOp with
                      | some (0, .inl rm3, m, r) =>
                          some (⟨pc, pc + pfxLen + 1 + m, .inc32R (mkReg rexB rm3)⟩, r)
                      | _ => none
                | _ => none
            | [] => none

/-- Fuel-based total program decoder over raw x86_64 machine bytes. -/
def decodeVirtioDmaLoop : Nat → Nat → Nat → List UInt8 → Option (List DecodedVirtioInstr)
  | _, _, _, [] => some []
  | 0, _, _, _ :: _ => none
  | f + 1, pc, totalLen, b :: bs =>
      match decodeVirtioDmaInstrAt pc totalLen (b :: bs) with
      | none => none
      | some (di, rest) =>
          match decodeVirtioDmaLoop f di.nextPc totalLen rest with
          | none => none
          | some tail => some (di :: tail)

def decodeVirtioDmaProgram (bytes : List UInt8) : Option (List DecodedVirtioInstr) :=
  decodeVirtioDmaLoop bytes.length 0 bytes.length bytes

@[simp] def findVirtioInstr : List DecodedVirtioInstr → Nat → Option DecodedVirtioInstr
  | [], _ => none
  | d :: rest, pc => if d.offset == pc then some d else findVirtioInstr rest pc

/-- Execute a single non-branch, non-ret instruction under the adversarial DMA memory model. -/
@[simp] def execVirtioDmaInstr (cfg : DmaConfig) (st : DmaState) : VirtioDmaInstr → Option DmaState
  | .loadZx16 dst ea =>
      let (v, st1) := readMem16Dma cfg st ea
      some { st1 with memSt := setReg64 st1.memSt dst (BitVec.zeroExtend 64 v) }
  | .loadZx8 dst ea =>
      let (v, st1) := readMem8Dma cfg st ea
      some { st1 with memSt := setReg64 st1.memSt dst (BitVec.zeroExtend 64 v) }
  | .load32 dst ea =>
      let (v, st1) := readMem32Dma cfg st ea
      some { st1 with memSt := setReg32 st1.memSt dst v }
  | .store8Imm ea imm =>
      some (writeMem8Dma st ea imm)
  | .store16 ea src =>
      some (writeMem16Dma cfg st ea (getReg16 st.memSt src))
  | .store64 ea src =>
      some (writeMem64Dma st ea (getReg64 st.memSt src))
  | .mov32RR dst src =>
      some { st with memSt := setReg32 st.memSt dst (getReg32 st.memSt src) }
  | .mov32Imm dst imm =>
      some { st with memSt := setReg32 st.memSt dst imm }
  | .mov64Imm dst imm =>
      some { st with memSt := setReg64 st.memSt dst imm }
  | .xor32RR dst src =>
      let r := getReg32 st.memSt dst ^^^ getReg32 st.memSt src
      some { st with memSt := { setReg32 st.memSt dst r with flags := logicFlags r } }
  | .and32Imm dst imm =>
      let r := getReg32 st.memSt dst &&& imm
      some { st with memSt := { setReg32 st.memSt dst r with flags := logicFlags r } }
  | .inc32R dst =>
      let a := getReg32 st.memSt dst
      let fl := addFlags a 1#32
      some { st with memSt := { setReg32 st.memSt dst (a + 1#32) with
                                flags := { fl with cf := st.memSt.flags.cf } } }
  | .cmp32RR lhs rhs =>
      some { st with memSt := { st.memSt with
                                flags := subFlags (getReg32 st.memSt lhs) (getReg32 st.memSt rhs) } }
  | .cmp64RR lhs rhs =>
      some { st with memSt := { st.memSt with
                                flags := subFlags (getReg64 st.memSt lhs) (getReg64 st.memSt rhs) } }
  | .cmp32Imm lhs imm =>
      some { st with memSt := { st.memSt with flags := subFlags (getReg32 st.memSt lhs) imm } }
  | .cmp64Imm lhs imm =>
      some { st with memSt := { st.memSt with flags := subFlags (getReg64 st.memSt lhs) imm } }
  | .test32RR lhs rhs =>
      some { st with memSt := { st.memSt with
                                flags := logicFlags (getReg32 st.memSt lhs &&& getReg32 st.memSt rhs) } }
  | .lfence =>
      some { st with traceRev := .dmaAcquire :: st.traceRev }
  | .sfence =>
      some { st with traceRev := .dmaReleaseBarrier :: st.traceRev }
  | .nop => some st
  | .jcc _ _ => none
  | .ret => none

/-- Fuel-bounded execution loop (strictly fail-closed on fault, red-zone access, stack imbalance,
poison flag read, invalid PC, or fuel exhaustion). -/
def execVirtioDmaLoop (cfg : DmaConfig) :
    Nat → List DecodedVirtioInstr → Nat → BitVec 64 → DmaState → Option DmaPostState
  | 0, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, st =>
      match findVirtioInstr prog pc with
      | none => none
      | some d =>
          match d.instr with
          | .ret =>
              if !st.memSt.rspDirty && st.memSt.stack.isEmpty && st.memSt.stackAlloc == 0 &&
                 !st.memSt.fault && st.redZoneClean then
                some {
                  abi := {
                    rax := st.memSt.rax, rbx := st.memSt.rbx, rbp := st.memSt.rbp,
                    r12 := st.memSt.r12, r13 := st.memSt.r13,
                    r14 := st.memSt.r14, r15 := st.memSt.r15,
                    rsp := st.memSt.rsp + 8#64, retPc := retAddr,
                    flags := st.memSt.flags, mem := st.memSt.mem
                  },
                  trace := st.traceRev.reverse,
                  dmaReadSeq := st.dmaReadSeq
                }
              else none
          | .jcc cc targetPc =>
              match evalCond cc st.memSt.flags with
              | none => none
              | some taken =>
                  execVirtioDmaLoop cfg fuel prog (if taken then targetPc else d.nextPc) retAddr st
          | ins =>
              match execVirtioDmaInstr cfg st ins with
              | none => none
              | some st' => execVirtioDmaLoop cfg fuel prog d.nextPc retAddr st'

/-- Top-level fail-closed System V AMD64 + Adversarial DMA execution semantics. -/
def execVirtioDmaAbi (cfg : DmaConfig) (bytes : List UInt8) (writable : List MemRange)
    (fuel : Nat) (init : MemAbiInitState) : Option DmaPostState :=
  match decodeVirtioDmaProgram bytes with
  | none => none
  | some prog => execVirtioDmaLoop cfg fuel prog 0 init.retAddr (initDmaState writable init)

/-! ### Universal Caller-Memory Frame Preservation Meta-Theorem -/

private theorem setReg64_mem_eq (st : MemState) (r : Reg) (v : BitVec 64) :
    (setReg64 st r v).mem = st.mem := by
  cases r <;> rfl

private theorem setReg64_writable_eq (st : MemState) (r : Reg) (v : BitVec 64) :
    (setReg64 st r v).writable = st.writable := by
  cases r <;> rfl

private theorem inRangeSpanB_byte_in_range {addr : BitVec 64} {w k : Nat} {r : MemRange}
    (hwLt : w < 2 ^ 64) (hk : k < w) (hsp : inRangeSpanB addr w r = true) :
    inRangeSpanB (addr + BitVec.ofNat 64 k) 1 r = true := by
  simp only [inRangeSpanB, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq] at hsp ⊢
  have hwNat : (BitVec.ofNat 64 w).toNat = w := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hwLt
  have hkNat : (BitVec.ofNat 64 k).toNat = k := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h1Nat : (1#64 : BitVec 64).toNat = 1 := rfl
  have hleW : BitVec.ofNat 64 w ≤ r.2 := hsp.1
  have hwLeR : w ≤ r.2.toNat := by rw [← hwNat]; exact hsp.1
  have hle1 : (1#64 : BitVec 64) ≤ r.2 := by
    show (1#64 : BitVec 64).toNat ≤ r.2.toNat; omega
  have hsubW : (r.2 - BitVec.ofNat 64 w).toNat = r.2.toNat - w := by
    rw [BitVec.toNat_sub_of_le hleW, hwNat]
  have hsub1 : (r.2 - 1#64).toNat = r.2.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le hle1, h1Nat]
  have hre : (addr + BitVec.ofNat 64 k) - r.1 = (addr - r.1) + BitVec.ofNat 64 k := by
    bv_omega
  have hr2 : r.2.toNat < 2 ^ 64 := r.2.isLt
  rw [hsubW] at hsp
  refine ⟨hle1, ?_⟩
  rw [hre, hsub1, BitVec.toNat_add, hkNat]
  have hnoOv : (addr - r.1).toNat + k < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hnoOv]
  omega

private theorem inAnyRangeSpanB_byte_in_ranges {addr : BitVec 64} {w k : Nat} {ranges : List MemRange}
    (hwLt : w < 2 ^ 64) (hk : k < w) (h : inAnyRangeSpanB addr w ranges = true) :
    inAnyRangeSpanB (addr + BitVec.ofNat 64 k) 1 ranges = true := by
  induction ranges with
  | nil => simp [inAnyRangeSpanB] at h
  | cons r rs ih =>
      simp only [inAnyRangeSpanB, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · exact Or.inl (inRangeSpanB_byte_in_range hwLt hk h1)
      · exact Or.inr (ih h2)

private theorem writeU8BvCond_preserves_frame (ok : Bool) (m : Mem) (addr : BitVec 64)
    (v : BitVec 8) (ranges : List MemRange)
    (hok : ok = true → inAnyRangeSpanB addr 1 ranges = true) :
    memFramePreserved m (writeU8BvCond ok m addr v) ranges := by
  intro a hout
  simp only [writeU8BvCond, writeU8Cond]
  cases hokb : ok
  · rfl
  · by_cases ha : a = addr
    · subst ha
      rcases inAnyRangeSpanB_exists (hok hokb) with ⟨r, hr, hsp⟩
      have hin : inRange a r := by
        simp only [inRangeSpanB, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq] at hsp
        simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq]
        have hle1 : (1#64 : BitVec 64) ≤ r.2 := hsp.1
        have hsub1 : (r.2 - 1#64).toNat = r.2.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le hle1]; rfl
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [hsub1] at hsp
        omega
      exact absurd hin (hout r hr)
    · have hbeq : (a == addr) = false := beq_false_of_ne ha
      simp [hbeq]

private theorem writeU16Cond_preserves_frame (ok : Bool) (m : Mem) (addr : BitVec 64)
    (v : BitVec 16) (ranges : List MemRange)
    (hok : ok = true → inAnyRangeSpanB addr 2 ranges = true) :
    memFramePreserved m (writeU16Cond ok m addr v) ranges := by
  unfold writeU16Cond
  apply memFramePreserved_trans
  · apply writeU8BvCond_preserves_frame ok m addr (BitVec.extractLsb' 0 8 v) ranges
    intro ht
    have hb := inAnyRangeSpanB_byte_in_ranges (w := 2) (k := 0) (by omega) (by omega) (hok ht)
    simpa using hb
  · exact writeU8BvCond_preserves_frame ok _ (addr + 1#64) (BitVec.extractLsb' 8 8 v) ranges
      (fun ht => inAnyRangeSpanB_byte_in_ranges (w := 2) (k := 1) (by omega) (by omega) (hok ht))

private theorem writeU64Cond_preserves_frame (ok : Bool) (m : Mem) (addr : BitVec 64)
    (v : BitVec 64) (ranges : List MemRange)
    (hok : ok = true → inAnyRangeSpanB addr 8 ranges = true) :
    memFramePreserved m (writeU64Cond ok m addr v) ranges := by
  unfold writeU64Cond
  apply memFramePreserved_trans
  · apply writeU8BvCond_preserves_frame ok m addr (BitVec.extractLsb' 0 8 v) ranges
    intro ht
    have hb := inAnyRangeSpanB_byte_in_ranges (w := 8) (k := 0) (by omega) (by omega) (hok ht)
    simpa using hb
  apply memFramePreserved_trans
  · exact writeU8BvCond_preserves_frame ok _ (addr + 1#64) (BitVec.extractLsb' 8 8 v) ranges
      (fun ht => inAnyRangeSpanB_byte_in_ranges (w := 8) (k := 1) (by omega) (by omega) (hok ht))
  apply memFramePreserved_trans
  · exact writeU8BvCond_preserves_frame ok _ (addr + 2#64) (BitVec.extractLsb' 16 8 v) ranges
      (fun ht => inAnyRangeSpanB_byte_in_ranges (w := 8) (k := 2) (by omega) (by omega) (hok ht))
  apply memFramePreserved_trans
  · exact writeU8BvCond_preserves_frame ok _ (addr + 3#64) (BitVec.extractLsb' 24 8 v) ranges
      (fun ht => inAnyRangeSpanB_byte_in_ranges (w := 8) (k := 3) (by omega) (by omega) (hok ht))
  apply memFramePreserved_trans
  · exact writeU8BvCond_preserves_frame ok _ (addr + 4#64) (BitVec.extractLsb' 32 8 v) ranges
      (fun ht => inAnyRangeSpanB_byte_in_ranges (w := 8) (k := 4) (by omega) (by omega) (hok ht))
  apply memFramePreserved_trans
  · exact writeU8BvCond_preserves_frame ok _ (addr + 5#64) (BitVec.extractLsb' 40 8 v) ranges
      (fun ht => inAnyRangeSpanB_byte_in_ranges (w := 8) (k := 5) (by omega) (by omega) (hok ht))
  apply memFramePreserved_trans
  · exact writeU8BvCond_preserves_frame ok _ (addr + 6#64) (BitVec.extractLsb' 48 8 v) ranges
      (fun ht => inAnyRangeSpanB_byte_in_ranges (w := 8) (k := 6) (by omega) (by omega) (hok ht))
  exact writeU8BvCond_preserves_frame ok _ (addr + 7#64) (BitVec.extractLsb' 56 8 v) ranges
    (fun ht => inAnyRangeSpanB_byte_in_ranges (w := 8) (k := 7) (by omega) (by omega) (hok ht))

theorem execVirtioDmaInstr_preserves_frame {cfg : DmaConfig} {st st' : DmaState}
    {ins : VirtioDmaInstr} (h : execVirtioDmaInstr cfg st ins = some st') :
    memFramePreserved st.memSt.mem st'.memSt.mem st.memSt.writable ∧
    st'.memSt.writable = st.memSt.writable := by
  cases ins with
  | loadZx16 dst ea =>
      simp only [execVirtioDmaInstr, Option.some.injEq] at h; subst h
      unfold readMem16Dma
      cases cfg.usedRingBase with
      | none =>
          dsimp only
          rw [setReg64_mem_eq, setReg64_writable_eq]
          exact ⟨memFramePreserved_refl _ _, rfl⟩
      | some u =>
          dsimp only
          split <;> (dsimp only; rw [setReg64_mem_eq, setReg64_writable_eq]; exact ⟨memFramePreserved_refl _ _, rfl⟩)
  | loadZx8 dst ea =>
      simp only [execVirtioDmaInstr, Option.some.injEq] at h; subst h
      unfold readMem8Dma
      dsimp only
      split <;> (dsimp only; rw [setReg64_mem_eq, setReg64_writable_eq]; exact ⟨memFramePreserved_refl _ _, rfl⟩)
  | load32 dst ea =>
      simp only [execVirtioDmaInstr, Option.some.injEq] at h; subst h
      unfold readMem32Dma
      cases cfg.usedRingBase with
      | none =>
          dsimp only [setReg32]
          rw [setReg64_mem_eq, setReg64_writable_eq]
          exact ⟨memFramePreserved_refl _ _, rfl⟩
      | some u =>
          dsimp only
          split <;> (dsimp only [setReg32]; rw [setReg64_mem_eq, setReg64_writable_eq]; exact ⟨memFramePreserved_refl _ _, rfl⟩)
  | store8Imm ea imm =>
      simp only [execVirtioDmaInstr, Option.some.injEq] at h; subst h
      refine ⟨?_, rfl⟩
      apply writeU8BvCond_preserves_frame
      intro hok; simp only [Bool.and_eq_true] at hok; exact hok.1
  | store16 ea src =>
      simp only [execVirtioDmaInstr, Option.some.injEq] at h; subst h
      refine ⟨?_, rfl⟩
      apply writeU16Cond_preserves_frame
      intro hok; simp only [Bool.and_eq_true] at hok; exact hok.1
  | store64 ea src =>
      simp only [execVirtioDmaInstr, Option.some.injEq] at h; subst h
      refine ⟨?_, rfl⟩
      apply writeU64Cond_preserves_frame
      intro hok; simp only [Bool.and_eq_true] at hok; exact hok.1
  | mov32RR dst _ | mov32Imm dst _ | xor32RR dst _ | and32Imm dst _ | inc32R dst =>
      simp only [execVirtioDmaInstr, Option.some.injEq] at h; subst h
      dsimp only [setReg32]
      rw [setReg64_mem_eq, setReg64_writable_eq]
      exact ⟨memFramePreserved_refl _ _, rfl⟩
  | mov64Imm dst _ =>
      simp only [execVirtioDmaInstr, Option.some.injEq] at h; subst h
      dsimp only
      rw [setReg64_mem_eq, setReg64_writable_eq]
      exact ⟨memFramePreserved_refl _ _, rfl⟩
  | cmp32RR _ _ | cmp64RR _ _ | cmp32Imm _ _ | cmp64Imm _ _ | test32RR _ _
  | lfence | sfence | nop =>
      simp only [execVirtioDmaInstr, Option.some.injEq] at h; subst h
      exact ⟨memFramePreserved_refl _ _, rfl⟩
  | jcc _ _ | ret => simp [execVirtioDmaInstr] at h

/-- Universal caller-memory frame preservation theorem: EVERY successful DMA execution leaves
every byte outside `writable` untouched! -/
theorem execVirtioDmaLoop_frame_preserved {cfg : DmaConfig} {fuel : Nat}
    {prog : List DecodedVirtioInstr} {pc : Nat} {retAddr : BitVec 64}
    {st : DmaState} {post : DmaPostState}
    (h : execVirtioDmaLoop cfg fuel prog pc retAddr st = some post) :
    memFramePreserved st.memSt.mem post.abi.mem st.memSt.writable := by
  induction fuel generalizing pc st with
  | zero => simp [execVirtioDmaLoop] at h
  | succ f ih =>
      simp only [execVirtioDmaLoop] at h
      cases hf : findVirtioInstr prog pc with
      | none => rw [hf] at h; cases h
      | some d =>
          rw [hf] at h; dsimp only at h
          cases hins : d.instr with
          | ret =>
              rw [hins] at h; dsimp only at h
              split at h
              · injection h with h'; subst h'; exact memFramePreserved_refl _ _
              · cases h
          | jcc cc tgt =>
              rw [hins] at h; dsimp only at h
              cases hc : evalCond cc st.memSt.flags with
              | none => rw [hc] at h; cases h
              | some b => rw [hc] at h; dsimp only at h; exact ih h
          | loadZx16 _ _ | loadZx8 _ _ | load32 _ _ | store8Imm _ _ | store16 _ _ | store64 _ _
          | mov32RR _ _ | mov32Imm _ _ | mov64Imm _ _ | xor32RR _ _ | and32Imm _ _ | inc32R _
          | cmp32RR _ _ | cmp64RR _ _ | cmp32Imm _ _ | cmp64Imm _ _ | test32RR _ _
          | lfence | sfence | nop =>
              simp only [hins] at h
              cases hstep : execVirtioDmaInstr cfg st _ with
              | none => rw [hstep] at h; cases h
              | some st' =>
                  rw [hstep] at h; dsimp only at h
                  have ⟨hfr, hwr⟩ := execVirtioDmaInstr_preserves_frame hstep
                  have hrest := ih h
                  rw [hwr] at hrest
                  exact memFramePreserved_trans hfr hrest

theorem execVirtioDmaAbi_frame_preserved {cfg : DmaConfig} {bytes : List UInt8}
    {writable : List MemRange} {fuel : Nat} {init : MemAbiInitState} {post : DmaPostState}
    (h : execVirtioDmaAbi cfg bytes writable fuel init = some post) :
    memFramePreserved init.mem0 post.abi.mem writable := by
  unfold execVirtioDmaAbi at h
  cases hd : decodeVirtioDmaProgram bytes with
  | none => simp only [hd] at h; cases h
  | some prog =>
      simp only [hd] at h
      exact execVirtioDmaLoop_frame_preserved h

/-! ### Clean Single-Step Reduction Lemmas (O(1) Proof Term Size for `nanoda_bin`) -/

private theorem step_loadZx16 {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {dst : Reg} {ea : MemAddr}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .loadZx16 dst ea⟩) :
    let p := readMem16Dma cfg st ea
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { p.2 with memSt := setReg64 p.2.memSt dst (BitVec.zeroExtend 64 p.1) } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_loadZx8 {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {dst : Reg} {ea : MemAddr}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .loadZx8 dst ea⟩) :
    let p := readMem8Dma cfg st ea
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { p.2 with memSt := setReg64 p.2.memSt dst (BitVec.zeroExtend 64 p.1) } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_load32 {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {dst : Reg} {ea : MemAddr}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .load32 dst ea⟩) :
    let p := readMem32Dma cfg st ea
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { p.2 with memSt := setReg32 p.2.memSt dst p.1 } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_store8Imm {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {ea : MemAddr} {imm : BitVec 8}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .store8Imm ea imm⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr (writeMem8Dma st ea imm) := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_store16 {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {ea : MemAddr} {src : Reg}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .store16 ea src⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        (writeMem16Dma cfg st ea (getReg16 st.memSt src)) := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_store64 {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {ea : MemAddr} {src : Reg}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .store64 ea src⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        (writeMem64Dma st ea (getReg64 st.memSt src)) := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_mov32RR {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {dst src : Reg}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .mov32RR dst src⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with memSt := setReg32 st.memSt dst (getReg32 st.memSt src) } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_mov32Imm {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {dst : Reg} {imm : BitVec 32}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .mov32Imm dst imm⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with memSt := setReg32 st.memSt dst imm } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_mov64Imm {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {dst : Reg} {imm : BitVec 64}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .mov64Imm dst imm⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with memSt := setReg64 st.memSt dst imm } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_xor32RR {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {dst src : Reg}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .xor32RR dst src⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with memSt := { setReg32 st.memSt dst (getReg32 st.memSt dst ^^^ getReg32 st.memSt src) with
                             flags := logicFlags (getReg32 st.memSt dst ^^^ getReg32 st.memSt src) } } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_and32Imm {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {dst : Reg} {imm : BitVec 32}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .and32Imm dst imm⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with memSt := { setReg32 st.memSt dst (getReg32 st.memSt dst &&& imm) with
                             flags := logicFlags (getReg32 st.memSt dst &&& imm) } } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_inc32R {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {dst : Reg}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .inc32R dst⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with memSt := { setReg32 st.memSt dst (getReg32 st.memSt dst + 1#32) with
                             flags := { addFlags (getReg32 st.memSt dst) 1#32 with
                                        cf := st.memSt.flags.cf } } } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_cmp32RR {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {lhs rhs : Reg}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .cmp32RR lhs rhs⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with memSt := { st.memSt with
                             flags := subFlags (getReg32 st.memSt lhs) (getReg32 st.memSt rhs) } } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_cmp64RR {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {lhs rhs : Reg}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .cmp64RR lhs rhs⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with memSt := { st.memSt with
                             flags := subFlags (getReg64 st.memSt lhs) (getReg64 st.memSt rhs) } } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_cmp32Imm {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {lhs : Reg} {imm : BitVec 32}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .cmp32Imm lhs imm⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with memSt := { st.memSt with flags := subFlags (getReg32 st.memSt lhs) imm } } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_cmp64Imm {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {lhs : Reg} {imm : BitVec 64}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .cmp64Imm lhs imm⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with memSt := { st.memSt with flags := subFlags (getReg64 st.memSt lhs) imm } } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_test32RR {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {lhs rhs : Reg}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .test32RR lhs rhs⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with memSt := { st.memSt with
                             flags := logicFlags (getReg32 st.memSt lhs &&& getReg32 st.memSt rhs) } } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_lfence {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .lfence⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with traceRev := .dmaAcquire :: st.traceRev } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_sfence {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .sfence⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with traceRev := .dmaReleaseBarrier :: st.traceRev } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_nop {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .nop⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr st := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_jcc {cfg : DmaConfig} {fuel pc nextPc targetPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {cc : CondCode} {taken : Bool}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .jcc cc targetPc⟩)
    (hc : evalCond cc st.memSt.flags = some taken) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog (if taken then targetPc else nextPc) retAddr st := by
  simp only [execVirtioDmaLoop, hf, hc]

private theorem step_ret_ok {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .ret⟩)
    (hd : st.memSt.rspDirty = false) (hs : st.memSt.stack = [])
    (ha : st.memSt.stackAlloc = 0) (hfl : st.memSt.fault = false)
    (hrz : st.redZoneClean = true) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      some {
        abi := {
          rax := st.memSt.rax, rbx := st.memSt.rbx, rbp := st.memSt.rbp,
          r12 := st.memSt.r12, r13 := st.memSt.r13,
          r14 := st.memSt.r14, r15 := st.memSt.r15,
          rsp := st.memSt.rsp + 8#64, retPc := retAddr,
          flags := st.memSt.flags, mem := st.memSt.mem
        },
        trace := st.traceRev.reverse,
        dmaReadSeq := st.dmaReadSeq
      } := by
  simp only [execVirtioDmaLoop, hf, hd, hs, ha, hfl, hrz, List.isEmpty_nil,
    beq_self_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte]

private theorem step_ret_fault {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .ret⟩)
    (hfl : st.memSt.fault = true) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st = none := by
  simp only [execVirtioDmaLoop, hf, hfl, Bool.not_true, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

/-! ## 4. Real Standalone PIC x86_64 Machine Binaries & Factored Decode Proofs -/

/-- Kernel 1: `virtio_rx_consume_validate` (**119 bytes** standalone PIC x86_64,
0 `.rodata`, 0 relocs, 0 stack spills, 0 callee-saved clobbers, `lfence` DMA acquire). -/
def virtioRxConsumeValidateBytes : List UInt8 :=
  [ 0x0f, 0xb7, 0x47, 0x02,                   -- 0x00: movzwl 2(%rdi), %eax
    0x44, 0x0f, 0xb7, 0x02,                   -- 0x04: movzwl (%rdx), %r8d
    0x44, 0x39, 0xc0,                         -- 0x08: cmpl   %r8d, %eax
    0x74, 0x4f,                               -- 0x0b: je     0x5c
    0x0f, 0xae, 0xe8,                         -- 0x0d: lfence
    0x45, 0x89, 0xc1,                         -- 0x10: movl   %r8d, %r9d
    0x41, 0x81, 0xe1, 0xff, 0x00, 0x00, 0x00, -- 0x13: andl   $0xff, %r9d
    0x46, 0x8b, 0x54, 0xcf, 0x04,             -- 0x1a: movl   4(%rdi,%r9,8), %r10d
    0x46, 0x8b, 0x5c, 0xcf, 0x08,             -- 0x1f: movl   8(%rdi,%r9,8), %r11d
    0x41, 0x81, 0xfa, 0x00, 0x01, 0x00, 0x00, -- 0x24: cmpl   $0x100, %r10d
    0x73, 0x32,                               -- 0x2b: jae    0x5f
    0x42, 0x0f, 0xb6, 0x04, 0x16,             -- 0x2d: movzbl (%rsi,%r10), %eax
    0x83, 0xf8, 0x01,                         -- 0x32: cmpl   $1, %eax
    0x75, 0x30,                               -- 0x35: jne    0x67
    0x49, 0x39, 0xcb,                         -- 0x37: cmpq   %rcx, %r11
    0x7f, 0x33,                               -- 0x3a: jg     0x6f
    0x42, 0xc6, 0x04, 0x16, 0x00,             -- 0x3c: movb   $0, (%rsi,%r10)
    0x41, 0xff, 0xc0,                         -- 0x41: incl   %r8d
    0x41, 0x81, 0xe0, 0xff, 0xff, 0x00, 0x00, -- 0x44: andl   $0xffff, %r8d
    0x4c, 0x89, 0x02,                         -- 0x4b: movq   %r8, (%rdx)
    0x4c, 0x89, 0x52, 0x08,                   -- 0x4e: movq   %r10, 8(%rdx)
    0x4c, 0x89, 0x5a, 0x10,                   -- 0x52: movq   %r11, 16(%rdx)
    0xb8, 0x01, 0x00, 0x00, 0x00,             -- 0x56: movl   $1, %eax
    0xc3,                                     -- 0x5b: retq
    0x31, 0xc0,                               -- 0x5c: xorl   %eax, %eax
    0xc3,                                     -- 0x5e: retq
    0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, -- 0x5f: movq   $-1, %rax
    0xc3,                                     -- 0x66: retq
    0x48, 0xc7, 0xc0, 0xfe, 0xff, 0xff, 0xff, -- 0x67: movq   $-2, %rax
    0xc3,                                     -- 0x6e: retq
    0x48, 0xc7, 0xc0, 0xfd, 0xff, 0xff, 0xff, -- 0x6f: movq   $-3, %rax
    0xc3 ]                                    -- 0x76: retq

/-- Kernel 2: `virtio_rx_recycle_avail` (**84 bytes** standalone PIC x86_64,
0 `.rodata`, 0 relocs, 0 stack spills, 0 callee-saved clobbers, `sfence` DMA release barrier). -/
def virtioRxRecycleAvailBytes : List UInt8 :=
  [ 0x48, 0x81, 0xf9, 0x00, 0x01, 0x00, 0x00, -- 0x00: cmpq   $0x100, %rcx
    0x73, 0x3b,                               -- 0x07: jae    0x44
    0x0f, 0xb6, 0x04, 0x0e,                   -- 0x09: movzbl (%rsi,%rcx), %eax
    0x85, 0xc0,                               -- 0x0d: testl  %eax, %eax
    0x75, 0x3b,                               -- 0x0f: jne    0x4c
    0xc6, 0x04, 0x0e, 0x01,                   -- 0x11: movb   $1, (%rsi,%rcx)
    0x44, 0x0f, 0xb7, 0x02,                   -- 0x15: movzwl (%rdx), %r8d
    0x45, 0x89, 0xc1,                         -- 0x19: movl   %r8d, %r9d
    0x41, 0x81, 0xe1, 0xff, 0x00, 0x00, 0x00, -- 0x1c: andl   $0xff, %r9d
    0x66, 0x42, 0x89, 0x4c, 0x4f, 0x04,       -- 0x23: movw   %cx, 4(%rdi,%r9,2)
    0x0f, 0xae, 0xf8,                         -- 0x29: sfence
    0x41, 0xff, 0xc0,                         -- 0x2c: incl   %r8d
    0x41, 0x81, 0xe0, 0xff, 0xff, 0x00, 0x00, -- 0x2f: andl   $0xffff, %r8d
    0x66, 0x44, 0x89, 0x47, 0x02,             -- 0x36: movw   %r8w, 2(%rdi)
    0x4c, 0x89, 0x02,                         -- 0x3b: movq   %r8, (%rdx)
    0xb8, 0x01, 0x00, 0x00, 0x00,             -- 0x3e: movl   $1, %eax
    0xc3,                                     -- 0x43: retq
    0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, -- 0x44: movq   $-1, %rax
    0xc3,                                     -- 0x4b: retq
    0x48, 0xc7, 0xc0, 0xfe, 0xff, 0xff, 0xff, -- 0x4c: movq   $-2, %rax
    0xc3 ]                                    -- 0x53: retq

/-- Adversarial Negative Control 1 (**124 bytes**): buggy double-fetch variant of
`virtio_rx_consume_validate` that re-reads `used->ring[slot].len` at `0x52` AFTER validating `len`! -/
def virtioRxConsumeDoubleFetchBuggyBytes : List UInt8 :=
  [ 0x0f, 0xb7, 0x47, 0x02,                   -- 0x00: movzwl 2(%rdi), %eax
    0x44, 0x0f, 0xb7, 0x02,                   -- 0x04: movzwl (%rdx), %r8d
    0x44, 0x39, 0xc0,                         -- 0x08: cmpl   %r8d, %eax
    0x74, 0x54,                               -- 0x0b: je     0x61
    0x0f, 0xae, 0xe8,                         -- 0x0d: lfence
    0x45, 0x89, 0xc1,                         -- 0x10: movl   %r8d, %r9d
    0x41, 0x81, 0xe1, 0xff, 0x00, 0x00, 0x00, -- 0x13: andl   $0xff, %r9d
    0x46, 0x8b, 0x54, 0xcf, 0x04,             -- 0x1a: movl   4(%rdi,%r9,8), %r10d
    0x46, 0x8b, 0x5c, 0xcf, 0x08,             -- 0x1f: movl   8(%rdi,%r9,8), %r11d (FETCH #1)
    0x41, 0x81, 0xfa, 0x00, 0x01, 0x00, 0x00, -- 0x24: cmpl   $0x100, %r10d
    0x73, 0x37,                               -- 0x2b: jae    0x64
    0x42, 0x0f, 0xb6, 0x04, 0x16,             -- 0x2d: movzbl (%rsi,%r10), %eax
    0x83, 0xf8, 0x01,                         -- 0x32: cmpl   $1, %eax
    0x75, 0x35,                               -- 0x35: jne    0x6c
    0x49, 0x39, 0xcb,                         -- 0x37: cmpq   %rcx, %r11
    0x7f, 0x38,                               -- 0x3a: jg     0x74
    0x42, 0xc6, 0x04, 0x16, 0x00,             -- 0x3c: movb   $0, (%rsi,%r10)
    0x41, 0xff, 0xc0,                         -- 0x41: incl   %r8d
    0x41, 0x81, 0xe0, 0xff, 0xff, 0x00, 0x00, -- 0x44: andl   $0xffff, %r8d
    0x4c, 0x89, 0x02,                         -- 0x4b: movq   %r8, (%rdx)
    0x4c, 0x89, 0x52, 0x08,                   -- 0x4e: movq   %r10, 8(%rdx)
    0x46, 0x8b, 0x5c, 0xcf, 0x08,             -- 0x52: movl   8(%rdi,%r9,8), %r11d (BUGGY FETCH #2!)
    0x4c, 0x89, 0x5a, 0x10,                   -- 0x57: movq   %r11, 16(%rdx)
    0xb8, 0x01, 0x00, 0x00, 0x00,             -- 0x5b: movl   $1, %eax
    0xc3,                                     -- 0x60: retq
    0x31, 0xc0,                               -- 0x61: xorl   %eax, %eax
    0xc3,                                     -- 0x63: retq
    0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, -- 0x64: movq   $-1, %rax
    0xc3,                                     -- 0x6b: retq
    0x48, 0xc7, 0xc0, 0xfe, 0xff, 0xff, 0xff, -- 0x6c: movq   $-2, %rax
    0xc3,                                     -- 0x73: retq
    0x48, 0xc7, 0xc0, 0xfd, 0xff, 0xff, 0xff, -- 0x74: movq   $-3, %rax
    0xc3 ]                                    -- 0x7b: retq

/-- Adversarial Negative Control 2 (**84 bytes**): `virtio_rx_recycle_avail` with `sfence`
(`0F AE F8` at `0x29`) tampered to `nop; nop; nop` (`90 90 90`). -/
def virtioRxRecycleNoSfenceBuggyBytes : List UInt8 :=
  [ 0x48, 0x81, 0xf9, 0x00, 0x01, 0x00, 0x00,
    0x73, 0x3b,
    0x0f, 0xb6, 0x04, 0x0e,
    0x85, 0xc0,
    0x75, 0x3b,
    0xc6, 0x04, 0x0e, 0x01,
    0x44, 0x0f, 0xb7, 0x02,
    0x45, 0x89, 0xc1,
    0x41, 0x81, 0xe1, 0xff, 0x00, 0x00, 0x00,
    0x66, 0x42, 0x89, 0x4c, 0x4f, 0x04,
    0x90, 0x90, 0x90,                         -- 0x29: TAMPERED! nop; nop; nop (missing sfence!)
    0x41, 0xff, 0xc0,
    0x41, 0x81, 0xe0, 0xff, 0xff, 0x00, 0x00,
    0x66, 0x44, 0x89, 0x47, 0x02,
    0x4c, 0x89, 0x02,
    0xb8, 0x01, 0x00, 0x00, 0x00,
    0xc3,
    0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff,
    0xc3,
    0x48, 0xc7, 0xc0, 0xfe, 0xff, 0xff, 0xff,
    0xc3 ]

/-- Decoded instruction list for `virtioRxConsumeValidateBytes`. -/
def consumeDecoded : List DecodedVirtioInstr :=
  [ ⟨0x00, 0x04, .loadZx16 .rax { base := some .rdi, index := none, disp := some 2#64 }⟩,
    ⟨0x04, 0x08, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩,
    ⟨0x08, 0x0b, .cmp32RR .rax .r8⟩,
    ⟨0x0b, 0x0d, .jcc .e 0x5c⟩,
    ⟨0x0d, 0x10, .lfence⟩,
    ⟨0x10, 0x13, .mov32RR .r9 .r8⟩,
    ⟨0x13, 0x1a, .and32Imm .r9 0xff#32⟩,
    ⟨0x1a, 0x1f, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩,
    ⟨0x1f, 0x24, .load32 .r11 { base := some .rdi, index := some (.r9, 3), disp := some 8#64 }⟩,
    ⟨0x24, 0x2b, .cmp32Imm .r10 0x100#32⟩,
    ⟨0x2b, 0x2d, .jcc .ae 0x5f⟩,
    ⟨0x2d, 0x32, .loadZx8 .rax { base := some .rsi, index := some (.r10, 0), disp := none }⟩,
    ⟨0x32, 0x35, .cmp32Imm .rax 1#32⟩,
    ⟨0x35, 0x37, .jcc .ne 0x67⟩,
    ⟨0x37, 0x3a, .cmp64RR .r11 .rcx⟩,
    ⟨0x3a, 0x3c, .jcc .g 0x6f⟩,
    ⟨0x3c, 0x41, .store8Imm { base := some .rsi, index := some (.r10, 0), disp := none } 0#8⟩,
    ⟨0x41, 0x44, .inc32R .r8⟩,
    ⟨0x44, 0x4b, .and32Imm .r8 0xffff#32⟩,
    ⟨0x4b, 0x4e, .store64 { base := some .rdx, index := none, disp := none } .r8⟩,
    ⟨0x4e, 0x52, .store64 { base := some .rdx, index := none, disp := some 8#64 } .r10⟩,
    ⟨0x52, 0x56, .store64 { base := some .rdx, index := none, disp := some 16#64 } .r11⟩,
    ⟨0x56, 0x5b, .mov32Imm .rax 1#32⟩,
    ⟨0x5b, 0x5c, .ret⟩,
    ⟨0x5c, 0x5e, .xor32RR .rax .rax⟩,
    ⟨0x5e, 0x5f, .ret⟩,
    ⟨0x5f, 0x66, .mov64Imm .rax (signExt32To64 0xffffffff)⟩,
    ⟨0x66, 0x67, .ret⟩,
    ⟨0x67, 0x6e, .mov64Imm .rax (signExt32To64 0xfffffffe)⟩,
    ⟨0x6e, 0x6f, .ret⟩,
    ⟨0x6f, 0x76, .mov64Imm .rax (signExt32To64 0xfffffffd)⟩,
    ⟨0x76, 0x77, .ret⟩ ]

/-! ### Factored Per-Instruction Decode Theorems for `consume` (`nanoda_bin` 8 MB stack safe!) -/

private theorem dec_c00 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x00 119 (0x0f :: 0xb7 :: 0x47 :: 0x02 :: rest) =
      some (⟨0x00, 0x04, .loadZx16 .rax { base := some .rdi, index := none, disp := some 2#64 }⟩, rest) := rfl
private theorem dec_c04 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x04 119 (0x44 :: 0x0f :: 0xb7 :: 0x02 :: rest) =
      some (⟨0x04, 0x08, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩, rest) := rfl
private theorem dec_c08 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x08 119 (0x44 :: 0x39 :: 0xc0 :: rest) =
      some (⟨0x08, 0x0b, .cmp32RR .rax .r8⟩, rest) := rfl
private theorem dec_c0b (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x0b 119 (0x74 :: 0x4f :: rest) =
      some (⟨0x0b, 0x0d, .jcc .e 0x5c⟩, rest) := rfl
private theorem dec_c0d (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x0d 119 (0x0f :: 0xae :: 0xe8 :: rest) =
      some (⟨0x0d, 0x10, .lfence⟩, rest) := rfl
private theorem dec_c10 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x10 119 (0x45 :: 0x89 :: 0xc1 :: rest) =
      some (⟨0x10, 0x13, .mov32RR .r9 .r8⟩, rest) := rfl
private theorem dec_c13 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x13 119 (0x41 :: 0x81 :: 0xe1 :: 0xff :: 0x00 :: 0x00 :: 0x00 :: rest) =
      some (⟨0x13, 0x1a, .and32Imm .r9 0xff#32⟩, rest) := rfl
private theorem dec_c1a (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x1a 119 (0x46 :: 0x8b :: 0x54 :: 0xcf :: 0x04 :: rest) =
      some (⟨0x1a, 0x1f, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩, rest) := rfl
private theorem dec_c1f (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x1f 119 (0x46 :: 0x8b :: 0x5c :: 0xcf :: 0x08 :: rest) =
      some (⟨0x1f, 0x24, .load32 .r11 { base := some .rdi, index := some (.r9, 3), disp := some 8#64 }⟩, rest) := rfl
private theorem dec_c24 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x24 119 (0x41 :: 0x81 :: 0xfa :: 0x00 :: 0x01 :: 0x00 :: 0x00 :: rest) =
      some (⟨0x24, 0x2b, .cmp32Imm .r10 0x100#32⟩, rest) := rfl
private theorem dec_c2b (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x2b 119 (0x73 :: 0x32 :: rest) =
      some (⟨0x2b, 0x2d, .jcc .ae 0x5f⟩, rest) := rfl
private theorem dec_c2d (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x2d 119 (0x42 :: 0x0f :: 0xb6 :: 0x04 :: 0x16 :: rest) =
      some (⟨0x2d, 0x32, .loadZx8 .rax { base := some .rsi, index := some (.r10, 0), disp := none }⟩, rest) := rfl
private theorem dec_c32 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x32 119 (0x83 :: 0xf8 :: 0x01 :: rest) =
      some (⟨0x32, 0x35, .cmp32Imm .rax 1#32⟩, rest) := rfl
private theorem dec_c35 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x35 119 (0x75 :: 0x30 :: rest) =
      some (⟨0x35, 0x37, .jcc .ne 0x67⟩, rest) := rfl
private theorem dec_c37 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x37 119 (0x49 :: 0x39 :: 0xcb :: rest) =
      some (⟨0x37, 0x3a, .cmp64RR .r11 .rcx⟩, rest) := rfl
private theorem dec_c3a (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x3a 119 (0x7f :: 0x33 :: rest) =
      some (⟨0x3a, 0x3c, .jcc .g 0x6f⟩, rest) := rfl
private theorem dec_c3c (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x3c 119 (0x42 :: 0xc6 :: 0x04 :: 0x16 :: 0x00 :: rest) =
      some (⟨0x3c, 0x41, .store8Imm { base := some .rsi, index := some (.r10, 0), disp := none } 0#8⟩, rest) := rfl
private theorem dec_c41 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x41 119 (0x41 :: 0xff :: 0xc0 :: rest) =
      some (⟨0x41, 0x44, .inc32R .r8⟩, rest) := rfl
private theorem dec_c44 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x44 119 (0x41 :: 0x81 :: 0xe0 :: 0xff :: 0xff :: 0x00 :: 0x00 :: rest) =
      some (⟨0x44, 0x4b, .and32Imm .r8 0xffff#32⟩, rest) := rfl
private theorem dec_c4b (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x4b 119 (0x4c :: 0x89 :: 0x02 :: rest) =
      some (⟨0x4b, 0x4e, .store64 { base := some .rdx, index := none, disp := none } .r8⟩, rest) := rfl
private theorem dec_c4e (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x4e 119 (0x4c :: 0x89 :: 0x52 :: 0x08 :: rest) =
      some (⟨0x4e, 0x52, .store64 { base := some .rdx, index := none, disp := some 8#64 } .r10⟩, rest) := rfl
private theorem dec_c52 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x52 119 (0x4c :: 0x89 :: 0x5a :: 0x10 :: rest) =
      some (⟨0x52, 0x56, .store64 { base := some .rdx, index := none, disp := some 16#64 } .r11⟩, rest) := rfl
private theorem dec_c56 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x56 119 (0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: rest) =
      some (⟨0x56, 0x5b, .mov32Imm .rax 1#32⟩, rest) := rfl
private theorem dec_c5b (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x5b 119 (0xc3 :: rest) = some (⟨0x5b, 0x5c, .ret⟩, rest) := rfl
private theorem dec_c5c (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x5c 119 (0x31 :: 0xc0 :: rest) =
      some (⟨0x5c, 0x5e, .xor32RR .rax .rax⟩, rest) := rfl
private theorem dec_c5e (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x5e 119 (0xc3 :: rest) = some (⟨0x5e, 0x5f, .ret⟩, rest) := rfl
private theorem dec_c5f (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x5f 119 (0x48 :: 0xc7 :: 0xc0 :: 0xff :: 0xff :: 0xff :: 0xff :: rest) =
      some (⟨0x5f, 0x66, .mov64Imm .rax (signExt32To64 0xffffffff)⟩, rest) := rfl
private theorem dec_c66 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x66 119 (0xc3 :: rest) = some (⟨0x66, 0x67, .ret⟩, rest) := rfl
private theorem dec_c67 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x67 119 (0x48 :: 0xc7 :: 0xc0 :: 0xfe :: 0xff :: 0xff :: 0xff :: rest) =
      some (⟨0x67, 0x6e, .mov64Imm .rax (signExt32To64 0xfffffffe)⟩, rest) := rfl
private theorem dec_c6e (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x6e 119 (0xc3 :: rest) = some (⟨0x6e, 0x6f, .ret⟩, rest) := rfl
private theorem dec_c6f (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x6f 119 (0x48 :: 0xc7 :: 0xc0 :: 0xfd :: 0xff :: 0xff :: 0xff :: rest) =
      some (⟨0x6f, 0x76, .mov64Imm .rax (signExt32To64 0xfffffffd)⟩, rest) := rfl
private theorem dec_c76 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x76 119 (0xc3 :: rest) = some (⟨0x76, 0x77, .ret⟩, rest) := rfl

private theorem decodeVirtioDmaLoop_step {f pc totalLen : Nat} {b : UInt8} {bs rest : List UInt8}
    {di : DecodedVirtioInstr} {tail : List DecodedVirtioInstr}
    (h1 : decodeVirtioDmaInstrAt pc totalLen (b :: bs) = some (di, rest))
    (h2 : decodeVirtioDmaLoop f di.nextPc totalLen rest = some tail) :
    decodeVirtioDmaLoop (f + 1) pc totalLen (b :: bs) = some (di :: tail) := by
  simp only [decodeVirtioDmaLoop, h1, h2]

theorem decodeVirtioDmaProgram_consume :
    decodeVirtioDmaProgram virtioRxConsumeValidateBytes = some consumeDecoded := by
  unfold decodeVirtioDmaProgram virtioRxConsumeValidateBytes consumeDecoded
  change decodeVirtioDmaLoop 119 0 119 _ = some _
  apply decodeVirtioDmaLoop_step (dec_c00 _)
  apply decodeVirtioDmaLoop_step (dec_c04 _)
  apply decodeVirtioDmaLoop_step (dec_c08 _)
  apply decodeVirtioDmaLoop_step (dec_c0b _)
  apply decodeVirtioDmaLoop_step (dec_c0d _)
  apply decodeVirtioDmaLoop_step (dec_c10 _)
  apply decodeVirtioDmaLoop_step (dec_c13 _)
  apply decodeVirtioDmaLoop_step (dec_c1a _)
  apply decodeVirtioDmaLoop_step (dec_c1f _)
  apply decodeVirtioDmaLoop_step (dec_c24 _)
  apply decodeVirtioDmaLoop_step (dec_c2b _)
  apply decodeVirtioDmaLoop_step (dec_c2d _)
  apply decodeVirtioDmaLoop_step (dec_c32 _)
  apply decodeVirtioDmaLoop_step (dec_c35 _)
  apply decodeVirtioDmaLoop_step (dec_c37 _)
  apply decodeVirtioDmaLoop_step (dec_c3a _)
  apply decodeVirtioDmaLoop_step (dec_c3c _)
  apply decodeVirtioDmaLoop_step (dec_c41 _)
  apply decodeVirtioDmaLoop_step (dec_c44 _)
  apply decodeVirtioDmaLoop_step (dec_c4b _)
  apply decodeVirtioDmaLoop_step (dec_c4e _)
  apply decodeVirtioDmaLoop_step (dec_c52 _)
  apply decodeVirtioDmaLoop_step (dec_c56 _)
  apply decodeVirtioDmaLoop_step (dec_c5b _)
  apply decodeVirtioDmaLoop_step (dec_c5c _)
  apply decodeVirtioDmaLoop_step (dec_c5e _)
  apply decodeVirtioDmaLoop_step (dec_c5f _)
  apply decodeVirtioDmaLoop_step (dec_c66 _)
  apply decodeVirtioDmaLoop_step (dec_c67 _)
  apply decodeVirtioDmaLoop_step (dec_c6e _)
  apply decodeVirtioDmaLoop_step (dec_c6f _)
  apply decodeVirtioDmaLoop_step (dec_c76 _)
  rfl

/-- Decoded instruction list for `virtioRxRecycleAvailBytes`. -/
def recycleDecoded : List DecodedVirtioInstr :=
  [ ⟨0x00, 0x07, .cmp64Imm .rcx (signExt32To64 0x100)⟩,
    ⟨0x07, 0x09, .jcc .ae 0x44⟩,
    ⟨0x09, 0x0d, .loadZx8 .rax { base := some .rsi, index := some (.rcx, 0), disp := none }⟩,
    ⟨0x0d, 0x0f, .test32RR .rax .rax⟩,
    ⟨0x0f, 0x11, .jcc .ne 0x4c⟩,
    ⟨0x11, 0x15, .store8Imm { base := some .rsi, index := some (.rcx, 0), disp := none } 1#8⟩,
    ⟨0x15, 0x19, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩,
    ⟨0x19, 0x1c, .mov32RR .r9 .r8⟩,
    ⟨0x1c, 0x23, .and32Imm .r9 0xff#32⟩,
    ⟨0x23, 0x29, .store16 { base := some .rdi, index := some (.r9, 1), disp := some 4#64 } .rcx⟩,
    ⟨0x29, 0x2c, .sfence⟩,
    ⟨0x2c, 0x2f, .inc32R .r8⟩,
    ⟨0x2f, 0x36, .and32Imm .r8 0xffff#32⟩,
    ⟨0x36, 0x3b, .store16 { base := some .rdi, index := none, disp := some 2#64 } .r8⟩,
    ⟨0x3b, 0x3e, .store64 { base := some .rdx, index := none, disp := none } .r8⟩,
    ⟨0x3e, 0x43, .mov32Imm .rax 1#32⟩,
    ⟨0x43, 0x44, .ret⟩,
    ⟨0x44, 0x4b, .mov64Imm .rax (signExt32To64 0xffffffff)⟩,
    ⟨0x4b, 0x4c, .ret⟩,
    ⟨0x4c, 0x53, .mov64Imm .rax (signExt32To64 0xfffffffe)⟩,
    ⟨0x53, 0x54, .ret⟩ ]

/-! ### Factored Per-Instruction Decode Theorems for `recycle` -/

private theorem dec_r00 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x00 84 (0x48 :: 0x81 :: 0xf9 :: 0x00 :: 0x01 :: 0x00 :: 0x00 :: rest) =
      some (⟨0x00, 0x07, .cmp64Imm .rcx (signExt32To64 0x100)⟩, rest) := rfl
private theorem dec_r07 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x07 84 (0x73 :: 0x3b :: rest) =
      some (⟨0x07, 0x09, .jcc .ae 0x44⟩, rest) := rfl
private theorem dec_r09 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x09 84 (0x0f :: 0xb6 :: 0x04 :: 0x0e :: rest) =
      some (⟨0x09, 0x0d, .loadZx8 .rax { base := some .rsi, index := some (.rcx, 0), disp := none }⟩, rest) := rfl
private theorem dec_r0d (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x0d 84 (0x85 :: 0xc0 :: rest) =
      some (⟨0x0d, 0x0f, .test32RR .rax .rax⟩, rest) := rfl
private theorem dec_r0f (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x0f 84 (0x75 :: 0x3b :: rest) =
      some (⟨0x0f, 0x11, .jcc .ne 0x4c⟩, rest) := rfl
private theorem dec_r11 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x11 84 (0xc6 :: 0x04 :: 0x0e :: 0x01 :: rest) =
      some (⟨0x11, 0x15, .store8Imm { base := some .rsi, index := some (.rcx, 0), disp := none } 1#8⟩, rest) := rfl
private theorem dec_r15 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x15 84 (0x44 :: 0x0f :: 0xb7 :: 0x02 :: rest) =
      some (⟨0x15, 0x19, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩, rest) := rfl
private theorem dec_r19 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x19 84 (0x45 :: 0x89 :: 0xc1 :: rest) =
      some (⟨0x19, 0x1c, .mov32RR .r9 .r8⟩, rest) := rfl
private theorem dec_r1c (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x1c 84 (0x41 :: 0x81 :: 0xe1 :: 0xff :: 0x00 :: 0x00 :: 0x00 :: rest) =
      some (⟨0x1c, 0x23, .and32Imm .r9 0xff#32⟩, rest) := rfl
private theorem dec_r23 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x23 84 (0x66 :: 0x42 :: 0x89 :: 0x4c :: 0x4f :: 0x04 :: rest) =
      some (⟨0x23, 0x29, .store16 { base := some .rdi, index := some (.r9, 1), disp := some 4#64 } .rcx⟩, rest) := rfl
private theorem dec_r29 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x29 84 (0x0f :: 0xae :: 0xf8 :: rest) =
      some (⟨0x29, 0x2c, .sfence⟩, rest) := rfl
private theorem dec_r2c (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x2c 84 (0x41 :: 0xff :: 0xc0 :: rest) =
      some (⟨0x2c, 0x2f, .inc32R .r8⟩, rest) := rfl
private theorem dec_r2f (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x2f 84 (0x41 :: 0x81 :: 0xe0 :: 0xff :: 0xff :: 0x00 :: 0x00 :: rest) =
      some (⟨0x2f, 0x36, .and32Imm .r8 0xffff#32⟩, rest) := rfl
private theorem dec_r36 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x36 84 (0x66 :: 0x44 :: 0x89 :: 0x47 :: 0x02 :: rest) =
      some (⟨0x36, 0x3b, .store16 { base := some .rdi, index := none, disp := some 2#64 } .r8⟩, rest) := rfl
private theorem dec_r3b (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x3b 84 (0x4c :: 0x89 :: 0x02 :: rest) =
      some (⟨0x3b, 0x3e, .store64 { base := some .rdx, index := none, disp := none } .r8⟩, rest) := rfl
private theorem dec_r3e (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x3e 84 (0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: rest) =
      some (⟨0x3e, 0x43, .mov32Imm .rax 1#32⟩, rest) := rfl
private theorem dec_r43 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x43 84 (0xc3 :: rest) = some (⟨0x43, 0x44, .ret⟩, rest) := rfl
private theorem dec_r44 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x44 84 (0x48 :: 0xc7 :: 0xc0 :: 0xff :: 0xff :: 0xff :: 0xff :: rest) =
      some (⟨0x44, 0x4b, .mov64Imm .rax (signExt32To64 0xffffffff)⟩, rest) := rfl
private theorem dec_r4b (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x4b 84 (0xc3 :: rest) = some (⟨0x4b, 0x4c, .ret⟩, rest) := rfl
private theorem dec_r4c (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x4c 84 (0x48 :: 0xc7 :: 0xc0 :: 0xfe :: 0xff :: 0xff :: 0xff :: rest) =
      some (⟨0x4c, 0x53, .mov64Imm .rax (signExt32To64 0xfffffffe)⟩, rest) := rfl
private theorem dec_r53 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x53 84 (0xc3 :: rest) = some (⟨0x53, 0x54, .ret⟩, rest) := rfl

theorem decodeVirtioDmaProgram_recycle :
    decodeVirtioDmaProgram virtioRxRecycleAvailBytes = some recycleDecoded := by
  unfold decodeVirtioDmaProgram virtioRxRecycleAvailBytes recycleDecoded
  change decodeVirtioDmaLoop 84 0 84 _ = some _
  apply decodeVirtioDmaLoop_step (dec_r00 _)
  apply decodeVirtioDmaLoop_step (dec_r07 _)
  apply decodeVirtioDmaLoop_step (dec_r09 _)
  apply decodeVirtioDmaLoop_step (dec_r0d _)
  apply decodeVirtioDmaLoop_step (dec_r0f _)
  apply decodeVirtioDmaLoop_step (dec_r11 _)
  apply decodeVirtioDmaLoop_step (dec_r15 _)
  apply decodeVirtioDmaLoop_step (dec_r19 _)
  apply decodeVirtioDmaLoop_step (dec_r1c _)
  apply decodeVirtioDmaLoop_step (dec_r23 _)
  apply decodeVirtioDmaLoop_step (dec_r29 _)
  apply decodeVirtioDmaLoop_step (dec_r2c _)
  apply decodeVirtioDmaLoop_step (dec_r2f _)
  apply decodeVirtioDmaLoop_step (dec_r36 _)
  apply decodeVirtioDmaLoop_step (dec_r3b _)
  apply decodeVirtioDmaLoop_step (dec_r3e _)
  apply decodeVirtioDmaLoop_step (dec_r43 _)
  apply decodeVirtioDmaLoop_step (dec_r44 _)
  apply decodeVirtioDmaLoop_step (dec_r4b _)
  apply decodeVirtioDmaLoop_step (dec_r4c _)
  apply decodeVirtioDmaLoop_step (dec_r53 _)
  rfl

/-! ## 5. Reusable Range, Address & BitVec Arithmetic Lemmas -/

private theorem inRangeSpanB_add_of_bounds (base : BitVec 64) (off w len : Nat)
    (hlen : len < 2 ^ 64) (hsum : off + w ≤ len) :
    inRangeSpanB (base + BitVec.ofNat 64 off) w (base, BitVec.ofNat 64 len) = true := by
  simp only [inRangeSpanB, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq]
  have hre : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by bv_omega
  rw [hre]
  have hw : (BitVec.ofNat 64 w).toNat = w := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hl : (BitVec.ofNat 64 len).toNat = len := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlen
  have ho : (BitVec.ofNat 64 off).toNat = off := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rw [hw, hl]; omega
  · have hle : BitVec.ofNat 64 w ≤ BitVec.ofNat 64 len := by
      show (BitVec.ofNat 64 w).toNat ≤ (BitVec.ofNat 64 len).toNat
      rw [hw, hl]; omega
    rw [BitVec.toNat_sub_of_le hle, hw, hl, ho]; omega

private theorem not_inRangeSpanB_of_disjoint (r1 r2 : MemRange) (addr : BitVec 64) (w : Nat)
    (hwPos : 0 < w) (hwLt : w < 2 ^ 64)
    (h1 : noWrapB r1 = true) (h2 : noWrapB r2 = true)
    (hdisj : rangesDisjointB r1 r2 = true)
    (hin : inRangeSpanB addr w r1 = true) :
    inRangeSpanB addr w r2 = false := by
  cases h : inRangeSpanB addr w r2
  · rfl
  · exfalso
    have hwNat : (BitVec.ofNat 64 w).toNat = w := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hwLt
    have hin1 : inRange addr r1 := by
      simp only [inRangeSpanB, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq] at hin
      simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq]
      rw [BitVec.toNat_sub_of_le hin.1, hwNat] at hin
      omega
    have hin2 : inRange addr r2 := by
      simp only [inRangeSpanB, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq] at h
      simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq]
      rw [BitVec.toNat_sub_of_le h.1, hwNat] at h
      omega
    exact rangesDisjointB_sound r1 r2 addr h1 h2 hdisj hin1 hin2

private theorem rangesDisjointB_symm (r1 r2 : MemRange)
    (h : rangesDisjointB r1 r2 = true) : rangesDisjointB r2 r1 = true := by
  simp only [rangesDisjointB, Bool.or_eq_true] at h ⊢
  rcases h with ((h1 | h2) | h3) | h4
  · exact Or.inl (Or.inl (Or.inr h1))
  · exact Or.inl (Or.inl (Or.inl h2))
  · exact Or.inr h3
  · exact Or.inl (Or.inr h4)

/-! ### Memory Read-After-Write & Non-Aliasing Lemmas -/

private theorem writeU8_eq (m : Mem) (a : BitVec 64) (v : UInt8) :
    writeU8 m a v a = v := by
  simp [writeU8]

private theorem writeU8_ne (m : Mem) (a b : BitVec 64) (v : UInt8) (hne : b ≠ a) :
    writeU8 m a v b = m b := by
  have hb : (b == a) = false := beq_false_of_ne hne
  simp [writeU8, hb]

private theorem writeU8Bv_eq (m : Mem) (a : BitVec 64) (v : BitVec 8) :
    writeU8Bv m a v a = UInt8.ofBitVec v := writeU8_eq m a _

private theorem writeU8Bv_ne (m : Mem) (a b : BitVec 64) (v : BitVec 8) (hne : b ≠ a) :
    writeU8Bv m a v b = m b := writeU8_ne m a b _ hne

private theorem writeU16_at_ne (m : Mem) (a b : BitVec 64) (v : BitVec 16)
    (h0 : b ≠ a) (h1 : b ≠ a + 1#64) :
    writeU16 m a v b = m b := by
  unfold writeU16
  rw [writeU8Bv_ne _ _ _ _ h1, writeU8Bv_ne _ _ _ _ h0]

private theorem writeU64_at_ne (m : Mem) (a b : BitVec 64) (v : BitVec 64)
    (h : ∀ k : Nat, k < 8 → b ≠ a + BitVec.ofNat 64 k) :
    writeU64 m a v b = m b := by
  unfold writeU64
  have h0 : b ≠ a := by simpa using h 0 (by omega)
  rw [writeU8Bv_ne _ _ _ _ (h 7 (by omega)),
      writeU8Bv_ne _ _ _ _ (h 6 (by omega)),
      writeU8Bv_ne _ _ _ _ (h 5 (by omega)),
      writeU8Bv_ne _ _ _ _ (h 4 (by omega)),
      writeU8Bv_ne _ _ _ _ (h 3 (by omega)),
      writeU8Bv_ne _ _ _ _ (h 2 (by omega)),
      writeU8Bv_ne _ _ _ _ (h 1 (by omega)),
      writeU8Bv_ne _ _ _ _ h0]

private theorem getLsbD_bv_shl {w : Nat} (x k : BitVec w) (i : Nat) :
    (x <<< k).getLsbD i = (decide (i < w) && decide (k.toNat ≤ i) && x.getLsbD (i - k.toNat)) := by
  change (x <<< k.toNat).getLsbD i = _
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h1 : i < w <;> by_cases h2 : k.toNat ≤ i <;> simp [h1, h2]

private theorem readU16_writeU16_self (m : Mem) (a : BitVec 64) (v : BitVec 16) :
    readU16 (writeU16 m a v) a = v := by
  unfold readU16 writeU16
  have hne01 : a ≠ a + 1#64 := by bv_omega
  rw [writeU8Bv_ne _ (a + 1#64) a _ hne01, writeU8Bv_eq, writeU8Bv_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, getLsbD_bv_shl, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have h8 : (8#16 : BitVec 16).toNat = 8 := rfl
  rw [h8]
  by_cases c0 : i < 8
  · simp [c0, show ¬ (8 ≤ i) by omega]
  · simp [c0, show 8 ≤ i by omega, show i - 8 < 8 by omega, show i - 8 < 16 by omega,
      show 8 + (i - 8) = i by omega]

private theorem readU64_writeU64_self (m : Mem) (a : BitVec 64) (v : BitVec 64) :
    readU64 (writeU64 m a v) a = v := by
  have hb (k : Nat) (hk : k < 8) :
      (writeU64 m a v (a + BitVec.ofNat 64 k)).toBitVec = BitVec.extractLsb' (8 * k) 8 v := by
    unfold writeU64
    have hne (i j : Nat) (hi : i < 8) (hj : j < 8) (hij : i ≠ j) :
        a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
      intro heq
      have : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
      have := congrArg BitVec.toNat this
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact hij this
    have hne0 (j : Nat) (hj : j < 8) (h0 : 0 ≠ j) : a ≠ a + BitVec.ofNat 64 j := by
      have h := hne 0 j (by omega) hj h0
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      exact h
    match k, hk with
    | 0, _ =>
        simp only [BitVec.add_zero]
        rw [writeU8Bv_ne _ _ _ _ (hne0 7 (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne0 6 (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne0 5 (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne0 4 (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne0 3 (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne0 2 (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne0 1 (by omega) (by omega)),
            writeU8Bv_eq, UInt8.toBitVec_ofBitVec]
    | 1, _ =>
        rw [writeU8Bv_ne _ _ _ _ (hne 1 7 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 1 6 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 1 5 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 1 4 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 1 3 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 1 2 (by omega) (by omega) (by omega)),
            writeU8Bv_eq, UInt8.toBitVec_ofBitVec]
    | 2, _ =>
        rw [writeU8Bv_ne _ _ _ _ (hne 2 7 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 2 6 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 2 5 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 2 4 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 2 3 (by omega) (by omega) (by omega)),
            writeU8Bv_eq, UInt8.toBitVec_ofBitVec]
    | 3, _ =>
        rw [writeU8Bv_ne _ _ _ _ (hne 3 7 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 3 6 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 3 5 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 3 4 (by omega) (by omega) (by omega)),
            writeU8Bv_eq, UInt8.toBitVec_ofBitVec]
    | 4, _ =>
        rw [writeU8Bv_ne _ _ _ _ (hne 4 7 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 4 6 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 4 5 (by omega) (by omega) (by omega)),
            writeU8Bv_eq, UInt8.toBitVec_ofBitVec]
    | 5, _ =>
        rw [writeU8Bv_ne _ _ _ _ (hne 5 7 (by omega) (by omega) (by omega)),
            writeU8Bv_ne _ _ _ _ (hne 5 6 (by omega) (by omega) (by omega)),
            writeU8Bv_eq, UInt8.toBitVec_ofBitVec]
    | 6, _ =>
        rw [writeU8Bv_ne _ _ _ _ (hne 6 7 (by omega) (by omega) (by omega)),
            writeU8Bv_eq, UInt8.toBitVec_ofBitVec]
    | 7, _ =>
        rw [writeU8Bv_eq, UInt8.toBitVec_ofBitVec]
  unfold readU64
  have h0 : (writeU64 m a v a).toBitVec = BitVec.extractLsb' 0 8 v := by
    have h := hb 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, getLsbD_bv_shl, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
  have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
  have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
  have h40 : (40#64 : BitVec 64).toNat = 40 := rfl
  have h48 : (48#64 : BitVec 64).toNat = 48 := rfl
  have h56 : (56#64 : BitVec 64).toNat = 56 := rfl
  rw [h8, h16, h24, h32, h40, h48, h56]
  by_cases c0 : i < 8
  · simp [c0, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega,
      show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega,
      show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
      show ¬ (56 ≤ i) by omega]
  · by_cases c1 : i < 16
    · simp [c0, show 8 ≤ i by omega, show i - 8 < 8 by omega, show i - 8 < 64 by omega,
        show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
        show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega,
        show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega,
        show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega,
          show 16 ≤ i by omega, show i - 16 < 8 by omega, show i - 16 < 64 by omega,
          show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega,
          show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
          show ¬ (56 ≤ i) by omega, show 16 + (i - 16) = i by omega]
      · by_cases c3 : i < 32
        · simp [c0, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega,
            show 16 ≤ i by omega, show ¬ (i - 16 < 8) by omega,
            show 24 ≤ i by omega, show i - 24 < 8 by omega, show i - 24 < 64 by omega,
            show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega,
            show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega,
            show 24 + (i - 24) = i by omega]
        · by_cases c4 : i < 40
          · simp [c0, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega,
              show 16 ≤ i by omega, show ¬ (i - 16 < 8) by omega,
              show 24 ≤ i by omega, show ¬ (i - 24 < 8) by omega,
              show 32 ≤ i by omega, show i - 32 < 8 by omega, show i - 32 < 64 by omega,
              show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
              show ¬ (56 ≤ i) by omega, show 32 + (i - 32) = i by omega]
          · by_cases c5 : i < 48
            · simp [c0, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega,
                show 16 ≤ i by omega, show ¬ (i - 16 < 8) by omega,
                show 24 ≤ i by omega, show ¬ (i - 24 < 8) by omega,
                show 32 ≤ i by omega, show ¬ (i - 32 < 8) by omega,
                show 40 ≤ i by omega, show i - 40 < 8 by omega, show i - 40 < 64 by omega,
                show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega,
                show 40 + (i - 40) = i by omega]
            · by_cases c6 : i < 56
              · simp [c0, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega,
                  show 16 ≤ i by omega, show ¬ (i - 16 < 8) by omega,
                  show 24 ≤ i by omega, show ¬ (i - 24 < 8) by omega,
                  show 32 ≤ i by omega, show ¬ (i - 32 < 8) by omega,
                  show 40 ≤ i by omega, show ¬ (i - 40 < 8) by omega,
                  show 48 ≤ i by omega, show i - 48 < 8 by omega, show i - 48 < 64 by omega,
                  show ¬ (56 ≤ i) by omega, show 48 + (i - 48) = i by omega]
              · simp [c0, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega,
                  show 16 ≤ i by omega, show ¬ (i - 16 < 8) by omega,
                  show 24 ≤ i by omega, show ¬ (i - 24 < 8) by omega,
                  show 32 ≤ i by omega, show ¬ (i - 32 < 8) by omega,
                  show 40 ≤ i by omega, show ¬ (i - 40 < 8) by omega,
                  show 48 ≤ i by omega, show ¬ (i - 48 < 8) by omega,
                  show 56 ≤ i by omega, show i - 56 < 8 by omega, show i - 56 < 64 by omega,
                  show 56 + (i - 56) = i by omega]

private theorem readU64_writeU64_disjoint (m : Mem) (a b v : BitVec 64)
    (h : ∀ j k : Nat, j < 8 → k < 8 → b + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k) :
    readU64 (writeU64 m a v) b = readU64 m b := by
  unfold readU64
  have hne0 (k : Nat) (hk : k < 8) : b ≠ a + BitVec.ofNat 64 k := by
    simpa using h 0 k (by omega) hk
  rw [writeU64_at_ne m a b v hne0,
      writeU64_at_ne m a (b + 1#64) v (h 1 · (by omega)),
      writeU64_at_ne m a (b + 2#64) v (h 2 · (by omega)),
      writeU64_at_ne m a (b + 3#64) v (h 3 · (by omega)),
      writeU64_at_ne m a (b + 4#64) v (h 4 · (by omega)),
      writeU64_at_ne m a (b + 5#64) v (h 5 · (by omega)),
      writeU64_at_ne m a (b + 6#64) v (h 6 · (by omega)),
      writeU64_at_ne m a (b + 7#64) v (h 7 · (by omega))]

private theorem readU16_writeU16_disjoint (m : Mem) (a b : BitVec 64) (v : BitVec 16)
    (h : ∀ j k : Nat, j < 2 → k < 2 → b + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k) :
    readU16 (writeU16 m a v) b = readU16 m b := by
  unfold readU16
  have h00 : b ≠ a := by simpa using h 0 0 (by omega) (by omega)
  have h01 : b ≠ a + 1#64 := by simpa using h 0 1 (by omega) (by omega)
  have h10 : b + 1#64 ≠ a := by simpa using h 1 0 (by omega) (by omega)
  have h11 : b + 1#64 ≠ a + 1#64 := h 1 1 (by omega) (by omega)
  rw [writeU16_at_ne m a b v h00 h01, writeU16_at_ne m a (b + 1#64) v h10 h11]

private theorem readU16_writeU64_disjoint (m : Mem) (a b : BitVec 64) (v : BitVec 64)
    (h : ∀ j k : Nat, j < 2 → k < 8 → b + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k) :
    readU16 (writeU64 m a v) b = readU16 m b := by
  unfold readU16
  have h0 (k : Nat) (hk : k < 8) : b ≠ a + BitVec.ofNat 64 k := by
    simpa using h 0 k (by omega) hk
  rw [writeU64_at_ne m a b v h0,
      writeU64_at_ne m a (b + 1#64) v (h 1 · (by omega))]

private theorem bytes_ne_of_disjoint_ranges {r1 r2 : MemRange} {a b : BitVec 64}
    (h1 : noWrapB r1 = true) (h2 : noWrapB r2 = true)
    (hd : rangesDisjointB r1 r2 = true)
    (ha : inRange a r1) (hb : inRange b r2) : a ≠ b := by
  intro heq; subst heq
  exact rangesDisjointB_sound r1 r2 a h1 h2 hd ha hb

private theorem inRange_of_add_lt (base : BitVec 64) (off len : Nat)
    (hlen : len < 2 ^ 64) (hlt : off < len) :
    inRange (base + BitVec.ofNat 64 off) (base, BitVec.ofNat 64 len) := by
  simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq]
  have hre : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by bv_omega
  rw [hre, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlen]
  exact hlt

/-! ### BitVec Condition-Flag & 16-Bit Wraparound Lemmas -/

private theorem evalCond_e_subFlags32 (a b : BitVec 32) :
    evalCond .e (subFlags a b) = some (a == b) := by
  simp only [evalCond, subFlags, Option.some.injEq]
  by_cases h : a = b
  · subst h; simp
  · have hsub : a - b ≠ 0#32 := fun heq => h (by bv_omega)
    simp [beq_false_of_ne h, beq_false_of_ne hsub]

private theorem evalCond_ne_subFlags32 (a b : BitVec 32) :
    evalCond .ne (subFlags a b) = some (a != b) := by
  simp only [evalCond, subFlags, Option.some.injEq]
  by_cases h : a = b
  · subst h; simp
  · have hsub : a - b ≠ 0#32 := fun heq => h (by bv_omega)
    simp [beq_false_of_ne h, beq_false_of_ne hsub, bne]

private theorem evalCond_ae_subFlags32 (a b : BitVec 32) :
    evalCond .ae (subFlags a b) = some (decide (b.toNat ≤ a.toNat)) := by
  simp only [evalCond, subFlags, Option.some.injEq, BitVec.ult]
  by_cases h : a.toNat < b.toNat
  · simp [h, show ¬ (b.toNat ≤ a.toNat) by omega]
  · simp [h, show b.toNat ≤ a.toNat by omega]

private theorem evalCond_ae_subFlags64 (a b : BitVec 64) :
    evalCond .ae (subFlags a b) = some (decide (b.toNat ≤ a.toNat)) := by
  simp only [evalCond, subFlags, Option.some.injEq, BitVec.ult]
  by_cases h : a.toNat < b.toNat
  · simp [h, show ¬ (b.toNat ≤ a.toNat) by omega]
  · simp [h, show b.toNat ≤ a.toNat by omega]

private theorem evalCond_ne_logicFlags32_self (a : BitVec 32) :
    evalCond .ne (logicFlags (a &&& a)) = some (a != 0#32) := by
  simp only [evalCond, logicFlags, BitVec.and_self, bne]

private theorem evalCond_g_subFlags64 (a b : BitVec 64) :
    evalCond .g (subFlags a b) = some (decide (b.toInt < a.toInt)) := by
  simp only [evalCond, subFlags, Option.some.injEq]
  have ha : a.toInt < 2 ^ 63 ∧ -(2 ^ 63) ≤ a.toInt := ⟨BitVec.toInt_lt, BitVec.le_toInt a⟩
  have hb : b.toInt < 2 ^ 63 ∧ -(2 ^ 63) ≤ b.toInt := ⟨BitVec.toInt_lt, BitVec.le_toInt b⟩
  have hmsb (x : BitVec 64) : x.msb = decide (x.toInt < 0) := by
    rw [BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond]
    have hx := x.isLt
    split <;> simp <;> omega
  have hz : (a - b == 0#64) = decide (a.toInt = b.toInt) := by
    by_cases heq : a = b
    · subst heq; simp
    · have hne : a.toInt ≠ b.toInt := fun hi => heq (BitVec.eq_of_toInt_eq hi)
      have hsub : a - b ≠ 0#64 := fun hs => heq (by bv_omega)
      simp [beq_false_of_ne hsub, hne]
  have hsubInt : (a - b).toInt =
      if a.toInt - b.toInt < -(2 ^ 63) then a.toInt - b.toInt + 2 ^ 64
      else if a.toInt - b.toInt < 2 ^ 63 then a.toInt - b.toInt
      else a.toInt - b.toInt - 2 ^ 64 := by
    rw [BitVec.toInt_sub, Int.bmod_def]
    split
    · omega
    · split <;> omega
  rw [hz, hmsb (a - b), hmsb a, hmsb b, hsubInt]
  by_cases c1 : a.toInt - b.toInt < -(2 ^ 63)
  · simp only [c1, ↓reduceIte]
    have hgt : ¬ (b.toInt < a.toInt) := by omega
    have heq : ¬ (a.toInt = b.toInt) := by omega
    have ha0 : a.toInt < 0 := by omega
    have hb0 : ¬ (b.toInt < 0) := by omega
    simp [hgt, heq, ha0, hb0]
  · simp only [c1, ↓reduceIte]
    by_cases c2 : a.toInt - b.toInt < 2 ^ 63
    · simp only [c2, ↓reduceIte]
      by_cases hlt : b.toInt < a.toInt <;> by_cases heq : a.toInt = b.toInt <;>
        by_cases ha0 : a.toInt < 0 <;> by_cases hb0 : b.toInt < 0 <;>
        by_cases hs0 : a.toInt - b.toInt < 0 <;> simp [hlt, heq, ha0, hb0, hs0] <;> omega
    · simp only [c2, ↓reduceIte]
      have hgt : b.toInt < a.toInt := by omega
      have heq : ¬ (a.toInt = b.toInt) := by omega
      have ha0 : ¬ (a.toInt < 0) := by omega
      have hb0 : b.toInt < 0 := by omega
      simp [hgt, heq, ha0, hb0]

private theorem bv32_and_ff_toNat (x : BitVec 16) :
    (BitVec.zeroExtend 32 x &&& 0xff#32).toNat = x.toNat % 256 := by
  have hx : x.toNat < 65536 := x.isLt
  have hff : (0xff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 8 - 1) := rfl
  rw [hff, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 2 ^ 8 - 1 < 2 ^ 32)]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8

private theorem bv32_inc_and_ffff_toNat (x : BitVec 16) :
    ((BitVec.zeroExtend 32 x + 1#32) &&& 0xffff#32).toNat = (x.toNat + 1) % 65536 := by
  have hx : x.toNat < 65536 := x.isLt
  have hffff : (0xffff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 16 - 1) := rfl
  rw [hffff, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : x.toNat + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 2 ^ 16 - 1 < 2 ^ 32)]
  exact Nat.and_two_pow_sub_one_eq_mod (x.toNat + 1) 16

private theorem bv64_zext_u32_shl3 (slot : Nat) (hslot : slot < 256) :
    (BitVec.ofNat 64 slot <<< 3#64) = BitVec.ofNat 64 (8 * slot) := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 slot <<< (3#64 : BitVec 64).toNat).toNat = _
  rw [show (3#64 : BitVec 64).toNat = 3 from rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : slot < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : slot * 2 ^ 3 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * slot < 2 ^ 64)]
  omega

private theorem bv64_zext_u32_shl1 (slot : Nat) (hslot : slot < 256) :
    (BitVec.ofNat 64 slot <<< 1#64) = BitVec.ofNat 64 (2 * slot) := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 slot <<< (1#64 : BitVec 64).toNat).toNat = _
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : slot < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : slot * 2 ^ 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * slot < 2 ^ 64)]
  omega

private theorem signExt32To64_neg1 : signExt32To64 0xffffffff = (-1 : BitVec 64) := by decide
private theorem signExt32To64_neg2 : signExt32To64 0xfffffffe = (-2 : BitVec 64) := by decide
private theorem signExt32To64_neg3 : signExt32To64 0xfffffffd = (-3 : BitVec 64) := by decide
private theorem signExt32To64_256  : signExt32To64 0x100 = 256#64 := by decide

private theorem extract32_zext64_8 (b : BitVec 8) :
    BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  apply BitVec.eq_of_toNat_eq; have hb := b.isLt
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]

private theorem extract32_zext64_16 (x : BitVec 16) :
    BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 x) = BitVec.zeroExtend 32 x := by
  apply BitVec.eq_of_toNat_eq; have hx := x.isLt
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]

private theorem extract32_zext64_32 (x : BitVec 32) :
    BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; have hx := x.isLt
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]

/-! ## 6. Flagship Pure-Kernel Theorems -/

/-! ### 6.1 Kernel 1: `virtio_rx_consume_validate_sound` -/

/-- Memory-layout & single-core poll-mode precondition for `virtio_rx_consume_validate`. -/
def virtioConsumePrecond (init : MemAbiInitState) (pollHyp : SingleCorePollModeHyp) : Prop :=
  let usedR  : MemRange := (init.rdi, USED_RING_BYTES)
  let ownerR : MemRange := (init.rsi, OWNER_TABLE_BYTES)
  let stateR : MemRange := (init.rdx, STATE_OUT_BYTES)
  let rzR    : MemRange := (init.rsp0 - 128#64, 128#64)
  pollHyp.valid ∧
  init.readable = [usedR] ∧
  noWrapB usedR = true ∧
  noWrapB ownerR = true ∧
  noWrapB stateR = true ∧
  noWrapB rzR = true ∧
  rangesDisjointB usedR ownerR = true ∧
  rangesDisjointB usedR stateR = true ∧
  rangesDisjointB ownerR stateR = true ∧
  rangesDisjointB usedR rzR = true ∧
  rangesDisjointB ownerR rzR = true ∧
  rangesDisjointB stateR rzR = true

/-- Top-level DMA safety property for any candidate `virtio_rx_consume_validate` binary:
under ANY adversarial `devOracle`, zero double-fetch holds, AND whenever it returns `1`
(`VALID_PKT`), the committed `out_id < 256` and `out_len ≤s max_pkt_len`! -/
def virtioConsumeValidateSafe (bytes : List UInt8) : Prop :=
  ∀ (init : MemAbiInitState) (devOracle : Nat → BitVec 64 → UInt8)
    (pollHyp : SingleCorePollModeHyp),
    virtioConsumePrecond init pollHyp →
    let cfg : DmaConfig :=
      { usedRingBase := some init.rdi, availRingBase := none,
        mmioNotifyAddr := none, devOracle := devOracle }
    let writable : List MemRange := [(init.rsi, OWNER_TABLE_BYTES), (init.rdx, STATE_OUT_BYTES)]
    ∃ post : DmaPostState,
      execVirtioDmaAbi cfg bytes writable 32 init = some post ∧
      zeroDoubleFetch post.trace ∧
      dmaAcquireOrdered post.trace ∧
      (post.abi.rax = 1#64 →
        (readU64 post.abi.mem (init.rdx + 8#64)).toNat < 256 ∧
        (readU64 post.abi.mem (init.rdx + 16#64)).toInt ≤ init.rcx.toInt)

/-- **Flagship Theorem 1 (`virtio_rx_consume_validate_sound`)**:
For EVERY universally quantified System V AMD64 initial state `init` (arbitrary GPRs, arbitrary
Intel SDM poison flags, arbitrary CPU memory `mem0`, arbitrary `max_pkt_len`), EVERY adversarial
device oracle `devOracle : Nat → BitVec 64 → UInt8`, and EVERY valid `SingleCorePollModeHyp`:
1. Zero double-fetch (`used.idx`, `used.ring[slot].id`, `used.ring[slot].len` read AT MOST ONCE!)
   and strict `lfence` (`dmaAcquire`) ordering before element reads.
2. Exact 5-way behavior: empty (`0`), out-of-range `id >= 256` (`-1`), duplicate/non-device-owned
   (`-2`), oversized `len > max_pkt_len` (`-3`) ALL leave `owner_table` and `state_out` untouched!
   Valid completion (`1`) flips ONLY `owner_table[id]` from `1 -> 0` (`device -> cpu`), advances
   `*last_used_idx` with exact 16-bit wraparound `(lastUsed + 1) % 65536` (`65535 → 0`), and
   writes validated `(id, len)` satisfying `id < 256 ∧ len ≤s max_pkt_len` into `state_out[1..2]`.
3. Frame preservation outside `[owner_table, state_out]`, all 6 callee-saved GPRs + `rsp = rsp0+8`
   strictly preserved, zero red-zone accesses! -/
theorem virtio_rx_consume_validate_sound
    (init : MemAbiInitState)
    (devOracle : Nat → BitVec 64 → UInt8)
    (pollHyp : SingleCorePollModeHyp)
    (hpre : virtioConsumePrecond init pollHyp) :
    let usedBase := init.rdi
    let ownerBase := init.rsi
    let stateOutBase := init.rdx
    let maxPktLen := init.rcx
    let cfg : DmaConfig :=
      { usedRingBase := some usedBase, availRingBase := none,
        mmioNotifyAddr := none, devOracle := devOracle }
    let writable : List MemRange := [(ownerBase, OWNER_TABLE_BYTES), (stateOutBase, STATE_OUT_BYTES)]
    let lastUsed := readU16 init.mem0 stateOutBase
    let usedIdx := readU16 (devOracle 0) (usedBase + 2#64)
    let slot := lastUsed.toNat % 256
    let idAddr := usedBase + BitVec.ofNat 64 (4 + 8 * slot)
    let lenAddr := usedBase + BitVec.ofNat 64 (8 + 8 * slot)
    let elemId := readU32 (devOracle 1) idAddr
    let elemLen := readU32 (devOracle 2) lenAddr
    ∃ post : DmaPostState,
      execVirtioDmaAbi cfg virtioRxConsumeValidateBytes writable 32 init = some post ∧
      zeroDoubleFetch post.trace ∧
      dmaAcquireOrdered post.trace ∧
      memFramePreserved init.mem0 post.abi.mem writable ∧
      post.abi.rbx = init.rbx0 ∧
      post.abi.rbp = init.rbp0 ∧
      post.abi.r12 = init.r12_0 ∧
      post.abi.r13 = init.r13_0 ∧
      post.abi.r14 = init.r14_0 ∧
      post.abi.r15 = init.r15_0 ∧
      post.abi.rsp = init.rsp0 + 8#64 ∧
      post.abi.retPc = init.retAddr ∧
      (usedIdx = lastUsed →
        post.abi.rax = 0#64 ∧ post.abi.mem = init.mem0 ∧
        post.trace = [.readUsedIdx (usedBase + 2#64) usedIdx] ∧ post.dmaReadSeq = 1) ∧
      (usedIdx ≠ lastUsed → 256 ≤ elemId.toNat →
        post.abi.rax = (-1 : BitVec 64) ∧ post.abi.mem = init.mem0 ∧ post.dmaReadSeq = 3) ∧
      (usedIdx ≠ lastUsed → elemId.toNat < 256 →
        init.mem0 (ownerBase + BitVec.zeroExtend 64 elemId) ≠ 1 →
        post.abi.rax = (-2 : BitVec 64) ∧ post.abi.mem = init.mem0 ∧ post.dmaReadSeq = 3) ∧
      (usedIdx ≠ lastUsed → elemId.toNat < 256 →
        init.mem0 (ownerBase + BitVec.zeroExtend 64 elemId) = 1 →
        maxPktLen.toInt < (BitVec.zeroExtend 64 elemLen).toInt →
        post.abi.rax = (-3 : BitVec 64) ∧ post.abi.mem = init.mem0 ∧ post.dmaReadSeq = 3) ∧
      (usedIdx ≠ lastUsed → ∀ hIdLt : elemId.toNat < 256,
        init.mem0 (ownerBase + BitVec.zeroExtend 64 elemId) = 1 →
        (BitVec.zeroExtend 64 elemLen).toInt ≤ maxPktLen.toInt →
        post.abi.rax = 1#64 ∧
        post.dmaReadSeq = 3 ∧
        post.trace = [.readUsedIdx (usedBase + 2#64) usedIdx,
                      .dmaAcquire,
                      .readUsedElem slot .id idAddr elemId,
                      .readUsedElem slot .len lenAddr elemLen] ∧
        post.abi.mem (ownerBase + BitVec.zeroExtend 64 elemId) = 0 ∧
        (∀ j : Fin 256, j.val ≠ elemId.toNat →
          post.abi.mem (ownerBase + BitVec.ofNat 64 j.val) =
            init.mem0 (ownerBase + BitVec.ofNat 64 j.val)) ∧
        ownerTableOf post.abi.mem ownerBase =
          updateOwner (ownerTableOf init.mem0 ownerBase) ⟨elemId.toNat, hIdLt⟩ .cpu ∧
        readU64 post.abi.mem stateOutBase = BitVec.ofNat 64 ((lastUsed.toNat + 1) % 65536) ∧
        readU64 post.abi.mem (stateOutBase + 8#64) = BitVec.zeroExtend 64 elemId ∧
        readU64 post.abi.mem (stateOutBase + 16#64) = BitVec.zeroExtend 64 elemLen ∧
        (readU64 post.abi.mem (stateOutBase + 8#64)).toNat < 256 ∧
        (readU64 post.abi.mem (stateOutBase + 16#64)).toInt ≤ maxPktLen.toInt) := by
  intro usedBase ownerBase stateOutBase maxPktLen cfg writable lastUsed usedIdx slot idAddr lenAddr elemId elemLen
  rcases hpre with ⟨_, hrd, hnwU, hnwO, hnwS, hnwRZ, hdUO, hdUS, hdOS, hdURZ, hdORZ, hdSRZ⟩
  let usedR  : MemRange := (usedBase, USED_RING_BYTES)
  let ownerR : MemRange := (ownerBase, OWNER_TABLE_BYTES)
  let stateR : MemRange := (stateOutBase, STATE_OUT_BYTES)
  let rzR    : MemRange := (init.rsp0 - 128#64, 128#64)
  -- Authorization & non-red-zone facts for all fixed accesses
  have hInU_idx : inRangeSpanB (usedBase + 2#64) 2 usedR = true :=
    inRangeSpanB_add_of_bounds usedBase 2 2 2052 (by omega) (by omega)
  have hNotRZ_idx : inRangeSpanB (usedBase + 2#64) 2 rzR = false :=
    not_inRangeSpanB_of_disjoint usedR rzR _ 2 (by omega) (by omega) hnwU hnwRZ hdURZ hInU_idx
  have hOff_idx : (usedBase + 2#64 - usedBase).toNat = 2 := by
    have : usedBase + 2#64 - usedBase = 2#64 := by bv_omega
    rw [this]; rfl
  have hInS_0_2 : inRangeSpanB stateOutBase 2 stateR = true := by
    have h := inRangeSpanB_add_of_bounds stateOutBase 0 2 24 (by omega) (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  have hNotU_s0 : inRangeSpanB stateOutBase 2 usedR = false :=
    not_inRangeSpanB_of_disjoint stateR usedR _ 2 (by omega) (by omega) hnwS hnwU
      (rangesDisjointB_symm usedR stateR hdUS) hInS_0_2
  have hNotRZ_s0 : inRangeSpanB stateOutBase 2 rzR = false :=
    not_inRangeSpanB_of_disjoint stateR rzR _ 2 (by omega) (by omega) hnwS hnwRZ hdSRZ hInS_0_2
  -- Start execution from pc = 0x00
  have hdec := decodeVirtioDmaProgram_consume
  -- Step 1..3: load used.idx, load last_used_idx, cmp32
  have hStep012 : ∀ f,
      execVirtioDmaLoop cfg (f + 4) consumeDecoded 0x00 init.retAddr (initDmaState writable init) =
      let st3 : DmaState :=
        { memSt := { initMemStateFromAbi writable init with
                     rax := BitVec.zeroExtend 64 usedIdx,
                     r8 := BitVec.zeroExtend 64 lastUsed,
                     flags := subFlags (BitVec.zeroExtend 32 usedIdx) (BitVec.zeroExtend 32 lastUsed) },
          dmaReadSeq := 1,
          traceRev := [.readUsedIdx (usedBase + 2#64) usedIdx],
          redZoneClean := true }
      execVirtioDmaLoop cfg (f + 1) consumeDecoded 0x0b init.retAddr st3 := by
    intro f
    rw [show f + 4 = (f + 3) + 1 by omega]
    rw [step_loadZx16 (by rfl : findVirtioInstr consumeDecoded 0x00 =
          some ⟨0x00, 0x04, .loadZx16 .rax { base := some .rdi, index := none, disp := some 2#64 }⟩)]
    have hread1 : readMem16Dma cfg (initDmaState writable init)
        { base := some .rdi, index := none, disp := some 2#64 } =
        (usedIdx,
         { memSt := initMemStateFromAbi writable init,
           dmaReadSeq := 1,
           traceRev := [.readUsedIdx (usedBase + 2#64) usedIdx],
           redZoneClean := true }) := by
      unfold readMem16Dma
      simp only [cfg, initDmaState, initMemStateFromAbi, evalMemAddr, getReg64,
        isRedZoneAccess, canReadCaller, hrd, inAnyRangeSpanB, hInU_idx, hNotRZ_idx, hOff_idx,
        Bool.or_false, Bool.true_or, Bool.not_true, Bool.not_false, Bool.and_true,
        ↓reduceIte, beq_self_eq_true, usedBase, usedIdx, usedR, rzR]
    dsimp only; rw [hread1]
    rw [show f + 3 = (f + 2) + 1 by omega]
    rw [step_loadZx16 (by rfl : findVirtioInstr consumeDecoded 0x04 =
          some ⟨0x04, 0x08, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩)]
    have hread2 : readMem16Dma cfg
        { memSt := setReg64 (initMemStateFromAbi writable init) .rax (BitVec.zeroExtend 64 usedIdx),
          dmaReadSeq := 1,
          traceRev := [.readUsedIdx (usedBase + 2#64) usedIdx],
          redZoneClean := true }
        { base := some .rdx, index := none, disp := none } =
        (lastUsed,
         { memSt := setReg64 (initMemStateFromAbi writable init) .rax (BitVec.zeroExtend 64 usedIdx),
           dmaReadSeq := 1,
           traceRev := [.readUsedIdx (usedBase + 2#64) usedIdx],
           redZoneClean := true }) := by
      unfold readMem16Dma
      simp only [cfg, setReg64, initMemStateFromAbi, evalMemAddr, getReg64,
        isRedZoneAccess, canReadCaller, writable, inAnyRangeSpanB, hInS_0_2, hNotU_s0, hNotRZ_s0,
        Bool.or_false, Bool.or_true, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte, stateOutBase, lastUsed, usedR, stateR, rzR]
    dsimp only; rw [hread2]
    rw [show f + 2 = (f + 1) + 1 by omega]
    rw [step_cmp32RR (by rfl : findVirtioInstr consumeDecoded 0x08 =
          some ⟨0x08, 0x0b, .cmp32RR .rax .r8⟩)]
    simp only [setReg64, getReg32, getReg64, extract32_zext64_16]
  -- Now split on usedIdx = lastUsed
  by_cases hEmpty : usedIdx = lastUsed
  · -- Case 1: Empty ring -> return 0
    have hEq32 : (BitVec.zeroExtend 32 usedIdx == BitVec.zeroExtend 32 lastUsed) = true := by
      rw [hEmpty]; simp
    have hExec : execVirtioDmaAbi cfg virtioRxConsumeValidateBytes writable 32 init =
        some {
          abi := { rax := 0#64, rbx := init.rbx0, rbp := init.rbp0,
                   r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
                   rsp := init.rsp0 + 8#64, retPc := init.retAddr,
                   flags := logicFlags 0#32, mem := init.mem0 },
          trace := [.readUsedIdx (usedBase + 2#64) usedIdx],
          dmaReadSeq := 1 } := by
      unfold execVirtioDmaAbi; rw [hdec]; dsimp only
      change execVirtioDmaLoop cfg (28 + 4) consumeDecoded 0x00 init.retAddr (initDmaState writable init) = _
      rw [hStep012 28]
      dsimp only
      rw [step_jcc (by rfl : findVirtioInstr consumeDecoded 0x0b = some ⟨0x0b, 0x0d, .jcc .e 0x5c⟩)
            (by rw [evalCond_e_subFlags32, hEq32])]
      simp only [↓reduceIte]
      change execVirtioDmaLoop cfg (27 + 1) _ _ _ _ = _
      rw [step_xor32RR (by rfl : findVirtioInstr consumeDecoded 0x5c = some ⟨0x5c, 0x5e, .xor32RR .rax .rax⟩)]
      change execVirtioDmaLoop cfg (26 + 1) _ _ _ _ = _
      rw [step_ret_ok (by rfl : findVirtioInstr consumeDecoded 0x5e = some ⟨0x5e, 0x5f, .ret⟩)
            rfl rfl rfl rfl rfl]
      simp [setReg32, setReg64, getReg32, getReg64, BitVec.xor_self]
    refine ⟨_, hExec, ?_, ?_, memFramePreserved_refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [zeroDoubleFetch, countReadUsedIdx, countReadUsedId, countReadUsedLen]
    · intro k sl fl a v hk; cases k <;> simp at hk
    · intro _; exact ⟨rfl, rfl, rfl, rfl⟩
    · intro hne; exact absurd hEmpty hne
    · intro hne; exact absurd hEmpty hne
    · intro hne; exact absurd hEmpty hne
    · intro hne; exact absurd hEmpty hne
  · -- Non-empty ring: lfence, compute slot, read id and len ONCE EACH!
    have hNe32 : (BitVec.zeroExtend 32 usedIdx == BitVec.zeroExtend 32 lastUsed) = false := by
      apply beq_false_of_ne
      intro heq
      apply hEmpty
      apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat heq
      have hu := usedIdx.isLt; have hl := lastUsed.isLt
      simp only [BitVec.toNat_setWidth] at h1
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      exact h1
    have hSlotLt : slot < 256 := Nat.mod_lt _ (by omega)
    have hInU_id : inRangeSpanB idAddr 4 usedR = true :=
      inRangeSpanB_add_of_bounds usedBase (4 + 8 * slot) 4 2052 (by omega) (by omega)
    have hNotRZ_id : inRangeSpanB idAddr 4 rzR = false :=
      not_inRangeSpanB_of_disjoint usedR rzR _ 4 (by omega) (by omega) hnwU hnwRZ hdURZ hInU_id
    have hOff_id : (idAddr - usedBase).toNat = 4 + 8 * slot := by
      have : idAddr - usedBase = BitVec.ofNat 64 (4 + 8 * slot) := by dsimp only [idAddr]; bv_omega
      rw [this, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hInU_len : inRangeSpanB lenAddr 4 usedR = true :=
      inRangeSpanB_add_of_bounds usedBase (8 + 8 * slot) 4 2052 (by omega) (by omega)
    have hNotRZ_len : inRangeSpanB lenAddr 4 rzR = false :=
      not_inRangeSpanB_of_disjoint usedR rzR _ 4 (by omega) (by omega) hnwU hnwRZ hdURZ hInU_len
    have hOff_len : (lenAddr - usedBase).toNat = 8 + 8 * slot := by
      have : lenAddr - usedBase = BitVec.ofNat 64 (8 + 8 * slot) := by dsimp only [lenAddr]; bv_omega
      rw [this, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hIdAddrEq : usedBase + (BitVec.ofNat 64 slot <<< 3#64) + 4#64 = idAddr := by
      rw [bv64_zext_u32_shl3 slot hSlotLt]
      dsimp only [idAddr]
      have h4 : BitVec.ofNat 64 (4 + 8 * slot) = BitVec.ofNat 64 (8 * slot) + 4#64 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
        omega
      rw [h4, BitVec.add_assoc]
    have hLenAddrEq : usedBase + (BitVec.ofNat 64 slot <<< 3#64) + 8#64 = lenAddr := by
      rw [bv64_zext_u32_shl3 slot hSlotLt]
      dsimp only [lenAddr]
      have h8 : BitVec.ofNat 64 (8 + 8 * slot) = BitVec.ofNat 64 (8 * slot) + 8#64 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
        omega
      rw [h8, BitVec.add_assoc]
    have hSlotBv : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 lastUsed &&& 0xff#32) = BitVec.ofNat 64 slot := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, bv32_and_ff_toNat, BitVec.toNat_ofNat]
    -- Common trace after reading id and len
    let trAfterReadsRev : List DmaEvent :=
      [.readUsedElem slot .len lenAddr elemLen,
       .readUsedElem slot .id idAddr elemId,
       .dmaAcquire,
       .readUsedIdx (usedBase + 2#64) usedIdx]
    have hTrZdf : zeroDoubleFetch trAfterReadsRev.reverse := by
      simp [trAfterReadsRev, zeroDoubleFetch, countReadUsedIdx, countReadUsedId, countReadUsedLen]
    have hTrAcq : dmaAcquireOrdered trAfterReadsRev.reverse := by
      intro k sl fl a v hk
      match k with
      | 0 => simp [trAfterReadsRev] at hk
      | 1 => simp [trAfterReadsRev] at hk
      | 2 => exact ⟨0, 1, usedBase + 2#64, usedIdx, by omega, by omega, rfl, rfl⟩
      | 3 => exact ⟨0, 1, usedBase + 2#64, usedIdx, by omega, by omega, rfl, rfl⟩
      | k + 4 => simp [trAfterReadsRev] at hk
    -- Step from pc = 0x0b through pc = 0x2b (after cmp $0x100, %r10d)
    have hStepTo2b : ∀ f,
        execVirtioDmaLoop cfg (f + 11) consumeDecoded 0x00 init.retAddr (initDmaState writable init) =
        let st2b : DmaState :=
          { memSt := { initMemStateFromAbi writable init with
                       rax := BitVec.zeroExtend 64 usedIdx,
                       r8  := BitVec.zeroExtend 64 lastUsed,
                       r9  := BitVec.ofNat 64 slot,
                       r10 := BitVec.zeroExtend 64 elemId,
                       r11 := BitVec.zeroExtend 64 elemLen,
                       flags := subFlags elemId 0x100#32 },
            dmaReadSeq := 3,
            traceRev := trAfterReadsRev,
            redZoneClean := true }
        execVirtioDmaLoop cfg (f + 1) consumeDecoded 0x2b init.retAddr st2b := by
      intro f
      rw [show f + 11 = (f + 7) + 4 by omega, hStep012 (f + 7)]
      dsimp only
      rw [step_jcc (by rfl : findVirtioInstr consumeDecoded 0x0b = some ⟨0x0b, 0x0d, .jcc .e 0x5c⟩)
            (by rw [evalCond_e_subFlags32, hNe32])]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show f + 7 = (f + 6) + 1 by omega]
      rw [step_lfence (by rfl : findVirtioInstr consumeDecoded 0x0d = some ⟨0x0d, 0x10, .lfence⟩)]
      rw [show f + 6 = (f + 5) + 1 by omega]
      rw [step_mov32RR (by rfl : findVirtioInstr consumeDecoded 0x10 = some ⟨0x10, 0x13, .mov32RR .r9 .r8⟩)]
      rw [show f + 5 = (f + 4) + 1 by omega]
      rw [step_and32Imm (by rfl : findVirtioInstr consumeDecoded 0x13 = some ⟨0x13, 0x1a, .and32Imm .r9 0xff#32⟩)]
      simp only [setReg32, setReg64, getReg32, getReg64, extract32_zext64_16, extract32_zext64_32, hSlotBv]
      rw [show f + 4 = (f + 3) + 1 by omega]
      rw [step_load32 (by rfl : findVirtioInstr consumeDecoded 0x1a =
            some ⟨0x1a, 0x1f, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩)]
      have hreadId : ∀ fls, readMem32Dma cfg
          { memSt := { initMemStateFromAbi writable init with
                       rax := BitVec.zeroExtend 64 usedIdx,
                       r8 := BitVec.zeroExtend 64 lastUsed,
                       r9 := BitVec.ofNat 64 slot,
                       flags := fls },
            dmaReadSeq := 1,
            traceRev := [.dmaAcquire, .readUsedIdx (usedBase + 2#64) usedIdx],
            redZoneClean := true }
          { base := some .rdi, index := some (.r9, 3), disp := some 4#64 } =
          (elemId,
           { memSt := { initMemStateFromAbi writable init with
                        rax := BitVec.zeroExtend 64 usedIdx,
                        r8 := BitVec.zeroExtend 64 lastUsed,
                        r9 := BitVec.ofNat 64 slot,
                        flags := fls },
             dmaReadSeq := 2,
             traceRev := [.readUsedElem slot .id idAddr elemId,
                          .dmaAcquire, .readUsedIdx (usedBase + 2#64) usedIdx],
             redZoneClean := true }) := by
        intro fls
        unfold readMem32Dma
        simp only [cfg, evalMemAddr, getReg64, initMemStateFromAbi, hIdAddrEq,
          isRedZoneAccess, canReadCaller, hrd, inAnyRangeSpanB, hInU_id, hNotRZ_id, hOff_id,
          Bool.or_false, Bool.true_or, Bool.not_true, Bool.not_false, Bool.and_true, ↓reduceIte,
          usedBase, idAddr, elemId, usedR, rzR]
        have hc1 : (4 ≤ 4 + 8 * slot && 4 + 8 * slot < 2052 && (4 + 8 * slot - 4) % 8 == 0) = true := by
          have : 4 ≤ 4 + 8 * slot := by omega
          have : 4 + 8 * slot < 2052 := by omega
          have : (4 + 8 * slot - 4) % 8 = 0 := by omega
          simp [*]
        have hdiv : (4 + 8 * slot - 4) / 8 = slot := by omega
        simp only [hc1, ↓reduceIte, hdiv]
      dsimp only; rw [hreadId]
      simp only [setReg32, setReg64]
      rw [show f + 3 = (f + 2) + 1 by omega]
      rw [step_load32 (by rfl : findVirtioInstr consumeDecoded 0x1f =
            some ⟨0x1f, 0x24, .load32 .r11 { base := some .rdi, index := some (.r9, 3), disp := some 8#64 }⟩)]
      have hreadLen : ∀ fls, readMem32Dma cfg
          { memSt := { initMemStateFromAbi writable init with
                       rax := BitVec.zeroExtend 64 usedIdx,
                       r8 := BitVec.zeroExtend 64 lastUsed,
                       r9 := BitVec.ofNat 64 slot,
                       r10 := BitVec.zeroExtend 64 elemId,
                       flags := fls },
            dmaReadSeq := 2,
            traceRev := [.readUsedElem slot .id idAddr elemId,
                         .dmaAcquire, .readUsedIdx (usedBase + 2#64) usedIdx],
            redZoneClean := true }
          { base := some .rdi, index := some (.r9, 3), disp := some 8#64 } =
          (elemLen,
           { memSt := { initMemStateFromAbi writable init with
                        rax := BitVec.zeroExtend 64 usedIdx,
                        r8 := BitVec.zeroExtend 64 lastUsed,
                        r9 := BitVec.ofNat 64 slot,
                        r10 := BitVec.zeroExtend 64 elemId,
                        flags := fls },
             dmaReadSeq := 3,
             traceRev := trAfterReadsRev,
             redZoneClean := true }) := by
        intro fls
        unfold readMem32Dma
        simp only [cfg, evalMemAddr, getReg64, initMemStateFromAbi, hLenAddrEq,
          isRedZoneAccess, canReadCaller, hrd, inAnyRangeSpanB, hInU_len, hNotRZ_len, hOff_len,
          Bool.or_false, Bool.true_or, Bool.not_true, Bool.not_false, Bool.and_true, ↓reduceIte,
          usedBase, lenAddr, elemLen, usedR, rzR, trAfterReadsRev]
        have hc1 : (4 ≤ 8 + 8 * slot && 8 + 8 * slot < 2052 && (8 + 8 * slot - 4) % 8 == 0) = false := by
          have : (8 + 8 * slot - 4) % 8 = 4 := by omega
          simp [this]
        have hc2 : (8 ≤ 8 + 8 * slot && 8 + 8 * slot < 2052 && (8 + 8 * slot - 8) % 8 == 0) = true := by
          have : 8 ≤ 8 + 8 * slot := by omega
          have : 8 + 8 * slot < 2052 := by omega
          have : (8 + 8 * slot - 8) % 8 = 0 := by omega
          simp [*]
        have hdiv : (8 + 8 * slot - 8) / 8 = slot := by omega
        simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, hdiv]
      dsimp only; rw [hreadLen]
      simp only [setReg32, setReg64]
      rw [show f + 2 = (f + 1) + 1 by omega]
      rw [step_cmp32Imm (by rfl : findVirtioInstr consumeDecoded 0x24 =
            some ⟨0x24, 0x2b, .cmp32Imm .r10 0x100#32⟩)]
      simp only [getReg32, getReg64, extract32_zext64_32]
    -- Now split on elemId.toNat < 256
    by_cases hIdLt : elemId.toNat < 256
    · -- elemId < 256: branch at 0x2b NOT taken! Read owner_table[elemId]
      have hJaeFalse : evalCond .ae (subFlags elemId 0x100#32) = some false := by
        rw [evalCond_ae_subFlags32]
        have h256 : (0x100#32 : BitVec 32).toNat = 256 := rfl
        rw [h256]; simp [show ¬ (256 ≤ elemId.toNat) by omega]
      have hIdBvEq : BitVec.zeroExtend 64 elemId = BitVec.ofNat 64 elemId.toNat := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have hInO_id : inRangeSpanB (ownerBase + BitVec.zeroExtend 64 elemId) 1 ownerR = true := by
        rw [hIdBvEq]; exact inRangeSpanB_add_of_bounds ownerBase elemId.toNat 1 256 (by omega) (by omega)
      have hNotU_o : inRangeSpanB (ownerBase + BitVec.zeroExtend 64 elemId) 1 usedR = false :=
        not_inRangeSpanB_of_disjoint ownerR usedR _ 1 (by omega) (by omega) hnwO hnwU
          (rangesDisjointB_symm usedR ownerR hdUO) hInO_id
      have hNotRZ_o : inRangeSpanB (ownerBase + BitVec.zeroExtend 64 elemId) 1 rzR = false :=
        not_inRangeSpanB_of_disjoint ownerR rzR _ 1 (by omega) (by omega) hnwO hnwRZ hdORZ hInO_id
      let ownerByte : UInt8 := init.mem0 (ownerBase + BitVec.zeroExtend 64 elemId)
      have hStepTo35 : ∀ f,
          execVirtioDmaLoop cfg (f + 14) consumeDecoded 0x00 init.retAddr (initDmaState writable init) =
          let st35 : DmaState :=
            { memSt := { initMemStateFromAbi writable init with
                         rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                         r8  := BitVec.zeroExtend 64 lastUsed,
                         r9  := BitVec.ofNat 64 slot,
                         r10 := BitVec.zeroExtend 64 elemId,
                         r11 := BitVec.zeroExtend 64 elemLen,
                         flags := subFlags (BitVec.zeroExtend 32 ownerByte.toBitVec) 1#32 },
              dmaReadSeq := 3,
              traceRev := trAfterReadsRev,
              redZoneClean := true }
          execVirtioDmaLoop cfg (f + 1) consumeDecoded 0x35 init.retAddr st35 := by
        intro f
        rw [show f + 14 = (f + 3) + 11 by omega, hStepTo2b (f + 3)]
        dsimp only
        rw [step_jcc (by rfl : findVirtioInstr consumeDecoded 0x2b = some ⟨0x2b, 0x2d, .jcc .ae 0x5f⟩) hJaeFalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show f + 3 = (f + 2) + 1 by omega]
        rw [step_loadZx8 (by rfl : findVirtioInstr consumeDecoded 0x2d =
              some ⟨0x2d, 0x32, .loadZx8 .rax { base := some .rsi, index := some (.r10, 0), disp := none }⟩)]
        have hreadOwn : readMem8Dma cfg
            { memSt := { initMemStateFromAbi writable init with
                         rax := BitVec.zeroExtend 64 usedIdx,
                         r8 := BitVec.zeroExtend 64 lastUsed,
                         r9 := BitVec.ofNat 64 slot,
                         r10 := BitVec.zeroExtend 64 elemId,
                         r11 := BitVec.zeroExtend 64 elemLen,
                         flags := subFlags elemId 0x100#32 },
              dmaReadSeq := 3, traceRev := trAfterReadsRev, redZoneClean := true }
            { base := some .rsi, index := some (.r10, 0), disp := none } =
            (ownerByte.toBitVec,
             { memSt := { initMemStateFromAbi writable init with
                          rax := BitVec.zeroExtend 64 usedIdx,
                          r8 := BitVec.zeroExtend 64 lastUsed,
                          r9 := BitVec.ofNat 64 slot,
                          r10 := BitVec.zeroExtend 64 elemId,
                          r11 := BitVec.zeroExtend 64 elemLen,
                          flags := subFlags elemId 0x100#32 },
               dmaReadSeq := 3, traceRev := trAfterReadsRev, redZoneClean := true }) := by
          unfold readMem8Dma
          simp only [cfg, evalMemAddr, getReg64, initMemStateFromAbi, targetsUsedRing,
            isRedZoneAccess, canReadCaller, writable, inAnyRangeSpanB, hInO_id, hNotU_o, hNotRZ_o,
            Bool.or_false, Bool.or_true, Bool.true_or, Bool.not_true, Bool.not_false, Bool.and_true,
            Bool.false_eq_true, ↓reduceIte, readU8Bv, ownerBase, ownerByte, ownerR, usedR, rzR]
        dsimp only; rw [hreadOwn]
        rw [show f + 2 = (f + 1) + 1 by omega]
        rw [step_cmp32Imm (by rfl : findVirtioInstr consumeDecoded 0x32 =
              some ⟨0x32, 0x35, .cmp32Imm .rax 1#32⟩)]
        simp only [setReg64, getReg32, getReg64, extract32_zext64_8]
      -- Split on ownerByte = 1
      by_cases hOwn1 : ownerByte = 1
      · -- ownerByte = 1 (device-owned): check len <= maxPktLen!
        have hJneFalse : evalCond .ne (subFlags (BitVec.zeroExtend 32 ownerByte.toBitVec) 1#32) = some false := by
          rw [evalCond_ne_subFlags32, hOwn1]; rfl
        by_cases hLenOk : (BitVec.zeroExtend 64 elemLen).toInt ≤ maxPktLen.toInt
        · -- Case 5: VALID_PKT!
          have hJgFalse : evalCond .g (subFlags (BitVec.zeroExtend 64 elemLen) maxPktLen) = some false := by
            rw [evalCond_g_subFlags64]
            simp only [show ¬ (maxPktLen.toInt < (BitVec.zeroExtend 64 elemLen).toInt) by omega, decide_false]
          have hInS0 : inRangeSpanB stateOutBase 8 stateR = true := by
            have h := inRangeSpanB_add_of_bounds stateOutBase 0 8 24 (by omega) (by omega)
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
            exact h
          have hInS8 : inRangeSpanB (stateOutBase + 8#64) 8 stateR = true :=
            inRangeSpanB_add_of_bounds stateOutBase 8 8 24 (by omega) (by omega)
          have hInS16 : inRangeSpanB (stateOutBase + 16#64) 8 stateR = true :=
            inRangeSpanB_add_of_bounds stateOutBase 16 8 24 (by omega) (by omega)
          have hNotRZ_s0_8 : inRangeSpanB stateOutBase 8 rzR = false :=
            not_inRangeSpanB_of_disjoint stateR rzR _ 8 (by omega) (by omega) hnwS hnwRZ hdSRZ hInS0
          have hNotRZ_s8 : inRangeSpanB (stateOutBase + 8#64) 8 rzR = false :=
            not_inRangeSpanB_of_disjoint stateR rzR _ 8 (by omega) (by omega) hnwS hnwRZ hdSRZ hInS8
          have hNotRZ_s16 : inRangeSpanB (stateOutBase + 16#64) 8 rzR = false :=
            not_inRangeSpanB_of_disjoint stateR rzR _ 8 (by omega) (by omega) hnwS hnwRZ hdSRZ hInS16
          let nextLastUsed : BitVec 64 := BitVec.ofNat 64 ((lastUsed.toNat + 1) % 65536)
          let mem1 : Mem := writeU8Bv init.mem0 (ownerBase + BitVec.zeroExtend 64 elemId) 0#8
          let mem2 : Mem := writeU64 mem1 stateOutBase nextLastUsed
          let mem3 : Mem := writeU64 mem2 (stateOutBase + 8#64) (BitVec.zeroExtend 64 elemId)
          let mem4 : Mem := writeU64 mem3 (stateOutBase + 16#64) (BitVec.zeroExtend 64 elemLen)
          have hNextEq : BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 lastUsed + 1#32) &&& 0xffff#32) = nextLastUsed := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, bv32_inc_and_ffff_toNat]
            simp only [nextLastUsed, BitVec.toNat_ofNat]
          have hExec : execVirtioDmaAbi cfg virtioRxConsumeValidateBytes writable 32 init =
              some {
                abi := { rax := 1#64, rbx := init.rbx0, rbp := init.rbp0,
                         r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
                         rsp := init.rsp0 + 8#64, retPc := init.retAddr,
                         flags := logicFlags ((BitVec.zeroExtend 32 lastUsed + 1#32) &&& 0xffff#32),
                         mem := mem4 },
                trace := trAfterReadsRev.reverse,
                dmaReadSeq := 3 } := by
            unfold execVirtioDmaAbi; rw [hdec]; dsimp only
            change execVirtioDmaLoop cfg (18 + 14) consumeDecoded 0x00 init.retAddr (initDmaState writable init) = _
            rw [hStepTo35 18]
            dsimp only
            rw [step_jcc (by rfl : findVirtioInstr consumeDecoded 0x35 = some ⟨0x35, 0x37, .jcc .ne 0x67⟩) hJneFalse]
            simp only [Bool.false_eq_true, ↓reduceIte]
            change execVirtioDmaLoop cfg (17 + 1) _ _ _ _ = _
            rw [step_cmp64RR (by rfl : findVirtioInstr consumeDecoded 0x37 = some ⟨0x37, 0x3a, .cmp64RR .r11 .rcx⟩)]
            simp only [getReg64]
            change execVirtioDmaLoop cfg (16 + 1) _ _ _ _ = _
            rw [step_jcc (by rfl : findVirtioInstr consumeDecoded 0x3a = some ⟨0x3a, 0x3c, .jcc .g 0x6f⟩) hJgFalse]
            simp only [Bool.false_eq_true, ↓reduceIte]
            change execVirtioDmaLoop cfg (15 + 1) _ _ _ _ = _
            rw [step_store8Imm (by rfl : findVirtioInstr consumeDecoded 0x3c =
                  some ⟨0x3c, 0x41, .store8Imm { base := some .rsi, index := some (.r10, 0), disp := none } 0#8⟩)]
            have hW1 : ∀ fls, writeMem8Dma
                { memSt := { initMemStateFromAbi writable init with
                             rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                             r8 := BitVec.zeroExtend 64 lastUsed, r9 := BitVec.ofNat 64 slot,
                             r10 := BitVec.zeroExtend 64 elemId, r11 := BitVec.zeroExtend 64 elemLen,
                             flags := fls },
                  dmaReadSeq := 3, traceRev := trAfterReadsRev, redZoneClean := true }
                { base := some .rsi, index := some (.r10, 0), disp := none } 0#8 =
                { memSt := { initMemStateFromAbi writable init with
                             rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                             r8 := BitVec.zeroExtend 64 lastUsed, r9 := BitVec.ofNat 64 slot,
                             r10 := BitVec.zeroExtend 64 elemId, r11 := BitVec.zeroExtend 64 elemLen,
                             flags := fls, mem := mem1 },
                  dmaReadSeq := 3, traceRev := trAfterReadsRev, redZoneClean := true } := by
              intro fls; unfold writeMem8Dma
              simp only [evalMemAddr, getReg64, initMemStateFromAbi, isRedZoneAccess, writable,
                inAnyRangeSpanB, hInO_id, hNotRZ_o, Bool.or_false, Bool.true_or, Bool.not_false,
                Bool.not_true, Bool.and_true, writeU8BvCond, writeU8Cond_true,
                ownerBase, ownerR, rzR, mem1, writeU8Bv]
            rw [hW1]
            change execVirtioDmaLoop cfg (14 + 1) _ _ _ _ = _
            rw [step_inc32R (by rfl : findVirtioInstr consumeDecoded 0x41 = some ⟨0x41, 0x44, .inc32R .r8⟩)]
            change execVirtioDmaLoop cfg (13 + 1) _ _ _ _ = _
            rw [step_and32Imm (by rfl : findVirtioInstr consumeDecoded 0x44 = some ⟨0x44, 0x4b, .and32Imm .r8 0xffff#32⟩)]
            simp only [setReg32, setReg64, getReg32, getReg64, extract32_zext64_16, extract32_zext64_32, hNextEq]
            change execVirtioDmaLoop cfg (12 + 1) _ _ _ _ = _
            rw [step_store64 (by rfl : findVirtioInstr consumeDecoded 0x4b =
                  some ⟨0x4b, 0x4e, .store64 { base := some .rdx, index := none, disp := none } .r8⟩)]
            have hW2 : ∀ fls, writeMem64Dma
                { memSt := { initMemStateFromAbi writable init with
                             rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                             r8 := nextLastUsed, r9 := BitVec.ofNat 64 slot,
                             r10 := BitVec.zeroExtend 64 elemId, r11 := BitVec.zeroExtend 64 elemLen,
                             flags := fls, mem := mem1 },
                  dmaReadSeq := 3, traceRev := trAfterReadsRev, redZoneClean := true }
                { base := some .rdx, index := none, disp := none } nextLastUsed =
                { memSt := { initMemStateFromAbi writable init with
                             rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                             r8 := nextLastUsed, r9 := BitVec.ofNat 64 slot,
                             r10 := BitVec.zeroExtend 64 elemId, r11 := BitVec.zeroExtend 64 elemLen,
                             flags := fls, mem := mem2 },
                  dmaReadSeq := 3, traceRev := trAfterReadsRev, redZoneClean := true } := by
              intro fls; unfold writeMem64Dma
              simp only [evalMemAddr, getReg64, initMemStateFromAbi, isRedZoneAccess, writable,
                inAnyRangeSpanB, hInS0, hNotRZ_s0_8, Bool.or_false, Bool.or_true, Bool.not_false,
                Bool.not_true, Bool.and_true, writeU64Cond, writeU8BvCond, writeU8Cond_true,
                stateOutBase, stateR, rzR, mem2, writeU64, writeU8Bv]
            simp only [getReg64]; rw [hW2]
            change execVirtioDmaLoop cfg (11 + 1) _ _ _ _ = _
            rw [step_store64 (by rfl : findVirtioInstr consumeDecoded 0x4e =
                  some ⟨0x4e, 0x52, .store64 { base := some .rdx, index := none, disp := some 8#64 } .r10⟩)]
            have hW3 : ∀ fls, writeMem64Dma
                { memSt := { initMemStateFromAbi writable init with
                             rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                             r8 := nextLastUsed, r9 := BitVec.ofNat 64 slot,
                             r10 := BitVec.zeroExtend 64 elemId, r11 := BitVec.zeroExtend 64 elemLen,
                             flags := fls, mem := mem2 },
                  dmaReadSeq := 3, traceRev := trAfterReadsRev, redZoneClean := true }
                { base := some .rdx, index := none, disp := some 8#64 } (BitVec.zeroExtend 64 elemId) =
                { memSt := { initMemStateFromAbi writable init with
                             rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                             r8 := nextLastUsed, r9 := BitVec.ofNat 64 slot,
                             r10 := BitVec.zeroExtend 64 elemId, r11 := BitVec.zeroExtend 64 elemLen,
                             flags := fls, mem := mem3 },
                  dmaReadSeq := 3, traceRev := trAfterReadsRev, redZoneClean := true } := by
              intro fls; unfold writeMem64Dma
              simp only [evalMemAddr, getReg64, initMemStateFromAbi, isRedZoneAccess, writable,
                inAnyRangeSpanB, hInS8, hNotRZ_s8, Bool.or_false, Bool.or_true, Bool.not_false,
                Bool.not_true, Bool.and_true, writeU64Cond, writeU8BvCond, writeU8Cond_true,
                stateOutBase, stateR, rzR, mem3, writeU64, writeU8Bv]
            simp only [getReg64]; rw [hW3]
            change execVirtioDmaLoop cfg (10 + 1) _ _ _ _ = _
            rw [step_store64 (by rfl : findVirtioInstr consumeDecoded 0x52 =
                  some ⟨0x52, 0x56, .store64 { base := some .rdx, index := none, disp := some 16#64 } .r11⟩)]
            have hW4 : ∀ fls, writeMem64Dma
                { memSt := { initMemStateFromAbi writable init with
                             rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                             r8 := nextLastUsed, r9 := BitVec.ofNat 64 slot,
                             r10 := BitVec.zeroExtend 64 elemId, r11 := BitVec.zeroExtend 64 elemLen,
                             flags := fls, mem := mem3 },
                  dmaReadSeq := 3, traceRev := trAfterReadsRev, redZoneClean := true }
                { base := some .rdx, index := none, disp := some 16#64 } (BitVec.zeroExtend 64 elemLen) =
                { memSt := { initMemStateFromAbi writable init with
                             rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                             r8 := nextLastUsed, r9 := BitVec.ofNat 64 slot,
                             r10 := BitVec.zeroExtend 64 elemId, r11 := BitVec.zeroExtend 64 elemLen,
                             flags := fls, mem := mem4 },
                  dmaReadSeq := 3, traceRev := trAfterReadsRev, redZoneClean := true } := by
              intro fls; unfold writeMem64Dma
              simp only [evalMemAddr, getReg64, initMemStateFromAbi, isRedZoneAccess, writable,
                inAnyRangeSpanB, hInS16, hNotRZ_s16, Bool.or_false, Bool.or_true, Bool.not_false,
                Bool.not_true, Bool.and_true, writeU64Cond, writeU8BvCond, writeU8Cond_true,
                stateOutBase, stateR, rzR, mem4, writeU64, writeU8Bv]
            simp only [getReg64]; rw [hW4]
            change execVirtioDmaLoop cfg (9 + 1) _ _ _ _ = _
            rw [step_mov32Imm (by rfl : findVirtioInstr consumeDecoded 0x56 = some ⟨0x56, 0x5b, .mov32Imm .rax 1#32⟩)]
            change execVirtioDmaLoop cfg (8 + 1) _ _ _ _ = _
            rw [step_ret_ok (by rfl : findVirtioInstr consumeDecoded 0x5b = some ⟨0x5b, 0x5c, .ret⟩)
                  rfl rfl rfl rfl rfl]
            rfl
          -- Prove post-state memory equalities on owner_table and state_out
          have hOwnDisjS (i : Nat) (hi : i < 256) (off k : Nat) (hoff : off + k < 24) :
              ownerBase + BitVec.ofNat 64 i ≠ stateOutBase + BitVec.ofNat 64 (off + k) :=
            bytes_ne_of_disjoint_ranges hnwO hnwS hdOS
              (inRange_of_add_lt ownerBase i 256 (by omega) hi)
              (inRange_of_add_lt stateOutBase (off + k) 24 (by omega) hoff)
          have hMem4_owner (i : Nat) (hi : i < 256) :
              mem4 (ownerBase + BitVec.ofNat 64 i) = mem1 (ownerBase + BitVec.ofNat 64 i) := by
            dsimp only [mem4, mem3, mem2]
            rw [writeU64_at_ne _ _ _ _ (fun k hk => by
                  have := hOwnDisjS i hi 16 k (by omega)
                  have hre : stateOutBase + 16#64 + BitVec.ofNat 64 k = stateOutBase + BitVec.ofNat 64 (16 + k) := by bv_omega
                  rw [hre]; exact this),
                writeU64_at_ne _ _ _ _ (fun k hk => by
                  have := hOwnDisjS i hi 8 k (by omega)
                  have hre : stateOutBase + 8#64 + BitVec.ofNat 64 k = stateOutBase + BitVec.ofNat 64 (8 + k) := by bv_omega
                  rw [hre]; exact this),
                writeU64_at_ne _ _ _ _ (fun k hk => by
                  have := hOwnDisjS i hi 0 k (by omega)
                  simpa using this)]
          have hOwnFlip : mem4 (ownerBase + BitVec.zeroExtend 64 elemId) = 0 := by
            rw [hIdBvEq, hMem4_owner elemId.toNat hIdLt]
            dsimp only [mem1]; rw [hIdBvEq, writeU8Bv_eq]; rfl
          have hOwnOther : ∀ j : Fin 256, j.val ≠ elemId.toNat →
              mem4 (ownerBase + BitVec.ofNat 64 j.val) = init.mem0 (ownerBase + BitVec.ofNat 64 j.val) := by
            intro j hj
            rw [hMem4_owner j.val j.isLt]
            dsimp only [mem1]; rw [hIdBvEq]
            apply writeU8Bv_ne
            intro heq
            have hbv : BitVec.ofNat 64 j.val = BitVec.ofNat 64 elemId.toNat := by bv_omega
            have hnat := congrArg BitVec.toNat hbv
            simp only [BitVec.toNat_ofNat] at hnat
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
            exact hj hnat
          have hOwnMap : ownerTableOf mem4 ownerBase =
              updateOwner (ownerTableOf init.mem0 ownerBase) ⟨elemId.toNat, hIdLt⟩ .cpu := by
            funext j
            by_cases hjeq : j = ⟨elemId.toNat, hIdLt⟩
            · subst hjeq
              simp only [ownerTableOf, updateOwner, ↓reduceIte]
              rw [← hIdBvEq, hOwnFlip]; rfl
            · have hne : j.val ≠ elemId.toNat := fun h => hjeq (Fin.ext h)
              simp only [ownerTableOf, updateOwner, hjeq, ↓reduceIte]
              rw [hOwnOther j hne]
          have hStOffNe (o1 o2 j k : Nat) (hj : j < 8) (hk : k < 8) (hdisj : o1 + j ≠ o2 + k)
              (h1 : o1 + j < 24) (h2 : o2 + k < 24) :
              (stateOutBase + BitVec.ofNat 64 o1) + BitVec.ofNat 64 j ≠
              (stateOutBase + BitVec.ofNat 64 o2) + BitVec.ofNat 64 k := by
            intro heq
            have hbv : BitVec.ofNat 64 (o1 + j) = BitVec.ofNat 64 (o2 + k) := by bv_omega
            have hnat := congrArg BitVec.toNat hbv
            simp only [BitVec.toNat_ofNat] at hnat
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
            exact hdisj hnat
          have hOut0 : readU64 mem4 stateOutBase = nextLastUsed := by
            dsimp only [mem4, mem3, mem2]
            rw [readU64_writeU64_disjoint _ _ _ _ (fun j k hj hk => by
                  simpa using hStOffNe 0 16 j k hj hk (by omega) (by omega) (by omega)),
                readU64_writeU64_disjoint _ _ _ _ (fun j k hj hk => by
                  simpa using hStOffNe 0 8 j k hj hk (by omega) (by omega) (by omega)),
                readU64_writeU64_self]
          have hOut1 : readU64 mem4 (stateOutBase + 8#64) = BitVec.zeroExtend 64 elemId := by
            dsimp only [mem4, mem3]
            rw [readU64_writeU64_disjoint _ _ _ _ (fun j k hj hk =>
                  hStOffNe 8 16 j k hj hk (by omega) (by omega) (by omega)),
                readU64_writeU64_self]
          have hOut2 : readU64 mem4 (stateOutBase + 16#64) = BitVec.zeroExtend 64 elemLen := by
            dsimp only [mem4]; exact readU64_writeU64_self _ _ _
          have hOut1Lt : (readU64 mem4 (stateOutBase + 8#64)).toNat < 256 := by
            rw [hOut1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hIdLt
          have hOut2Le : (readU64 mem4 (stateOutBase + 16#64)).toInt ≤ maxPktLen.toInt := by
            rw [hOut2]; exact hLenOk
          refine ⟨_, hExec, hTrZdf, hTrAcq, execVirtioDmaAbi_frame_preserved hExec,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · intro he; exact absurd he hEmpty
          · intro _ hge; omega
          · intro _ _ hne; exact absurd hOwn1 hne
          · intro _ _ _ hgt; omega
          · intro _ _ _ _
            exact ⟨rfl, rfl, rfl, hOwnFlip, hOwnOther, hOwnMap, hOut0, hOut1, hOut2, hOut1Lt, hOut2Le⟩
        · -- Case 4: Oversized len > max_pkt_len -> return -3, mem untouched!
          have hJgTrue : evalCond .g (subFlags (BitVec.zeroExtend 64 elemLen) maxPktLen) = some true := by
            rw [evalCond_g_subFlags64]
            simp only [show maxPktLen.toInt < (BitVec.zeroExtend 64 elemLen).toInt by omega, decide_true]
          have hExec : execVirtioDmaAbi cfg virtioRxConsumeValidateBytes writable 32 init =
              some {
                abi := { rax := (-3 : BitVec 64), rbx := init.rbx0, rbp := init.rbp0,
                         r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
                         rsp := init.rsp0 + 8#64, retPc := init.retAddr,
                         flags := subFlags (BitVec.zeroExtend 64 elemLen) maxPktLen, mem := init.mem0 },
                trace := trAfterReadsRev.reverse,
                dmaReadSeq := 3 } := by
            unfold execVirtioDmaAbi; rw [hdec]; dsimp only
            change execVirtioDmaLoop cfg (18 + 14) consumeDecoded 0x00 init.retAddr (initDmaState writable init) = _
            rw [hStepTo35 18]
            dsimp only
            rw [step_jcc (by rfl : findVirtioInstr consumeDecoded 0x35 = some ⟨0x35, 0x37, .jcc .ne 0x67⟩) hJneFalse]
            simp only [Bool.false_eq_true, ↓reduceIte]
            change execVirtioDmaLoop cfg (17 + 1) _ _ _ _ = _
            rw [step_cmp64RR (by rfl : findVirtioInstr consumeDecoded 0x37 = some ⟨0x37, 0x3a, .cmp64RR .r11 .rcx⟩)]
            simp only [getReg64]
            change execVirtioDmaLoop cfg (16 + 1) _ _ _ _ = _
            rw [step_jcc (by rfl : findVirtioInstr consumeDecoded 0x3a = some ⟨0x3a, 0x3c, .jcc .g 0x6f⟩) hJgTrue]
            simp only [↓reduceIte]
            change execVirtioDmaLoop cfg (15 + 1) _ _ _ _ = _
            rw [step_mov64Imm (by rfl : findVirtioInstr consumeDecoded 0x6f =
                  some ⟨0x6f, 0x76, .mov64Imm .rax (signExt32To64 0xfffffffd)⟩)]
            change execVirtioDmaLoop cfg (14 + 1) _ _ _ _ = _
            rw [step_ret_ok (by rfl : findVirtioInstr consumeDecoded 0x76 = some ⟨0x76, 0x77, .ret⟩)
                  rfl rfl rfl rfl rfl]
            simp only [setReg64, initMemStateFromAbi, signExt32To64_neg3]
            rfl
          refine ⟨_, hExec, hTrZdf, hTrAcq, memFramePreserved_refl _ _,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · intro he; exact absurd he hEmpty
          · intro _ hge; omega
          · intro _ _ hne; exact absurd hOwn1 hne
          · intro _ _ _ _; exact ⟨rfl, rfl, rfl⟩
          · intro _ _ _ hle; exact absurd hle hLenOk
      · -- Case 3: owner_table[id] != 1 (not device-owned) -> return -2, mem untouched!
        have hJneTrue : evalCond .ne (subFlags (BitVec.zeroExtend 32 ownerByte.toBitVec) 1#32) = some true := by
          rw [evalCond_ne_subFlags32]
          have hne32 : BitVec.zeroExtend 32 ownerByte.toBitVec ≠ 1#32 := by
            intro heq; apply hOwn1
            apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            have h1 := congrArg BitVec.toNat heq
            have hb := ownerByte.toBitVec.isLt
            simp only [BitVec.toNat_setWidth] at h1
            rw [Nat.mod_eq_of_lt (by omega)] at h1
            exact h1
          simp [bne, beq_false_of_ne hne32]
        have hExec : execVirtioDmaAbi cfg virtioRxConsumeValidateBytes writable 32 init =
            some {
              abi := { rax := (-2 : BitVec 64), rbx := init.rbx0, rbp := init.rbp0,
                       r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
                       rsp := init.rsp0 + 8#64, retPc := init.retAddr,
                       flags := subFlags (BitVec.zeroExtend 32 ownerByte.toBitVec) 1#32, mem := init.mem0 },
              trace := trAfterReadsRev.reverse,
              dmaReadSeq := 3 } := by
          unfold execVirtioDmaAbi; rw [hdec]; dsimp only
          change execVirtioDmaLoop cfg (18 + 14) consumeDecoded 0x00 init.retAddr (initDmaState writable init) = _
          rw [hStepTo35 18]
          dsimp only
          rw [step_jcc (by rfl : findVirtioInstr consumeDecoded 0x35 = some ⟨0x35, 0x37, .jcc .ne 0x67⟩) hJneTrue]
          simp only [↓reduceIte]
          change execVirtioDmaLoop cfg (17 + 1) _ _ _ _ = _
          rw [step_mov64Imm (by rfl : findVirtioInstr consumeDecoded 0x67 =
                some ⟨0x67, 0x6e, .mov64Imm .rax (signExt32To64 0xfffffffe)⟩)]
          change execVirtioDmaLoop cfg (16 + 1) _ _ _ _ = _
          rw [step_ret_ok (by rfl : findVirtioInstr consumeDecoded 0x6e = some ⟨0x6e, 0x6f, .ret⟩)
                rfl rfl rfl rfl rfl]
          simp [setReg64]
        refine ⟨_, hExec, hTrZdf, hTrAcq, memFramePreserved_refl _ _,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro he; exact absurd he hEmpty
        · intro _ hge; omega
        · intro _ _ _; exact ⟨rfl, rfl, rfl⟩
        · intro _ _ heq; exact absurd heq hOwn1
        · intro _ _ heq; exact absurd heq hOwn1
    · -- Case 2: elemId >= 256 -> return -1, mem untouched!
      have hJaeTrue : evalCond .ae (subFlags elemId 0x100#32) = some true := by
        rw [evalCond_ae_subFlags32]
        have h256 : (0x100#32 : BitVec 32).toNat = 256 := rfl
        rw [h256]; simp [show 256 ≤ elemId.toNat by omega]
      have hExec : execVirtioDmaAbi cfg virtioRxConsumeValidateBytes writable 32 init =
          some {
            abi := { rax := (-1 : BitVec 64), rbx := init.rbx0, rbp := init.rbp0,
                     r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
                     rsp := init.rsp0 + 8#64, retPc := init.retAddr,
                     flags := subFlags elemId 0x100#32, mem := init.mem0 },
            trace := trAfterReadsRev.reverse,
            dmaReadSeq := 3 } := by
        unfold execVirtioDmaAbi; rw [hdec]; dsimp only
        change execVirtioDmaLoop cfg (21 + 11) consumeDecoded 0x00 init.retAddr (initDmaState writable init) = _
        rw [hStepTo2b 21]
        dsimp only
        rw [step_jcc (by rfl : findVirtioInstr consumeDecoded 0x2b = some ⟨0x2b, 0x2d, .jcc .ae 0x5f⟩) hJaeTrue]
        simp only [↓reduceIte]
        change execVirtioDmaLoop cfg (20 + 1) _ _ _ _ = _
        rw [step_mov64Imm (by rfl : findVirtioInstr consumeDecoded 0x5f =
              some ⟨0x5f, 0x66, .mov64Imm .rax (signExt32To64 0xffffffff)⟩)]
        change execVirtioDmaLoop cfg (19 + 1) _ _ _ _ = _
        rw [step_ret_ok (by rfl : findVirtioInstr consumeDecoded 0x66 = some ⟨0x66, 0x67, .ret⟩)
              rfl rfl rfl rfl rfl]
        simp [setReg64]
      refine ⟨_, hExec, hTrZdf, hTrAcq, memFramePreserved_refl _ _,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro he; exact absurd he hEmpty
      · intro _ _; exact ⟨rfl, rfl, rfl⟩
      · intro _ hlt; exact absurd hlt hIdLt
      · intro _ hlt; exact absurd hlt hIdLt
      · intro _ hlt; exact absurd hlt hIdLt

/-- Corollary: `virtioRxConsumeValidateBytes` satisfies `virtioConsumeValidateSafe`. -/
theorem virtio_rx_consume_validate_is_safe :
    virtioConsumeValidateSafe virtioRxConsumeValidateBytes := by
  intro init devOracle pollHyp hpre
  rcases virtio_rx_consume_validate_sound init devOracle pollHyp hpre with
    ⟨post, hexec, hzdf, hacq, _, _, _, _, _, _, _, _, _, hC1, hC2, hC3, hC4, hC5⟩
  refine ⟨post, hexec, hzdf, hacq, ?_⟩
  intro hrax
  let lastUsed := readU16 init.mem0 init.rdx
  let usedIdx := readU16 (devOracle 0) (init.rdi + 2#64)
  let slot := lastUsed.toNat % 256
  let elemId := readU32 (devOracle 1) (init.rdi + BitVec.ofNat 64 (4 + 8 * slot))
  let elemLen := readU32 (devOracle 2) (init.rdi + BitVec.ofNat 64 (8 + 8 * slot))
  by_cases hE : usedIdx = lastUsed
  · have h0 := (hC1 hE).1; rw [h0] at hrax; exact absurd hrax (by decide)
  · by_cases hId : elemId.toNat < 256
    · by_cases hOwn : init.mem0 (init.rsi + BitVec.zeroExtend 64 elemId) = 1
      · by_cases hLen : (BitVec.zeroExtend 64 elemLen).toInt ≤ init.rcx.toInt
        · have h5 := hC5 hE hId hOwn hLen
          exact ⟨h5.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2⟩
        · have hGt : init.rcx.toInt < (BitVec.zeroExtend 64 elemLen).toInt := by omega
          have h3 := (hC4 hE hId hOwn hGt).1
          rw [h3] at hrax; exact absurd hrax (by decide)
      · have h2 := (hC3 hE hId hOwn).1; rw [h2] at hrax; exact absurd hrax (by decide)
    · have hGe : 256 ≤ elemId.toNat := by omega
      have h1 := (hC2 hE hGe).1
      rw [h1] at hrax; exact absurd hrax (by decide)

/-! ### 6.2 Kernel 2: `virtio_rx_recycle_avail_sound` -/

/-- Memory-layout & single-core poll-mode precondition for `virtio_rx_recycle_avail`. -/
def virtioRecyclePrecond (init : MemAbiInitState) (pollHyp : SingleCorePollModeHyp) : Prop :=
  let availR  : MemRange := (init.rdi, AVAIL_RING_BYTES)
  let ownerR  : MemRange := (init.rsi, OWNER_TABLE_BYTES)
  let shadowR : MemRange := (init.rdx, SHADOW_IDX_BYTES)
  let rzR     : MemRange := (init.rsp0 - 128#64, 128#64)
  pollHyp.valid ∧
  noWrapB availR = true ∧
  noWrapB ownerR = true ∧
  noWrapB shadowR = true ∧
  noWrapB rzR = true ∧
  rangesDisjointB availR ownerR = true ∧
  rangesDisjointB availR shadowR = true ∧
  rangesDisjointB ownerR shadowR = true ∧
  rangesDisjointB availR rzR = true ∧
  rangesDisjointB ownerR rzR = true ∧
  rangesDisjointB shadowR rzR = true

/-- Top-level DMA release-barrier & ownership safety property for `virtio_rx_recycle_avail`. -/
def virtioRecycleAvailSafe (bytes : List UInt8) : Prop :=
  ∀ (init : MemAbiInitState) (devOracle : Nat → BitVec 64 → UInt8)
    (pollHyp : SingleCorePollModeHyp),
    virtioRecyclePrecond init pollHyp →
    let cfg : DmaConfig :=
      { usedRingBase := none, availRingBase := some init.rdi,
        mmioNotifyAddr := none, devOracle := devOracle }
    let writable : List MemRange :=
      [(init.rdi, AVAIL_RING_BYTES), (init.rsi, OWNER_TABLE_BYTES), (init.rdx, SHADOW_IDX_BYTES)]
    ∃ post : DmaPostState,
      execVirtioDmaAbi cfg bytes writable 24 init = some post ∧
      (post.abi.rax = 1#64 → dmaReleaseBarrierOrdered post.trace)

/-- **Flagship Theorem 2 (`virtio_rx_recycle_avail_sound`)**:
For EVERY initial state `init`, EVERY `desc_id = init.rcx`, and EVERY valid `SingleCorePollModeHyp`:
1. Out-of-range `desc_id >= 256` (including negative `int64_t`) returns `-1`, zero mutations, empty trace.
2. Already device-owned (`owner[desc_id] != 0`) returns `-2`, zero mutations, empty trace.
3. Valid CPU-owned `desc_id < 256` returns `1`, flips ONLY `owner[desc_id] : 0 → 1` (`cpu → device`),
   writes `avail->ring[slot] = (u16)desc_id`, issues hardware **`sfence` (`dmaReleaseBarrier`)**
   STRICTLY AFTER `writeAvailRing` and STRICTLY BEFORE `writeAvailIdx`, writes
   `avail->idx = (u16)((shadowAvail + 1) % 65536)` (exact `65535 → 0` wraparound!), updates
   `*shadow_avail_idx`, preserves frame outside `[avail_ring, owner_table, shadow_avail_idx]`,
   and preserves all 6 callee-saved GPRs + `rsp = rsp0 + 8` with zero red-zone accesses! -/
theorem virtio_rx_recycle_avail_sound
    (init : MemAbiInitState)
    (devOracle : Nat → BitVec 64 → UInt8)
    (pollHyp : SingleCorePollModeHyp)
    (hpre : virtioRecyclePrecond init pollHyp) :
    let availBase := init.rdi
    let ownerBase := init.rsi
    let shadowBase := init.rdx
    let descId := init.rcx
    let cfg : DmaConfig :=
      { usedRingBase := none, availRingBase := some availBase,
        mmioNotifyAddr := none, devOracle := devOracle }
    let writable : List MemRange :=
      [(availBase, AVAIL_RING_BYTES), (ownerBase, OWNER_TABLE_BYTES), (shadowBase, SHADOW_IDX_BYTES)]
    let shadowAvail := readU16 init.mem0 shadowBase
    let slot := shadowAvail.toNat % 256
    let ringAddr := availBase + BitVec.ofNat 64 (4 + 2 * slot)
    let nextAvail16 : BitVec 16 := BitVec.ofNat 16 ((shadowAvail.toNat + 1) % 65536)
    let nextAvail64 : BitVec 64 := BitVec.ofNat 64 ((shadowAvail.toNat + 1) % 65536)
    ∃ post : DmaPostState,
      execVirtioDmaAbi cfg virtioRxRecycleAvailBytes writable 24 init = some post ∧
      memFramePreserved init.mem0 post.abi.mem writable ∧
      post.abi.rbx = init.rbx0 ∧
      post.abi.rbp = init.rbp0 ∧
      post.abi.r12 = init.r12_0 ∧
      post.abi.r13 = init.r13_0 ∧
      post.abi.r14 = init.r14_0 ∧
      post.abi.r15 = init.r15_0 ∧
      post.abi.rsp = init.rsp0 + 8#64 ∧
      post.abi.retPc = init.retAddr ∧
      (256 ≤ descId.toNat →
        post.abi.rax = (-1 : BitVec 64) ∧ post.abi.mem = init.mem0 ∧ post.trace = []) ∧
      (descId.toNat < 256 → init.mem0 (ownerBase + descId) ≠ 0 →
        post.abi.rax = (-2 : BitVec 64) ∧ post.abi.mem = init.mem0 ∧ post.trace = []) ∧
      (∀ hIdLt : descId.toNat < 256, init.mem0 (ownerBase + descId) = 0 →
        post.abi.rax = 1#64 ∧
        post.trace = [.writeAvailRing slot ringAddr (BitVec.extractLsb' 0 16 descId),
                      .dmaReleaseBarrier,
                      .writeAvailIdx (availBase + 2#64) nextAvail16] ∧
        dmaReleaseBarrierOrdered post.trace ∧
        post.abi.mem (ownerBase + descId) = 1 ∧
        (∀ j : Fin 256, j.val ≠ descId.toNat →
          post.abi.mem (ownerBase + BitVec.ofNat 64 j.val) =
            init.mem0 (ownerBase + BitVec.ofNat 64 j.val)) ∧
        ownerTableOf post.abi.mem ownerBase =
          updateOwner (ownerTableOf init.mem0 ownerBase) ⟨descId.toNat, hIdLt⟩ .device ∧
        readU16 post.abi.mem ringAddr = BitVec.extractLsb' 0 16 descId ∧
        readU16 post.abi.mem (availBase + 2#64) = nextAvail16 ∧
        readU64 post.abi.mem shadowBase = nextAvail64) := by
  intro availBase ownerBase shadowBase descId cfg writable shadowAvail slot ringAddr nextAvail16 nextAvail64
  rcases hpre with ⟨_, hnwA, hnwO, hnwSh, hnwRZ, hdAO, hdASh, hdOSh, hdARZ, hdORZ, hdShRZ⟩
  let availR  : MemRange := (availBase, AVAIL_RING_BYTES)
  let ownerR  : MemRange := (ownerBase, OWNER_TABLE_BYTES)
  let shadowR : MemRange := (shadowBase, SHADOW_IDX_BYTES)
  let rzR     : MemRange := (init.rsp0 - 128#64, 128#64)
  have hdec := decodeVirtioDmaProgram_recycle
  by_cases hIdLt : descId.toNat < 256
  · have hJaeFalse : evalCond .ae (subFlags descId (signExt32To64 0x100)) = some false := by
      rw [signExt32To64_256, evalCond_ae_subFlags64]
      have h256 : (256#64 : BitVec 64).toNat = 256 := rfl
      rw [h256]; simp [show ¬ (256 ≤ descId.toNat) by omega]
    have hDescBvEq : descId = BitVec.ofNat 64 descId.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
    have hInO_id : inRangeSpanB (ownerBase + descId) 1 ownerR = true := by
      rw [hDescBvEq]; exact inRangeSpanB_add_of_bounds ownerBase descId.toNat 1 256 (by omega) (by omega)
    have hNotRZ_o : inRangeSpanB (ownerBase + descId) 1 rzR = false :=
      not_inRangeSpanB_of_disjoint ownerR rzR _ 1 (by omega) (by omega) hnwO hnwRZ hdORZ hInO_id
    let ownerByte : UInt8 := init.mem0 (ownerBase + descId)
    have hStepTo0f : ∀ f,
        execVirtioDmaLoop cfg (f + 5) recycleDecoded 0x00 init.retAddr (initDmaState writable init) =
        let st0f : DmaState :=
          { memSt := { initMemStateFromAbi writable init with
                       rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                       flags := logicFlags (BitVec.zeroExtend 32 ownerByte.toBitVec &&&
                                            BitVec.zeroExtend 32 ownerByte.toBitVec) },
            dmaReadSeq := 0, traceRev := [], redZoneClean := true }
        execVirtioDmaLoop cfg (f + 1) recycleDecoded 0x0f init.retAddr st0f := by
      intro f
      rw [show f + 5 = (f + 4) + 1 by omega]
      rw [step_cmp64Imm (by rfl : findVirtioInstr recycleDecoded 0x00 =
            some ⟨0x00, 0x07, .cmp64Imm .rcx (signExt32To64 0x100)⟩)]
      simp only [initDmaState, getReg64]
      rw [show f + 4 = (f + 3) + 1 by omega]
      rw [step_jcc (by rfl : findVirtioInstr recycleDecoded 0x07 = some ⟨0x07, 0x09, .jcc .ae 0x44⟩) hJaeFalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show f + 3 = (f + 2) + 1 by omega]
      rw [step_loadZx8 (by rfl : findVirtioInstr recycleDecoded 0x09 =
            some ⟨0x09, 0x0d, .loadZx8 .rax { base := some .rsi, index := some (.rcx, 0), disp := none }⟩)]
      have hreadOwn : ∀ fls, readMem8Dma cfg
          { memSt := { initMemStateFromAbi writable init with flags := fls },
            dmaReadSeq := 0, traceRev := [], redZoneClean := true }
          { base := some .rsi, index := some (.rcx, 0), disp := none } =
          (ownerByte.toBitVec,
           { memSt := { initMemStateFromAbi writable init with flags := fls },
             dmaReadSeq := 0, traceRev := [], redZoneClean := true }) := by
        intro fls; unfold readMem8Dma
        simp only [cfg, evalMemAddr, getReg64, initMemStateFromAbi, targetsUsedRing,
          isRedZoneAccess, canReadCaller, writable, inAnyRangeSpanB, hInO_id, hNotRZ_o,
          Bool.or_false, Bool.or_true, Bool.true_or, Bool.not_true, Bool.not_false, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte, readU8Bv, ownerBase, descId, ownerByte, ownerR, rzR]
      dsimp only; rw [hreadOwn]
      rw [show f + 2 = (f + 1) + 1 by omega]
      rw [step_test32RR (by rfl : findVirtioInstr recycleDecoded 0x0d = some ⟨0x0d, 0x0f, .test32RR .rax .rax⟩)]
      simp only [setReg64, getReg32, getReg64, extract32_zext64_8]
    by_cases hOwn0 : ownerByte = 0
    · -- Case 3: Valid CPU-owned descriptor -> recycle to avail ring with `sfence`!
      have hJneFalse : evalCond .ne (logicFlags (BitVec.zeroExtend 32 ownerByte.toBitVec &&&
                                                 BitVec.zeroExtend 32 ownerByte.toBitVec)) = some false := by
        rw [evalCond_ne_logicFlags32_self, hOwn0]; rfl
      have hSlotLt : slot < 256 := Nat.mod_lt _ (by omega)
      have hInSh_2 : inRangeSpanB shadowBase 2 shadowR = true := by
        have h := inRangeSpanB_add_of_bounds shadowBase 0 2 8 (by omega) (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
        exact h
      have hInSh_8 : inRangeSpanB shadowBase 8 shadowR = true := by
        have h := inRangeSpanB_add_of_bounds shadowBase 0 8 8 (by omega) (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
        exact h
      have hNotRZ_sh2 : inRangeSpanB shadowBase 2 rzR = false :=
        not_inRangeSpanB_of_disjoint shadowR rzR _ 2 (by omega) (by omega) hnwSh hnwRZ hdShRZ hInSh_2
      have hNotRZ_sh8 : inRangeSpanB shadowBase 8 rzR = false :=
        not_inRangeSpanB_of_disjoint shadowR rzR _ 8 (by omega) (by omega) hnwSh hnwRZ hdShRZ hInSh_8
      have hInA_ring : inRangeSpanB ringAddr 2 availR = true :=
        inRangeSpanB_add_of_bounds availBase (4 + 2 * slot) 2 516 (by omega) (by omega)
      have hNotRZ_ring : inRangeSpanB ringAddr 2 rzR = false :=
        not_inRangeSpanB_of_disjoint availR rzR _ 2 (by omega) (by omega) hnwA hnwRZ hdARZ hInA_ring
      have hInA_idx : inRangeSpanB (availBase + 2#64) 2 availR = true :=
        inRangeSpanB_add_of_bounds availBase 2 2 516 (by omega) (by omega)
      have hNotRZ_aidx : inRangeSpanB (availBase + 2#64) 2 rzR = false :=
        not_inRangeSpanB_of_disjoint availR rzR _ 2 (by omega) (by omega) hnwA hnwRZ hdARZ hInA_idx
      have hOff_ring : (ringAddr - availBase).toNat = 4 + 2 * slot := by
        have : ringAddr - availBase = BitVec.ofNat 64 (4 + 2 * slot) := by dsimp only [ringAddr]; bv_omega
        rw [this, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hOff_aidx : (availBase + 2#64 - availBase).toNat = 2 := by
        have : availBase + 2#64 - availBase = 2#64 := by bv_omega
        rw [this]; rfl
      have hRingAddrEq : availBase + (BitVec.ofNat 64 slot <<< 1#64) + 4#64 = ringAddr := by
        rw [bv64_zext_u32_shl1 slot hSlotLt]
        dsimp only [ringAddr]
        have h4 : BitVec.ofNat 64 (4 + 2 * slot) = BitVec.ofNat 64 (2 * slot) + 4#64 := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; omega
        rw [h4, BitVec.add_assoc]
      have hSlotBv : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 shadowAvail &&& 0xff#32) = BitVec.ofNat 64 slot := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, bv32_and_ff_toNat, BitVec.toNat_ofNat]
      have hNextEq : BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 shadowAvail + 1#32) &&& 0xffff#32) = nextAvail64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, bv32_inc_and_ffff_toNat]
        simp only [nextAvail64, BitVec.toNat_ofNat]
      have hNext16Eq : BitVec.extractLsb' 0 16 nextAvail64 = nextAvail16 := by
        apply BitVec.eq_of_toNat_eq
        simp only [nextAvail64, nextAvail16, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
        rw [Nat.mod_eq_of_lt (by omega : (shadowAvail.toNat + 1) % 65536 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : (shadowAvail.toNat + 1) % 65536 < 65536)]
      let mem1 : Mem := writeU8Bv init.mem0 (ownerBase + descId) 1#8
      let mem2 : Mem := writeU16 mem1 ringAddr (BitVec.extractLsb' 0 16 descId)
      let mem3 : Mem := writeU16 mem2 (availBase + 2#64) nextAvail16
      let mem4 : Mem := writeU64 mem3 shadowBase nextAvail64
      have hReadSh1 : readU16 mem1 shadowBase = shadowAvail := by
        unfold readU16 shadowAvail
        have hne0 : shadowBase ≠ ownerBase + descId := by
          rw [hDescBvEq]
          have hr0 : inRange shadowBase shadowR := by
            have h := inRange_of_add_lt shadowBase 0 8 (by omega) (by omega)
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
            exact h
          exact bytes_ne_of_disjoint_ranges hnwSh hnwO (rangesDisjointB_symm ownerR shadowR hdOSh)
            hr0 (inRange_of_add_lt ownerBase descId.toNat 256 (by omega) hIdLt)
        have hne1 : shadowBase + 1#64 ≠ ownerBase + descId := by
          rw [hDescBvEq]
          exact bytes_ne_of_disjoint_ranges hnwSh hnwO (rangesDisjointB_symm ownerR shadowR hdOSh)
            (inRange_of_add_lt shadowBase 1 8 (by omega) (by omega))
            (inRange_of_add_lt ownerBase descId.toNat 256 (by omega) hIdLt)
        dsimp only [mem1]
        rw [writeU8Bv_ne _ _ _ _ hne0, writeU8Bv_ne _ _ _ _ hne1]
        rfl
      let trFinal : List DmaEvent :=
        [.writeAvailRing slot ringAddr (BitVec.extractLsb' 0 16 descId),
         .dmaReleaseBarrier,
         .writeAvailIdx (availBase + 2#64) nextAvail16]
      have hExec : execVirtioDmaAbi cfg virtioRxRecycleAvailBytes writable 24 init =
          some {
            abi := { rax := 1#64, rbx := init.rbx0, rbp := init.rbp0,
                     r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
                     rsp := init.rsp0 + 8#64, retPc := init.retAddr,
                     flags := logicFlags ((BitVec.zeroExtend 32 shadowAvail + 1#32) &&& 0xffff#32),
                     mem := mem4 },
            trace := trFinal,
            dmaReadSeq := 0 } := by
        unfold execVirtioDmaAbi; rw [hdec]; dsimp only
        change execVirtioDmaLoop cfg (19 + 5) recycleDecoded 0x00 init.retAddr (initDmaState writable init) = _
        rw [hStepTo0f 19]
        dsimp only
        rw [step_jcc (by rfl : findVirtioInstr recycleDecoded 0x0f = some ⟨0x0f, 0x11, .jcc .ne 0x4c⟩) hJneFalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change execVirtioDmaLoop cfg (18 + 1) _ _ _ _ = _
        rw [step_store8Imm (by rfl : findVirtioInstr recycleDecoded 0x11 =
              some ⟨0x11, 0x15, .store8Imm { base := some .rsi, index := some (.rcx, 0), disp := none } 1#8⟩)]
        have hW1 : ∀ fls, writeMem8Dma
            { memSt := { initMemStateFromAbi writable init with
                         rax := BitVec.zeroExtend 64 ownerByte.toBitVec, flags := fls },
              dmaReadSeq := 0, traceRev := [], redZoneClean := true }
            { base := some .rsi, index := some (.rcx, 0), disp := none } 1#8 =
            { memSt := { initMemStateFromAbi writable init with
                         rax := BitVec.zeroExtend 64 ownerByte.toBitVec, flags := fls, mem := mem1 },
              dmaReadSeq := 0, traceRev := [], redZoneClean := true } := by
          intro fls; unfold writeMem8Dma
          simp only [evalMemAddr, getReg64, initMemStateFromAbi, isRedZoneAccess, writable,
            inAnyRangeSpanB, hInO_id, hNotRZ_o, Bool.or_false, Bool.or_true, Bool.true_or,
            Bool.not_false, Bool.not_true, Bool.and_true, writeU8BvCond, writeU8Cond_true,
            ownerBase, descId, ownerR, rzR, mem1, writeU8Bv]
        rw [hW1]
        change execVirtioDmaLoop cfg (17 + 1) _ _ _ _ = _
        rw [step_loadZx16 (by rfl : findVirtioInstr recycleDecoded 0x15 =
              some ⟨0x15, 0x19, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩)]
        have hRsh : ∀ fls, readMem16Dma cfg
            { memSt := { initMemStateFromAbi writable init with
                         rax := BitVec.zeroExtend 64 ownerByte.toBitVec, flags := fls, mem := mem1 },
              dmaReadSeq := 0, traceRev := [], redZoneClean := true }
            { base := some .rdx, index := none, disp := none } =
            (shadowAvail,
             { memSt := { initMemStateFromAbi writable init with
                          rax := BitVec.zeroExtend 64 ownerByte.toBitVec, flags := fls, mem := mem1 },
               dmaReadSeq := 0, traceRev := [], redZoneClean := true }) := by
          intro fls; unfold readMem16Dma
          simp only [cfg, evalMemAddr, getReg64, initMemStateFromAbi, isRedZoneAccess, canReadCaller,
            writable, inAnyRangeSpanB, hInSh_2, hNotRZ_sh2, Bool.or_false, Bool.or_true,
            Bool.not_true, Bool.not_false, Bool.and_true, hReadSh1, shadowBase, shadowR, rzR]
        dsimp only; rw [hRsh]
        change execVirtioDmaLoop cfg (16 + 1) _ _ _ _ = _
        rw [step_mov32RR (by rfl : findVirtioInstr recycleDecoded 0x19 = some ⟨0x19, 0x1c, .mov32RR .r9 .r8⟩)]
        change execVirtioDmaLoop cfg (15 + 1) _ _ _ _ = _
        rw [step_and32Imm (by rfl : findVirtioInstr recycleDecoded 0x1c = some ⟨0x1c, 0x23, .and32Imm .r9 0xff#32⟩)]
        simp only [setReg32, setReg64, getReg32, getReg64, extract32_zext64_16, extract32_zext64_32, hSlotBv]
        change execVirtioDmaLoop cfg (14 + 1) _ _ _ _ = _
        rw [step_store16 (by rfl : findVirtioInstr recycleDecoded 0x23 =
              some ⟨0x23, 0x29, .store16 { base := some .rdi, index := some (.r9, 1), disp := some 4#64 } .rcx⟩)]
        have hW2 : ∀ fls, writeMem16Dma cfg
            { memSt := { initMemStateFromAbi writable init with
                         rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                         r8 := BitVec.zeroExtend 64 shadowAvail, r9 := BitVec.ofNat 64 slot,
                         flags := fls, mem := mem1 },
              dmaReadSeq := 0, traceRev := [], redZoneClean := true }
            { base := some .rdi, index := some (.r9, 1), disp := some 4#64 }
            (BitVec.extractLsb' 0 16 descId) =
            { memSt := { initMemStateFromAbi writable init with
                         rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                         r8 := BitVec.zeroExtend 64 shadowAvail, r9 := BitVec.ofNat 64 slot,
                         flags := fls, mem := mem2 },
              dmaReadSeq := 0,
              traceRev := [.writeAvailRing slot ringAddr (BitVec.extractLsb' 0 16 descId)],
              redZoneClean := true } := by
          intro fls; unfold writeMem16Dma
          simp only [cfg, evalMemAddr, getReg64, initMemStateFromAbi, hRingAddrEq,
            isRedZoneAccess, writable, inAnyRangeSpanB, hInA_ring, hNotRZ_ring, hOff_ring,
            Bool.or_false, Bool.true_or, Bool.not_false, Bool.not_true, Bool.and_true,
            ↓reduceIte, writeU16Cond, writeU8BvCond, writeU8Cond_true,
            availBase, ringAddr, availR, rzR, mem2, writeU16, writeU8Bv]
          have hne2 : (4 + 2 * slot == 2) = false := by
            apply beq_false_of_ne; omega
          have hcond : (4 ≤ 4 + 2 * slot && 4 + 2 * slot < 516 && (4 + 2 * slot - 4) % 2 == 0) = true := by
            have : 4 ≤ 4 + 2 * slot := by omega
            have : 4 + 2 * slot < 516 := by omega
            have : (4 + 2 * slot - 4) % 2 = 0 := by omega
            simp [*]
          have hdiv : (4 + 2 * slot - 4) / 2 = slot := by omega
          simp only [hne2, Bool.false_eq_true, ↓reduceIte, hcond, hdiv]
        simp only [getReg16, getReg64]
        rw [show BitVec.extractLsb' 0 16 (initMemStateFromAbi writable init).rcx =
                 BitVec.extractLsb' 0 16 descId from rfl, hW2]
        change execVirtioDmaLoop cfg (13 + 1) _ _ _ _ = _
        rw [step_sfence (by rfl : findVirtioInstr recycleDecoded 0x29 = some ⟨0x29, 0x2c, .sfence⟩)]
        change execVirtioDmaLoop cfg (12 + 1) _ _ _ _ = _
        rw [step_inc32R (by rfl : findVirtioInstr recycleDecoded 0x2c = some ⟨0x2c, 0x2f, .inc32R .r8⟩)]
        change execVirtioDmaLoop cfg (11 + 1) _ _ _ _ = _
        rw [step_and32Imm (by rfl : findVirtioInstr recycleDecoded 0x2f = some ⟨0x2f, 0x36, .and32Imm .r8 0xffff#32⟩)]
        simp only [setReg32, setReg64, getReg32, getReg64, extract32_zext64_16, extract32_zext64_32, hNextEq]
        change execVirtioDmaLoop cfg (10 + 1) _ _ _ _ = _
        rw [step_store16 (by rfl : findVirtioInstr recycleDecoded 0x36 =
              some ⟨0x36, 0x3b, .store16 { base := some .rdi, index := none, disp := some 2#64 } .r8⟩)]
        have hW3 : ∀ fls, writeMem16Dma cfg
            { memSt := { initMemStateFromAbi writable init with
                         rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                         r8 := nextAvail64, r9 := BitVec.ofNat 64 slot,
                         flags := fls, mem := mem2 },
              dmaReadSeq := 0,
              traceRev := [.dmaReleaseBarrier,
                           .writeAvailRing slot ringAddr (BitVec.extractLsb' 0 16 descId)],
              redZoneClean := true }
            { base := some .rdi, index := none, disp := some 2#64 } nextAvail16 =
            { memSt := { initMemStateFromAbi writable init with
                         rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                         r8 := nextAvail64, r9 := BitVec.ofNat 64 slot,
                         flags := fls, mem := mem3 },
              dmaReadSeq := 0,
              traceRev := [.writeAvailIdx (availBase + 2#64) nextAvail16,
                           .dmaReleaseBarrier,
                           .writeAvailRing slot ringAddr (BitVec.extractLsb' 0 16 descId)],
              redZoneClean := true } := by
          intro fls; unfold writeMem16Dma
          simp only [cfg, evalMemAddr, getReg64, initMemStateFromAbi,
            isRedZoneAccess, writable, inAnyRangeSpanB, hInA_idx, hNotRZ_aidx, hOff_aidx,
            Bool.or_false, Bool.true_or, Bool.not_false, Bool.not_true, Bool.and_true,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, writeU16Cond, writeU8BvCond, writeU8Cond_true,
            availBase, availR, rzR, mem3, writeU16, writeU8Bv]
        simp only [getReg16, getReg64, hNext16Eq]; rw [hW3]
        change execVirtioDmaLoop cfg (9 + 1) _ _ _ _ = _
        rw [step_store64 (by rfl : findVirtioInstr recycleDecoded 0x3b =
              some ⟨0x3b, 0x3e, .store64 { base := some .rdx, index := none, disp := none } .r8⟩)]
        have hW4 : ∀ fls, writeMem64Dma
            { memSt := { initMemStateFromAbi writable init with
                         rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                         r8 := nextAvail64, r9 := BitVec.ofNat 64 slot,
                         flags := fls, mem := mem3 },
              dmaReadSeq := 0,
              traceRev := [.writeAvailIdx (availBase + 2#64) nextAvail16,
                           .dmaReleaseBarrier,
                           .writeAvailRing slot ringAddr (BitVec.extractLsb' 0 16 descId)],
              redZoneClean := true }
            { base := some .rdx, index := none, disp := none } nextAvail64 =
            { memSt := { initMemStateFromAbi writable init with
                         rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                         r8 := nextAvail64, r9 := BitVec.ofNat 64 slot,
                         flags := fls, mem := mem4 },
              dmaReadSeq := 0,
              traceRev := [.writeAvailIdx (availBase + 2#64) nextAvail16,
                           .dmaReleaseBarrier,
                           .writeAvailRing slot ringAddr (BitVec.extractLsb' 0 16 descId)],
              redZoneClean := true } := by
          intro fls; unfold writeMem64Dma
          simp only [evalMemAddr, getReg64, initMemStateFromAbi, isRedZoneAccess, writable,
            inAnyRangeSpanB, hInSh_8, hNotRZ_sh8, Bool.or_false, Bool.or_true, Bool.not_false,
            Bool.not_true, Bool.and_true, writeU64Cond, writeU8BvCond, writeU8Cond_true,
            shadowBase, shadowR, rzR, mem4, writeU64, writeU8Bv]
        simp only [getReg64]; rw [hW4]
        change execVirtioDmaLoop cfg (8 + 1) _ _ _ _ = _
        rw [step_mov32Imm (by rfl : findVirtioInstr recycleDecoded 0x3e = some ⟨0x3e, 0x43, .mov32Imm .rax 1#32⟩)]
        change execVirtioDmaLoop cfg (7 + 1) _ _ _ _ = _
        rw [step_ret_ok (by rfl : findVirtioInstr recycleDecoded 0x43 = some ⟨0x43, 0x44, .ret⟩)
              rfl rfl rfl rfl rfl]
        rfl
      -- Post-state memory equalities
      have hOwnDisjA (i : Nat) (hi : i < 256) (off : Nat) (hoff : off < 516) :
          ownerBase + BitVec.ofNat 64 i ≠ availBase + BitVec.ofNat 64 off :=
        bytes_ne_of_disjoint_ranges hnwO hnwA (rangesDisjointB_symm availR ownerR hdAO)
          (inRange_of_add_lt ownerBase i 256 (by omega) hi)
          (inRange_of_add_lt availBase off 516 (by omega) hoff)
      have hOwnDisjSh (i : Nat) (hi : i < 256) (k : Nat) (hk : k < 8) :
          ownerBase + BitVec.ofNat 64 i ≠ shadowBase + BitVec.ofNat 64 k :=
        bytes_ne_of_disjoint_ranges hnwO hnwSh hdOSh
          (inRange_of_add_lt ownerBase i 256 (by omega) hi)
          (inRange_of_add_lt shadowBase k 8 (by omega) hk)
      have hADisjSh (off : Nat) (hoff : off < 516) (k : Nat) (hk : k < 8) :
          availBase + BitVec.ofNat 64 off ≠ shadowBase + BitVec.ofNat 64 k :=
        bytes_ne_of_disjoint_ranges hnwA hnwSh hdASh
          (inRange_of_add_lt availBase off 516 (by omega) hoff)
          (inRange_of_add_lt shadowBase k 8 (by omega) hk)
      have hMem4_owner (i : Nat) (hi : i < 256) :
          mem4 (ownerBase + BitVec.ofNat 64 i) = mem1 (ownerBase + BitVec.ofNat 64 i) := by
        dsimp only [mem4, mem3, mem2]
        have h3eq : availBase + 2#64 + 1#64 = availBase + BitVec.ofNat 64 3 := by bv_omega
        have h5eq : ringAddr + 1#64 = availBase + BitVec.ofNat 64 (5 + 2 * slot) := by
          dsimp only [ringAddr]; bv_omega
        rw [writeU64_at_ne _ _ _ _ (fun k hk => hOwnDisjSh i hi k hk),
            writeU16_at_ne _ _ _ _
              (hOwnDisjA i hi 2 (by omega))
              (by rw [h3eq]; exact hOwnDisjA i hi 3 (by omega)),
            writeU16_at_ne _ _ _ _
              (hOwnDisjA i hi (4 + 2 * slot) (by omega))
              (by rw [h5eq]; exact hOwnDisjA i hi (5 + 2 * slot) (by omega))]
      have hOwnFlip : mem4 (ownerBase + descId) = 1 := by
        have hm := hMem4_owner descId.toNat hIdLt
        rw [← hDescBvEq] at hm
        rw [hm]; exact writeU8Bv_eq _ _ _
      have hOwnOther : ∀ j : Fin 256, j.val ≠ descId.toNat →
          mem4 (ownerBase + BitVec.ofNat 64 j.val) = init.mem0 (ownerBase + BitVec.ofNat 64 j.val) := by
        intro j hj
        rw [hMem4_owner j.val j.isLt]
        dsimp only [mem1]; rw [hDescBvEq]
        apply writeU8Bv_ne
        intro heq
        have hbv : BitVec.ofNat 64 j.val = BitVec.ofNat 64 descId.toNat := by bv_omega
        have hnat := congrArg BitVec.toNat hbv
        simp only [BitVec.toNat_ofNat] at hnat
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
        exact hj hnat
      have hOwnMap : ownerTableOf mem4 ownerBase =
          updateOwner (ownerTableOf init.mem0 ownerBase) ⟨descId.toNat, hIdLt⟩ .device := by
        funext j
        by_cases hjeq : j = ⟨descId.toNat, hIdLt⟩
        · subst hjeq
          simp only [ownerTableOf, updateOwner, ↓reduceIte]
          rw [← hDescBvEq, hOwnFlip]; rfl
        · have hne : j.val ≠ descId.toNat := fun h => hjeq (Fin.ext h)
          simp only [ownerTableOf, updateOwner, hjeq, ↓reduceIte]
          rw [hOwnOther j hne]
      have hRingRead : readU16 mem4 ringAddr = BitVec.extractLsb' 0 16 descId := by
        dsimp only [mem4, mem3, mem2]
        rw [readU16_writeU64_disjoint _ _ _ _ (fun j k hj hk => by
              have hre : ringAddr + BitVec.ofNat 64 j = availBase + BitVec.ofNat 64 (4 + 2 * slot + j) := by
                dsimp only [ringAddr]; bv_omega
              rw [hre]; exact hADisjSh (4 + 2 * slot + j) (by omega) k hk),
            readU16_writeU16_disjoint _ _ _ _ (fun j k hj hk => by
              intro heq
              have hbv : BitVec.ofNat 64 (4 + 2 * slot + j) = BitVec.ofNat 64 (2 + k) := by
                dsimp only [ringAddr] at heq; bv_omega
              have hnat := congrArg BitVec.toNat hbv
              simp only [BitVec.toNat_ofNat] at hnat
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
              omega),
            readU16_writeU16_self]
      have hIdxRead : readU16 mem4 (availBase + 2#64) = nextAvail16 := by
        dsimp only [mem4, mem3]
        rw [readU16_writeU64_disjoint _ _ _ _ (fun j k hj hk => by
              have hre : availBase + 2#64 + BitVec.ofNat 64 j = availBase + BitVec.ofNat 64 (2 + j) := by bv_omega
              rw [hre]; exact hADisjSh (2 + j) (by omega) k hk),
            readU16_writeU16_self]
      have hShRead : readU64 mem4 shadowBase = nextAvail64 := by
        dsimp only [mem4]; exact readU64_writeU64_self _ _ _
      have hOrd : dmaReleaseBarrierOrdered trFinal :=
        ⟨0, 1, 2, slot, ringAddr, BitVec.extractLsb' 0 16 descId, availBase + 2#64, nextAvail16,
         by omega, by omega, rfl, rfl, rfl⟩
      refine ⟨_, hExec, execVirtioDmaAbi_frame_preserved hExec,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro hge; omega
      · intro _ hne; exact absurd hOwn0 hne
      · intro _ _
        exact ⟨rfl, rfl, hOrd, hOwnFlip, hOwnOther, hOwnMap, hRingRead, hIdxRead, hShRead⟩
    · -- Case 2: Already device-owned (owner != 0) -> return -2, mem untouched, trace = []!
      have hJneTrue : evalCond .ne (logicFlags (BitVec.zeroExtend 32 ownerByte.toBitVec &&&
                                                BitVec.zeroExtend 32 ownerByte.toBitVec)) = some true := by
        rw [evalCond_ne_logicFlags32_self]
        have hne32 : BitVec.zeroExtend 32 ownerByte.toBitVec ≠ 0#32 := by
          intro heq; apply hOwn0
          apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          have h1 := congrArg BitVec.toNat heq
          have hb := ownerByte.toBitVec.isLt
          simp only [BitVec.toNat_setWidth] at h1
          rw [Nat.mod_eq_of_lt (by omega)] at h1
          exact h1
        simp [bne, beq_false_of_ne hne32]
      have hExec : execVirtioDmaAbi cfg virtioRxRecycleAvailBytes writable 24 init =
          some {
            abi := { rax := (-2 : BitVec 64), rbx := init.rbx0, rbp := init.rbp0,
                     r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
                     rsp := init.rsp0 + 8#64, retPc := init.retAddr,
                     flags := logicFlags (BitVec.zeroExtend 32 ownerByte.toBitVec &&&
                                          BitVec.zeroExtend 32 ownerByte.toBitVec),
                     mem := init.mem0 },
            trace := [], dmaReadSeq := 0 } := by
        unfold execVirtioDmaAbi; rw [hdec]; dsimp only
        change execVirtioDmaLoop cfg (19 + 5) recycleDecoded 0x00 init.retAddr (initDmaState writable init) = _
        rw [hStepTo0f 19]
        dsimp only
        rw [step_jcc (by rfl : findVirtioInstr recycleDecoded 0x0f = some ⟨0x0f, 0x11, .jcc .ne 0x4c⟩) hJneTrue]
        simp only [↓reduceIte]
        change execVirtioDmaLoop cfg (18 + 1) _ _ _ _ = _
        rw [step_mov64Imm (by rfl : findVirtioInstr recycleDecoded 0x4c =
              some ⟨0x4c, 0x53, .mov64Imm .rax (signExt32To64 0xfffffffe)⟩)]
        change execVirtioDmaLoop cfg (17 + 1) _ _ _ _ = _
        rw [step_ret_ok (by rfl : findVirtioInstr recycleDecoded 0x53 = some ⟨0x53, 0x54, .ret⟩)
              rfl rfl rfl rfl rfl]
        simp [setReg64]
      refine ⟨_, hExec, memFramePreserved_refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro hge; omega
      · intro _ _; exact ⟨rfl, rfl, rfl⟩
      · intro _ h0; exact absurd h0 hOwn0
  · -- Case 1: desc_id >= 256 (or negative int64_t) -> return -1, mem untouched, trace = []!
    have hJaeTrue : evalCond .ae (subFlags descId (signExt32To64 0x100)) = some true := by
      rw [signExt32To64_256, evalCond_ae_subFlags64]
      have h256 : (256#64 : BitVec 64).toNat = 256 := rfl
      rw [h256]; simp [show 256 ≤ descId.toNat by omega]
    have hExec : execVirtioDmaAbi cfg virtioRxRecycleAvailBytes writable 24 init =
        some {
          abi := { rax := (-1 : BitVec 64), rbx := init.rbx0, rbp := init.rbp0,
                   r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
                   rsp := init.rsp0 + 8#64, retPc := init.retAddr,
                   flags := subFlags descId (signExt32To64 0x100), mem := init.mem0 },
          trace := [], dmaReadSeq := 0 } := by
      unfold execVirtioDmaAbi; rw [hdec]; dsimp only
      change execVirtioDmaLoop cfg (23 + 1) recycleDecoded 0x00 init.retAddr (initDmaState writable init) = _
      rw [step_cmp64Imm (by rfl : findVirtioInstr recycleDecoded 0x00 =
            some ⟨0x00, 0x07, .cmp64Imm .rcx (signExt32To64 0x100)⟩)]
      simp only [initDmaState, initMemStateFromAbi, getReg64]
      change execVirtioDmaLoop cfg (22 + 1) _ _ _ _ = _
      rw [step_jcc (by rfl : findVirtioInstr recycleDecoded 0x07 = some ⟨0x07, 0x09, .jcc .ae 0x44⟩) hJaeTrue]
      simp only [↓reduceIte]
      change execVirtioDmaLoop cfg (21 + 1) _ _ _ _ = _
      rw [step_mov64Imm (by rfl : findVirtioInstr recycleDecoded 0x44 =
            some ⟨0x44, 0x4b, .mov64Imm .rax (signExt32To64 0xffffffff)⟩)]
      change execVirtioDmaLoop cfg (20 + 1) _ _ _ _ = _
      rw [step_ret_ok (by rfl : findVirtioInstr recycleDecoded 0x4b = some ⟨0x4b, 0x4c, .ret⟩)
            rfl rfl rfl rfl rfl]
      simp only [setReg64, signExt32To64_neg1]
      rfl
    refine ⟨_, hExec, memFramePreserved_refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro _; exact ⟨rfl, rfl, rfl⟩
    · intro hlt; exact absurd hlt hIdLt
    · intro hlt; exact absurd hlt hIdLt

theorem virtio_rx_recycle_avail_is_safe :
    virtioRecycleAvailSafe virtioRxRecycleAvailBytes := by
  intro init devOracle pollHyp hpre
  rcases virtio_rx_recycle_avail_sound init devOracle pollHyp hpre with
    ⟨post, hexec, _, _, _, _, _, _, _, _, _, hC1, hC2, hC3⟩
  refine ⟨post, hexec, ?_⟩
  intro hrax
  by_cases hId : init.rcx.toNat < 256
  · by_cases hOwn : init.mem0 (init.rsi + init.rcx) = 0
    · exact (hC3 hId hOwn).2.2.1
    · have h2 := (hC2 hId hOwn).1; rw [h2] at hrax; exact absurd hrax (by decide)
  · have h1 := (hC1 (by omega)).1; rw [h1] at hrax; exact absurd hrax (by decide)

/-! ### 6.3 Full-Cycle Compositional Ownership Conservation & Footprint Isolation Theorems -/

/-- Abstract verified packet-processing stage with explicit **packet-buffer footprint isolation**:
each descriptor `d : Fin 256` owns a non-wrapping packet buffer `[pktBufBase d, pktBufBase d + pktBufCap d)`
that is pairwise disjoint from all other descriptor buffers (`d1 ≠ d2`) and disjoint from
`owner_table`, `avail_ring`, `used_ring`, `shadow_avail_idx`, and `state_out`.
When processing the selected CPU-owned descriptor `d` (`owner1 d = .cpu`), `step` may mutate ONLY
bytes inside `[pktBufBase d, pktBufBase d + pktBufCap d)`: every byte outside that range retains
its exact pre-step value (`preserves_outside_pkt_buf`). -/
structure VerifiedPktProcessor
    (usedBase availBase ownerBase shadowBase stateOutBase : BitVec 64) where
  pktBufBase : Fin 256 → BitVec 64
  pktBufCap  : Fin 256 → BitVec 64
  step : Mem → (d : Fin 256) → (pktLen : BitVec 64) → Mem
  pktBufNoWrap : ∀ d : Fin 256, noWrapB (pktBufBase d, pktBufCap d) = true
  pktBufPairwiseDisjoint : ∀ d1 d2 : Fin 256, d1 ≠ d2 →
    rangesDisjointB (pktBufBase d1, pktBufCap d1) (pktBufBase d2, pktBufCap d2) = true
  pktBufDisjointOwner : ∀ d : Fin 256,
    rangesDisjointB (pktBufBase d, pktBufCap d) (ownerBase, OWNER_TABLE_BYTES) = true
  pktBufDisjointAvail : ∀ d : Fin 256,
    rangesDisjointB (pktBufBase d, pktBufCap d) (availBase, AVAIL_RING_BYTES) = true
  pktBufDisjointUsed : ∀ d : Fin 256,
    rangesDisjointB (pktBufBase d, pktBufCap d) (usedBase, USED_RING_BYTES) = true
  pktBufDisjointShadow : ∀ d : Fin 256,
    rangesDisjointB (pktBufBase d, pktBufCap d) (shadowBase, SHADOW_IDX_BYTES) = true
  pktBufDisjointStateOut : ∀ d : Fin 256,
    rangesDisjointB (pktBufBase d, pktBufCap d) (stateOutBase, STATE_OUT_BYTES) = true
  preserves_outside_pkt_buf : ∀ m d len a,
    ¬ inRange a (pktBufBase d, pktBufCap d) → step m d len a = m a

theorem VerifiedPktProcessor.preservesOwner
    {usedBase availBase ownerBase shadowBase stateOutBase : BitVec 64}
    (proc : VerifiedPktProcessor usedBase availBase ownerBase shadowBase stateOutBase)
    (hnwO : noWrapB (ownerBase, OWNER_TABLE_BYTES) = true)
    (m : Mem) (d : Fin 256) (len : BitVec 64) (j : Fin 256) :
    proc.step m d len (ownerBase + BitVec.ofNat 64 j.val) =
      m (ownerBase + BitVec.ofNat 64 j.val) := by
  apply proc.preserves_outside_pkt_buf
  intro hInPkt
  have hInOwn : inRange (ownerBase + BitVec.ofNat 64 j.val) (ownerBase, OWNER_TABLE_BYTES) :=
    inRange_of_add_lt ownerBase j.val 256 (by omega) j.isLt
  exact rangesDisjointB_sound _ _ _ (proc.pktBufNoWrap d) hnwO (proc.pktBufDisjointOwner d) hInPkt hInOwn

theorem VerifiedPktProcessor.preservesAvail
    {usedBase availBase ownerBase shadowBase stateOutBase : BitVec 64}
    (proc : VerifiedPktProcessor usedBase availBase ownerBase shadowBase stateOutBase)
    (hnwA : noWrapB (availBase, AVAIL_RING_BYTES) = true)
    (m : Mem) (d : Fin 256) (len : BitVec 64) (a : BitVec 64)
    (ha : inRange a (availBase, AVAIL_RING_BYTES)) :
    proc.step m d len a = m a := by
  apply proc.preserves_outside_pkt_buf
  intro hInPkt
  exact rangesDisjointB_sound _ _ _ (proc.pktBufNoWrap d) hnwA (proc.pktBufDisjointAvail d) hInPkt ha

theorem VerifiedPktProcessor.preservesUsed
    {usedBase availBase ownerBase shadowBase stateOutBase : BitVec 64}
    (proc : VerifiedPktProcessor usedBase availBase ownerBase shadowBase stateOutBase)
    (hnwU : noWrapB (usedBase, USED_RING_BYTES) = true)
    (m : Mem) (d : Fin 256) (len : BitVec 64) (a : BitVec 64)
    (ha : inRange a (usedBase, USED_RING_BYTES)) :
    proc.step m d len a = m a := by
  apply proc.preserves_outside_pkt_buf
  intro hInPkt
  exact rangesDisjointB_sound _ _ _ (proc.pktBufNoWrap d) hnwU (proc.pktBufDisjointUsed d) hInPkt ha

theorem VerifiedPktProcessor.preservesShadow
    {usedBase availBase ownerBase shadowBase stateOutBase : BitVec 64}
    (proc : VerifiedPktProcessor usedBase availBase ownerBase shadowBase stateOutBase)
    (hnwSh : noWrapB (shadowBase, SHADOW_IDX_BYTES) = true)
    (m : Mem) (d : Fin 256) (len : BitVec 64) (a : BitVec 64)
    (ha : inRange a (shadowBase, SHADOW_IDX_BYTES)) :
    proc.step m d len a = m a := by
  apply proc.preserves_outside_pkt_buf
  intro hInPkt
  exact rangesDisjointB_sound _ _ _ (proc.pktBufNoWrap d) hnwSh (proc.pktBufDisjointShadow d) hInPkt ha

theorem VerifiedPktProcessor.preservesOtherPktBuf
    {usedBase availBase ownerBase shadowBase stateOutBase : BitVec 64}
    (proc : VerifiedPktProcessor usedBase availBase ownerBase shadowBase stateOutBase)
    (m : Mem) (d j : Fin 256) (len : BitVec 64) (a : BitVec 64)
    (hne : j ≠ d)
    (ha : inRange a (proc.pktBufBase j, proc.pktBufCap j)) :
    proc.step m d len a = m a := by
  apply proc.preserves_outside_pkt_buf
  intro hInPkt
  exact rangesDisjointB_sound _ _ _ (proc.pktBufNoWrap d) (proc.pktBufNoWrap j)
    (proc.pktBufPairwiseDisjoint d j hne.symm) hInPkt ha

/-- **Flagship Theorem 3 (`virtio_rx_full_cycle_ownership_conserved`)**:
Composes `virtio_rx_consume_validate` → `VerifiedPktProcessor` → `virtio_rx_recycle_avail`
for any valid device completion `(d, len)` under an arbitrary adversarial `devOracle`, proving:
1. Descriptor ownership invariant `#cpu_owned + #device_owned = 256` at EVERY stage (`0, 1, 2`).
2. `owner1 d = .cpu` during packet processing (zero CPU access while device-owned!).
3. Exact ownership round-trip conservation `owner2 = owner0`, `cpuOwnedCount owner2 = cpuOwnedCount owner0`,
   `deviceOwnedCount owner2 = deviceOwnedCount owner0`, never double-owned, well-formedness preserved.
4. Combined DMA safety & ordering (`zeroDoubleFetch`, `lfence` acquire, `sfence` release barrier)
   AND strict packet-buffer footprint isolation (zero writes outside `pktBuf d` during processing,
   zero writes to any device-owned descriptor buffer across all 3 stages)! -/
theorem virtio_rx_full_cycle_ownership_conserved
    (initConsume : MemAbiInitState)
    (availBase shadowBase : BitVec 64)
    (devOracle : Nat → BitVec 64 → UInt8)
    (pollHyp : SingleCorePollModeHyp)
    (proc : VerifiedPktProcessor initConsume.rdi availBase initConsume.rsi shadowBase initConsume.rdx)
    (hpreC : virtioConsumePrecond initConsume pollHyp)
    (hWf0 : ownerTableWellFormed initConsume.mem0 initConsume.rsi)
    -- Non-wrapping & disjointness for recycle stage
    (hnwA : noWrapB (availBase, AVAIL_RING_BYTES) = true)
    (hnwSh : noWrapB (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdAO : rangesDisjointB (availBase, AVAIL_RING_BYTES) (initConsume.rsi, OWNER_TABLE_BYTES) = true)
    (hdASh : rangesDisjointB (availBase, AVAIL_RING_BYTES) (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdOSh : rangesDisjointB (initConsume.rsi, OWNER_TABLE_BYTES) (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdARZ : rangesDisjointB (availBase, AVAIL_RING_BYTES) (initConsume.rsp0 - 128#64, 128#64) = true)
    (hdShRZ : rangesDisjointB (shadowBase, SHADOW_IDX_BYTES) (initConsume.rsp0 - 128#64, 128#64) = true)
    -- Valid completion witness from adversarial device oracle
    (hNonEmpty : readU16 (devOracle 0) (initConsume.rdi + 2#64) ≠ readU16 initConsume.mem0 initConsume.rdx)
    (hIdLt : (readU32 (devOracle 1) (initConsume.rdi + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256)))).toNat < 256)
    (hDevOwned : initConsume.mem0 (initConsume.rsi + BitVec.zeroExtend 64 (readU32 (devOracle 1) (initConsume.rdi + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256))))) = 1)
    (hLenOk : (BitVec.zeroExtend 64 (readU32 (devOracle 2) (initConsume.rdi + BitVec.ofNat 64 (8 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256))))).toInt ≤ initConsume.rcx.toInt) :
    let ownerBase := initConsume.rsi
    let elemId := readU32 (devOracle 1) (initConsume.rdi + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256)))
    let d : Fin 256 := ⟨elemId.toNat, hIdLt⟩
    let cfgC : DmaConfig :=
      { usedRingBase := some initConsume.rdi, availRingBase := none,
        mmioNotifyAddr := none, devOracle := devOracle }
    let cfgR : DmaConfig :=
      { usedRingBase := none, availRingBase := some availBase,
        mmioNotifyAddr := none, devOracle := devOracle }
    let writableC : List MemRange := [(ownerBase, OWNER_TABLE_BYTES), (initConsume.rdx, STATE_OUT_BYTES)]
    let writableR : List MemRange :=
      [(availBase, AVAIL_RING_BYTES), (ownerBase, OWNER_TABLE_BYTES), (shadowBase, SHADOW_IDX_BYTES)]
    ∃ (postC postR : DmaPostState),
      execVirtioDmaAbi cfgC virtioRxConsumeValidateBytes writableC 32 initConsume = some postC ∧
      postC.abi.rax = 1#64 ∧
      let pktLen := readU64 postC.abi.mem (initConsume.rdx + 16#64)
      let memProc := proc.step postC.abi.mem d pktLen
      let initRecycle : MemAbiInitState :=
        { initConsume with
          rdi := availBase, rsi := ownerBase, rdx := shadowBase,
          rcx := readU64 postC.abi.mem (initConsume.rdx + 8#64),
          mem0 := memProc }
      execVirtioDmaAbi cfgR virtioRxRecycleAvailBytes writableR 24 initRecycle = some postR ∧
      postR.abi.rax = 1#64 ∧
      let owner0 := ownerTableOf initConsume.mem0 ownerBase
      let owner1 := ownerTableOf memProc ownerBase
      let owner2 := ownerTableOf postR.abi.mem ownerBase
      -- 1. Ownership conservation at EVERY stage
      cpuOwnedCount owner0 + deviceOwnedCount owner0 = 256 ∧
      cpuOwnedCount owner1 + deviceOwnedCount owner1 = 256 ∧
      cpuOwnedCount owner2 + deviceOwnedCount owner2 = 256 ∧
      -- 2. Strict CPU ownership during processing & exact round-trip conservation
      owner0 d = .device ∧
      owner1 d = .cpu ∧
      owner2 d = .device ∧
      owner2 = owner0 ∧
      cpuOwnedCount owner1 = cpuOwnedCount owner0 + 1 ∧
      deviceOwnedCount owner1 + 1 = deviceOwnedCount owner0 ∧
      cpuOwnedCount owner2 = cpuOwnedCount owner0 ∧
      deviceOwnedCount owner2 = deviceOwnedCount owner0 ∧
      ownerTableWellFormed memProc ownerBase ∧
      ownerTableWellFormed postR.abi.mem ownerBase ∧
      -- 3. Combined DMA safety, ordering & packet-buffer footprint isolation across full cycle
      zeroDoubleFetch postC.trace ∧
      dmaAcquireOrdered postC.trace ∧
      dmaReleaseBarrierOrdered postR.trace ∧
      memFramePreserved postC.abi.mem memProc [(proc.pktBufBase d, proc.pktBufCap d)] ∧
      (∀ j : Fin 256, owner1 j = .device → ∀ a : BitVec 64,
        inRange a (proc.pktBufBase j, proc.pktBufCap j) →
          postC.abi.mem a = initConsume.mem0 a ∧
          memProc a = initConsume.mem0 a ∧
          postR.abi.mem a = initConsume.mem0 a) := by
  intro ownerBase elemId d cfgC cfgR writableC writableR
  rcases virtio_rx_consume_validate_sound initConsume devOracle pollHyp hpreC with
    ⟨postC, hExecC, hZdfC, hAcqC, hFrameC, _, _, _, _, _, _, _, _, _, _, _, _, hC5⟩
  rcases hC5 hNonEmpty hIdLt hDevOwned hLenOk with
    ⟨hRaxC, _, _, hOwnFlipC, hOwnOtherC, hOwnMapC, _, hOutIdC, _, _, _⟩
  rcases hpreC with ⟨hp, _, _, hnwO, hnwS, hnwRZ, _, _, _, _, hdORZ, _⟩
  let pktLen := readU64 postC.abi.mem (initConsume.rdx + 16#64)
  let memProc := proc.step postC.abi.mem d pktLen
  let initRecycle : MemAbiInitState :=
    { initConsume with
      rdi := availBase, rsi := ownerBase, rdx := shadowBase,
      rcx := readU64 postC.abi.mem (initConsume.rdx + 8#64),
      mem0 := memProc }
  have hpreR : virtioRecyclePrecond initRecycle pollHyp :=
    ⟨hp, hnwA, hnwO, hnwSh, hnwRZ, hdAO, hdASh, hdOSh, hdARZ, hdORZ, hdShRZ⟩
  rcases virtio_rx_recycle_avail_sound initRecycle devOracle pollHyp hpreR with
    ⟨postR, hExecR, hFrameR, _, _, _, _, _, _, _, _, _, _, hR3⟩
  have hRcxEq : initRecycle.rcx = BitVec.zeroExtend 64 elemId := hOutIdC
  have hRcxLt : initRecycle.rcx.toNat < 256 := by
    rw [hRcxEq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hIdLt
  have hIdBvEq : BitVec.zeroExtend 64 elemId = BitVec.ofNat 64 d.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [d, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hMemProcOwn0 : memProc (ownerBase + initRecycle.rcx) = 0 := by
    rw [hRcxEq, hIdBvEq]
    dsimp only [memProc]
    rw [proc.preservesOwner hnwO postC.abi.mem d pktLen d, ← hIdBvEq, hOwnFlipC]
  rcases hR3 hRcxLt hMemProcOwn0 with
    ⟨hRaxR, _, hOrdR, hOwnFlipR, hOwnOtherR, hOwnMapR, _, _, _⟩
  have hOwnProcEq : ownerTableOf memProc ownerBase = ownerTableOf postC.abi.mem ownerBase := by
    funext j
    simp only [ownerTableOf, memProc]
    rw [proc.preservesOwner hnwO postC.abi.mem d pktLen j]
  have hOwner0d : ownerTableOf initConsume.mem0 ownerBase d = .device := by
    simp only [ownerTableOf, ← hIdBvEq, ownerBase, elemId, hDevOwned, ownerOfByte]; rfl
  have hOwner1 : ownerTableOf memProc ownerBase =
      updateOwner (ownerTableOf initConsume.mem0 ownerBase) d .cpu := by
    rw [hOwnProcEq]; exact hOwnMapC
  have hOwner1d : ownerTableOf memProc ownerBase d = .cpu := by
    rw [hOwner1]; simp [updateOwner]
  have hRcxFin : (⟨initRecycle.rcx.toNat, hRcxLt⟩ : Fin 256) = d := by
    apply Fin.ext
    show initRecycle.rcx.toNat = elemId.toNat
    rw [hRcxEq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hOwner2 : ownerTableOf postR.abi.mem ownerBase = ownerTableOf initConsume.mem0 ownerBase := by
    funext j
    have hstep := congrFun hOwnMapR j
    change ownerTableOf postR.abi.mem ownerBase j =
      updateOwner (ownerTableOf memProc ownerBase) ⟨initRecycle.rcx.toNat, hRcxLt⟩ .device j at hstep
    rw [hRcxFin, hOwner1] at hstep
    rw [hstep]
    by_cases hjd : j = d
    · subst hjd; simp [updateOwner, hOwner0d]
    · simp [updateOwner, hjd]
  have hCounts1 := owner_update_to_cpu_counts (ownerTableOf initConsume.mem0 ownerBase) d hOwner0d
  rw [← hOwner1] at hCounts1
  have hWf1 : ownerTableWellFormed memProc ownerBase := by
    intro j
    dsimp only [memProc]; rw [proc.preservesOwner hnwO]
    by_cases hjd : j.val = elemId.toNat
    · left; have : BitVec.ofNat 64 j.val = BitVec.zeroExtend 64 elemId := by rw [hjd]; exact hIdBvEq.symm
      rw [this, hOwnFlipC]
    · rw [hOwnOtherC j hjd]; exact hWf0 j
  have hWf2 : ownerTableWellFormed postR.abi.mem ownerBase := by
    intro j
    by_cases hjd : j.val = initRecycle.rcx.toNat
    · right
      have hEqAddr : BitVec.ofNat 64 j.val = initRecycle.rcx := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hjd, Nat.mod_eq_of_lt (by omega)]
      rw [hEqAddr]; exact hOwnFlipR
    · rw [hOwnOtherR j hjd]; exact hWf1 j
  have hFrameProc : memFramePreserved postC.abi.mem memProc [(proc.pktBufBase d, proc.pktBufCap d)] := by
    intro a ha
    exact proc.preserves_outside_pkt_buf postC.abi.mem d pktLen a (ha _ (List.Mem.head _))
  have hDevIso : ∀ j : Fin 256, ownerTableOf memProc ownerBase j = .device → ∀ a : BitVec 64,
      inRange a (proc.pktBufBase j, proc.pktBufCap j) →
        postC.abi.mem a = initConsume.mem0 a ∧
        memProc a = initConsume.mem0 a ∧
        postR.abi.mem a = initConsume.mem0 a := by
    intro j hjDev a ha
    have hne : j ≠ d := by
      intro heq; rw [heq, hOwner1d] at hjDev; cases hjDev
    have hNotO : ¬ inRange a (ownerBase, OWNER_TABLE_BYTES) :=
      rangesDisjointB_sound _ _ a (proc.pktBufNoWrap j) hnwO (proc.pktBufDisjointOwner j) ha
    have hNotS : ¬ inRange a (initConsume.rdx, STATE_OUT_BYTES) :=
      rangesDisjointB_sound _ _ a (proc.pktBufNoWrap j) hnwS (proc.pktBufDisjointStateOut j) ha
    have hNotA : ¬ inRange a (availBase, AVAIL_RING_BYTES) :=
      rangesDisjointB_sound _ _ a (proc.pktBufNoWrap j) hnwA (proc.pktBufDisjointAvail j) ha
    have hNotSh : ¬ inRange a (shadowBase, SHADOW_IDX_BYTES) :=
      rangesDisjointB_sound _ _ a (proc.pktBufNoWrap j) hnwSh (proc.pktBufDisjointShadow j) ha
    have hCeq : postC.abi.mem a = initConsume.mem0 a := by
      apply hFrameC a
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hNotO
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hNotS
        · cases hr
    have hPeq : memProc a = postC.abi.mem a :=
      proc.preservesOtherPktBuf postC.abi.mem d j pktLen a hne ha
    have hReq : postR.abi.mem a = memProc a := by
      apply hFrameR a
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hNotA
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hNotO
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hNotSh
          · cases hr
    exact ⟨hCeq, hPeq.trans hCeq, hReq.trans (hPeq.trans hCeq)⟩
  refine ⟨postC, postR, hExecC, hRaxC, hExecR, hRaxR,
    owner_count_conservation _, owner_count_conservation _, owner_count_conservation _,
    hOwner0d, hOwner1d, by rw [hOwner2]; exact hOwner0d, hOwner2,
    hCounts1.1, hCounts1.2, by rw [hOwner2], by rw [hOwner2],
    hWf1, hWf2, hZdfC, hAcqC, hOrdR, hFrameProc, hDevIso⟩

/-- **Flagship Theorem 4 (`virtio_rx_full_cycle_device_mem_isolated`)**:
Proves strict **device-owned memory isolation** across EVERY stage of the full VirtIO 1.0 RX cycle
(`virtio_rx_consume_validate` → `VerifiedPktProcessor` → `virtio_rx_recycle_avail`):
1. **Consume stage (0 → 1)**: ZERO writes to ANY descriptor buffer `pktBuf j` (all `j : Fin 256`).
2. **Packet-processing stage (1 → 2)**: strict packet-buffer footprint isolation
   (`memFramePreserved postC.abi.mem memProc [(proc.pktBufBase d, proc.pktBufCap d)]`),
   guaranteeing ZERO writes to ANY device-owned descriptor buffer (`owner1 j = .device`).
3. **Recycle stage (2 → 3)**: ZERO writes to ANY descriptor buffer `pktBuf j` (all `j : Fin 256`).
4. **Full cycle (0 → 3)**:
   - ZERO writes to ANY device-owned descriptor buffer (`owner1 j = .device`) at EVERY stage.
   - ZERO writes to `used_ring` at EVERY stage.
   - Combined full-cycle frame preservation outside
     `[owner_table, state_out, pktBuf d, avail_ring, shadow_avail_idx]`. -/
theorem virtio_rx_full_cycle_device_mem_isolated
    (initConsume : MemAbiInitState)
    (availBase shadowBase : BitVec 64)
    (devOracle : Nat → BitVec 64 → UInt8)
    (pollHyp : SingleCorePollModeHyp)
    (proc : VerifiedPktProcessor initConsume.rdi availBase initConsume.rsi shadowBase initConsume.rdx)
    (hpreC : virtioConsumePrecond initConsume pollHyp)
    (hnwA : noWrapB (availBase, AVAIL_RING_BYTES) = true)
    (hnwSh : noWrapB (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdAO : rangesDisjointB (availBase, AVAIL_RING_BYTES) (initConsume.rsi, OWNER_TABLE_BYTES) = true)
    (hdASh : rangesDisjointB (availBase, AVAIL_RING_BYTES) (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdOSh : rangesDisjointB (initConsume.rsi, OWNER_TABLE_BYTES) (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdARZ : rangesDisjointB (availBase, AVAIL_RING_BYTES) (initConsume.rsp0 - 128#64, 128#64) = true)
    (hdShRZ : rangesDisjointB (shadowBase, SHADOW_IDX_BYTES) (initConsume.rsp0 - 128#64, 128#64) = true)
    (hdAU : rangesDisjointB (availBase, AVAIL_RING_BYTES) (initConsume.rdi, USED_RING_BYTES) = true)
    (hdShU : rangesDisjointB (shadowBase, SHADOW_IDX_BYTES) (initConsume.rdi, USED_RING_BYTES) = true)
    (hNonEmpty : readU16 (devOracle 0) (initConsume.rdi + 2#64) ≠ readU16 initConsume.mem0 initConsume.rdx)
    (hIdLt : (readU32 (devOracle 1) (initConsume.rdi + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256)))).toNat < 256)
    (hDevOwned : initConsume.mem0 (initConsume.rsi + BitVec.zeroExtend 64 (readU32 (devOracle 1) (initConsume.rdi + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256))))) = 1)
    (hLenOk : (BitVec.zeroExtend 64 (readU32 (devOracle 2) (initConsume.rdi + BitVec.ofNat 64 (8 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256))))).toInt ≤ initConsume.rcx.toInt) :
    let usedBase := initConsume.rdi
    let ownerBase := initConsume.rsi
    let stateOutBase := initConsume.rdx
    let elemId := readU32 (devOracle 1) (usedBase + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 stateOutBase).toNat % 256)))
    let d : Fin 256 := ⟨elemId.toNat, hIdLt⟩
    let cfgC : DmaConfig :=
      { usedRingBase := some usedBase, availRingBase := none,
        mmioNotifyAddr := none, devOracle := devOracle }
    let cfgR : DmaConfig :=
      { usedRingBase := none, availRingBase := some availBase,
        mmioNotifyAddr := none, devOracle := devOracle }
    let writableC : List MemRange := [(ownerBase, OWNER_TABLE_BYTES), (stateOutBase, STATE_OUT_BYTES)]
    let writableR : List MemRange :=
      [(availBase, AVAIL_RING_BYTES), (ownerBase, OWNER_TABLE_BYTES), (shadowBase, SHADOW_IDX_BYTES)]
    ∃ (postC postR : DmaPostState),
      execVirtioDmaAbi cfgC virtioRxConsumeValidateBytes writableC 32 initConsume = some postC ∧
      postC.abi.rax = 1#64 ∧
      let pktLen := readU64 postC.abi.mem (stateOutBase + 16#64)
      let memProc := proc.step postC.abi.mem d pktLen
      let initRecycle : MemAbiInitState :=
        { initConsume with
          rdi := availBase, rsi := ownerBase, rdx := shadowBase,
          rcx := readU64 postC.abi.mem (stateOutBase + 8#64),
          mem0 := memProc }
      execVirtioDmaAbi cfgR virtioRxRecycleAvailBytes writableR 24 initRecycle = some postR ∧
      postR.abi.rax = 1#64 ∧
      let owner1 := ownerTableOf memProc ownerBase
      -- 1. Consume stage touches zero descriptor packet buffers
      (∀ j : Fin 256, ∀ a : BitVec 64,
        inRange a (proc.pktBufBase j, proc.pktBufCap j) →
          postC.abi.mem a = initConsume.mem0 a) ∧
      -- 2. Packet processor preserves every byte outside selected CPU-owned `pktBuf d`
      memFramePreserved postC.abi.mem memProc [(proc.pktBufBase d, proc.pktBufCap d)] ∧
      -- 3. Recycle stage touches zero descriptor packet buffers
      (∀ j : Fin 256, ∀ a : BitVec 64,
        inRange a (proc.pktBufBase j, proc.pktBufCap j) →
          postR.abi.mem a = memProc a) ∧
      -- 4. Zero writes to ANY device-owned descriptor buffer across ALL 3 stages
      (∀ j : Fin 256, owner1 j = .device → ∀ a : BitVec 64,
        inRange a (proc.pktBufBase j, proc.pktBufCap j) →
          postC.abi.mem a = initConsume.mem0 a ∧
          memProc a = initConsume.mem0 a ∧
          postR.abi.mem a = initConsume.mem0 a) ∧
      -- 5. Zero writes to `used_ring` across ALL 3 stages
      (∀ a : BitVec 64, inRange a (usedBase, USED_RING_BYTES) →
        postC.abi.mem a = initConsume.mem0 a ∧
        memProc a = initConsume.mem0 a ∧
        postR.abi.mem a = initConsume.mem0 a) ∧
      -- 6. Full-cycle frame preservation outside `[owner_table, state_out, pktBuf d, avail_ring, shadow_avail_idx]`
      memFramePreserved initConsume.mem0 postR.abi.mem
        [(ownerBase, OWNER_TABLE_BYTES), (stateOutBase, STATE_OUT_BYTES),
         (proc.pktBufBase d, proc.pktBufCap d), (availBase, AVAIL_RING_BYTES),
         (shadowBase, SHADOW_IDX_BYTES)] := by
  intro usedBase ownerBase stateOutBase elemId d cfgC cfgR writableC writableR
  rcases virtio_rx_consume_validate_sound initConsume devOracle pollHyp hpreC with
    ⟨postC, hExecC, _, _, hFrameC, _, _, _, _, _, _, _, _, _, _, _, _, hC5⟩
  rcases hC5 hNonEmpty hIdLt hDevOwned hLenOk with
    ⟨hRaxC, _, _, hOwnFlipC, _, hOwnMapC, _, hOutIdC, _, _, _⟩
  rcases hpreC with ⟨hp, _, hnwU, hnwO, hnwS, hnwRZ, hdUO, hdUS, _, _, hdORZ, _⟩
  let pktLen := readU64 postC.abi.mem (stateOutBase + 16#64)
  let memProc := proc.step postC.abi.mem d pktLen
  let initRecycle : MemAbiInitState :=
    { initConsume with
      rdi := availBase, rsi := ownerBase, rdx := shadowBase,
      rcx := readU64 postC.abi.mem (stateOutBase + 8#64),
      mem0 := memProc }
  have hpreR : virtioRecyclePrecond initRecycle pollHyp :=
    ⟨hp, hnwA, hnwO, hnwSh, hnwRZ, hdAO, hdASh, hdOSh, hdARZ, hdORZ, hdShRZ⟩
  rcases virtio_rx_recycle_avail_sound initRecycle devOracle pollHyp hpreR with
    ⟨postR, hExecR, hFrameR, _, _, _, _, _, _, _, _, _, _, hR3⟩
  have hRcxEq : initRecycle.rcx = BitVec.zeroExtend 64 elemId := hOutIdC
  have hRcxLt : initRecycle.rcx.toNat < 256 := by
    rw [hRcxEq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hIdLt
  have hIdBvEq : BitVec.zeroExtend 64 elemId = BitVec.ofNat 64 d.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [d, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hMemProcOwn0 : memProc (ownerBase + initRecycle.rcx) = 0 := by
    rw [hRcxEq, hIdBvEq]
    dsimp only [memProc]
    rw [proc.preservesOwner hnwO postC.abi.mem d pktLen d, ← hIdBvEq, hOwnFlipC]
  rcases hR3 hRcxLt hMemProcOwn0 with ⟨hRaxR, _, _, _, _, _, _, _, _⟩
  have hOwnProcEq : ownerTableOf memProc ownerBase = ownerTableOf postC.abi.mem ownerBase := by
    funext j
    simp only [ownerTableOf, memProc]
    rw [proc.preservesOwner hnwO postC.abi.mem d pktLen j]
  have hOwner1 : ownerTableOf memProc ownerBase =
      updateOwner (ownerTableOf initConsume.mem0 ownerBase) d .cpu := by
    rw [hOwnProcEq]; exact hOwnMapC
  have hOwner1d : ownerTableOf memProc ownerBase d = .cpu := by
    rw [hOwner1]; simp [updateOwner]
  have hConsumeBufIso : ∀ j : Fin 256, ∀ a : BitVec 64,
      inRange a (proc.pktBufBase j, proc.pktBufCap j) →
        postC.abi.mem a = initConsume.mem0 a := by
    intro j a ha
    have hNotO : ¬ inRange a (ownerBase, OWNER_TABLE_BYTES) :=
      rangesDisjointB_sound _ _ a (proc.pktBufNoWrap j) hnwO (proc.pktBufDisjointOwner j) ha
    have hNotS : ¬ inRange a (stateOutBase, STATE_OUT_BYTES) :=
      rangesDisjointB_sound _ _ a (proc.pktBufNoWrap j) hnwS (proc.pktBufDisjointStateOut j) ha
    apply hFrameC a
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hNotO
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hNotS
      · cases hr
  have hFrameProc : memFramePreserved postC.abi.mem memProc [(proc.pktBufBase d, proc.pktBufCap d)] := by
    intro a ha
    exact proc.preserves_outside_pkt_buf postC.abi.mem d pktLen a (ha _ (List.Mem.head _))
  have hRecycleBufIso : ∀ j : Fin 256, ∀ a : BitVec 64,
      inRange a (proc.pktBufBase j, proc.pktBufCap j) →
        postR.abi.mem a = memProc a := by
    intro j a ha
    have hNotA : ¬ inRange a (availBase, AVAIL_RING_BYTES) :=
      rangesDisjointB_sound _ _ a (proc.pktBufNoWrap j) hnwA (proc.pktBufDisjointAvail j) ha
    have hNotO : ¬ inRange a (ownerBase, OWNER_TABLE_BYTES) :=
      rangesDisjointB_sound _ _ a (proc.pktBufNoWrap j) hnwO (proc.pktBufDisjointOwner j) ha
    have hNotSh : ¬ inRange a (shadowBase, SHADOW_IDX_BYTES) :=
      rangesDisjointB_sound _ _ a (proc.pktBufNoWrap j) hnwSh (proc.pktBufDisjointShadow j) ha
    apply hFrameR a
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hNotA
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hNotO
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hNotSh
        · cases hr
  have hDevIso : ∀ j : Fin 256, ownerTableOf memProc ownerBase j = .device → ∀ a : BitVec 64,
      inRange a (proc.pktBufBase j, proc.pktBufCap j) →
        postC.abi.mem a = initConsume.mem0 a ∧
        memProc a = initConsume.mem0 a ∧
        postR.abi.mem a = initConsume.mem0 a := by
    intro j hjDev a ha
    have hne : j ≠ d := by
      intro heq; rw [heq, hOwner1d] at hjDev; cases hjDev
    have hCeq := hConsumeBufIso j a ha
    have hPeq := proc.preservesOtherPktBuf postC.abi.mem d j pktLen a hne ha
    have hReq := hRecycleBufIso j a ha
    exact ⟨hCeq, hPeq.trans hCeq, hReq.trans (hPeq.trans hCeq)⟩
  have hUsedIso : ∀ a : BitVec 64, inRange a (usedBase, USED_RING_BYTES) →
      postC.abi.mem a = initConsume.mem0 a ∧
      memProc a = initConsume.mem0 a ∧
      postR.abi.mem a = initConsume.mem0 a := by
    intro a ha
    have hNotO : ¬ inRange a (ownerBase, OWNER_TABLE_BYTES) :=
      rangesDisjointB_sound _ _ a hnwU hnwO hdUO ha
    have hNotS : ¬ inRange a (stateOutBase, STATE_OUT_BYTES) :=
      rangesDisjointB_sound _ _ a hnwU hnwS hdUS ha
    have hNotA : ¬ inRange a (availBase, AVAIL_RING_BYTES) :=
      rangesDisjointB_sound _ _ a hnwU hnwA (rangesDisjointB_symm _ _ hdAU) ha
    have hNotSh : ¬ inRange a (shadowBase, SHADOW_IDX_BYTES) :=
      rangesDisjointB_sound _ _ a hnwU hnwSh (rangesDisjointB_symm _ _ hdShU) ha
    have hCeq : postC.abi.mem a = initConsume.mem0 a := by
      apply hFrameC a
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hNotO
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hNotS
        · cases hr
    have hPeq : memProc a = postC.abi.mem a :=
      proc.preservesUsed hnwU postC.abi.mem d pktLen a ha
    have hReq : postR.abi.mem a = memProc a := by
      apply hFrameR a
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hNotA
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hNotO
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hNotSh
          · cases hr
    exact ⟨hCeq, hPeq.trans hCeq, hReq.trans (hPeq.trans hCeq)⟩
  have hFullFrame : memFramePreserved initConsume.mem0 postR.abi.mem
      [(ownerBase, OWNER_TABLE_BYTES), (stateOutBase, STATE_OUT_BYTES),
       (proc.pktBufBase d, proc.pktBufCap d), (availBase, AVAIL_RING_BYTES),
       (shadowBase, SHADOW_IDX_BYTES)] := by
    intro a ha
    have hNotO : ¬ inRange a (ownerBase, OWNER_TABLE_BYTES) := ha _ (by simp)
    have hNotS : ¬ inRange a (stateOutBase, STATE_OUT_BYTES) := ha _ (by simp)
    have hNotP : ¬ inRange a (proc.pktBufBase d, proc.pktBufCap d) := ha _ (by simp)
    have hNotA : ¬ inRange a (availBase, AVAIL_RING_BYTES) := ha _ (by simp)
    have hNotSh : ¬ inRange a (shadowBase, SHADOW_IDX_BYTES) := ha _ (by simp)
    have hCeq : postC.abi.mem a = initConsume.mem0 a := by
      apply hFrameC a
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hNotO
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hNotS
        · cases hr
    have hPeq : memProc a = postC.abi.mem a :=
      proc.preserves_outside_pkt_buf postC.abi.mem d pktLen a hNotP
    have hReq : postR.abi.mem a = memProc a := by
      apply hFrameR a
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hNotA
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hNotO
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hNotSh
          · cases hr
    exact hReq.trans (hPeq.trans hCeq)
  exact ⟨postC, postR, hExecC, hRaxC, hExecR, hRaxR,
    hConsumeBufIso, hFrameProc, hRecycleBufIso, hDevIso, hUsedIso, hFullFrame⟩

/-! ## 7. Mandatory Fail-Closed Adversarial Negative Controls & 16-Bit Wraparound Witnesses -/

/-! ### 7.1 Adversarial Double-Fetch Bug Refutation (`double_fetch_buggy_refuted`) -/

def buggyConsumeDecoded : List DecodedVirtioInstr :=
  [ ⟨0x00, 0x04, .loadZx16 .rax { base := some .rdi, index := none, disp := some 2#64 }⟩,
    ⟨0x04, 0x08, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩,
    ⟨0x08, 0x0b, .cmp32RR .rax .r8⟩,
    ⟨0x0b, 0x0d, .jcc .e 0x61⟩,
    ⟨0x0d, 0x10, .lfence⟩,
    ⟨0x10, 0x13, .mov32RR .r9 .r8⟩,
    ⟨0x13, 0x1a, .and32Imm .r9 0xff#32⟩,
    ⟨0x1a, 0x1f, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩,
    ⟨0x1f, 0x24, .load32 .r11 { base := some .rdi, index := some (.r9, 3), disp := some 8#64 }⟩,
    ⟨0x24, 0x2b, .cmp32Imm .r10 0x100#32⟩,
    ⟨0x2b, 0x2d, .jcc .ae 0x64⟩,
    ⟨0x2d, 0x32, .loadZx8 .rax { base := some .rsi, index := some (.r10, 0), disp := none }⟩,
    ⟨0x32, 0x35, .cmp32Imm .rax 1#32⟩,
    ⟨0x35, 0x37, .jcc .ne 0x6c⟩,
    ⟨0x37, 0x3a, .cmp64RR .r11 .rcx⟩,
    ⟨0x3a, 0x3c, .jcc .g 0x74⟩,
    ⟨0x3c, 0x41, .store8Imm { base := some .rsi, index := some (.r10, 0), disp := none } 0#8⟩,
    ⟨0x41, 0x44, .inc32R .r8⟩,
    ⟨0x44, 0x4b, .and32Imm .r8 0xffff#32⟩,
    ⟨0x4b, 0x4e, .store64 { base := some .rdx, index := none, disp := none } .r8⟩,
    ⟨0x4e, 0x52, .store64 { base := some .rdx, index := none, disp := some 8#64 } .r10⟩,
    ⟨0x52, 0x57, .load32 .r11 { base := some .rdi, index := some (.r9, 3), disp := some 8#64 }⟩,
    ⟨0x57, 0x5b, .store64 { base := some .rdx, index := none, disp := some 16#64 } .r11⟩,
    ⟨0x5b, 0x60, .mov32Imm .rax 1#32⟩,
    ⟨0x60, 0x61, .ret⟩,
    ⟨0x61, 0x63, .xor32RR .rax .rax⟩,
    ⟨0x63, 0x64, .ret⟩,
    ⟨0x64, 0x6b, .mov64Imm .rax (signExt32To64 0xffffffff)⟩,
    ⟨0x6b, 0x6c, .ret⟩,
    ⟨0x6c, 0x73, .mov64Imm .rax (signExt32To64 0xfffffffe)⟩,
    ⟨0x73, 0x74, .ret⟩,
    ⟨0x74, 0x7b, .mov64Imm .rax (signExt32To64 0xfffffffd)⟩,
    ⟨0x7b, 0x7c, .ret⟩ ]

private theorem dec_b00 (r : List UInt8) : decodeVirtioDmaInstrAt 0x00 124 (0x0f :: 0xb7 :: 0x47 :: 0x02 :: r) = some (⟨0x00, 0x04, .loadZx16 .rax { base := some .rdi, index := none, disp := some 2#64 }⟩, r) := rfl
private theorem dec_b04 (r : List UInt8) : decodeVirtioDmaInstrAt 0x04 124 (0x44 :: 0x0f :: 0xb7 :: 0x02 :: r) = some (⟨0x04, 0x08, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩, r) := rfl
private theorem dec_b08 (r : List UInt8) : decodeVirtioDmaInstrAt 0x08 124 (0x44 :: 0x39 :: 0xc0 :: r) = some (⟨0x08, 0x0b, .cmp32RR .rax .r8⟩, r) := rfl
private theorem dec_b0b (r : List UInt8) : decodeVirtioDmaInstrAt 0x0b 124 (0x74 :: 0x54 :: r) = some (⟨0x0b, 0x0d, .jcc .e 0x61⟩, r) := rfl
private theorem dec_b0d (r : List UInt8) : decodeVirtioDmaInstrAt 0x0d 124 (0x0f :: 0xae :: 0xe8 :: r) = some (⟨0x0d, 0x10, .lfence⟩, r) := rfl
private theorem dec_b10 (r : List UInt8) : decodeVirtioDmaInstrAt 0x10 124 (0x45 :: 0x89 :: 0xc1 :: r) = some (⟨0x10, 0x13, .mov32RR .r9 .r8⟩, r) := rfl
private theorem dec_b13 (r : List UInt8) : decodeVirtioDmaInstrAt 0x13 124 (0x41 :: 0x81 :: 0xe1 :: 0xff :: 0x00 :: 0x00 :: 0x00 :: r) = some (⟨0x13, 0x1a, .and32Imm .r9 0xff#32⟩, r) := rfl
private theorem dec_b1a (r : List UInt8) : decodeVirtioDmaInstrAt 0x1a 124 (0x46 :: 0x8b :: 0x54 :: 0xcf :: 0x04 :: r) = some (⟨0x1a, 0x1f, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩, r) := rfl
private theorem dec_b1f (r : List UInt8) : decodeVirtioDmaInstrAt 0x1f 124 (0x46 :: 0x8b :: 0x5c :: 0xcf :: 0x08 :: r) = some (⟨0x1f, 0x24, .load32 .r11 { base := some .rdi, index := some (.r9, 3), disp := some 8#64 }⟩, r) := rfl
private theorem dec_b24 (r : List UInt8) : decodeVirtioDmaInstrAt 0x24 124 (0x41 :: 0x81 :: 0xfa :: 0x00 :: 0x01 :: 0x00 :: 0x00 :: r) = some (⟨0x24, 0x2b, .cmp32Imm .r10 0x100#32⟩, r) := rfl
private theorem dec_b2b (r : List UInt8) : decodeVirtioDmaInstrAt 0x2b 124 (0x73 :: 0x37 :: r) = some (⟨0x2b, 0x2d, .jcc .ae 0x64⟩, r) := rfl
private theorem dec_b2d (r : List UInt8) : decodeVirtioDmaInstrAt 0x2d 124 (0x42 :: 0x0f :: 0xb6 :: 0x04 :: 0x16 :: r) = some (⟨0x2d, 0x32, .loadZx8 .rax { base := some .rsi, index := some (.r10, 0), disp := none }⟩, r) := rfl
private theorem dec_b32 (r : List UInt8) : decodeVirtioDmaInstrAt 0x32 124 (0x83 :: 0xf8 :: 0x01 :: r) = some (⟨0x32, 0x35, .cmp32Imm .rax 1#32⟩, r) := rfl
private theorem dec_b35 (r : List UInt8) : decodeVirtioDmaInstrAt 0x35 124 (0x75 :: 0x35 :: r) = some (⟨0x35, 0x37, .jcc .ne 0x6c⟩, r) := rfl
private theorem dec_b37 (r : List UInt8) : decodeVirtioDmaInstrAt 0x37 124 (0x49 :: 0x39 :: 0xcb :: r) = some (⟨0x37, 0x3a, .cmp64RR .r11 .rcx⟩, r) := rfl
private theorem dec_b3a (r : List UInt8) : decodeVirtioDmaInstrAt 0x3a 124 (0x7f :: 0x38 :: r) = some (⟨0x3a, 0x3c, .jcc .g 0x74⟩, r) := rfl
private theorem dec_b3c (r : List UInt8) : decodeVirtioDmaInstrAt 0x3c 124 (0x42 :: 0xc6 :: 0x04 :: 0x16 :: 0x00 :: r) = some (⟨0x3c, 0x41, .store8Imm { base := some .rsi, index := some (.r10, 0), disp := none } 0#8⟩, r) := rfl
private theorem dec_b41 (r : List UInt8) : decodeVirtioDmaInstrAt 0x41 124 (0x41 :: 0xff :: 0xc0 :: r) = some (⟨0x41, 0x44, .inc32R .r8⟩, r) := rfl
private theorem dec_b44 (r : List UInt8) : decodeVirtioDmaInstrAt 0x44 124 (0x41 :: 0x81 :: 0xe0 :: 0xff :: 0xff :: 0x00 :: 0x00 :: r) = some (⟨0x44, 0x4b, .and32Imm .r8 0xffff#32⟩, r) := rfl
private theorem dec_b4b (r : List UInt8) : decodeVirtioDmaInstrAt 0x4b 124 (0x4c :: 0x89 :: 0x02 :: r) = some (⟨0x4b, 0x4e, .store64 { base := some .rdx, index := none, disp := none } .r8⟩, r) := rfl
private theorem dec_b4e (r : List UInt8) : decodeVirtioDmaInstrAt 0x4e 124 (0x4c :: 0x89 :: 0x52 :: 0x08 :: r) = some (⟨0x4e, 0x52, .store64 { base := some .rdx, index := none, disp := some 8#64 } .r10⟩, r) := rfl
private theorem dec_b52 (r : List UInt8) : decodeVirtioDmaInstrAt 0x52 124 (0x46 :: 0x8b :: 0x5c :: 0xcf :: 0x08 :: r) = some (⟨0x52, 0x57, .load32 .r11 { base := some .rdi, index := some (.r9, 3), disp := some 8#64 }⟩, r) := rfl
private theorem dec_b57 (r : List UInt8) : decodeVirtioDmaInstrAt 0x57 124 (0x4c :: 0x89 :: 0x5a :: 0x10 :: r) = some (⟨0x57, 0x5b, .store64 { base := some .rdx, index := none, disp := some 16#64 } .r11⟩, r) := rfl
private theorem dec_b5b (r : List UInt8) : decodeVirtioDmaInstrAt 0x5b 124 (0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: r) = some (⟨0x5b, 0x60, .mov32Imm .rax 1#32⟩, r) := rfl
private theorem dec_b60 (r : List UInt8) : decodeVirtioDmaInstrAt 0x60 124 (0xc3 :: r) = some (⟨0x60, 0x61, .ret⟩, r) := rfl
private theorem dec_b61 (r : List UInt8) : decodeVirtioDmaInstrAt 0x61 124 (0x31 :: 0xc0 :: r) = some (⟨0x61, 0x63, .xor32RR .rax .rax⟩, r) := rfl
private theorem dec_b63 (r : List UInt8) : decodeVirtioDmaInstrAt 0x63 124 (0xc3 :: r) = some (⟨0x63, 0x64, .ret⟩, r) := rfl
private theorem dec_b64 (r : List UInt8) : decodeVirtioDmaInstrAt 0x64 124 (0x48 :: 0xc7 :: 0xc0 :: 0xff :: 0xff :: 0xff :: 0xff :: r) = some (⟨0x64, 0x6b, .mov64Imm .rax (signExt32To64 0xffffffff)⟩, r) := rfl
private theorem dec_b6b (r : List UInt8) : decodeVirtioDmaInstrAt 0x6b 124 (0xc3 :: r) = some (⟨0x6b, 0x6c, .ret⟩, r) := rfl
private theorem dec_b6c (r : List UInt8) : decodeVirtioDmaInstrAt 0x6c 124 (0x48 :: 0xc7 :: 0xc0 :: 0xfe :: 0xff :: 0xff :: 0xff :: r) = some (⟨0x6c, 0x73, .mov64Imm .rax (signExt32To64 0xfffffffe)⟩, r) := rfl
private theorem dec_b73 (r : List UInt8) : decodeVirtioDmaInstrAt 0x73 124 (0xc3 :: r) = some (⟨0x73, 0x74, .ret⟩, r) := rfl
private theorem dec_b74 (r : List UInt8) : decodeVirtioDmaInstrAt 0x74 124 (0x48 :: 0xc7 :: 0xc0 :: 0xfd :: 0xff :: 0xff :: 0xff :: r) = some (⟨0x74, 0x7b, .mov64Imm .rax (signExt32To64 0xfffffffd)⟩, r) := rfl
private theorem dec_b7b (r : List UInt8) : decodeVirtioDmaInstrAt 0x7b 124 (0xc3 :: r) = some (⟨0x7b, 0x7c, .ret⟩, r) := rfl

theorem decodeVirtioDmaProgram_buggy :
    decodeVirtioDmaProgram virtioRxConsumeDoubleFetchBuggyBytes = some buggyConsumeDecoded := by
  unfold decodeVirtioDmaProgram virtioRxConsumeDoubleFetchBuggyBytes buggyConsumeDecoded
  change decodeVirtioDmaLoop 124 0 124 _ = some _
  apply decodeVirtioDmaLoop_step (dec_b00 _)
  apply decodeVirtioDmaLoop_step (dec_b04 _)
  apply decodeVirtioDmaLoop_step (dec_b08 _)
  apply decodeVirtioDmaLoop_step (dec_b0b _)
  apply decodeVirtioDmaLoop_step (dec_b0d _)
  apply decodeVirtioDmaLoop_step (dec_b10 _)
  apply decodeVirtioDmaLoop_step (dec_b13 _)
  apply decodeVirtioDmaLoop_step (dec_b1a _)
  apply decodeVirtioDmaLoop_step (dec_b1f _)
  apply decodeVirtioDmaLoop_step (dec_b24 _)
  apply decodeVirtioDmaLoop_step (dec_b2b _)
  apply decodeVirtioDmaLoop_step (dec_b2d _)
  apply decodeVirtioDmaLoop_step (dec_b32 _)
  apply decodeVirtioDmaLoop_step (dec_b35 _)
  apply decodeVirtioDmaLoop_step (dec_b37 _)
  apply decodeVirtioDmaLoop_step (dec_b3a _)
  apply decodeVirtioDmaLoop_step (dec_b3c _)
  apply decodeVirtioDmaLoop_step (dec_b41 _)
  apply decodeVirtioDmaLoop_step (dec_b44 _)
  apply decodeVirtioDmaLoop_step (dec_b4b _)
  apply decodeVirtioDmaLoop_step (dec_b4e _)
  apply decodeVirtioDmaLoop_step (dec_b52 _)
  apply decodeVirtioDmaLoop_step (dec_b57 _)
  apply decodeVirtioDmaLoop_step (dec_b5b _)
  apply decodeVirtioDmaLoop_step (dec_b60 _)
  apply decodeVirtioDmaLoop_step (dec_b61 _)
  apply decodeVirtioDmaLoop_step (dec_b63 _)
  apply decodeVirtioDmaLoop_step (dec_b64 _)
  apply decodeVirtioDmaLoop_step (dec_b6b _)
  apply decodeVirtioDmaLoop_step (dec_b6c _)
  apply decodeVirtioDmaLoop_step (dec_b73 _)
  apply decodeVirtioDmaLoop_step (dec_b74 _)
  apply decodeVirtioDmaLoop_step (dec_b7b _)
  rfl

/-- Concrete adversarial DMA oracle that exploits the double-fetch TOCTOU bug:
- Read #0 (`used.idx`): returns `1`
- Read #1 (`used.ring[0].id`): returns `7`
- Read #2 (`used.ring[0].len` — first fetch, validated!): returns `64` (`≤ 1526` PASS!)
- Read #3 (`used.ring[0].len` — buggy second fetch!): returns `9000` (`> 1526` OVERFLOW!) -/
def adversarialToctouOracle : Nat → BitVec 64 → UInt8
  | 0 => writeU16 emptyMem (0x10000#64 + 2#64) 1#16
  | 1 => writeU32 emptyMem (0x10000#64 + 4#64) 7#32
  | 2 => writeU32 emptyMem (0x10000#64 + 8#64) 64#32
  | _ => writeU32 emptyMem (0x10000#64 + 8#64) 9000#32

/-- Concrete initial CPU state for the adversarial double-fetch refutation witness:
`used = 0x10000`, `owner = 0x20000` (`owner[7] = 1`), `state_out = 0x30000` (`last_used = 0`),
`max_pkt_len = 1526`. -/
def buggyInitState : MemAbiInitState :=
  defaultMemAbiInit 0x10000#64 0x20000#64 0x30000#64 1526#64
    (writeU8 emptyMem (0x20000#64 + 7#64) 1)
    [(0x10000#64, USED_RING_BYTES)]

private theorem buggyInit_precond : virtioConsumePrecond buggyInitState pollModeIF0 := by
  refine ⟨⟨rfl, rfl, rfl⟩, rfl, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Mandatory Fail-Closed Adversarial Negative Control (`double_fetch_buggy_refuted`)**:
1. Constructively witnesses that `virtioRxConsumeDoubleFetchBuggyBytes` returns `post.rax = 1`
   (`VALID_PKT`) under `adversarialToctouOracle` YET commits `out_len = 9000 > max_pkt_len = 1526`
   and performs `2` reads of `used.ring[0].len`!
2. Mathematically refutes `virtioConsumeValidateSafe virtioRxConsumeDoubleFetchBuggyBytes`! -/
theorem double_fetch_buggy_refuted :
    (∃ post : DmaPostState,
      execVirtioDmaAbi
        { usedRingBase := some 0x10000#64, availRingBase := none,
          mmioNotifyAddr := none, devOracle := adversarialToctouOracle }
        virtioRxConsumeDoubleFetchBuggyBytes
        [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, STATE_OUT_BYTES)]
        32 buggyInitState = some post ∧
      post.abi.rax = 1#64 ∧
      readU64 post.abi.mem (0x30000#64 + 16#64) = 9000#64 ∧
      (1526#64 : BitVec 64).toInt < (readU64 post.abi.mem (0x30000#64 + 16#64)).toInt ∧
      countReadUsedLen post.trace = 2) ∧
    ¬ virtioConsumeValidateSafe virtioRxConsumeDoubleFetchBuggyBytes := by
  let cfg : DmaConfig :=
    { usedRingBase := some 0x10000#64, availRingBase := none,
      mmioNotifyAddr := none, devOracle := adversarialToctouOracle }
  let wr : List MemRange := [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, STATE_OUT_BYTES)]
  let m0 : Mem := writeU8 emptyMem (0x20000#64 + 7#64) 1
  let m1 : Mem := writeU8Bv m0 (0x20000#64 + 7#64) 0#8
  let m2 : Mem := writeU64 m1 0x30000#64 1#64
  let m3 : Mem := writeU64 m2 (0x30000#64 + 8#64) 7#64
  let m4 : Mem := writeU64 m3 (0x30000#64 + 16#64) 9000#64
  let tr1 : List DmaEvent := [.readUsedIdx (0x10000#64 + 2#64) 1#16]
  let tr2 : List DmaEvent := .dmaAcquire :: tr1
  let tr3 : List DmaEvent := .readUsedElem 0 .id (0x10000#64 + 4#64) 7#32 :: tr2
  let tr4 : List DmaEvent := .readUsedElem 0 .len (0x10000#64 + 8#64) 64#32 :: tr3
  let tr5 : List DmaEvent := .readUsedElem 0 .len (0x10000#64 + 8#64) 9000#32 :: tr4
  let stBase : MemState := initMemStateFromAbi wr buggyInitState
  have hExecPost : execVirtioDmaAbi cfg virtioRxConsumeDoubleFetchBuggyBytes wr 32 buggyInitState =
      some {
        abi := { rax := 1#64, rbx := 0#64, rbp := 0#64,
                 r12 := 0#64, r13 := 0#64, r14 := 0#64, r15 := 0#64,
                 rsp := 0x00007FFFFFFFE000#64 + 8#64, retPc := 0x0000000000401000#64,
                 flags := logicFlags ((0#32 + 1#32) &&& 0xffff#32), mem := m4 },
        trace := tr5.reverse,
        dmaReadSeq := 4 } := by
    unfold execVirtioDmaAbi; rw [decodeVirtioDmaProgram_buggy]; dsimp only
    change execVirtioDmaLoop cfg (31 + 1) buggyConsumeDecoded 0 buggyInitState.retAddr
      { memSt := stBase, dmaReadSeq := 0, traceRev := [], redZoneClean := true } = _
    rw [step_loadZx16 (by rfl : findVirtioInstr buggyConsumeDecoded 0x00 = some ⟨0x00, 0x04, .loadZx16 .rax { base := some .rdi, index := none, disp := some 2#64 }⟩)]
    have hr0 : readMem16Dma cfg { memSt := stBase, dmaReadSeq := 0, traceRev := [], redZoneClean := true }
        { base := some .rdi, index := none, disp := some 2#64 } =
        (1#16, { memSt := stBase, dmaReadSeq := 1, traceRev := tr1, redZoneClean := true }) := by
      unfold readMem16Dma
      simp only [cfg, stBase, wr, buggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        adversarialToctouOracle, evalMemAddr, getReg64, isRedZoneAccess, canReadCaller, tr1]
      have h16 : readU16 (writeU16 emptyMem (0x10000#64 + 2#64) 1#16) (0x10000#64 + 2#64) = 1#16 :=
        readU16_writeU16_self _ _ _
      have hsp : inRangeSpanB (0x10000#64 + 2#64) 2 (0x10000#64, USED_RING_BYTES) = true := by decide
      have hcan : inAnyRangeSpanB (0x10000#64 + 2#64) 2 [(0x10000#64, USED_RING_BYTES)] = true := by decide
      have hrz : inRangeSpanB (0x10000#64 + 2#64) 2 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      have hoff : (0x10000#64 + 2#64 - 0x10000#64).toNat = 2 := by decide
      simp only [h16, hsp, hcan, hrz, hoff, Bool.or_false, Bool.true_or,
        Bool.not_true, Bool.not_false, Bool.and_true, beq_self_eq_true, ↓reduceIte]
    dsimp only; rw [hr0]
    change execVirtioDmaLoop cfg (30 + 1) _ _ _ _ = _
    rw [step_loadZx16 (by rfl : findVirtioInstr buggyConsumeDecoded 0x04 = some ⟨0x04, 0x08, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩)]
    have hr1 : readMem16Dma cfg
        { memSt := { stBase with rax := 1#64 }, dmaReadSeq := 1, traceRev := tr1, redZoneClean := true }
        { base := some .rdx, index := none, disp := none } =
        (0#16, { memSt := { stBase with rax := 1#64 }, dmaReadSeq := 1, traceRev := tr1, redZoneClean := true }) := by
      unfold readMem16Dma
      simp only [cfg, stBase, wr, buggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, isRedZoneAccess, canReadCaller]
      have h16 : readU16 (writeU8 emptyMem (0x20000#64 + 7#64) 1) 0x30000#64 = 0#16 := by decide
      have hsp : inRangeSpanB 0x30000#64 2 (0x10000#64, USED_RING_BYTES) = false := by decide
      have hcan : inAnyRangeSpanB 0x30000#64 2 [(0x10000#64, USED_RING_BYTES)] = false := by decide
      have hcanW : inAnyRangeSpanB 0x30000#64 2 [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, STATE_OUT_BYTES)] = true := by decide
      have hrz : inRangeSpanB 0x30000#64 2 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [h16, hsp, hcan, hcanW, hrz, Bool.false_eq_true, ↓reduceIte,
        Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false, Bool.and_true]
    dsimp only [setReg64]; rw [show BitVec.zeroExtend 64 1#16 = 1#64 from rfl, hr1]
    dsimp only [setReg64]; rw [show BitVec.zeroExtend 64 0#16 = 0#64 from rfl]
    change execVirtioDmaLoop cfg (29 + 1) _ _ _ _ = _
    rw [step_cmp32RR (by rfl : findVirtioInstr buggyConsumeDecoded 0x08 = some ⟨0x08, 0x0b, .cmp32RR .rax .r8⟩)]
    dsimp only [getReg32, getReg64]
    change execVirtioDmaLoop cfg (28 + 1) _ _ _ _ = _
    rw [step_jcc (taken := false)
          (by rfl : findVirtioInstr buggyConsumeDecoded 0x0b = some ⟨0x0b, 0x0d, .jcc .e 0x61⟩)
          (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change execVirtioDmaLoop cfg (27 + 1) _ _ _ _ = _
    rw [step_lfence (by rfl : findVirtioInstr buggyConsumeDecoded 0x0d = some ⟨0x0d, 0x10, .lfence⟩)]
    change execVirtioDmaLoop cfg (26 + 1) _ _ _ _ = _
    rw [step_mov32RR (by rfl : findVirtioInstr buggyConsumeDecoded 0x10 = some ⟨0x10, 0x13, .mov32RR .r9 .r8⟩)]
    change execVirtioDmaLoop cfg (25 + 1) _ _ _ _ = _
    rw [step_and32Imm (by rfl : findVirtioInstr buggyConsumeDecoded 0x13 = some ⟨0x13, 0x1a, .and32Imm .r9 0xff#32⟩)]
    dsimp only [setReg32, setReg64, getReg32, getReg64]
    change execVirtioDmaLoop cfg (24 + 1) _ _ _ _ = _
    rw [step_load32 (by rfl : findVirtioInstr buggyConsumeDecoded 0x1a = some ⟨0x1a, 0x1f, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩)]
    have hr2 : ∀ fls, readMem32Dma cfg
        { memSt := { stBase with rax := 1#64, r8 := 0#64, r9 := 0#64, flags := fls },
          dmaReadSeq := 1, traceRev := tr2, redZoneClean := true }
        { base := some .rdi, index := some (.r9, 3), disp := some 4#64 } =
        (7#32, { memSt := { stBase with rax := 1#64, r8 := 0#64, r9 := 0#64, flags := fls },
                 dmaReadSeq := 2, traceRev := tr3, redZoneClean := true }) := by
      intro fls; unfold readMem32Dma
      simp only [cfg, stBase, wr, buggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        adversarialToctouOracle, evalMemAddr, getReg64, isRedZoneAccess, canReadCaller, tr3, tr2]
      have haddr : 0x10000#64 + (0#64 <<< 3#64) + 4#64 = 0x10000#64 + 4#64 := by decide
      have h32 : readU32 (writeU32 emptyMem (0x10000#64 + 4#64) 7#32) (0x10000#64 + 4#64) = 7#32 := by decide
      have hsp : inRangeSpanB (0x10000#64 + 4#64) 4 (0x10000#64, USED_RING_BYTES) = true := by decide
      have hrz : inRangeSpanB (0x10000#64 + 4#64) 4 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      have hoff : (0x10000#64 + 4#64 - 0x10000#64).toNat = 4 := by decide
      simp only [haddr, h32, hsp, hrz, hoff, inAnyRangeSpanB,
        Bool.or_false, Bool.true_or, Bool.not_true, Bool.not_false, Bool.and_true, ↓reduceIte]
      rfl
    dsimp only
    rw [show BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 0#64)) &&& 255#32) = 0#64 from rfl,
        hr2]
    dsimp only [setReg32, setReg64]
    rw [show BitVec.zeroExtend 64 7#32 = 7#64 from rfl]
    change execVirtioDmaLoop cfg (23 + 1) _ _ _ _ = _
    rw [step_load32 (by rfl : findVirtioInstr buggyConsumeDecoded 0x1f = some ⟨0x1f, 0x24, .load32 .r11 { base := some .rdi, index := some (.r9, 3), disp := some 8#64 }⟩)]
    have hr3 : ∀ fls, readMem32Dma cfg
        { memSt := { stBase with rax := 1#64, r8 := 0#64, r9 := 0#64, r10 := 7#64, flags := fls },
          dmaReadSeq := 2, traceRev := tr3, redZoneClean := true }
        { base := some .rdi, index := some (.r9, 3), disp := some 8#64 } =
        (64#32, { memSt := { stBase with rax := 1#64, r8 := 0#64, r9 := 0#64, r10 := 7#64, flags := fls },
                  dmaReadSeq := 3, traceRev := tr4, redZoneClean := true }) := by
      intro fls; unfold readMem32Dma
      simp only [cfg, stBase, wr, buggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        adversarialToctouOracle, evalMemAddr, getReg64, isRedZoneAccess, canReadCaller, tr4, tr3]
      have haddr : 0x10000#64 + (0#64 <<< 3#64) + 8#64 = 0x10000#64 + 8#64 := by decide
      have h32 : readU32 (writeU32 emptyMem (0x10000#64 + 8#64) 64#32) (0x10000#64 + 8#64) = 64#32 := by decide
      have hsp : inRangeSpanB (0x10000#64 + 8#64) 4 (0x10000#64, USED_RING_BYTES) = true := by decide
      have hrz : inRangeSpanB (0x10000#64 + 8#64) 4 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      have hoff : (0x10000#64 + 8#64 - 0x10000#64).toNat = 8 := by decide
      simp only [haddr, h32, hsp, hrz, hoff, inAnyRangeSpanB,
        Bool.or_false, Bool.true_or, Bool.not_true, Bool.not_false, Bool.and_true, ↓reduceIte]
      rfl
    dsimp only; rw [hr3]
    dsimp only [setReg32, setReg64]
    rw [show BitVec.zeroExtend 64 64#32 = 64#64 from rfl]
    change execVirtioDmaLoop cfg (22 + 1) _ _ _ _ = _
    rw [step_cmp32Imm (by rfl : findVirtioInstr buggyConsumeDecoded 0x24 = some ⟨0x24, 0x2b, .cmp32Imm .r10 0x100#32⟩)]
    dsimp only [getReg32, getReg64]
    change execVirtioDmaLoop cfg (21 + 1) _ _ _ _ = _
    rw [step_jcc (taken := false)
          (by rfl : findVirtioInstr buggyConsumeDecoded 0x2b = some ⟨0x2b, 0x2d, .jcc .ae 0x64⟩)
          (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change execVirtioDmaLoop cfg (20 + 1) _ _ _ _ = _
    rw [step_loadZx8 (by rfl : findVirtioInstr buggyConsumeDecoded 0x2d = some ⟨0x2d, 0x32, .loadZx8 .rax { base := some .rsi, index := some (.r10, 0), disp := none }⟩)]
    have hr4 : ∀ fls, readMem8Dma cfg
        { memSt := { stBase with rax := 1#64, r8 := 0#64, r9 := 0#64, r10 := 7#64, r11 := 64#64, flags := fls },
          dmaReadSeq := 3, traceRev := tr4, redZoneClean := true }
        { base := some .rsi, index := some (.r10, 0), disp := none } =
        (1#8, { memSt := { stBase with rax := 1#64, r8 := 0#64, r9 := 0#64, r10 := 7#64, r11 := 64#64, flags := fls },
                dmaReadSeq := 3, traceRev := tr4, redZoneClean := true }) := by
      intro fls; unfold readMem8Dma
      simp only [cfg, stBase, wr, buggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, targetsUsedRing, isRedZoneAccess, canReadCaller, readU8Bv]
      have ht : inRangeSpanB (0x20000#64 + 7#64) 1 (0x10000#64, USED_RING_BYTES) = false := by decide
      have hw : inAnyRangeSpanB (0x20000#64 + 7#64) 1 [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, STATE_OUT_BYTES)] = true := by decide
      have hrz : inRangeSpanB (0x20000#64 + 7#64) 1 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [ht, hw, hrz, writeU8_eq, Bool.false_eq_true, ↓reduceIte,
        Bool.or_false, Bool.or_true, Bool.not_true]
      rfl
    dsimp only; rw [hr4]
    dsimp only [setReg64]; rw [show BitVec.zeroExtend 64 1#8 = 1#64 from rfl]
    change execVirtioDmaLoop cfg (19 + 1) _ _ _ _ = _
    rw [step_cmp32Imm (by rfl : findVirtioInstr buggyConsumeDecoded 0x32 = some ⟨0x32, 0x35, .cmp32Imm .rax 1#32⟩)]
    dsimp only [getReg32, getReg64]
    change execVirtioDmaLoop cfg (18 + 1) _ _ _ _ = _
    rw [step_jcc (taken := false)
          (by rfl : findVirtioInstr buggyConsumeDecoded 0x35 = some ⟨0x35, 0x37, .jcc .ne 0x6c⟩)
          (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change execVirtioDmaLoop cfg (17 + 1) _ _ _ _ = _
    rw [step_cmp64RR (by rfl : findVirtioInstr buggyConsumeDecoded 0x37 = some ⟨0x37, 0x3a, .cmp64RR .r11 .rcx⟩)]
    dsimp only [getReg64]
    change execVirtioDmaLoop cfg (16 + 1) _ _ _ _ = _
    rw [step_jcc (taken := false)
          (by rfl : findVirtioInstr buggyConsumeDecoded 0x3a = some ⟨0x3a, 0x3c, .jcc .g 0x74⟩)
          (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change execVirtioDmaLoop cfg (15 + 1) _ _ _ _ = _
    rw [step_store8Imm (by rfl : findVirtioInstr buggyConsumeDecoded 0x3c = some ⟨0x3c, 0x41, .store8Imm { base := some .rsi, index := some (.r10, 0), disp := none } 0#8⟩)]
    have hw1 : ∀ fls, writeMem8Dma
        { memSt := { stBase with rax := 1#64, r8 := 0#64, r9 := 0#64, r10 := 7#64, r11 := 64#64, flags := fls },
          dmaReadSeq := 3, traceRev := tr4, redZoneClean := true }
        { base := some .rsi, index := some (.r10, 0), disp := none } 0#8 =
        { memSt := { stBase with rax := 1#64, r8 := 0#64, r9 := 0#64, r10 := 7#64, r11 := 64#64, flags := fls, mem := m1 },
          dmaReadSeq := 3, traceRev := tr4, redZoneClean := true } := by
      intro fls; unfold writeMem8Dma
      simp only [stBase, wr, buggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, isRedZoneAccess]
      have hcan : inAnyRangeSpanB (0x20000#64 + 7#64) 1 [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, STATE_OUT_BYTES)] = true := by decide
      have hrz : inRangeSpanB (0x20000#64 + 7#64) 1 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [hcan, hrz, Bool.or_false, Bool.not_true, Bool.not_false, Bool.and_true,
        writeU8BvCond, writeU8Cond_true, m1, m0, writeU8Bv]
    rw [hw1]
    change execVirtioDmaLoop cfg (14 + 1) _ _ _ _ = _
    rw [step_inc32R (by rfl : findVirtioInstr buggyConsumeDecoded 0x41 = some ⟨0x41, 0x44, .inc32R .r8⟩)]
    change execVirtioDmaLoop cfg (13 + 1) _ _ _ _ = _
    rw [step_and32Imm (by rfl : findVirtioInstr buggyConsumeDecoded 0x44 = some ⟨0x44, 0x4b, .and32Imm .r8 0xffff#32⟩)]
    dsimp only [setReg32, setReg64, getReg32, getReg64]
    rw [show BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 0#64 + 1#32)) &&& 0xffff#32) = 1#64 from rfl]
    change execVirtioDmaLoop cfg (12 + 1) _ _ _ _ = _
    rw [step_store64 (by rfl : findVirtioInstr buggyConsumeDecoded 0x4b = some ⟨0x4b, 0x4e, .store64 { base := some .rdx, index := none, disp := none } .r8⟩)]
    have hw2 : ∀ fls, writeMem64Dma
        { memSt := { stBase with rax := 1#64, r8 := 1#64, r9 := 0#64, r10 := 7#64, r11 := 64#64, flags := fls, mem := m1 },
          dmaReadSeq := 3, traceRev := tr4, redZoneClean := true }
        { base := some .rdx, index := none, disp := none } 1#64 =
        { memSt := { stBase with rax := 1#64, r8 := 1#64, r9 := 0#64, r10 := 7#64, r11 := 64#64, flags := fls, mem := m2 },
          dmaReadSeq := 3, traceRev := tr4, redZoneClean := true } := by
      intro fls; unfold writeMem64Dma
      simp only [stBase, wr, buggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, isRedZoneAccess]
      have hcan : inAnyRangeSpanB 0x30000#64 8 [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, STATE_OUT_BYTES)] = true := by decide
      have hrz : inRangeSpanB 0x30000#64 8 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [hcan, hrz, Bool.or_false, Bool.not_true, Bool.not_false, Bool.and_true,
        writeU64Cond, writeU8BvCond, writeU8Cond_true, m2, writeU64, writeU8Bv]
    dsimp only [getReg64]; rw [hw2]
    change execVirtioDmaLoop cfg (11 + 1) _ _ _ _ = _
    rw [step_store64 (by rfl : findVirtioInstr buggyConsumeDecoded 0x4e = some ⟨0x4e, 0x52, .store64 { base := some .rdx, index := none, disp := some 8#64 } .r10⟩)]
    have hw3 : ∀ fls, writeMem64Dma
        { memSt := { stBase with rax := 1#64, r8 := 1#64, r9 := 0#64, r10 := 7#64, r11 := 64#64, flags := fls, mem := m2 },
          dmaReadSeq := 3, traceRev := tr4, redZoneClean := true }
        { base := some .rdx, index := none, disp := some 8#64 } 7#64 =
        { memSt := { stBase with rax := 1#64, r8 := 1#64, r9 := 0#64, r10 := 7#64, r11 := 64#64, flags := fls, mem := m3 },
          dmaReadSeq := 3, traceRev := tr4, redZoneClean := true } := by
      intro fls; unfold writeMem64Dma
      simp only [stBase, wr, buggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, isRedZoneAccess]
      have hcan : inAnyRangeSpanB (0x30000#64 + 8#64) 8 [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, STATE_OUT_BYTES)] = true := by decide
      have hrz : inRangeSpanB (0x30000#64 + 8#64) 8 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [hcan, hrz, Bool.or_false, Bool.not_true, Bool.not_false, Bool.and_true,
        writeU64Cond, writeU8BvCond, writeU8Cond_true, m3, writeU64, writeU8Bv]
    dsimp only [getReg64]; rw [hw3]
    change execVirtioDmaLoop cfg (10 + 1) _ _ _ _ = _
    -- BUGGY SECOND FETCH AT 0x52!! Reads 9000 from adversarialToctouOracle 3!
    rw [step_load32 (by rfl : findVirtioInstr buggyConsumeDecoded 0x52 = some ⟨0x52, 0x57, .load32 .r11 { base := some .rdi, index := some (.r9, 3), disp := some 8#64 }⟩)]
    have hr5 : ∀ fls, readMem32Dma cfg
        { memSt := { stBase with rax := 1#64, r8 := 1#64, r9 := 0#64, r10 := 7#64, r11 := 64#64, flags := fls, mem := m3 },
          dmaReadSeq := 3, traceRev := tr4, redZoneClean := true }
        { base := some .rdi, index := some (.r9, 3), disp := some 8#64 } =
        (9000#32, { memSt := { stBase with rax := 1#64, r8 := 1#64, r9 := 0#64, r10 := 7#64, r11 := 64#64, flags := fls, mem := m3 },
                    dmaReadSeq := 4, traceRev := tr5, redZoneClean := true }) := by
      intro fls; unfold readMem32Dma
      simp only [cfg, stBase, wr, buggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        adversarialToctouOracle, evalMemAddr, getReg64, isRedZoneAccess, canReadCaller, tr5, tr4]
      have haddr : 0x10000#64 + (0#64 <<< 3#64) + 8#64 = 0x10000#64 + 8#64 := by decide
      have h32 : readU32 (writeU32 emptyMem (0x10000#64 + 8#64) 9000#32) (0x10000#64 + 8#64) = 9000#32 := by decide
      have hsp : inRangeSpanB (0x10000#64 + 8#64) 4 (0x10000#64, USED_RING_BYTES) = true := by decide
      have hrz : inRangeSpanB (0x10000#64 + 8#64) 4 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      have hoff : (0x10000#64 + 8#64 - 0x10000#64).toNat = 8 := by decide
      simp only [haddr, h32, hsp, hrz, hoff, inAnyRangeSpanB,
        Bool.or_false, Bool.true_or, Bool.not_true, Bool.not_false, Bool.and_true, ↓reduceIte]
      rfl
    dsimp only; rw [hr5]
    dsimp only [setReg32, setReg64]
    rw [show BitVec.zeroExtend 64 9000#32 = 9000#64 from rfl]
    change execVirtioDmaLoop cfg (9 + 1) _ _ _ _ = _
    rw [step_store64 (by rfl : findVirtioInstr buggyConsumeDecoded 0x57 = some ⟨0x57, 0x5b, .store64 { base := some .rdx, index := none, disp := some 16#64 } .r11⟩)]
    have hw4 : ∀ fls, writeMem64Dma
        { memSt := { stBase with rax := 1#64, r8 := 1#64, r9 := 0#64, r10 := 7#64, r11 := 9000#64, flags := fls, mem := m3 },
          dmaReadSeq := 4, traceRev := tr5, redZoneClean := true }
        { base := some .rdx, index := none, disp := some 16#64 } 9000#64 =
        { memSt := { stBase with rax := 1#64, r8 := 1#64, r9 := 0#64, r10 := 7#64, r11 := 9000#64, flags := fls, mem := m4 },
          dmaReadSeq := 4, traceRev := tr5, redZoneClean := true } := by
      intro fls; unfold writeMem64Dma
      simp only [stBase, wr, buggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, isRedZoneAccess]
      have hcan : inAnyRangeSpanB (0x30000#64 + 16#64) 8 [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, STATE_OUT_BYTES)] = true := by decide
      have hrz : inRangeSpanB (0x30000#64 + 16#64) 8 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [hcan, hrz, Bool.or_false, Bool.not_true, Bool.not_false, Bool.and_true,
        writeU64Cond, writeU8BvCond, writeU8Cond_true, m4, writeU64, writeU8Bv]
    dsimp only [getReg64]; rw [hw4]
    change execVirtioDmaLoop cfg (8 + 1) _ _ _ _ = _
    rw [step_mov32Imm (by rfl : findVirtioInstr buggyConsumeDecoded 0x5b = some ⟨0x5b, 0x60, .mov32Imm .rax 1#32⟩)]
    change execVirtioDmaLoop cfg (7 + 1) _ _ _ _ = _
    rw [step_ret_ok (by rfl : findVirtioInstr buggyConsumeDecoded 0x60 = some ⟨0x60, 0x61, .ret⟩)
          rfl rfl rfl rfl rfl]
    rfl
  have hLen9000 : readU64 m4 (0x30000#64 + 16#64) = 9000#64 := readU64_writeU64_self _ _ _
  have hCnt2 : countReadUsedLen tr5.reverse = 2 := rfl
  refine ⟨⟨_, hExecPost, rfl, hLen9000, by rw [hLen9000]; decide, hCnt2⟩, ?_⟩
  intro hSafe
  rcases hSafe buggyInitState adversarialToctouOracle pollModeIF0 buggyInit_precond with
    ⟨post', hExec', hZdf', _, _⟩
  have heq : post' = _ := Option.some.inj (hExec'.symm.trans hExecPost)
  rw [heq] at hZdf'
  have hle : countReadUsedLen tr5.reverse ≤ 1 := hZdf'.2.2
  rw [hCnt2] at hle
  omega

/-! ### 7.2 Missing `sfence` Tamper Refutation (`recycle_missing_sfence_refuted`) -/

def noSfenceRecycleDecoded : List DecodedVirtioInstr :=
  [ ⟨0x00, 0x07, .cmp64Imm .rcx (signExt32To64 0x100)⟩,
    ⟨0x07, 0x09, .jcc .ae 0x44⟩,
    ⟨0x09, 0x0d, .loadZx8 .rax { base := some .rsi, index := some (.rcx, 0), disp := none }⟩,
    ⟨0x0d, 0x0f, .test32RR .rax .rax⟩,
    ⟨0x0f, 0x11, .jcc .ne 0x4c⟩,
    ⟨0x11, 0x15, .store8Imm { base := some .rsi, index := some (.rcx, 0), disp := none } 1#8⟩,
    ⟨0x15, 0x19, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩,
    ⟨0x19, 0x1c, .mov32RR .r9 .r8⟩,
    ⟨0x1c, 0x23, .and32Imm .r9 0xff#32⟩,
    ⟨0x23, 0x29, .store16 { base := some .rdi, index := some (.r9, 1), disp := some 4#64 } .rcx⟩,
    ⟨0x29, 0x2a, .nop⟩,
    ⟨0x2a, 0x2b, .nop⟩,
    ⟨0x2b, 0x2c, .nop⟩,
    ⟨0x2c, 0x2f, .inc32R .r8⟩,
    ⟨0x2f, 0x36, .and32Imm .r8 0xffff#32⟩,
    ⟨0x36, 0x3b, .store16 { base := some .rdi, index := none, disp := some 2#64 } .r8⟩,
    ⟨0x3b, 0x3e, .store64 { base := some .rdx, index := none, disp := none } .r8⟩,
    ⟨0x3e, 0x43, .mov32Imm .rax 1#32⟩,
    ⟨0x43, 0x44, .ret⟩,
    ⟨0x44, 0x4b, .mov64Imm .rax (signExt32To64 0xffffffff)⟩,
    ⟨0x4b, 0x4c, .ret⟩,
    ⟨0x4c, 0x53, .mov64Imm .rax (signExt32To64 0xfffffffe)⟩,
    ⟨0x53, 0x54, .ret⟩ ]

private theorem dec_n29 (r : List UInt8) : decodeVirtioDmaInstrAt 0x29 84 (0x90 :: r) = some (⟨0x29, 0x2a, .nop⟩, r) := rfl
private theorem dec_n2a (r : List UInt8) : decodeVirtioDmaInstrAt 0x2a 84 (0x90 :: r) = some (⟨0x2a, 0x2b, .nop⟩, r) := rfl
private theorem dec_n2b (r : List UInt8) : decodeVirtioDmaInstrAt 0x2b 84 (0x90 :: r) = some (⟨0x2b, 0x2c, .nop⟩, r) := rfl

theorem decodeVirtioDmaProgram_no_sfence :
    decodeVirtioDmaProgram virtioRxRecycleNoSfenceBuggyBytes = some noSfenceRecycleDecoded := by
  unfold decodeVirtioDmaProgram virtioRxRecycleNoSfenceBuggyBytes noSfenceRecycleDecoded
  change decodeVirtioDmaLoop 84 0 84 _ = some _
  apply decodeVirtioDmaLoop_step (dec_r00 _)
  apply decodeVirtioDmaLoop_step (dec_r07 _)
  apply decodeVirtioDmaLoop_step (dec_r09 _)
  apply decodeVirtioDmaLoop_step (dec_r0d _)
  apply decodeVirtioDmaLoop_step (dec_r0f _)
  apply decodeVirtioDmaLoop_step (dec_r11 _)
  apply decodeVirtioDmaLoop_step (dec_r15 _)
  apply decodeVirtioDmaLoop_step (dec_r19 _)
  apply decodeVirtioDmaLoop_step (dec_r1c _)
  apply decodeVirtioDmaLoop_step (dec_r23 _)
  apply decodeVirtioDmaLoop_step (dec_n29 _)
  apply decodeVirtioDmaLoop_step (dec_n2a _)
  apply decodeVirtioDmaLoop_step (dec_n2b _)
  apply decodeVirtioDmaLoop_step (dec_r2c _)
  apply decodeVirtioDmaLoop_step (dec_r2f _)
  apply decodeVirtioDmaLoop_step (dec_r36 _)
  apply decodeVirtioDmaLoop_step (dec_r3b _)
  apply decodeVirtioDmaLoop_step (dec_r3e _)
  apply decodeVirtioDmaLoop_step (dec_r43 _)
  apply decodeVirtioDmaLoop_step (dec_r44 _)
  apply decodeVirtioDmaLoop_step (dec_r4b _)
  apply decodeVirtioDmaLoop_step (dec_r4c _)
  apply decodeVirtioDmaLoop_step (dec_r53 _)
  rfl

/-- **Fail-Closed Negative Control 2 (`recycle_missing_sfence_refuted`)**:
Replacing `sfence` (`0F AE F8`) with `nop; nop; nop` (`90 90 90`) still returns `1`,
yet emits `[writeAvailRing, writeAvailIdx]` with ZERO `dmaReleaseBarrier` — mathematically
refuting `virtioRecycleAvailSafe virtioRxRecycleNoSfenceBuggyBytes`! -/
theorem recycle_missing_sfence_refuted :
    ¬ virtioRecycleAvailSafe virtioRxRecycleNoSfenceBuggyBytes := by
  intro hSafe
  let init0 := defaultMemAbiInit 0x10000#64 0x20000#64 0x30000#64 7#64 emptyMem []
  have hpre0 : virtioRecyclePrecond init0 pollModeIF0 :=
    ⟨⟨rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide, by decide⟩
  let cfg : DmaConfig :=
    { usedRingBase := none, availRingBase := some 0x10000#64,
      mmioNotifyAddr := none, devOracle := fun _ => emptyMem }
  let wr : List MemRange :=
    [(0x10000#64, AVAIL_RING_BYTES), (0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, SHADOW_IDX_BYTES)]
  rcases hSafe init0 (fun _ => emptyMem) pollModeIF0 hpre0 with ⟨post, hExec, hOrd⟩
  let stBase : MemState := initMemStateFromAbi wr init0
  let m1 : Mem := writeU8Bv emptyMem (0x20000#64 + 7#64) 1#8
  let m2 : Mem := writeU16 m1 (0x10000#64 + 4#64) 7#16
  let m3 : Mem := writeU16 m2 (0x10000#64 + 2#64) 1#16
  let m4 : Mem := writeU64 m3 0x30000#64 1#64
  let tr1 : List DmaEvent := [.writeAvailRing 0 (0x10000#64 + 4#64) 7#16]
  let tr2 : List DmaEvent := .writeAvailIdx (0x10000#64 + 2#64) 1#16 :: tr1
  have hExecP : execVirtioDmaAbi cfg virtioRxRecycleNoSfenceBuggyBytes wr 24 init0 =
      some {
        abi := { rax := 1#64, rbx := 0#64, rbp := 0#64,
                 r12 := 0#64, r13 := 0#64, r14 := 0#64, r15 := 0#64,
                 rsp := 0x00007FFFFFFFE000#64 + 8#64, retPc := 0x0000000000401000#64,
                 flags := logicFlags ((0#32 + 1#32) &&& 0xffff#32), mem := m4 },
        trace := tr2.reverse,
        dmaReadSeq := 0 } := by
    unfold execVirtioDmaAbi; rw [decodeVirtioDmaProgram_no_sfence]; dsimp only
    change execVirtioDmaLoop cfg (23 + 1) noSfenceRecycleDecoded 0 init0.retAddr
      { memSt := stBase, dmaReadSeq := 0, traceRev := [], redZoneClean := true } = _
    rw [step_cmp64Imm (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x00 = some ⟨0x00, 0x07, .cmp64Imm .rcx (signExt32To64 0x100)⟩)]
    dsimp only [getReg64]
    change execVirtioDmaLoop cfg (22 + 1) _ _ _ _ = _
    rw [step_jcc (taken := false)
          (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x07 = some ⟨0x07, 0x09, .jcc .ae 0x44⟩)
          (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change execVirtioDmaLoop cfg (21 + 1) _ _ _ _ = _
    rw [step_loadZx8 (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x09 = some ⟨0x09, 0x0d, .loadZx8 .rax { base := some .rsi, index := some (.rcx, 0), disp := none }⟩)]
    have hr0 : ∀ fls, readMem8Dma cfg
        { memSt := { stBase with flags := fls }, dmaReadSeq := 0, traceRev := [], redZoneClean := true }
        { base := some .rsi, index := some (.rcx, 0), disp := none } =
        (0#8, { memSt := { stBase with flags := fls }, dmaReadSeq := 0, traceRev := [], redZoneClean := true }) := by
      intro fls; unfold readMem8Dma
      simp only [cfg, stBase, wr, init0, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, targetsUsedRing, isRedZoneAccess, canReadCaller, readU8Bv, emptyMem]
      have hw : inAnyRangeSpanB (0x20000#64 + 7#64) 1 [(0x10000#64, AVAIL_RING_BYTES), (0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, SHADOW_IDX_BYTES)] = true := by decide
      have hrz : inRangeSpanB (0x20000#64 + 7#64) 1 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [hw, hrz, Bool.or_false, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    dsimp only; rw [hr0]
    dsimp only [setReg64]; rw [show BitVec.zeroExtend 64 0#8 = 0#64 from rfl]
    change execVirtioDmaLoop cfg (20 + 1) _ _ _ _ = _
    rw [step_test32RR (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x0d = some ⟨0x0d, 0x0f, .test32RR .rax .rax⟩)]
    dsimp only [getReg32, getReg64]
    change execVirtioDmaLoop cfg (19 + 1) _ _ _ _ = _
    rw [step_jcc (taken := false)
          (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x0f = some ⟨0x0f, 0x11, .jcc .ne 0x4c⟩)
          (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change execVirtioDmaLoop cfg (18 + 1) _ _ _ _ = _
    rw [step_store8Imm (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x11 = some ⟨0x11, 0x15, .store8Imm { base := some .rsi, index := some (.rcx, 0), disp := none } 1#8⟩)]
    have hw1 : ∀ fls, writeMem8Dma
        { memSt := { stBase with rax := 0#64, flags := fls }, dmaReadSeq := 0, traceRev := [], redZoneClean := true }
        { base := some .rsi, index := some (.rcx, 0), disp := none } 1#8 =
        { memSt := { stBase with rax := 0#64, flags := fls, mem := m1 }, dmaReadSeq := 0, traceRev := [], redZoneClean := true } := by
      intro fls; unfold writeMem8Dma
      simp only [stBase, wr, init0, defaultMemAbiInit, initMemStateFromAbi, evalMemAddr, getReg64, isRedZoneAccess]
      have hcan : inAnyRangeSpanB (0x20000#64 + 7#64) 1 [(0x10000#64, AVAIL_RING_BYTES), (0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, SHADOW_IDX_BYTES)] = true := by decide
      have hrz : inRangeSpanB (0x20000#64 + 7#64) 1 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [hcan, hrz, Bool.or_false, Bool.not_true, Bool.not_false, Bool.and_true,
        writeU8BvCond, writeU8Cond_true, m1, writeU8Bv]
    rw [hw1]
    change execVirtioDmaLoop cfg (17 + 1) _ _ _ _ = _
    rw [step_loadZx16 (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x15 = some ⟨0x15, 0x19, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩)]
    have hr1 : ∀ fls, readMem16Dma cfg
        { memSt := { stBase with rax := 0#64, flags := fls, mem := m1 }, dmaReadSeq := 0, traceRev := [], redZoneClean := true }
        { base := some .rdx, index := none, disp := none } =
        (0#16, { memSt := { stBase with rax := 0#64, flags := fls, mem := m1 }, dmaReadSeq := 0, traceRev := [], redZoneClean := true }) := by
      intro fls; unfold readMem16Dma
      simp only [cfg, stBase, wr, init0, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, isRedZoneAccess, canReadCaller]
      have h16 : readU16 m1 0x30000#64 = 0#16 := by decide
      have hcan : inAnyRangeSpanB 0x30000#64 2 [(0x10000#64, AVAIL_RING_BYTES), (0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, SHADOW_IDX_BYTES)] = true := by decide
      have hrz : inRangeSpanB 0x30000#64 2 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [h16, hcan, hrz, Bool.or_false, Bool.or_true, Bool.not_true, Bool.not_false, Bool.and_true]
    dsimp only; rw [hr1]
    dsimp only [setReg64]; rw [show BitVec.zeroExtend 64 0#16 = 0#64 from rfl]
    change execVirtioDmaLoop cfg (16 + 1) _ _ _ _ = _
    rw [step_mov32RR (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x19 = some ⟨0x19, 0x1c, .mov32RR .r9 .r8⟩)]
    change execVirtioDmaLoop cfg (15 + 1) _ _ _ _ = _
    rw [step_and32Imm (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x1c = some ⟨0x1c, 0x23, .and32Imm .r9 0xff#32⟩)]
    dsimp only [setReg32, setReg64, getReg32, getReg64]
    rw [show BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 0#64)) &&& 255#32) = 0#64 from rfl]
    change execVirtioDmaLoop cfg (14 + 1) _ _ _ _ = _
    rw [step_store16 (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x23 = some ⟨0x23, 0x29, .store16 { base := some .rdi, index := some (.r9, 1), disp := some 4#64 } .rcx⟩)]
    have hw2 : ∀ fls, writeMem16Dma cfg
        { memSt := { stBase with rax := 0#64, r8 := 0#64, r9 := 0#64, flags := fls, mem := m1 },
          dmaReadSeq := 0, traceRev := [], redZoneClean := true }
        { base := some .rdi, index := some (.r9, 1), disp := some 4#64 } 7#16 =
        { memSt := { stBase with rax := 0#64, r8 := 0#64, r9 := 0#64, flags := fls, mem := m2 },
          dmaReadSeq := 0, traceRev := tr1, redZoneClean := true } := by
      intro fls; unfold writeMem16Dma
      simp only [cfg, stBase, wr, init0, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, isRedZoneAccess, tr1]
      have haddr : 0x10000#64 + (0#64 <<< 1#64) + 4#64 = 0x10000#64 + 4#64 := by decide
      have hsp : inRangeSpanB (0x10000#64 + 4#64) 2 (0x10000#64, AVAIL_RING_BYTES) = true := by decide
      have hcan : inAnyRangeSpanB (0x10000#64 + 4#64) 2 [(0x10000#64, AVAIL_RING_BYTES), (0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, SHADOW_IDX_BYTES)] = true := by decide
      have hrz : inRangeSpanB (0x10000#64 + 4#64) 2 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      have hoff : (0x10000#64 + 4#64 - 0x10000#64).toNat = 4 := by decide
      simp only [haddr, hsp, hcan, hrz, hoff, Bool.or_false, Bool.not_true, Bool.not_false,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte, writeU16Cond, writeU8BvCond, writeU8Cond_true,
        m2, writeU16, writeU8Bv]
      rfl
    dsimp only [getReg16, getReg64]
    rw [show BitVec.extractLsb' 0 16 stBase.rcx = 7#16 from rfl, hw2]
    change execVirtioDmaLoop cfg (13 + 1) _ _ _ _ = _
    rw [step_nop (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x29 = some ⟨0x29, 0x2a, .nop⟩)]
    change execVirtioDmaLoop cfg (12 + 1) _ _ _ _ = _
    rw [step_nop (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x2a = some ⟨0x2a, 0x2b, .nop⟩)]
    change execVirtioDmaLoop cfg (11 + 1) _ _ _ _ = _
    rw [step_nop (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x2b = some ⟨0x2b, 0x2c, .nop⟩)]
    change execVirtioDmaLoop cfg (10 + 1) _ _ _ _ = _
    rw [step_inc32R (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x2c = some ⟨0x2c, 0x2f, .inc32R .r8⟩)]
    change execVirtioDmaLoop cfg (9 + 1) _ _ _ _ = _
    rw [step_and32Imm (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x2f = some ⟨0x2f, 0x36, .and32Imm .r8 0xffff#32⟩)]
    dsimp only [setReg32, setReg64, getReg32, getReg64]
    rw [show BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 0#64 + 1#32)) &&& 0xffff#32) = 1#64 from rfl]
    change execVirtioDmaLoop cfg (8 + 1) _ _ _ _ = _
    rw [step_store16 (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x36 = some ⟨0x36, 0x3b, .store16 { base := some .rdi, index := none, disp := some 2#64 } .r8⟩)]
    have hw3 : ∀ fls, writeMem16Dma cfg
        { memSt := { stBase with rax := 0#64, r8 := 1#64, r9 := 0#64, flags := fls, mem := m2 },
          dmaReadSeq := 0, traceRev := tr1, redZoneClean := true }
        { base := some .rdi, index := none, disp := some 2#64 } 1#16 =
        { memSt := { stBase with rax := 0#64, r8 := 1#64, r9 := 0#64, flags := fls, mem := m3 },
          dmaReadSeq := 0, traceRev := tr2, redZoneClean := true } := by
      intro fls; unfold writeMem16Dma
      simp only [cfg, stBase, wr, init0, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, isRedZoneAccess, tr2, tr1]
      have hsp : inRangeSpanB (0x10000#64 + 2#64) 2 (0x10000#64, AVAIL_RING_BYTES) = true := by decide
      have hcan : inAnyRangeSpanB (0x10000#64 + 2#64) 2 [(0x10000#64, AVAIL_RING_BYTES), (0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, SHADOW_IDX_BYTES)] = true := by decide
      have hrz : inRangeSpanB (0x10000#64 + 2#64) 2 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      have hoff : (0x10000#64 + 2#64 - 0x10000#64).toNat = 2 := by decide
      simp only [hsp, hcan, hrz, hoff, Bool.or_false, Bool.not_true, Bool.not_false,
        Bool.and_true, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, writeU16Cond,
        writeU8BvCond, writeU8Cond_true, m3, writeU16, writeU8Bv]
    dsimp only [getReg16, getReg64]
    rw [show BitVec.extractLsb' 0 16 1#64 = 1#16 from rfl, hw3]
    change execVirtioDmaLoop cfg (7 + 1) _ _ _ _ = _
    rw [step_store64 (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x3b = some ⟨0x3b, 0x3e, .store64 { base := some .rdx, index := none, disp := none } .r8⟩)]
    have hw4 : ∀ fls, writeMem64Dma
        { memSt := { stBase with rax := 0#64, r8 := 1#64, r9 := 0#64, flags := fls, mem := m3 },
          dmaReadSeq := 0, traceRev := tr2, redZoneClean := true }
        { base := some .rdx, index := none, disp := none } 1#64 =
        { memSt := { stBase with rax := 0#64, r8 := 1#64, r9 := 0#64, flags := fls, mem := m4 },
          dmaReadSeq := 0, traceRev := tr2, redZoneClean := true } := by
      intro fls; unfold writeMem64Dma
      simp only [stBase, wr, init0, defaultMemAbiInit, initMemStateFromAbi, evalMemAddr, getReg64, isRedZoneAccess]
      have hcan : inAnyRangeSpanB 0x30000#64 8 [(0x10000#64, AVAIL_RING_BYTES), (0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, SHADOW_IDX_BYTES)] = true := by decide
      have hrz : inRangeSpanB 0x30000#64 8 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [hcan, hrz, Bool.or_false, Bool.not_true, Bool.not_false, Bool.and_true,
        writeU64Cond, writeU8BvCond, writeU8Cond_true, m4, writeU64, writeU8Bv]
    dsimp only [getReg64]; rw [hw4]
    change execVirtioDmaLoop cfg (6 + 1) _ _ _ _ = _
    rw [step_mov32Imm (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x3e = some ⟨0x3e, 0x43, .mov32Imm .rax 1#32⟩)]
    change execVirtioDmaLoop cfg (5 + 1) _ _ _ _ = _
    rw [step_ret_ok (by rfl : findVirtioInstr noSfenceRecycleDecoded 0x43 = some ⟨0x43, 0x44, .ret⟩)
          rfl rfl rfl rfl rfl]
    rfl
  have heq : post = _ := Option.some.inj (hExec.symm.trans hExecP)
  rw [heq] at hOrd
  rcases hOrd rfl with ⟨i, j, k, _, _, _, _, _, hij, hjk, _, _, hk⟩
  -- trace `tr2.reverse` has length 2, so i < j < k implies k >= 2 -> tr[k]? = none!
  match k with
  | 0 | 1 => omega
  | k' + 2 => simp [tr2, tr1] at hk

/-! ### 7.3 Explicit 16-Bit Wraparound (`65535 → 0`) Corollaries -/

/-- Explicit 16-bit wraparound witness (`last_used_idx = 65535 → 0`) for `virtio_rx_consume_validate`. -/
theorem consume_wraparound_65535_to_0
    (init : MemAbiInitState) (devOracle : Nat → BitVec 64 → UInt8) (pollHyp : SingleCorePollModeHyp)
    (hpre : virtioConsumePrecond init pollHyp)
    (hLast : readU16 init.mem0 init.rdx = 65535#16)
    (hUsed : readU16 (devOracle 0) (init.rdi + 2#64) = 0#16)
    (hIdLt : (readU32 (devOracle 1) (init.rdi + BitVec.ofNat 64 (4 + 8 * 255))).toNat < 256)
    (hOwn : init.mem0 (init.rsi + BitVec.zeroExtend 64 (readU32 (devOracle 1) (init.rdi + BitVec.ofNat 64 (4 + 8 * 255)))) = 1)
    (hLen : (BitVec.zeroExtend 64 (readU32 (devOracle 2) (init.rdi + BitVec.ofNat 64 (8 + 8 * 255)))).toInt ≤ init.rcx.toInt) :
    ∃ post : DmaPostState,
      execVirtioDmaAbi
        { usedRingBase := some init.rdi, availRingBase := none, mmioNotifyAddr := none, devOracle := devOracle }
        virtioRxConsumeValidateBytes [(init.rsi, OWNER_TABLE_BYTES), (init.rdx, STATE_OUT_BYTES)] 32 init = some post ∧
      post.abi.rax = 1#64 ∧
      readU64 post.abi.mem init.rdx = 0#64 := by
  rcases virtio_rx_consume_validate_sound init devOracle pollHyp hpre with
    ⟨post, hexec, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hC5⟩
  have hMod : (readU16 init.mem0 init.rdx).toNat % 256 = 255 := by rw [hLast]; rfl
  have hNe : readU16 (devOracle 0) (init.rdi + 2#64) ≠ readU16 init.mem0 init.rdx := by
    rw [hUsed, hLast]; decide
  rw [← hMod] at hIdLt hOwn hLen
  rcases hC5 hNe hIdLt hOwn hLen with ⟨hRax, _, _, _, _, _, hWrap, _, _, _, _⟩
  rw [hLast] at hWrap
  exact ⟨post, hexec, hRax, hWrap⟩

/-- Explicit 16-bit wraparound witness (`shadow_avail_idx = 65535 → 0`) for `virtio_rx_recycle_avail`. -/
theorem recycle_wraparound_65535_to_0
    (init : MemAbiInitState) (devOracle : Nat → BitVec 64 → UInt8) (pollHyp : SingleCorePollModeHyp)
    (hpre : virtioRecyclePrecond init pollHyp)
    (hSh : readU16 init.mem0 init.rdx = 65535#16)
    (hIdLt : init.rcx.toNat < 256)
    (hOwn : init.mem0 (init.rsi + init.rcx) = 0) :
    ∃ post : DmaPostState,
      execVirtioDmaAbi
        { usedRingBase := none, availRingBase := some init.rdi, mmioNotifyAddr := none, devOracle := devOracle }
        virtioRxRecycleAvailBytes
        [(init.rdi, AVAIL_RING_BYTES), (init.rsi, OWNER_TABLE_BYTES), (init.rdx, SHADOW_IDX_BYTES)] 24 init = some post ∧
      post.abi.rax = 1#64 ∧
      readU16 post.abi.mem (init.rdi + 2#64) = 0#16 ∧
      readU64 post.abi.mem init.rdx = 0#64 := by
  rcases virtio_rx_recycle_avail_sound init devOracle pollHyp hpre with
    ⟨post, hexec, _, _, _, _, _, _, _, _, _, _, _, hR3⟩
  rcases hR3 hIdLt hOwn with ⟨hRax, _, _, _, _, _, _, hAIdx, hShOut⟩
  rw [hSh] at hAIdx hShOut
  exact ⟨post, hexec, hRax, hAIdx, hShOut⟩

/-! ## 8. Three-Tier Memory Ownership Precision (`NSSA-2B` Pillar 3)

Separates and formally proves all three distinct tiers of packet-processor memory isolation:
- **Tier 1 (Write restriction — `tier1WriteIsolated`)**: every byte outside the CPU-owned packet
  slice `[bufPtr, bufPtr + pktLen)` is unchanged (`mem' a = m a`).
- **Tier 2 (Read-dependence / non-interference — `tier2ReadIndependent`)**: any two memories
  agreeing on every byte inside `[bufPtr, bufPtr + pktLen)` yield identical return values,
  identical post-state bytes inside `[bufPtr, bufPtr + pktLen)`, and identical issued-access
  traces (device-owned memory cannot influence outputs or control/memory behavior).
- **Tier 3 (Execution-level issued-access restriction — `tier3AccessesInCpuBuf`)**: every single
  memory read or write issued in the execution trace lies strictly inside `[bufPtr, bufPtr + pktLen)`
  without 64-bit unsigned wraparound.

Includes:
- `VerifiedPktProcessor3Tier` + clean `VirtioRxRingLayout` bridge to `VerifiedPktProcessor`,
- Constructive non-vacuous inhabitants (`echoXorPktProcessor3Tier`, `fnv1aReadOnlyPktProcessor3Tier`),
- Full-cycle 3-tier theorem (`virtio_rx_full_cycle_3tier_device_mem_isolated`), and
- Strict-separation negative control (`neg_forbidden_read_and_discard_refuted`) proving that
  Tier-1 + Tier-2 alone do NOT prevent forbidden read-and-discard accesses to device memory. -/

/-! ### 8.1 Explicit Issued-Access Trace Model & 3-Tier Predicates -/

/-- Kind of an individual memory access issued by a packet processor. -/
inductive AccessKind where
  | read
  | write
  deriving DecidableEq, Repr

/-- A single concrete memory access `(kind, addr, width)` issued during packet-processor execution. -/
structure IssuedAccess where
  kind  : AccessKind
  addr  : BitVec 64
  width : Nat
  deriving DecidableEq, Repr

/-- Propositional membership of a single byte address `a` in the non-wrapping CPU-owned slice
`[bufPtr, bufPtr + pktLen)`. -/
def byteInCpuBuf (a : BitVec 64) (bufPtr : BitVec 64) (pktLen : Nat) : Prop :=
  bufPtr.toNat ≤ a.toNat ∧
  a.toNat < bufPtr.toNat + pktLen ∧
  bufPtr.toNat + pktLen ≤ 2 ^ 64

/-- Every byte `[acc.addr, acc.addr + acc.width)` of an issued memory access lies strictly inside
the non-wrapping CPU-owned slice `[bufPtr, bufPtr + pktLen)` (with `0 < acc.width`). -/
def accessInsideCpuBuf (acc : IssuedAccess) (bufPtr : BitVec 64) (pktLen : Nat) : Prop :=
  0 < acc.width ∧
  bufPtr.toNat ≤ acc.addr.toNat ∧
  acc.addr.toNat + acc.width ≤ bufPtr.toNat + pktLen ∧
  bufPtr.toNat + pktLen ≤ 2 ^ 64

/-- Byte address `a` falls within the byte span `[acc.addr, acc.addr + acc.width)` accessed by `acc`. -/
def accessTouchesAddr (acc : IssuedAccess) (a : BitVec 64) : Prop :=
  ∃ k : Nat, k < acc.width ∧ acc.addr + BitVec.ofNat 64 k = a

private theorem noWrapB_toNat_le (base cap : BitVec 64)
    (hnw : noWrapB (base, cap) = true) :
    base.toNat + cap.toNat ≤ 2 ^ 64 := by
  simp only [noWrapB, Bool.or_eq_true, beq_iff_eq, BitVec.ule, decide_eq_true_eq] at hnw
  have hb := base.isLt
  have hc := cap.isLt
  rcases hnw with h0 | hle
  · have hcap0 : cap.toNat = 0 := by rw [h0]; rfl
    omega
  · simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at hle
    by_cases hcap0 : cap.toNat = 0
    · omega
    · omega

theorem inRange_of_byteInCpuBuf_le
    {a base cap : BitVec 64} {pktLen : Nat}
    (hlen : pktLen ≤ cap.toNat)
    (hIn : byteInCpuBuf a base pktLen) :
    inRange a (base, cap) := by
  rcases hIn with ⟨hge, hlt, hnw⟩
  simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub]
  have ha := a.isLt
  have hb := base.isLt
  have hc := cap.isLt
  omega

theorem inRange_iff_byteInCpuBuf
    (a base cap : BitVec 64)
    (hnw : noWrapB (base, cap) = true) :
    inRange a (base, cap) ↔ byteInCpuBuf a base cap.toNat := by
  constructor
  · intro hIn
    have hle := noWrapB_toNat_le base cap hnw
    simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub] at hIn
    have ha := a.isLt
    have hb := base.isLt
    have hc := cap.isLt
    exact ⟨by omega, by omega, hle⟩
  · exact inRange_of_byteInCpuBuf_le (Nat.le_refl _)

theorem accessInsideCpuBuf_byte_in_buf
    {acc : IssuedAccess} {bufPtr : BitVec 64} {pktLen : Nat} {a : BitVec 64}
    (hAcc : accessInsideCpuBuf acc bufPtr pktLen)
    (hTouch : accessTouchesAddr acc a) :
    byteInCpuBuf a bufPtr pktLen := by
  rcases hAcc with ⟨_, hge, hle, hnw⟩
  rcases hTouch with ⟨k, hk, rfl⟩
  have hAddNat : (acc.addr + BitVec.ofNat 64 k).toNat = acc.addr.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega, hnw⟩

theorem accessInsideCpuBuf_not_touches_outside
    {acc : IssuedAccess} {bufPtr : BitVec 64} {pktLen : Nat} {a : BitVec 64}
    (hAcc : accessInsideCpuBuf acc bufPtr pktLen)
    (hNotIn : ¬ byteInCpuBuf a bufPtr pktLen) :
    ¬ accessTouchesAddr acc a :=
  fun hTouch => hNotIn (accessInsideCpuBuf_byte_in_buf hAcc hTouch)

theorem accessInsideCpuBuf_not_touches_disjoint_range
    {acc : IssuedAccess} {bufPtr cap : BitVec 64} {pktLen : Nat} {r : MemRange} {a : BitVec 64}
    (hnwBuf : noWrapB (bufPtr, cap) = true)
    (hnwR : noWrapB r = true)
    (hDisj : rangesDisjointB (bufPtr, cap) r = true)
    (hLen : pktLen ≤ cap.toNat)
    (hAcc : accessInsideCpuBuf acc bufPtr pktLen)
    (ha : inRange a r) :
    ¬ accessTouchesAddr acc a := by
  intro hTouch
  have hInBuf := accessInsideCpuBuf_byte_in_buf hAcc hTouch
  have hInCap := inRange_of_byteInCpuBuf_le hLen hInBuf
  exact rangesDisjointB_sound _ _ a hnwBuf hnwR hDisj hInCap ha

/-- **Tier 1 (Write restriction)**: every address outside `[bufPtr, bufPtr + pktLen)` retains
its exact pre-execution byte value (`mem' a = m a`). -/
def tier1WriteIsolated
    (run : BitVec 64 → Nat → Mem → BitVec 64 × Mem × List IssuedAccess) : Prop :=
  ∀ (bufPtr : BitVec 64) (pktLen : Nat) (m : Mem) (a : BitVec 64),
    ¬ byteInCpuBuf a bufPtr pktLen → (run bufPtr pktLen m).2.1 a = m a

/-- **Tier 2 (Read-dependence / non-interference restriction)**: any two memories agreeing on
every byte in `[bufPtr, bufPtr + pktLen)` produce identical return values, identical post-state
bytes inside `[bufPtr, bufPtr + pktLen)`, and identical issued-access traces. -/
def tier2ReadIndependent
    (run : BitVec 64 → Nat → Mem → BitVec 64 × Mem × List IssuedAccess) : Prop :=
  ∀ (bufPtr : BitVec 64) (pktLen : Nat) (m1 m2 : Mem),
    (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen → m1 a = m2 a) →
    (run bufPtr pktLen m1).1 = (run bufPtr pktLen m2).1 ∧
    (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen →
      (run bufPtr pktLen m1).2.1 a = (run bufPtr pktLen m2).2.1 a) ∧
    (run bufPtr pktLen m1).2.2 = (run bufPtr pktLen m2).2.2

/-- **Tier 3 (Execution-level issued-access restriction)**: every single load or store recorded in
the execution trace lies strictly inside `[bufPtr, bufPtr + pktLen)` without wrapping. -/
def tier3AccessesInCpuBuf
    (run : BitVec 64 → Nat → Mem → BitVec 64 × Mem × List IssuedAccess) : Prop :=
  ∀ (bufPtr : BitVec 64) (pktLen : Nat) (m : Mem) (acc : IssuedAccess),
    acc ∈ (run bufPtr pktLen m).2.2 → accessInsideCpuBuf acc bufPtr pktLen

/-- **3-Tier Verified Packet Processor (`VerifiedPktProcessor3Tier`)**:
Upgrades write-only isolation (`VerifiedPktProcessor`) with explicit return value, post-memory,
and issued-access trace satisfying all three memory-ownership isolation tiers simultaneously:
1. `write_isolated` (Tier 1): no writes outside `[bufPtr, bufPtr + pktLen)`.
2. `read_independent` (Tier 2): no data/trace dependence on bytes outside `[bufPtr, bufPtr + pktLen)`.
3. `accesses_in_cpu_buf` (Tier 3): every issued read/write stays strictly inside `[bufPtr, bufPtr + pktLen)`. -/
structure VerifiedPktProcessor3Tier where
  run : BitVec 64 → Nat → Mem → BitVec 64 × Mem × List IssuedAccess
  write_isolated : tier1WriteIsolated run
  read_independent : tier2ReadIndependent run
  accesses_in_cpu_buf : tier3AccessesInCpuBuf run

/-- Disjoint VirtIO 1.0 split-ring descriptor buffer layout separated from processor logic so any
`VerifiedPktProcessor3Tier` composes cleanly with any valid ring/buffer allocation. -/
structure VirtioRxRingLayout
    (usedBase availBase ownerBase shadowBase stateOutBase : BitVec 64) where
  pktBufBase : Fin 256 → BitVec 64
  pktBufCap  : Fin 256 → BitVec 64
  pktBufNoWrap : ∀ d : Fin 256, noWrapB (pktBufBase d, pktBufCap d) = true
  pktBufPairwiseDisjoint : ∀ d1 d2 : Fin 256, d1 ≠ d2 →
    rangesDisjointB (pktBufBase d1, pktBufCap d1) (pktBufBase d2, pktBufCap d2) = true
  pktBufDisjointOwner : ∀ d : Fin 256,
    rangesDisjointB (pktBufBase d, pktBufCap d) (ownerBase, OWNER_TABLE_BYTES) = true
  pktBufDisjointAvail : ∀ d : Fin 256,
    rangesDisjointB (pktBufBase d, pktBufCap d) (availBase, AVAIL_RING_BYTES) = true
  pktBufDisjointUsed : ∀ d : Fin 256,
    rangesDisjointB (pktBufBase d, pktBufCap d) (usedBase, USED_RING_BYTES) = true
  pktBufDisjointShadow : ∀ d : Fin 256,
    rangesDisjointB (pktBufBase d, pktBufCap d) (shadowBase, SHADOW_IDX_BYTES) = true
  pktBufDisjointStateOut : ∀ d : Fin 256,
    rangesDisjointB (pktBufBase d, pktBufCap d) (stateOutBase, STATE_OUT_BYTES) = true

/-- Extract the underlying `VirtioRxRingLayout` from a legacy `VerifiedPktProcessor`. -/
def VerifiedPktProcessor.toLayout
    {usedBase availBase ownerBase shadowBase stateOutBase : BitVec 64}
    (proc : VerifiedPktProcessor usedBase availBase ownerBase shadowBase stateOutBase) :
    VirtioRxRingLayout usedBase availBase ownerBase shadowBase stateOutBase :=
  { pktBufBase := proc.pktBufBase
    pktBufCap := proc.pktBufCap
    pktBufNoWrap := proc.pktBufNoWrap
    pktBufPairwiseDisjoint := proc.pktBufPairwiseDisjoint
    pktBufDisjointOwner := proc.pktBufDisjointOwner
    pktBufDisjointAvail := proc.pktBufDisjointAvail
    pktBufDisjointUsed := proc.pktBufDisjointUsed
    pktBufDisjointShadow := proc.pktBufDisjointShadow
    pktBufDisjointStateOut := proc.pktBufDisjointStateOut }

/-- Clean bridge from `VerifiedPktProcessor3Tier` + `VirtioRxRingLayout` to `VerifiedPktProcessor`
so all existing full-cycle theorems compose directly without modification.
Clamping `pktLen` to `pktBufCap d` ensures unconditional write isolation and is a no-op whenever
`pktLen.toNat ≤ (layout.pktBufCap d).toNat` (as validated by `virtio_rx_consume_validate`). -/
def VerifiedPktProcessor3Tier.toVerifiedPktProcessor
    {usedBase availBase ownerBase shadowBase stateOutBase : BitVec 64}
    (proc : VerifiedPktProcessor3Tier)
    (layout : VirtioRxRingLayout usedBase availBase ownerBase shadowBase stateOutBase) :
    VerifiedPktProcessor usedBase availBase ownerBase shadowBase stateOutBase :=
  { pktBufBase := layout.pktBufBase
    pktBufCap := layout.pktBufCap
    step := fun m d len =>
      (proc.run (layout.pktBufBase d) (Nat.min len.toNat (layout.pktBufCap d).toNat) m).2.1
    pktBufNoWrap := layout.pktBufNoWrap
    pktBufPairwiseDisjoint := layout.pktBufPairwiseDisjoint
    pktBufDisjointOwner := layout.pktBufDisjointOwner
    pktBufDisjointAvail := layout.pktBufDisjointAvail
    pktBufDisjointUsed := layout.pktBufDisjointUsed
    pktBufDisjointShadow := layout.pktBufDisjointShadow
    pktBufDisjointStateOut := layout.pktBufDisjointStateOut
    preserves_outside_pkt_buf := fun m d len a hNotIn => by
      apply proc.write_isolated
      intro hInMin
      exact hNotIn (inRange_of_byteInCpuBuf_le (Nat.min_le_right _ _) hInMin) }

/-! ### 8.2 Concrete Verified 3-Tier Processor Inhabitants (Constructive Non-Vacuity) -/

private theorem addr_add_ofNat_toNat
    {bufPtr : BitVec 64} {n pktLen : Nat}
    (hn : n < pktLen) (hnw : bufPtr.toNat + pktLen ≤ 2 ^ 64) :
    (bufPtr + BitVec.ofNat 64 n).toNat = bufPtr.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

private theorem addr_in_cpu_buf
    {bufPtr : BitVec 64} {n pktLen : Nat}
    (hn : n < pktLen) (hnw : bufPtr.toNat + pktLen ≤ 2 ^ 64) :
    byteInCpuBuf (bufPtr + BitVec.ofNat 64 n) bufPtr pktLen := by
  have hNat := addr_add_ofNat_toNat hn hnw
  exact ⟨by omega, by omega, hnw⟩

private theorem addr_access_in_cpu_buf
    (k : AccessKind) {bufPtr : BitVec 64} {n pktLen : Nat}
    (hn : n < pktLen) (hnw : bufPtr.toNat + pktLen ≤ 2 ^ 64) :
    accessInsideCpuBuf (IssuedAccess.mk k (bufPtr + BitVec.ofNat 64 n) 1) bufPtr pktLen := by
  have hNat := addr_add_ofNat_toNat hn hnw
  simp only [accessInsideCpuBuf]
  exact ⟨by omega, by omega, by omega, hnw⟩

/-- Descending byte loop for `echoXorPktProcessor3Tier`: reads every byte in `[bufPtr, bufPtr + n)`,
XORs it with `mask`, accumulates a byte-sum in `acc`, writes the transformed byte back in-place,
and records both `.read` and `.write` `IssuedAccess` entries. -/
def echoXorLoop (mask : UInt8) (bufPtr : BitVec 64) :
    Nat → BitVec 64 → Mem → List IssuedAccess → BitVec 64 × Mem × List IssuedAccess
  | 0, acc, m, trRev => (acc, m, trRev.reverse)
  | n + 1, acc, m, trRev =>
      let addr := bufPtr + BitVec.ofNat 64 n
      let b := m addr
      let b' := b ^^^ mask
      let acc' := acc + BitVec.zeroExtend 64 b'.toBitVec
      let m' := writeU8 m addr b'
      let trRev' := IssuedAccess.mk .write addr 1 :: IssuedAccess.mk .read addr 1 :: trRev
      echoXorLoop mask bufPtr n acc' m' trRev'

/-- Top-level execution function for `echoXorPktProcessor3Tier` (fails closed without issuing
any memory access if `[bufPtr, bufPtr + pktLen)` would wrap 64-bit address space). -/
def echoXorRun (mask : UInt8) (bufPtr : BitVec 64) (pktLen : Nat) (m : Mem) :
    BitVec 64 × Mem × List IssuedAccess :=
  if bufPtr.toNat + pktLen ≤ 2 ^ 64 then
    echoXorLoop mask bufPtr pktLen 0#64 m []
  else
    (0#64, m, [])

private theorem echoXorLoop_write_isolated
    (mask : UInt8) (bufPtr : BitVec 64) (pktLen : Nat)
    (hnw : bufPtr.toNat + pktLen ≤ 2 ^ 64) :
    ∀ n ≤ pktLen, ∀ acc m trRev a,
      ¬ byteInCpuBuf a bufPtr pktLen →
      (echoXorLoop mask bufPtr n acc m trRev).2.1 a = m a := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _; rfl
  | succ k ih =>
      intro hle acc m trRev a hNotIn
      simp only [echoXorLoop]
      rw [ih (by omega) _ _ _ a hNotIn]
      have hInAddr : byteInCpuBuf (bufPtr + BitVec.ofNat 64 k) bufPtr pktLen :=
        addr_in_cpu_buf (by omega) hnw
      have hne : a ≠ bufPtr + BitVec.ofNat 64 k := fun heq => hNotIn (heq ▸ hInAddr)
      simp [writeU8, beq_false_of_ne hne]

private theorem echoXorLoop_read_independent
    (mask : UInt8) (bufPtr : BitVec 64) (pktLen : Nat)
    (hnw : bufPtr.toNat + pktLen ≤ 2 ^ 64) :
    ∀ n ≤ pktLen, ∀ acc m1 m2 trRev,
      (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen → m1 a = m2 a) →
      (echoXorLoop mask bufPtr n acc m1 trRev).1 = (echoXorLoop mask bufPtr n acc m2 trRev).1 ∧
      (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen →
        (echoXorLoop mask bufPtr n acc m1 trRev).2.1 a =
          (echoXorLoop mask bufPtr n acc m2 trRev).2.1 a) ∧
      (echoXorLoop mask bufPtr n acc m1 trRev).2.2 =
        (echoXorLoop mask bufPtr n acc m2 trRev).2.2 := by
  intro n
  induction n with
  | zero =>
      intro _ _ _ _ _ hAgree
      exact ⟨rfl, hAgree, rfl⟩
  | succ k ih =>
      intro hle acc m1 m2 trRev hAgree
      simp only [echoXorLoop]
      have hInAddr : byteInCpuBuf (bufPtr + BitVec.ofNat 64 k) bufPtr pktLen :=
        addr_in_cpu_buf (by omega) hnw
      have hByteEq : m1 (bufPtr + BitVec.ofNat 64 k) = m2 (bufPtr + BitVec.ofNat 64 k) :=
        hAgree _ hInAddr
      rw [hByteEq]
      apply ih (by omega)
      intro a ha
      simp only [writeU8]
      by_cases hEq : a = bufPtr + BitVec.ofNat 64 k
      · subst hEq; simp
      · simp [beq_false_of_ne hEq, hAgree a ha]

private theorem echoXorLoop_accesses_in_cpu_buf
    (mask : UInt8) (bufPtr : BitVec 64) (pktLen : Nat)
    (hnw : bufPtr.toNat + pktLen ≤ 2 ^ 64) :
    ∀ n ≤ pktLen, ∀ acc m trRev,
      (∀ x ∈ trRev, accessInsideCpuBuf x bufPtr pktLen) →
      ∀ x ∈ (echoXorLoop mask bufPtr n acc m trRev).2.2,
        accessInsideCpuBuf x bufPtr pktLen := by
  intro n
  induction n with
  | zero =>
      intro _ _ _ _ hTr x hx
      exact hTr x (List.mem_reverse.mp hx)
  | succ k ih =>
      intro hle acc m trRev hTr x hx
      simp only [echoXorLoop] at hx
      apply ih (by omega) _ _ _ _ x hx
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact addr_access_in_cpu_buf .write (by omega) hnw
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact addr_access_in_cpu_buf .read (by omega) hnw
        · exact hTr y hy

/-- Concrete **read-write** verified 3-tier packet processor inhabitant (`echoXorPktProcessor3Tier`):
proves `VerifiedPktProcessor3Tier` is constructively inhabited by a stateful, data-dependent
processor issuing both `.read` and `.write` memory accesses. -/
def echoXorPktProcessor3Tier (mask : UInt8) : VerifiedPktProcessor3Tier where
  run := echoXorRun mask
  write_isolated := by
    intro bufPtr pktLen m a hNotIn
    unfold echoXorRun
    split
    · next hnw => exact echoXorLoop_write_isolated mask bufPtr pktLen hnw pktLen (Nat.le_refl _) 0#64 m [] a hNotIn
    · rfl
  read_independent := by
    intro bufPtr pktLen m1 m2 hAgree
    unfold echoXorRun
    split
    · next hnw => exact echoXorLoop_read_independent mask bufPtr pktLen hnw pktLen (Nat.le_refl _) 0#64 m1 m2 [] hAgree
    · exact ⟨rfl, hAgree, rfl⟩
  accesses_in_cpu_buf := by
    intro bufPtr pktLen m acc hMem
    unfold echoXorRun at hMem
    split at hMem
    · next hnw =>
        exact echoXorLoop_accesses_in_cpu_buf mask bufPtr pktLen hnw pktLen (Nat.le_refl _) 0#64 m []
          (fun _ h => by cases h) acc hMem
    · cases hMem

/-- Non-vacuity witness showing `echoXorPktProcessor3Tier 0x5a` genuinely reads, mutates, returns a
non-zero checksum, and emits a non-empty trace of `.read` and `.write` accesses on a 2-byte packet. -/
theorem echoXorPktProcessor3Tier_inhabited_nonvacuous :
    let proc := echoXorPktProcessor3Tier (0x5a : UInt8)
    let res := proc.run 0x40000#64 2 emptyMem
    res.1 = 0xb4#64 ∧
    res.2.1 0x40000#64 = 0x5a ∧
    res.2.1 0x40001#64 = 0x5a ∧
    res.2.1 0x40002#64 = 0 ∧
    res.2.2.length = 4 := by
  decide

/-- Descending byte loop for `fnv1aReadOnlyPktProcessor3Tier`: hashes `[bufPtr, bufPtr + n)`
with FNV-1a 64-bit prime (`0x100000001b3`), leaving memory untouched and recording `.read` accesses. -/
def fnv1aReadOnlyLoop (bufPtr : BitVec 64) :
    Nat → BitVec 64 → Mem → List IssuedAccess → BitVec 64 × Mem × List IssuedAccess
  | 0, h, m, trRev => (h, m, trRev.reverse)
  | n + 1, h, m, trRev =>
      let addr := bufPtr + BitVec.ofNat 64 n
      let h' := (h ^^^ BitVec.zeroExtend 64 (m addr).toBitVec) * 0x100000001b3#64
      let trRev' := IssuedAccess.mk .read addr 1 :: trRev
      fnv1aReadOnlyLoop bufPtr n h' m trRev'

def fnv1aReadOnlyRun (bufPtr : BitVec 64) (pktLen : Nat) (m : Mem) :
    BitVec 64 × Mem × List IssuedAccess :=
  if bufPtr.toNat + pktLen ≤ 2 ^ 64 then
    fnv1aReadOnlyLoop bufPtr pktLen 0xcbf29ce484222325#64 m []
  else
    (0xcbf29ce484222325#64, m, [])

private theorem fnv1aReadOnlyLoop_mem_eq (bufPtr : BitVec 64) :
    ∀ n h m trRev, (fnv1aReadOnlyLoop bufPtr n h m trRev).2.1 = m := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ k ih => intro h m trRev; exact ih _ m _

private theorem fnv1aReadOnlyLoop_read_independent
    (bufPtr : BitVec 64) (pktLen : Nat) (hnw : bufPtr.toNat + pktLen ≤ 2 ^ 64) :
    ∀ n ≤ pktLen, ∀ h m1 m2 trRev,
      (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen → m1 a = m2 a) →
      (fnv1aReadOnlyLoop bufPtr n h m1 trRev).1 = (fnv1aReadOnlyLoop bufPtr n h m2 trRev).1 ∧
      (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen →
        (fnv1aReadOnlyLoop bufPtr n h m1 trRev).2.1 a =
          (fnv1aReadOnlyLoop bufPtr n h m2 trRev).2.1 a) ∧
      (fnv1aReadOnlyLoop bufPtr n h m1 trRev).2.2 =
        (fnv1aReadOnlyLoop bufPtr n h m2 trRev).2.2 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ hAgree; exact ⟨rfl, hAgree, rfl⟩
  | succ k ih =>
      intro hle h m1 m2 trRev hAgree
      simp only [fnv1aReadOnlyLoop]
      have hInAddr : byteInCpuBuf (bufPtr + BitVec.ofNat 64 k) bufPtr pktLen :=
        addr_in_cpu_buf (by omega) hnw
      rw [hAgree _ hInAddr]
      exact ih (by omega) _ m1 m2 _ hAgree

private theorem fnv1aReadOnlyLoop_accesses_in_cpu_buf
    (bufPtr : BitVec 64) (pktLen : Nat) (hnw : bufPtr.toNat + pktLen ≤ 2 ^ 64) :
    ∀ n ≤ pktLen, ∀ h m trRev,
      (∀ x ∈ trRev, accessInsideCpuBuf x bufPtr pktLen) →
      ∀ x ∈ (fnv1aReadOnlyLoop bufPtr n h m trRev).2.2,
        accessInsideCpuBuf x bufPtr pktLen := by
  intro n
  induction n with
  | zero =>
      intro _ _ _ _ hTr x hx
      exact hTr x (List.mem_reverse.mp hx)
  | succ k ih =>
      intro hle h m trRev hTr x hx
      simp only [fnv1aReadOnlyLoop] at hx
      apply ih (by omega) _ _ _ _ x hx
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact addr_access_in_cpu_buf .read (by omega) hnw
      · exact hTr y hy

/-- Concrete **read-only** verified 3-tier packet processor inhabitant (`fnv1aReadOnlyPktProcessor3Tier`). -/
def fnv1aReadOnlyPktProcessor3Tier : VerifiedPktProcessor3Tier where
  run := fnv1aReadOnlyRun
  write_isolated := by
    intro bufPtr pktLen m a _
    unfold fnv1aReadOnlyRun
    split
    · rw [fnv1aReadOnlyLoop_mem_eq]
    · rfl
  read_independent := by
    intro bufPtr pktLen m1 m2 hAgree
    unfold fnv1aReadOnlyRun
    split
    · next hnw => exact fnv1aReadOnlyLoop_read_independent bufPtr pktLen hnw pktLen (Nat.le_refl _) _ m1 m2 [] hAgree
    · exact ⟨rfl, hAgree, rfl⟩
  accesses_in_cpu_buf := by
    intro bufPtr pktLen m acc hMem
    unfold fnv1aReadOnlyRun at hMem
    split at hMem
    · next hnw =>
        exact fnv1aReadOnlyLoop_accesses_in_cpu_buf bufPtr pktLen hnw pktLen (Nat.le_refl _) _ m []
          (fun _ h => by cases h) acc hMem
    · cases hMem

/-! ### 8.3 Full-Cycle 3-Tier Device-Memory Isolation Theorem -/

private theorem zeroExtend32_toInt_eq_toNat (x : BitVec 32) :
    (BitVec.zeroExtend 64 x).toInt = ((BitVec.zeroExtend 64 x).toNat : Int) := by
  have hx := x.isLt
  have hNat : (BitVec.zeroExtend 64 x).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * (BitVec.zeroExtend 64 x).toNat < 2 ^ 64 := by omega
  simp only [hlt, ↓reduceIte]

/-- **Flagship Theorem 5 (`virtio_rx_full_cycle_3tier_device_mem_isolated`)**:
Connects `virtio_rx_consume_validate` (acquiring CPU ownership of `[bufPtr, bufPtr + pktLen)` via
`lfence`) → `VerifiedPktProcessor3Tier` → `virtio_rx_recycle_avail` (releasing ownership via
`sfence`) under an arbitrary adversarial `devOracle`, simultaneously proving:
1. **Descriptor-ownership conservation & DMA ordering** across stages `0 → 1 → 2` (`#cpu + #device = 256`,
   `owner0 d = .device`, `owner1 d = .cpu`, `owner2 d = .device`, `owner2 = owner0`, `zeroDoubleFetch`,
   `dmaAcquireOrdered`, `dmaReleaseBarrierOrdered`).
2. **Tier 1 (Write restriction)**: every byte outside `[bufPtr, bufPtr + pktLen)` is unmutated by
   packet processing; every device-owned descriptor buffer (`owner1 j = .device`) and `used_ring`
   are unmutated across ALL 3 stages; full-cycle frame preservation holds.
3. **Tier 2 (Read-dependence / non-interference)**: arbitrarily modifying ANY bytes outside the
   CPU-owned packet slice `[bufPtr, bufPtr + pktLen)` — and specifically arbitrarily modifying any
   device-owned descriptor buffer `pktBuf j` (`owner1 j = .device`) — leaves the processor's return
   value, written packet bytes, and issued-access trace 100% invariant.
4. **Tier 3 (Execution-level issued-access restriction)**: every issued read or write in `procTrace`
   lies strictly inside `[bufPtr, bufPtr + pktLen)` without wrapping, guaranteeing ZERO issued
   reads or writes to ANY byte in any device-owned descriptor buffer, `used_ring`, `avail_ring`,
   `owner_table`, `shadow_avail_idx`, or `state_out`. -/
theorem virtio_rx_full_cycle_3tier_device_mem_isolated
    (initConsume : MemAbiInitState)
    (availBase shadowBase : BitVec 64)
    (devOracle : Nat → BitVec 64 → UInt8)
    (pollHyp : SingleCorePollModeHyp)
    (layout : VirtioRxRingLayout initConsume.rdi availBase initConsume.rsi shadowBase initConsume.rdx)
    (proc : VerifiedPktProcessor3Tier)
    (hpreC : virtioConsumePrecond initConsume pollHyp)
    (hWf0 : ownerTableWellFormed initConsume.mem0 initConsume.rsi)
    (hCapFits : ∀ j : Fin 256, initConsume.rcx.toInt ≤ ((layout.pktBufCap j).toNat : Int))
    -- Non-wrapping & disjointness for recycle stage
    (hnwA : noWrapB (availBase, AVAIL_RING_BYTES) = true)
    (hnwSh : noWrapB (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdAO : rangesDisjointB (availBase, AVAIL_RING_BYTES) (initConsume.rsi, OWNER_TABLE_BYTES) = true)
    (hdASh : rangesDisjointB (availBase, AVAIL_RING_BYTES) (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdOSh : rangesDisjointB (initConsume.rsi, OWNER_TABLE_BYTES) (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdARZ : rangesDisjointB (availBase, AVAIL_RING_BYTES) (initConsume.rsp0 - 128#64, 128#64) = true)
    (hdShRZ : rangesDisjointB (shadowBase, SHADOW_IDX_BYTES) (initConsume.rsp0 - 128#64, 128#64) = true)
    (hdAU : rangesDisjointB (availBase, AVAIL_RING_BYTES) (initConsume.rdi, USED_RING_BYTES) = true)
    (hdShU : rangesDisjointB (shadowBase, SHADOW_IDX_BYTES) (initConsume.rdi, USED_RING_BYTES) = true)
    -- Valid completion witness from adversarial device oracle
    (hNonEmpty : readU16 (devOracle 0) (initConsume.rdi + 2#64) ≠ readU16 initConsume.mem0 initConsume.rdx)
    (hIdLt : (readU32 (devOracle 1) (initConsume.rdi + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256)))).toNat < 256)
    (hDevOwned : initConsume.mem0 (initConsume.rsi + BitVec.zeroExtend 64 (readU32 (devOracle 1) (initConsume.rdi + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256))))) = 1)
    (hLenOk : (BitVec.zeroExtend 64 (readU32 (devOracle 2) (initConsume.rdi + BitVec.ofNat 64 (8 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256))))).toInt ≤ initConsume.rcx.toInt) :
    let usedBase := initConsume.rdi
    let ownerBase := initConsume.rsi
    let stateOutBase := initConsume.rdx
    let elemId := readU32 (devOracle 1) (usedBase + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 stateOutBase).toNat % 256)))
    let d : Fin 256 := ⟨elemId.toNat, hIdLt⟩
    let cfgC : DmaConfig :=
      { usedRingBase := some usedBase, availRingBase := none,
        mmioNotifyAddr := none, devOracle := devOracle }
    let cfgR : DmaConfig :=
      { usedRingBase := none, availRingBase := some availBase,
        mmioNotifyAddr := none, devOracle := devOracle }
    let writableC : List MemRange := [(ownerBase, OWNER_TABLE_BYTES), (stateOutBase, STATE_OUT_BYTES)]
    let writableR : List MemRange :=
      [(availBase, AVAIL_RING_BYTES), (ownerBase, OWNER_TABLE_BYTES), (shadowBase, SHADOW_IDX_BYTES)]
    ∃ (postC postR : DmaPostState),
      execVirtioDmaAbi cfgC virtioRxConsumeValidateBytes writableC 32 initConsume = some postC ∧
      postC.abi.rax = 1#64 ∧
      let pktLen := readU64 postC.abi.mem (stateOutBase + 16#64)
      let bufPtr := layout.pktBufBase d
      let procRes := proc.run bufPtr pktLen.toNat postC.abi.mem
      let retVal := procRes.1
      let memProc := procRes.2.1
      let procTrace := procRes.2.2
      let initRecycle : MemAbiInitState :=
        { initConsume with
          rdi := availBase, rsi := ownerBase, rdx := shadowBase,
          rcx := readU64 postC.abi.mem (stateOutBase + 8#64),
          mem0 := memProc }
      execVirtioDmaAbi cfgR virtioRxRecycleAvailBytes writableR 24 initRecycle = some postR ∧
      postR.abi.rax = 1#64 ∧
      pktLen.toNat ≤ (layout.pktBufCap d).toNat ∧
      let owner0 := ownerTableOf initConsume.mem0 ownerBase
      let owner1 := ownerTableOf memProc ownerBase
      let owner2 := ownerTableOf postR.abi.mem ownerBase
      -- 1. Ownership conservation & DMA ordering
      cpuOwnedCount owner0 + deviceOwnedCount owner0 = 256 ∧
      cpuOwnedCount owner1 + deviceOwnedCount owner1 = 256 ∧
      cpuOwnedCount owner2 + deviceOwnedCount owner2 = 256 ∧
      owner0 d = .device ∧
      owner1 d = .cpu ∧
      owner2 d = .device ∧
      owner2 = owner0 ∧
      cpuOwnedCount owner1 = cpuOwnedCount owner0 + 1 ∧
      deviceOwnedCount owner1 + 1 = deviceOwnedCount owner0 ∧
      cpuOwnedCount owner2 = cpuOwnedCount owner0 ∧
      deviceOwnedCount owner2 = deviceOwnedCount owner0 ∧
      ownerTableWellFormed memProc ownerBase ∧
      ownerTableWellFormed postR.abi.mem ownerBase ∧
      zeroDoubleFetch postC.trace ∧
      dmaAcquireOrdered postC.trace ∧
      dmaReleaseBarrierOrdered postR.trace ∧
      -- 2. (a) Tier 1 — Write restriction (device-owned memory unmutated across all 3 stages)
      (∀ a : BitVec 64, ¬ byteInCpuBuf a bufPtr pktLen.toNat →
        memProc a = postC.abi.mem a) ∧
      (∀ j : Fin 256, owner1 j = .device → ∀ a : BitVec 64,
        inRange a (layout.pktBufBase j, layout.pktBufCap j) →
          postC.abi.mem a = initConsume.mem0 a ∧
          memProc a = initConsume.mem0 a ∧
          postR.abi.mem a = initConsume.mem0 a) ∧
      (∀ a : BitVec 64, inRange a (usedBase, USED_RING_BYTES) →
        postC.abi.mem a = initConsume.mem0 a ∧
        memProc a = initConsume.mem0 a ∧
        postR.abi.mem a = initConsume.mem0 a) ∧
      memFramePreserved initConsume.mem0 postR.abi.mem
        [(ownerBase, OWNER_TABLE_BYTES), (stateOutBase, STATE_OUT_BYTES),
         (layout.pktBufBase d, layout.pktBufCap d), (availBase, AVAIL_RING_BYTES),
         (shadowBase, SHADOW_IDX_BYTES)] ∧
      -- 3. (b) Tier 2 — Read-dependence / non-interference of all device-owned memory
      (∀ mAlt : Mem,
        (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen.toNat → mAlt a = postC.abi.mem a) →
        (proc.run bufPtr pktLen.toNat mAlt).1 = retVal ∧
        (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen.toNat →
          (proc.run bufPtr pktLen.toNat mAlt).2.1 a = memProc a) ∧
        (proc.run bufPtr pktLen.toNat mAlt).2.2 = procTrace) ∧
      (∀ j : Fin 256, owner1 j = .device → ∀ mAlt : Mem,
        (∀ a : BitVec 64, ¬ inRange a (layout.pktBufBase j, layout.pktBufCap j) →
          mAlt a = postC.abi.mem a) →
        (proc.run bufPtr pktLen.toNat mAlt).1 = retVal ∧
        (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen.toNat →
          (proc.run bufPtr pktLen.toNat mAlt).2.1 a = memProc a) ∧
        (proc.run bufPtr pktLen.toNat mAlt).2.2 = procTrace) ∧
      -- 4. (c) Tier 3 — Execution-level issued-access restriction (zero device-memory accesses)
      (∀ acc ∈ procTrace, accessInsideCpuBuf acc bufPtr pktLen.toNat) ∧
      (∀ j : Fin 256, owner1 j = .device → ∀ a : BitVec 64,
        inRange a (layout.pktBufBase j, layout.pktBufCap j) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (usedBase, USED_RING_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (availBase, AVAIL_RING_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (ownerBase, OWNER_TABLE_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (shadowBase, SHADOW_IDX_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (stateOutBase, STATE_OUT_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) := by
  intro usedBase ownerBase stateOutBase elemId d cfgC cfgR writableC writableR
  let proc1 : VerifiedPktProcessor usedBase availBase ownerBase shadowBase stateOutBase :=
    proc.toVerifiedPktProcessor layout
  rcases virtio_rx_full_cycle_ownership_conserved initConsume availBase shadowBase devOracle
      pollHyp proc1 hpreC hWf0 hnwA hnwSh hdAO hdASh hdOSh hdARZ hdShRZ
      hNonEmpty hIdLt hDevOwned hLenOk with
    ⟨postC, postR, hExecC, hRaxC, hExecR, hRaxR,
     hCons0, hCons1, hCons2, hOwn0d, hOwn1d, hOwn2d, hOwn2Eq,
     hCpu1, hDev1, hCpu2, hDev2, hWf1, hWf2,
     hZdfC, hAcqC, hOrdR, _, hDevIso⟩
  rcases virtio_rx_full_cycle_device_mem_isolated initConsume availBase shadowBase devOracle
      pollHyp proc1 hpreC hnwA hnwSh hdAO hdASh hdOSh hdARZ hdShRZ hdAU hdShU
      hNonEmpty hIdLt hDevOwned hLenOk with
    ⟨postC', postR', hExecC', _, hExecR', _, _, _, _, _, hUsedIso', hFullFrame'⟩
  have hPostCEq : postC' = postC := Option.some.inj (hExecC'.symm.trans hExecC)
  rw [hPostCEq] at hExecR' hUsedIso'
  have hPostREq : postR' = postR := Option.some.inj (hExecR'.symm.trans hExecR)
  rw [hPostREq] at hUsedIso' hFullFrame'
  -- Derive `pktLen.toNat ≤ (layout.pktBufCap d).toNat` from validated `elemLen ≤s max_pkt_len`
  rcases virtio_rx_consume_validate_sound initConsume devOracle pollHyp hpreC with
    ⟨postC2, hExecC2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hC5⟩
  have hPostC2Eq : postC2 = postC := Option.some.inj (hExecC2.symm.trans hExecC)
  rw [hPostC2Eq] at hC5
  rcases hC5 hNonEmpty hIdLt hDevOwned hLenOk with
    ⟨_, _, _, _, _, _, _, _, hOutLenC, _, hLenLeMax⟩
  have hPktLenLe : (readU64 postC.abi.mem (stateOutBase + 16#64)).toNat ≤ (layout.pktBufCap d).toNat := by
    have hCapD := hCapFits d
    have hIntEq : (readU64 postC.abi.mem (initConsume.rdx + 16#64)).toInt =
        ((readU64 postC.abi.mem (initConsume.rdx + 16#64)).toNat : Int) := by
      rw [hOutLenC]
      exact zeroExtend32_toInt_eq_toNat _
    dsimp only [stateOutBase]
    omega
  -- Since `pktLen.toNat ≤ (layout.pktBufCap d).toNat`, `proc1.step` equals `(proc.run ...).2.1`!
  have hStepEq :
      proc1.step postC.abi.mem d (readU64 postC.abi.mem (stateOutBase + 16#64)) =
      (proc.run (layout.pktBufBase d) (readU64 postC.abi.mem (stateOutBase + 16#64)).toNat
        postC.abi.mem).2.1 := by
    simp only [proc1, VerifiedPktProcessor3Tier.toVerifiedPktProcessor, Nat.min_eq_left hPktLenLe]
  rw [hStepEq] at hExecR hCons1 hOwn1d hCpu1 hDev1 hWf1 hDevIso hUsedIso'
  rcases hpreC with ⟨_, _, hnwU, hnwO, hnwS, _, _, _, _, _, _, _⟩
  let pktLen := readU64 postC.abi.mem (stateOutBase + 16#64)
  let bufPtr := layout.pktBufBase d
  let procTrace := (proc.run bufPtr pktLen.toNat postC.abi.mem).2.2
  have hTier1Slice : ∀ a : BitVec 64, ¬ byteInCpuBuf a bufPtr pktLen.toNat →
      (proc.run bufPtr pktLen.toNat postC.abi.mem).2.1 a = postC.abi.mem a :=
    proc.write_isolated bufPtr pktLen.toNat postC.abi.mem
  have hTier2Gen : ∀ mAlt : Mem,
      (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen.toNat → mAlt a = postC.abi.mem a) →
      (proc.run bufPtr pktLen.toNat mAlt).1 = (proc.run bufPtr pktLen.toNat postC.abi.mem).1 ∧
      (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen.toNat →
        (proc.run bufPtr pktLen.toNat mAlt).2.1 a =
          (proc.run bufPtr pktLen.toNat postC.abi.mem).2.1 a) ∧
      (proc.run bufPtr pktLen.toNat mAlt).2.2 = procTrace :=
    fun mAlt hAgree => proc.read_independent bufPtr pktLen.toNat mAlt postC.abi.mem hAgree
  have hTier2DevBuf : ∀ j : Fin 256,
      ownerTableOf (proc.run bufPtr pktLen.toNat postC.abi.mem).2.1 ownerBase j = .device →
      ∀ mAlt : Mem,
        (∀ a : BitVec 64, ¬ inRange a (layout.pktBufBase j, layout.pktBufCap j) →
          mAlt a = postC.abi.mem a) →
        (proc.run bufPtr pktLen.toNat mAlt).1 = (proc.run bufPtr pktLen.toNat postC.abi.mem).1 ∧
        (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen.toNat →
          (proc.run bufPtr pktLen.toNat mAlt).2.1 a =
            (proc.run bufPtr pktLen.toNat postC.abi.mem).2.1 a) ∧
        (proc.run bufPtr pktLen.toNat mAlt).2.2 = procTrace := by
    intro j hjDev mAlt hAltOut
    have hne : j ≠ d := by
      intro heq; rw [heq, hOwn1d] at hjDev; cases hjDev
    apply hTier2Gen mAlt
    intro a ha
    apply hAltOut a
    have hInD : inRange a (layout.pktBufBase d, layout.pktBufCap d) :=
      inRange_of_byteInCpuBuf_le hPktLenLe ha
    exact rangesDisjointB_sound _ _ a (layout.pktBufNoWrap d) (layout.pktBufNoWrap j)
      (layout.pktBufPairwiseDisjoint d j hne.symm) hInD
  have hTier3Trace : ∀ acc ∈ procTrace, accessInsideCpuBuf acc bufPtr pktLen.toNat :=
    proc.accesses_in_cpu_buf bufPtr pktLen.toNat postC.abi.mem
  have hTier3DevBuf : ∀ j : Fin 256,
      ownerTableOf (proc.run bufPtr pktLen.toNat postC.abi.mem).2.1 ownerBase j = .device →
      ∀ a : BitVec 64, inRange a (layout.pktBufBase j, layout.pktBufCap j) →
      ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a := by
    intro j hjDev a ha acc hMem
    have hne : j ≠ d := by
      intro heq; rw [heq, hOwn1d] at hjDev; cases hjDev
    exact accessInsideCpuBuf_not_touches_disjoint_range
      (layout.pktBufNoWrap d) (layout.pktBufNoWrap j)
      (layout.pktBufPairwiseDisjoint d j hne.symm) hPktLenLe (hTier3Trace acc hMem) ha
  have hTier3Used : ∀ a : BitVec 64, inRange a (usedBase, USED_RING_BYTES) →
      ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a :=
    fun a ha acc hMem => accessInsideCpuBuf_not_touches_disjoint_range
      (layout.pktBufNoWrap d) hnwU (layout.pktBufDisjointUsed d) hPktLenLe (hTier3Trace acc hMem) ha
  have hTier3Avail : ∀ a : BitVec 64, inRange a (availBase, AVAIL_RING_BYTES) →
      ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a :=
    fun a ha acc hMem => accessInsideCpuBuf_not_touches_disjoint_range
      (layout.pktBufNoWrap d) hnwA (layout.pktBufDisjointAvail d) hPktLenLe (hTier3Trace acc hMem) ha
  have hTier3Owner : ∀ a : BitVec 64, inRange a (ownerBase, OWNER_TABLE_BYTES) →
      ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a :=
    fun a ha acc hMem => accessInsideCpuBuf_not_touches_disjoint_range
      (layout.pktBufNoWrap d) hnwO (layout.pktBufDisjointOwner d) hPktLenLe (hTier3Trace acc hMem) ha
  have hTier3Shadow : ∀ a : BitVec 64, inRange a (shadowBase, SHADOW_IDX_BYTES) →
      ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a :=
    fun a ha acc hMem => accessInsideCpuBuf_not_touches_disjoint_range
      (layout.pktBufNoWrap d) hnwSh (layout.pktBufDisjointShadow d) hPktLenLe (hTier3Trace acc hMem) ha
  have hTier3StateOut : ∀ a : BitVec 64, inRange a (stateOutBase, STATE_OUT_BYTES) →
      ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a :=
    fun a ha acc hMem => accessInsideCpuBuf_not_touches_disjoint_range
      (layout.pktBufNoWrap d) hnwS (layout.pktBufDisjointStateOut d) hPktLenLe (hTier3Trace acc hMem) ha
  exact ⟨postC, postR, hExecC, hRaxC, hExecR, hRaxR, hPktLenLe,
    hCons0, hCons1, hCons2, hOwn0d, hOwn1d, hOwn2d, hOwn2Eq,
    hCpu1, hDev1, hCpu2, hDev2, hWf1, hWf2,
    hZdfC, hAcqC, hOrdR,
    hTier1Slice, hDevIso, hUsedIso', hFullFrame',
    hTier2Gen, hTier2DevBuf,
    hTier3Trace, hTier3DevBuf, hTier3Used, hTier3Avail, hTier3Owner, hTier3Shadow, hTier3StateOut⟩

/-! ### 8.4 Negative Counterexample Refuting Tier-1+Tier-2-Only (`neg_forbidden_read_and_discard_refuted`) -/

/-- Concrete malicious/buggy processor that issues a forbidden 1-byte load to a device-owned
address `devAddr` (recording `IssuedAccess.mk .read devAddr 1` in its issued-access trace) and
discards the loaded value (returning `0#64` and leaving memory completely unchanged). -/
def forbiddenReadAndDiscardProc (devAddr : BitVec 64)
    (_bufPtr : BitVec 64) (_pktLen : Nat) (m : Mem) :
    BitVec 64 × Mem × List IssuedAccess :=
  let _discarded : UInt8 := m devAddr
  (0#64, m, [IssuedAccess.mk .read devAddr 1])

private theorem forbiddenReadAndDiscard_tier1 (devAddr : BitVec 64) :
    tier1WriteIsolated (forbiddenReadAndDiscardProc devAddr) := by
  intro _ _ _ _ _
  rfl

private theorem forbiddenReadAndDiscard_tier2 (devAddr : BitVec 64) :
    tier2ReadIndependent (forbiddenReadAndDiscardProc devAddr) := by
  intro _ _ _ _ hAgree
  exact ⟨rfl, hAgree, rfl⟩

private theorem forbiddenReadAndDiscard_refuted_tier3
    (devAddr bufPtr : BitVec 64) (pktLen : Nat) (m : Mem)
    (hForbidden : ¬ byteInCpuBuf devAddr bufPtr pktLen) :
    ¬ (∀ acc ∈ (forbiddenReadAndDiscardProc devAddr bufPtr pktLen m).2.2,
        accessInsideCpuBuf acc bufPtr pktLen) := by
  intro hAll
  have hAcc : accessInsideCpuBuf (IssuedAccess.mk .read devAddr 1) bufPtr pktLen :=
    hAll (IssuedAccess.mk .read devAddr 1) (List.Mem.head _)
  have hTouch : accessTouchesAddr (IssuedAccess.mk .read devAddr 1) devAddr :=
    ⟨0, Nat.zero_lt_one, by simp⟩
  exact hForbidden (accessInsideCpuBuf_byte_in_buf hAcc hTouch)

/-- **Mandatory Negative Control (`neg_forbidden_read_and_discard_refuted`)**:
Mathematically proves that **Tier 3 is strictly stronger than Tier 1 + Tier 2 combined**:
1. Universally, for ANY forbidden address `devAddr ∉ [bufPtr, bufPtr + pktLen)`,
   `forbiddenReadAndDiscardProc devAddr` **SATISFIES** Tier 1 (write restriction) AND
   **SATISFIES** Tier 2 (read-dependence / non-interference), yet is **REFUTED** by Tier 3!
2. Concretely witnessed on `devAddr = 0x50000#64` outside CPU buffer `[0x40000#64, 0x40040#64)`.
3. Strict hierarchy corollary: `∃ run, tier1WriteIsolated run ∧ tier2ReadIndependent run ∧ ¬ tier3AccessesInCpuBuf run`. -/
theorem neg_forbidden_read_and_discard_refuted :
    (∀ (devAddr bufPtr : BitVec 64) (pktLen : Nat) (m : Mem),
      ¬ byteInCpuBuf devAddr bufPtr pktLen →
        tier1WriteIsolated (forbiddenReadAndDiscardProc devAddr) ∧
        tier2ReadIndependent (forbiddenReadAndDiscardProc devAddr) ∧
        ¬ (∀ acc ∈ (forbiddenReadAndDiscardProc devAddr bufPtr pktLen m).2.2,
            accessInsideCpuBuf acc bufPtr pktLen) ∧
        ¬ tier3AccessesInCpuBuf (forbiddenReadAndDiscardProc devAddr)) ∧
    (let devAddr : BitVec 64 := 0x50000#64
     let bufPtr : BitVec 64 := 0x40000#64
     let pktLen : Nat := 64
     tier1WriteIsolated (forbiddenReadAndDiscardProc devAddr) ∧
     tier2ReadIndependent (forbiddenReadAndDiscardProc devAddr) ∧
     ¬ (∀ acc ∈ (forbiddenReadAndDiscardProc devAddr bufPtr pktLen emptyMem).2.2,
          accessInsideCpuBuf acc bufPtr pktLen) ∧
     ¬ tier3AccessesInCpuBuf (forbiddenReadAndDiscardProc devAddr)) ∧
    (∃ run : BitVec 64 → Nat → Mem → BitVec 64 × Mem × List IssuedAccess,
      tier1WriteIsolated run ∧ tier2ReadIndependent run ∧ ¬ tier3AccessesInCpuBuf run) := by
  have hUniv : ∀ (devAddr bufPtr : BitVec 64) (pktLen : Nat) (m : Mem),
      ¬ byteInCpuBuf devAddr bufPtr pktLen →
        tier1WriteIsolated (forbiddenReadAndDiscardProc devAddr) ∧
        tier2ReadIndependent (forbiddenReadAndDiscardProc devAddr) ∧
        ¬ (∀ acc ∈ (forbiddenReadAndDiscardProc devAddr bufPtr pktLen m).2.2,
            accessInsideCpuBuf acc bufPtr pktLen) ∧
        ¬ tier3AccessesInCpuBuf (forbiddenReadAndDiscardProc devAddr) := by
    intro devAddr bufPtr pktLen m hForb
    have hRef := forbiddenReadAndDiscard_refuted_tier3 devAddr bufPtr pktLen m hForb
    exact ⟨forbiddenReadAndDiscard_tier1 devAddr,
           forbiddenReadAndDiscard_tier2 devAddr,
           hRef,
           fun hT3 => hRef (hT3 bufPtr pktLen m)⟩
  have hForbConcrete : ¬ byteInCpuBuf 0x50000#64 0x40000#64 64 := by
    intro ⟨_, hlt, _⟩
    exact absurd hlt (by decide)
  have hConcrete := hUniv 0x50000#64 0x40000#64 64 emptyMem hForbConcrete
  exact ⟨hUniv, hConcrete,
    ⟨forbiddenReadAndDiscardProc 0x50000#64, hConcrete.1, hConcrete.2.1, hConcrete.2.2.2⟩⟩

/-! ## 9. Real Instruction-Derived x86_64 Memory-Access Trace & Verified Binary Instantiation (`P1-5`)

Eliminates self-reported Tier-3 logs by deriving `List IssuedAccess` directly from decoded
`X86_64MemSem.X86MemInstr` instructions during actual x86_64 machine-byte execution:
1. `instrIssuedAccesses` exhaustively maps every `X86MemInstr` load/store/read-modify-write
   instruction to its exact `(kind, evalMemAddr st ea, width)` accesses.
2. `stepX86MemLogged`, `execX86MemLogged`, and `execX86MemAbiLogged` instrument `X86_64MemSem`
   execution with instruction-derived traces, with proved soundness & completeness
   (`execX86MemLogged_iff_execX86Mem`, `stepX86MemLogged_read_logged`,
   `stepX86MemLogged_write_logged`, `stepX86MemLogged_mem_change_logged`).
3. `VerifiedX86PktProcessor3Tier` binds Tier-3 isolation to actual x86_64 machine bytes
   executed via `execX86MemAbiLogged`, instantiated constructively on the verbatim 47-byte
   `fnv1a_hash_u8` x86_64 binary (`fnv1aX86PktProcessor3Tier`) and composed end-to-end in
   `virtio_rx_full_cycle_x86_3tier_device_mem_isolated`.
4. `neg_x86_forbidden_load_and_discard_refuted` refutes a real 6-byte x86_64 binary
   (`movzbl (%rdx), %eax; xorl %eax, %eax; retq`) that satisfies Tier 1 & Tier 2 yet forcibly
   emits `IssuedAccess.read 0x50000 1` under `execX86MemAbiLogged` / `execX86MemLogged`. -/

/-! ### 9.1 Instruction-Level Memory-Access Trace Semantics over `X86_64MemSem` -/

/-- Convenience constructor for a read `IssuedAccess`. -/
@[simp] def IssuedAccess.read (addr : BitVec 64) (width : Nat) : IssuedAccess :=
  ⟨.read, addr, width⟩

/-- Convenience constructor for a write `IssuedAccess`. -/
@[simp] def IssuedAccess.write (addr : BitVec 64) (width : Nat) : IssuedAccess :=
  ⟨.write, addr, width⟩

/-- Byte width of an `X86_64MemSem.OpSize` memory operand. -/
@[simp] def opSizeBytes : OpSize → Nat
  | .w32 => 4
  | .w64 => 8

/-- x86_64 execution state `(pc, memState)` for single-step and multi-step logged transitions. -/
abbrev X86MemExecState := Nat × MemState

/-- Exact memory accesses issued by a single decoded `X86_64MemSem.X86MemInstr` in state `st`.
Every load emits `IssuedAccess.read (evalMemAddr st ea) w`, every store emits
`IssuedAccess.write (evalMemAddr st ea) w`, every read-modify-write emits both in architectural
order, and every non-memory instruction emits `[]`. -/
@[simp] def instrIssuedAccesses (st : MemState) : X86MemInstr → List IssuedAccess
  -- Memory loads
  | .load sz _ ea        => [IssuedAccess.read (evalMemAddr st ea) (opSizeBytes sz)]
  | .load16 _ ea         => [IssuedAccess.read (evalMemAddr st ea) 2]
  | .load8 _ ea          => [IssuedAccess.read (evalMemAddr st ea) 1]
  | .loadZx8 _ ea        => [IssuedAccess.read (evalMemAddr st ea) 1]
  | .loadZx16 _ ea       => [IssuedAccess.read (evalMemAddr st ea) 2]
  | .loadSx8 _ _ ea      => [IssuedAccess.read (evalMemAddr st ea) 1]
  | .loadSx16 _ _ ea     => [IssuedAccess.read (evalMemAddr st ea) 2]
  | .loadSxd _ ea        => [IssuedAccess.read (evalMemAddr st ea) 4]
  -- Memory stores
  | .store sz ea _       => [IssuedAccess.write (evalMemAddr st ea) (opSizeBytes sz)]
  | .store16 ea _        => [IssuedAccess.write (evalMemAddr st ea) 2]
  | .store8 ea _         => [IssuedAccess.write (evalMemAddr st ea) 1]
  | .storeImm sz ea _    => [IssuedAccess.write (evalMemAddr st ea) (opSizeBytes sz)]
  | .store16Imm ea _     => [IssuedAccess.write (evalMemAddr st ea) 2]
  | .store8Imm ea _      => [IssuedAccess.write (evalMemAddr st ea) 1]
  -- Memory-operand ALU / Test / Inc / Dec / Neg / Not / Imul / Cmov / Setcc
  | .aluRM sz _ _ ea     => [IssuedAccess.read (evalMemAddr st ea) (opSizeBytes sz)]
  | .aluMR sz op ea _    =>
      let a := evalMemAddr st ea; let w := opSizeBytes sz
      match op with
      | .cmp => [IssuedAccess.read a w]
      | _    => [IssuedAccess.read a w, IssuedAccess.write a w]
  | .aluMI sz op ea _    =>
      let a := evalMemAddr st ea; let w := opSizeBytes sz
      match op with
      | .cmp => [IssuedAccess.read a w]
      | _    => [IssuedAccess.read a w, IssuedAccess.write a w]
  | .alu8RM _ _ ea       => [IssuedAccess.read (evalMemAddr st ea) 1]
  | .alu8MR op ea _      =>
      let a := evalMemAddr st ea
      match op with
      | .cmp => [IssuedAccess.read a 1]
      | _    => [IssuedAccess.read a 1, IssuedAccess.write a 1]
  | .alu8MI op ea _      =>
      let a := evalMemAddr st ea
      match op with
      | .cmp => [IssuedAccess.read a 1]
      | _    => [IssuedAccess.read a 1, IssuedAccess.write a 1]
  | .testMR sz ea _      => [IssuedAccess.read (evalMemAddr st ea) (opSizeBytes sz)]
  | .testMI sz ea _      => [IssuedAccess.read (evalMemAddr st ea) (opSizeBytes sz)]
  | .test8MR ea _        => [IssuedAccess.read (evalMemAddr st ea) 1]
  | .test8MI ea _        => [IssuedAccess.read (evalMemAddr st ea) 1]
  | .incM sz ea          => let a := evalMemAddr st ea; let w := opSizeBytes sz; [IssuedAccess.read a w, IssuedAccess.write a w]
  | .decM sz ea          => let a := evalMemAddr st ea; let w := opSizeBytes sz; [IssuedAccess.read a w, IssuedAccess.write a w]
  | .inc8M ea            => let a := evalMemAddr st ea; [IssuedAccess.read a 1, IssuedAccess.write a 1]
  | .dec8M ea            => let a := evalMemAddr st ea; [IssuedAccess.read a 1, IssuedAccess.write a 1]
  | .negM sz ea          => let a := evalMemAddr st ea; let w := opSizeBytes sz; [IssuedAccess.read a w, IssuedAccess.write a w]
  | .neg8M ea            => let a := evalMemAddr st ea; [IssuedAccess.read a 1, IssuedAccess.write a 1]
  | .notM sz ea          => let a := evalMemAddr st ea; let w := opSizeBytes sz; [IssuedAccess.read a w, IssuedAccess.write a w]
  | .not8M ea            => let a := evalMemAddr st ea; [IssuedAccess.read a 1, IssuedAccess.write a 1]
  | .imul2M sz _ ea      => [IssuedAccess.read (evalMemAddr st ea) (opSizeBytes sz)]
  | .imul3M sz _ ea _    => [IssuedAccess.read (evalMemAddr st ea) (opSizeBytes sz)]
  | .cmovM sz _ _ ea     => [IssuedAccess.read (evalMemAddr st ea) (opSizeBytes sz)]
  | .setccM _ ea         => [IssuedAccess.write (evalMemAddr st ea) 1]
  -- Non-memory instructions (register-only, control flow, abstract stack list)
  | .movRR _ _ _ | .movImm _ _ _ | .mov8RR _ _ | .mov8Imm _ _
  | .movzx8 _ _ | .movzx16 _ _ | .movsx8 _ _ _ | .movsx16 _ _ _ | .movsxd _ _
  | .lea _ _ _
  | .aluRR _ _ _ _ | .aluRI _ _ _ _ | .alu8RR _ _ _ | .alu8RI _ _ _
  | .testRR _ _ _ | .testRI _ _ _ | .test8RR _ _ | .test8RI _ _
  | .imul2 _ _ _ | .imul3 _ _ _ _
  | .neg _ _ | .neg8 _ | .not _ _ | .not8 _
  | .inc _ _ | .dec _ _ | .inc8 _ | .dec8 _
  | .shift _ _ _ _ | .cmov _ _ _ _ | .setcc _ _
  | .jcc _ _ | .jmp _ | .push _ | .pop _ | .nop | .ret => []

/-- Target `(addr, width)` if `ins` performs a memory read in state `st`. -/
@[simp] def instrReadAccess (st : MemState) : X86MemInstr → Option (BitVec 64 × Nat)
  | .load sz _ ea     => some (evalMemAddr st ea, opSizeBytes sz)
  | .load16 _ ea      => some (evalMemAddr st ea, 2)
  | .load8 _ ea       => some (evalMemAddr st ea, 1)
  | .loadZx8 _ ea     => some (evalMemAddr st ea, 1)
  | .loadZx16 _ ea    => some (evalMemAddr st ea, 2)
  | .loadSx8 _ _ ea   => some (evalMemAddr st ea, 1)
  | .loadSx16 _ _ ea  => some (evalMemAddr st ea, 2)
  | .loadSxd _ ea     => some (evalMemAddr st ea, 4)
  | .aluRM sz _ _ ea  => some (evalMemAddr st ea, opSizeBytes sz)
  | .aluMR sz _ ea _  => some (evalMemAddr st ea, opSizeBytes sz)
  | .aluMI sz _ ea _  => some (evalMemAddr st ea, opSizeBytes sz)
  | .alu8RM _ _ ea    => some (evalMemAddr st ea, 1)
  | .alu8MR _ ea _    => some (evalMemAddr st ea, 1)
  | .alu8MI _ ea _    => some (evalMemAddr st ea, 1)
  | .testMR sz ea _   => some (evalMemAddr st ea, opSizeBytes sz)
  | .testMI sz ea _   => some (evalMemAddr st ea, opSizeBytes sz)
  | .test8MR ea _     => some (evalMemAddr st ea, 1)
  | .test8MI ea _     => some (evalMemAddr st ea, 1)
  | .incM sz ea       => some (evalMemAddr st ea, opSizeBytes sz)
  | .decM sz ea       => some (evalMemAddr st ea, opSizeBytes sz)
  | .inc8M ea         => some (evalMemAddr st ea, 1)
  | .dec8M ea         => some (evalMemAddr st ea, 1)
  | .negM sz ea       => some (evalMemAddr st ea, opSizeBytes sz)
  | .neg8M ea         => some (evalMemAddr st ea, 1)
  | .notM sz ea       => some (evalMemAddr st ea, opSizeBytes sz)
  | .not8M ea         => some (evalMemAddr st ea, 1)
  | .imul2M sz _ ea   => some (evalMemAddr st ea, opSizeBytes sz)
  | .imul3M sz _ ea _ => some (evalMemAddr st ea, opSizeBytes sz)
  | .cmovM sz _ _ ea  => some (evalMemAddr st ea, opSizeBytes sz)
  | _                 => none

/-- Target `(addr, width)` if `ins` performs a memory write in state `st`. -/
@[simp] def instrWriteAccess (st : MemState) : X86MemInstr → Option (BitVec 64 × Nat)
  | .store sz ea _    => some (evalMemAddr st ea, opSizeBytes sz)
  | .store16 ea _     => some (evalMemAddr st ea, 2)
  | .store8 ea _      => some (evalMemAddr st ea, 1)
  | .storeImm sz ea _ => some (evalMemAddr st ea, opSizeBytes sz)
  | .store16Imm ea _  => some (evalMemAddr st ea, 2)
  | .store8Imm ea _   => some (evalMemAddr st ea, 1)
  | .aluMR sz op ea _ => match op with | .cmp => none | _ => some (evalMemAddr st ea, opSizeBytes sz)
  | .aluMI sz op ea _ => match op with | .cmp => none | _ => some (evalMemAddr st ea, opSizeBytes sz)
  | .alu8MR op ea _   => match op with | .cmp => none | _ => some (evalMemAddr st ea, 1)
  | .alu8MI op ea _   => match op with | .cmp => none | _ => some (evalMemAddr st ea, 1)
  | .incM sz ea       => some (evalMemAddr st ea, opSizeBytes sz)
  | .decM sz ea       => some (evalMemAddr st ea, opSizeBytes sz)
  | .inc8M ea         => some (evalMemAddr st ea, 1)
  | .dec8M ea         => some (evalMemAddr st ea, 1)
  | .negM sz ea       => some (evalMemAddr st ea, opSizeBytes sz)
  | .neg8M ea         => some (evalMemAddr st ea, 1)
  | .notM sz ea       => some (evalMemAddr st ea, opSizeBytes sz)
  | .not8M ea         => some (evalMemAddr st ea, 1)
  | .setccM _ ea      => some (evalMemAddr st ea, 1)
  | _                 => none

/-- Single-step logged transition on a decoded `X86_64MemSem` program. -/
def stepDecodedX86MemLogged (prog : List DecodedMemInstr)
    (s1 s2 : X86MemExecState) (acc : List IssuedAccess) : Prop :=
  ∃ di : DecodedMemInstr,
    findInstr prog s1.1 = some di ∧
    match di.instr with
    | .ret => False
    | .jmp target => s2.1 = target ∧ s2.2 = s1.2 ∧ acc = []
    | .jcc cc target =>
        ∃ b : Bool, evalCond cc s1.2.flags = some b ∧
          s2.1 = (if b then target else di.nextPc) ∧ s2.2 = s1.2 ∧ acc = []
    | ins =>
        execMemInstr s1.2 ins = some s2.2 ∧
        s2.1 = di.nextPc ∧
        acc = instrIssuedAccesses s1.2 ins

/-- Single-step logged transition directly over raw x86_64 machine bytes `code`. -/
def stepX86MemLogged (code : List UInt8)
    (s1 s2 : X86MemExecState) (acc : List IssuedAccess) : Prop :=
  ∃ prog : List DecodedMemInstr,
    decodeProgram code = some prog ∧
    stepDecodedX86MemLogged prog s1 s2 acc

/-- Reflexive-transitive `n`-step logged execution relation over raw x86_64 machine bytes `code`. -/
inductive execX86MemLogged (code : List UInt8) :
    Nat → X86MemExecState → X86MemExecState → List IssuedAccess → Prop where
  | refl (s : X86MemExecState) :
      execX86MemLogged code 0 s s []
  | step {n : Nat} {s1 s2 s3 : X86MemExecState} {a1 a2 : List IssuedAccess}
      (hStep : stepX86MemLogged code s1 s2 a1)
      (hRest : execX86MemLogged code n s2 s3 a2) :
      execX86MemLogged code (n + 1) s1 s3 (a1 ++ a2)

/-- Fuel-bounded instrumented execution loop mirroring `X86_64MemSem.execMemLoop` identically,
recording the exact instruction-derived `List IssuedAccess` along every step. -/
@[simp] def execMemLoopLogged (fuel : Nat) (prog : List DecodedMemInstr) (pc : Nat)
    (retAddr : BitVec 64) (st : MemState) : Option (MemAbiPostState × List IssuedAccess) :=
  match fuel with
  | 0 => none
  | f + 1 =>
      match findInstr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret =>
              match st.rspDirty, st.stack, st.stackAlloc with
              | false, [], 0 =>
                  let post : MemAbiPostState := {
                    rax   := st.rax
                    rbx   := st.rbx
                    rbp   := st.rbp
                    r12   := st.r12
                    r13   := st.r13
                    r14   := st.r14
                    r15   := st.r15
                    rsp   := st.rsp + 8#64
                    retPc := retAddr
                    flags := st.flags
                    mem   := st.mem
                  }
                  cond st.fault none (some (post, []))
              | _, _, _ => none
          | .jmp target => execMemLoopLogged f prog target retAddr st
          | .jcc cc target =>
              match evalCond cc st.flags with
              | none => none
              | some b =>
                  cond b
                    (execMemLoopLogged f prog target retAddr st)
                    (execMemLoopLogged f prog di.nextPc retAddr st)
          | other =>
              match execMemInstr st other with
              | none => none
              | some st' =>
                  match execMemLoopLogged f prog di.nextPc retAddr st' with
                  | none => none
                  | some (post, restAcc) => some (post, instrIssuedAccesses st other ++ restAcc)

/-- Top-level instrumented System V AMD64 execution semantics over raw x86_64 machine bytes `code`. -/
@[simp] def execX86MemAbiLogged (code : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option (MemAbiPostState × List IssuedAccess) :=
  match decodeProgram code with
  | none => none
  | some prog => execMemLoopLogged fuel prog 0 init.retAddr (initMemStateFromAbi writable init)

/-! ### 9.2 Trace Soundness & Completeness Meta-Theorems -/

theorem execMemLoopLogged_fst_eq_execMemLoop (fuel : Nat) (prog : List DecodedMemInstr)
    (pc : Nat) (retAddr : BitVec 64) (st : MemState) :
    (execMemLoopLogged fuel prog pc retAddr st).map Prod.fst =
      execMemLoop fuel prog pc retAddr st := by
  induction fuel generalizing pc st with
  | zero => rfl
  | succ f ih =>
      simp only [execMemLoopLogged, execMemLoop]
      cases hf : findInstr prog pc with
      | none => rfl
      | some di =>
          dsimp only
          cases di.instr with
          | ret =>
              dsimp only
              cases st.rspDirty <;> cases st.stack <;> cases st.stackAlloc <;> cases st.fault <;> rfl
          | jmp tgt => exact ih tgt st
          | jcc cc tgt =>
              dsimp only
              cases hc : evalCond cc st.flags with
              | none => rfl
              | some b => cases b <;> exact ih _ st
          | _ =>
              dsimp only
              cases hs : execMemInstr st _ with
              | none => rfl
              | some st' =>
                  dsimp only
                  have hrec := ih di.nextPc st'
                  cases hl : execMemLoopLogged f prog di.nextPc retAddr st' with
                  | none => rw [hl] at hrec; simpa using hrec
                  | some p => rw [hl] at hrec; simpa using hrec

theorem execX86MemAbiLogged_fst_eq_execX86MemAbi
    (code : List UInt8) (writable : List MemRange) (fuel : Nat) (init : MemAbiInitState) :
    (execX86MemAbiLogged code writable fuel init).map Prod.fst =
      execX86MemAbi code writable fuel init := by
  simp only [execX86MemAbiLogged, execX86MemAbi, execDecodedMemAbi]
  cases decodeProgram code with
  | none => rfl
  | some prog => exact execMemLoopLogged_fst_eq_execMemLoop fuel prog 0 init.retAddr _

/-- **Trace Soundness & Equivalence (`execX86MemLogged_iff_execX86Mem`)**:
`execX86MemAbi` succeeds with `post` if and only if `execX86MemAbiLogged` succeeds with `(post, acc)`
for some instruction-derived access trace `acc`. -/
theorem execX86MemLogged_iff_execX86Mem
    (code : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) (post : MemAbiPostState) :
    execX86MemAbi code writable fuel init = some post ↔
      ∃ acc : List IssuedAccess,
        execX86MemAbiLogged code writable fuel init = some (post, acc) := by
  have h := execX86MemAbiLogged_fst_eq_execX86MemAbi code writable fuel init
  constructor
  · intro hExec
    rw [hExec] at h
    cases hl : execX86MemAbiLogged code writable fuel init with
    | none => rw [hl] at h; cases h
    | some p =>
        rw [hl] at h
        simp only [Option.map_some, Option.some.injEq] at h
        rcases p with ⟨post', acc⟩
        simp only at h
        subst h
        exact ⟨acc, rfl⟩
  · rintro ⟨acc, hLog⟩
    rw [hLog] at h
    simpa using h.symm

/-- Bridge from `execMemLoopLogged` to the relational `execX86MemLogged` multi-step trace. -/
theorem execMemLoopLogged_to_execX86MemLogged
    {code : List UInt8} {prog : List DecodedMemInstr}
    (hDec : decodeProgram code = some prog)
    {fuel pc : Nat} {retAddr : BitVec 64} {st : MemState}
    {post : MemAbiPostState} {acc : List IssuedAccess}
    (hRun : execMemLoopLogged fuel prog pc retAddr st = some (post, acc)) :
    ∃ (n : Nat) (sRet : X86MemExecState) (diRet : DecodedMemInstr),
      n < fuel ∧
      execX86MemLogged code n (pc, st) sRet acc ∧
      findInstr prog sRet.1 = some diRet ∧
      diRet.instr = .ret ∧
      sRet.2.mem = post.mem ∧
      sRet.2.rax = post.rax := by
  induction fuel generalizing pc st acc with
  | zero => simp [execMemLoopLogged] at hRun
  | succ f ih =>
      simp only [execMemLoopLogged] at hRun
      cases hf : findInstr prog pc with
      | none => rw [hf] at hRun; cases hRun
      | some di =>
          rw [hf] at hRun
          dsimp only at hRun
          cases hins : di.instr with
          | ret =>
              rw [hins] at hRun
              dsimp only at hRun
              cases hr : st.rspDirty <;> cases hs : st.stack <;> cases ha : st.stackAlloc <;>
                cases hfl : st.fault <;>
                simp only [hr, hs, ha, hfl, Bool.cond_true, Bool.cond_false] at hRun <;>
                try (cases hRun; done)
              injection hRun with hpair
              injection hpair with hpost hacc
              subst hpost; subst hacc
              exact ⟨0, (pc, st), di, Nat.zero_lt_succ f,
                execX86MemLogged.refl (pc, st), hf, hins, rfl, rfl⟩
          | jmp tgt =>
              rw [hins] at hRun
              dsimp only at hRun
              rcases ih hRun with ⟨n, sRet, diRet, hn, hExec, hfi, hret, hmem, hrax⟩
              have hStep : stepX86MemLogged code (pc, st) (tgt, st) [] :=
                ⟨prog, hDec, di, hf, by rw [hins]; exact ⟨rfl, rfl, rfl⟩⟩
              exact ⟨n + 1, sRet, diRet, Nat.succ_lt_succ hn,
                execX86MemLogged.step hStep hExec, hfi, hret, hmem, hrax⟩
          | jcc cc tgt =>
              rw [hins] at hRun
              dsimp only at hRun
              cases hc : evalCond cc st.flags with
              | none => rw [hc] at hRun; cases hRun
              | some b =>
                  rw [hc] at hRun
                  cases b
                  · simp only [Bool.cond_false] at hRun
                    rcases ih hRun with ⟨n, sRet, diRet, hn, hExec, hfi, hret, hmem, hrax⟩
                    have hStep : stepX86MemLogged code (pc, st) (di.nextPc, st) [] :=
                      ⟨prog, hDec, di, hf, by rw [hins]; exact ⟨false, hc, rfl, rfl, rfl⟩⟩
                    exact ⟨n + 1, sRet, diRet, Nat.succ_lt_succ hn,
                      execX86MemLogged.step hStep hExec, hfi, hret, hmem, hrax⟩
                  · simp only [Bool.cond_true] at hRun
                    rcases ih hRun with ⟨n, sRet, diRet, hn, hExec, hfi, hret, hmem, hrax⟩
                    have hStep : stepX86MemLogged code (pc, st) (tgt, st) [] :=
                      ⟨prog, hDec, di, hf, by rw [hins]; exact ⟨true, hc, rfl, rfl, rfl⟩⟩
                    exact ⟨n + 1, sRet, diRet, Nat.succ_lt_succ hn,
                      execX86MemLogged.step hStep hExec, hfi, hret, hmem, hrax⟩
          | _ =>
              simp only [hins] at hRun
              cases hst' : execMemInstr st _ with
              | none => rw [hst'] at hRun; cases hRun
              | some st' =>
                  rw [hst'] at hRun
                  dsimp only at hRun
                  cases hrec : execMemLoopLogged f prog di.nextPc retAddr st' with
                  | none => rw [hrec] at hRun; cases hRun
                  | some p =>
                      rcases p with ⟨post', restAcc⟩
                      rw [hrec] at hRun
                      dsimp only at hRun
                      injection hRun with hpair
                      injection hpair with hpost hacc
                      subst hpost; subst hacc
                      rcases ih hrec with ⟨n, sRet, diRet, hn, hExec, hfi, hret, hmem, hrax⟩
                      have hStep : stepX86MemLogged code (pc, st) (di.nextPc, st')
                          (instrIssuedAccesses st di.instr) :=
                        ⟨prog, hDec, di, hf, by rw [hins]; exact ⟨hst', rfl, rfl⟩⟩
                      exact ⟨n + 1, sRet, diRet, Nat.succ_lt_succ hn,
                        execX86MemLogged.step (by rw [← hins]; exact hStep) hExec,
                        hfi, hret, hmem, hrax⟩

theorem execX86MemAbiLogged_to_execX86MemLogged
    {code : List UInt8} {writable : List MemRange} {fuel : Nat}
    {init : MemAbiInitState} {post : MemAbiPostState} {acc : List IssuedAccess}
    (hRun : execX86MemAbiLogged code writable fuel init = some (post, acc)) :
    ∃ (n : Nat) (sRet : X86MemExecState),
      n < fuel ∧
      execX86MemLogged code n (0, initMemStateFromAbi writable init) sRet acc ∧
      sRet.2.mem = post.mem ∧
      sRet.2.rax = post.rax := by
  simp only [execX86MemAbiLogged] at hRun
  cases hDec : decodeProgram code with
  | none => rw [hDec] at hRun; cases hRun
  | some prog =>
      rw [hDec] at hRun
      rcases execMemLoopLogged_to_execX86MemLogged hDec hRun with
        ⟨n, sRet, _, hn, hExec, _, _, hmem, hrax⟩
      exact ⟨n, sRet, hn, hExec, hmem, hrax⟩

private theorem instrReadAccess_mem_instrIssuedAccesses (st : MemState) (ins : X86MemInstr)
    {addr : BitVec 64} {w : Nat} (h : instrReadAccess st ins = some (addr, w)) :
    IssuedAccess.read addr w ∈ instrIssuedAccesses st ins := by
  cases ins with
  | aluMR _ op _ _ | aluMI _ op _ _ | alu8MR op _ _ | alu8MI op _ _ =>
      cases op <;> simp only [instrReadAccess, Option.some.injEq, Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl⟩ <;> simp [instrIssuedAccesses]
  | _ =>
      simp only [instrReadAccess] at h
      first
      | (cases h; done)
      | (injection h with hp; injection hp with ha hw; subst ha; subst hw;
         simp [instrIssuedAccesses])

private theorem instrWriteAccess_mem_instrIssuedAccesses (st : MemState) (ins : X86MemInstr)
    {addr : BitVec 64} {w : Nat} (h : instrWriteAccess st ins = some (addr, w)) :
    IssuedAccess.write addr w ∈ instrIssuedAccesses st ins := by
  cases ins with
  | aluMR _ op _ _ | aluMI _ op _ _ | alu8MR op _ _ | alu8MI op _ _ =>
      cases op <;> simp only [instrWriteAccess] at h <;>
        first
        | (cases h; done)
        | (injection h with hp; injection hp with ha hw; subst ha; subst hw;
           simp [instrIssuedAccesses])
  | _ =>
      simp only [instrWriteAccess] at h
      first
      | (cases h; done)
      | (injection h with hp; injection hp with ha hw; subst ha; subst hw;
         simp [instrIssuedAccesses])

/-- **Read-Trace Completeness (`stepX86MemLogged_read_logged`)**:
Whenever a decoded x86_64 instruction at `s1.1` performs a memory read at `(addr, w)`,
every `stepX86MemLogged` transition from `s1` MUST record `IssuedAccess.read addr w ∈ acc` —
an x86_64 binary cannot omit any decoded load from its trace. -/
theorem stepX86MemLogged_read_logged
    {code : List UInt8} {prog : List DecodedMemInstr} {di : DecodedMemInstr}
    {s1 s2 : X86MemExecState} {acc : List IssuedAccess} {addr : BitVec 64} {w : Nat}
    (hDec : decodeProgram code = some prog)
    (hFind : findInstr prog s1.1 = some di)
    (hRead : instrReadAccess s1.2 di.instr = some (addr, w))
    (hStep : stepX86MemLogged code s1 s2 acc) :
    IssuedAccess.read addr w ∈ acc := by
  rcases hStep with ⟨prog', hDec', di', hFind', hBody⟩
  have hpeq : prog' = prog := Option.some.inj (hDec'.symm.trans hDec)
  subst hpeq
  have hdeq : di' = di := Option.some.inj (hFind'.symm.trans hFind)
  rw [hdeq] at hBody
  cases hins : di.instr with
  | ret | jmp _ | jcc _ _ => rw [hins] at hRead; cases hRead
  | _ =>
      simp only [hins] at hBody
      rw [hBody.2.2, ← hins]
      exact instrReadAccess_mem_instrIssuedAccesses s1.2 di.instr hRead

/-- **Write-Trace Completeness (`stepX86MemLogged_write_logged`)**:
Whenever a decoded x86_64 instruction at `s1.1` performs a memory write at `(addr, w)`,
every `stepX86MemLogged` transition from `s1` MUST record `IssuedAccess.write addr w ∈ acc` —
an x86_64 binary cannot omit any decoded store from its trace. -/
theorem stepX86MemLogged_write_logged
    {code : List UInt8} {prog : List DecodedMemInstr} {di : DecodedMemInstr}
    {s1 s2 : X86MemExecState} {acc : List IssuedAccess} {addr : BitVec 64} {w : Nat}
    (hDec : decodeProgram code = some prog)
    (hFind : findInstr prog s1.1 = some di)
    (hWrite : instrWriteAccess s1.2 di.instr = some (addr, w))
    (hStep : stepX86MemLogged code s1 s2 acc) :
    IssuedAccess.write addr w ∈ acc := by
  rcases hStep with ⟨prog', hDec', di', hFind', hBody⟩
  have hpeq : prog' = prog := Option.some.inj (hDec'.symm.trans hDec)
  subst hpeq
  have hdeq : di' = di := Option.some.inj (hFind'.symm.trans hFind)
  rw [hdeq] at hBody
  cases hins : di.instr with
  | ret | jmp _ | jcc _ _ => rw [hins] at hWrite; cases hWrite
  | _ =>
      simp only [hins] at hBody
      rw [hBody.2.2, ← hins]
      exact instrWriteAccess_mem_instrIssuedAccesses s1.2 di.instr hWrite

private theorem writeU8Cond_ne_imp {ok : Bool} {m : Mem} {addr a : BitVec 64} {v : UInt8}
    (h : writeU8Cond ok m addr v a ≠ m a) : a = addr := by
  by_cases heq : a = addr
  · exact heq
  · exfalso
    exact h (by simp [writeU8Cond, beq_false_of_ne heq])

private theorem writeMem8Checked_ne_touches {st : MemState} {addr a : BitVec 64} {v : BitVec 8}
    (h : (writeMem8Checked st addr v).mem a ≠ st.mem a) :
    accessTouchesAddr (IssuedAccess.write addr 1) a := by
  have hm : writeU8BvCond (inAnyRangeSpanB addr 1 st.writable) st.mem addr v a ≠ st.mem a := by
    unfold writeMem8Checked at h
    cases ha : st.stackAlloc <;> simp only [ha] at h <;> exact h
  have heq := writeU8Cond_ne_imp hm
  exact ⟨0, by simp [IssuedAccess.write], by simp [heq]⟩

private theorem writeMem16Checked_ne_touches {st : MemState} {addr a : BitVec 64} {v : BitVec 16}
    (h : (writeMem16Checked st addr v).mem a ≠ st.mem a) :
    accessTouchesAddr (IssuedAccess.write addr 2) a := by
  have hm : writeU16Cond (inAnyRangeSpanB addr 2 st.writable) st.mem addr v a ≠ st.mem a := by
    unfold writeMem16Checked at h
    cases ha : st.stackAlloc <;> simp only [ha] at h <;> exact h
  simp only [writeU16Cond, writeU8BvCond, writeU8Cond] at hm
  by_cases h1 : a = addr + 1#64
  · exact ⟨1, by simp [IssuedAccess.write], h1.symm⟩
  · simp only [beq_false_of_ne h1, Bool.and_false, Bool.cond_false] at hm
    by_cases h0 : a = addr
    · exact ⟨0, by simp [IssuedAccess.write], by simp [h0]⟩
    · simp only [beq_false_of_ne h0, Bool.and_false, Bool.cond_false] at hm
      exact absurd rfl hm

private theorem writeMem32Checked_ne_touches {st : MemState} {addr a : BitVec 64} {v : BitVec 32}
    (h : (writeMem32Checked st addr v).mem a ≠ st.mem a) :
    accessTouchesAddr (IssuedAccess.write addr 4) a := by
  have hm : writeU32Cond (inAnyRangeSpanB addr 4 st.writable) st.mem addr v a ≠ st.mem a := by
    unfold writeMem32Checked at h
    cases ha : st.stackAlloc <;> simp only [ha] at h <;> exact h
  simp only [writeU32Cond, writeU8BvCond, writeU8Cond] at hm
  by_cases h3 : a = addr + 3#64
  · exact ⟨3, by simp [IssuedAccess.write], h3.symm⟩
  · simp only [beq_false_of_ne h3, Bool.and_false, Bool.cond_false] at hm
    by_cases h2 : a = addr + 2#64
    · exact ⟨2, by simp [IssuedAccess.write], h2.symm⟩
    · simp only [beq_false_of_ne h2, Bool.and_false, Bool.cond_false] at hm
      by_cases h1 : a = addr + 1#64
      · exact ⟨1, by simp [IssuedAccess.write], h1.symm⟩
      · simp only [beq_false_of_ne h1, Bool.and_false, Bool.cond_false] at hm
        by_cases h0 : a = addr
        · exact ⟨0, by simp [IssuedAccess.write], by simp [h0]⟩
        · simp only [beq_false_of_ne h0, Bool.and_false, Bool.cond_false] at hm
          exact absurd rfl hm

private theorem writeMem64Checked_ne_touches {st : MemState} {addr a : BitVec 64} {v : BitVec 64}
    (h : (writeMem64Checked st addr v).mem a ≠ st.mem a) :
    accessTouchesAddr (IssuedAccess.write addr 8) a := by
  have hm : writeU64Cond (inAnyRangeSpanB addr 8 st.writable) st.mem addr v a ≠ st.mem a := by
    unfold writeMem64Checked at h
    cases ha : st.stackAlloc <;> simp only [ha] at h <;> exact h
  simp only [writeU64Cond, writeU8BvCond, writeU8Cond] at hm
  by_cases h7 : a = addr + 7#64
  · exact ⟨7, by simp [IssuedAccess.write], h7.symm⟩
  · simp only [beq_false_of_ne h7, Bool.and_false, Bool.cond_false] at hm
    by_cases h6 : a = addr + 6#64
    · exact ⟨6, by simp [IssuedAccess.write], h6.symm⟩
    · simp only [beq_false_of_ne h6, Bool.and_false, Bool.cond_false] at hm
      by_cases h5 : a = addr + 5#64
      · exact ⟨5, by simp [IssuedAccess.write], h5.symm⟩
      · simp only [beq_false_of_ne h5, Bool.and_false, Bool.cond_false] at hm
        by_cases h4 : a = addr + 4#64
        · exact ⟨4, by simp [IssuedAccess.write], h4.symm⟩
        · simp only [beq_false_of_ne h4, Bool.and_false, Bool.cond_false] at hm
          by_cases h3 : a = addr + 3#64
          · exact ⟨3, by simp [IssuedAccess.write], h3.symm⟩
          · simp only [beq_false_of_ne h3, Bool.and_false, Bool.cond_false] at hm
            by_cases h2 : a = addr + 2#64
            · exact ⟨2, by simp [IssuedAccess.write], h2.symm⟩
            · simp only [beq_false_of_ne h2, Bool.and_false, Bool.cond_false] at hm
              by_cases h1 : a = addr + 1#64
              · exact ⟨1, by simp [IssuedAccess.write], h1.symm⟩
              · simp only [beq_false_of_ne h1, Bool.and_false, Bool.cond_false] at hm
                by_cases h0 : a = addr
                · exact ⟨0, by simp [IssuedAccess.write], by simp [h0]⟩
                · simp only [beq_false_of_ne h0, Bool.and_false, Bool.cond_false] at hm
                  exact absurd rfl hm

private theorem readMem8Checked_mem_eq (st : MemState) (addr : BitVec 64) :
    (readMem8Checked st addr).2.mem = st.mem := by
  unfold readMem8Checked; cases st.stackAlloc <;> rfl

private theorem readMem16Checked_mem_eq (st : MemState) (addr : BitVec 64) :
    (readMem16Checked st addr).2.mem = st.mem := by
  unfold readMem16Checked; cases st.stackAlloc <;> rfl

private theorem readMem32Checked_mem_eq (st : MemState) (addr : BitVec 64) :
    (readMem32Checked st addr).2.mem = st.mem := by
  unfold readMem32Checked; cases st.stackAlloc <;> rfl

private theorem readMem64Checked_mem_eq (st : MemState) (addr : BitVec 64) :
    (readMem64Checked st addr).2.mem = st.mem := by
  unfold readMem64Checked; cases st.stackAlloc <;> rfl

private theorem setReg8_mem_eq (st : MemState) (r : Reg8) (v : BitVec 8) :
    (setReg8 st r v).mem = st.mem := by
  cases r <;> exact setReg64_mem_eq st _ _

private theorem execMemInstr_mem_change_logged {st st' : MemState} {ins : X86MemInstr} {a : BitVec 64}
    (hExec : execMemInstr st ins = some st')
    (hNe : st'.mem a ≠ st.mem a) :
    ∃ x ∈ instrIssuedAccesses st ins, x.kind = .write ∧ accessTouchesAddr x a := by
  cases ins with
  | store sz ea _ | storeImm sz ea _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hExec <;> subst hExec
      · exact ⟨_, List.Mem.head _, rfl, writeMem32Checked_ne_touches hNe⟩
      · exact ⟨_, List.Mem.head _, rfl, writeMem64Checked_ne_touches hNe⟩
  | store16 ea _ | store16Imm ea _ =>
      simp only [execMemInstr, Option.some.injEq] at hExec; subst hExec
      exact ⟨_, List.Mem.head _, rfl, writeMem16Checked_ne_touches hNe⟩
  | store8 ea _ | store8Imm ea _ =>
      simp only [execMemInstr, Option.some.injEq] at hExec; subst hExec
      exact ⟨_, List.Mem.head _, rfl, writeMem8Checked_ne_touches hNe⟩
  | aluMR sz op ea _ | aluMI sz op ea _ =>
      cases sz <;> cases op <;> simp only [execMemInstr, Option.some.injEq] at hExec <;> subst hExec
      all_goals first
        | exact absurd (congrFun (readMem32Checked_mem_eq st _) a) hNe
        | exact absurd (congrFun (readMem64Checked_mem_eq st _) a) hNe
        | exact ⟨_, List.Mem.tail _ (List.Mem.head _), rfl,
            writeMem32Checked_ne_touches (by rwa [readMem32Checked_mem_eq])⟩
        | exact ⟨_, List.Mem.tail _ (List.Mem.head _), rfl,
            writeMem64Checked_ne_touches (by rwa [readMem64Checked_mem_eq])⟩
  | alu8MR op ea _ | alu8MI op ea _ =>
      cases op <;> simp only [execMemInstr, Option.some.injEq] at hExec <;> subst hExec
      all_goals first
        | exact absurd (congrFun (readMem8Checked_mem_eq st _) a) hNe
        | exact ⟨_, List.Mem.tail _ (List.Mem.head _), rfl,
            writeMem8Checked_ne_touches (by rwa [readMem8Checked_mem_eq])⟩
  | incM sz ea | decM sz ea | negM sz ea | notM sz ea =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hExec <;> subst hExec
      · exact ⟨_, List.Mem.tail _ (List.Mem.head _), rfl,
          writeMem32Checked_ne_touches (by rwa [readMem32Checked_mem_eq])⟩
      · exact ⟨_, List.Mem.tail _ (List.Mem.head _), rfl,
          writeMem64Checked_ne_touches (by rwa [readMem64Checked_mem_eq])⟩
  | inc8M ea | dec8M ea | neg8M ea | not8M ea =>
      simp only [execMemInstr, Option.some.injEq] at hExec; subst hExec
      exact ⟨_, List.Mem.tail _ (List.Mem.head _), rfl,
        writeMem8Checked_ne_touches (by rwa [readMem8Checked_mem_eq])⟩
  | setccM cc ea =>
      simp only [execMemInstr] at hExec
      cases hc : evalCond cc st.flags <;> simp only [hc] at hExec
      · cases hExec
      · injection hExec with hst; subst hst
        exact ⟨_, List.Mem.head _, rfl, writeMem8Checked_ne_touches hNe⟩
  | movRR sz _ _ | movImm sz _ _ | movsx8 sz _ _ | movsx16 sz _ _ | lea sz _ _
  | imul2 sz _ _ | imul3 sz _ _ _ | neg sz _ | not sz _ | inc sz _ | dec sz _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hExec <;> subst hExec <;>
        exact absurd (congrFun (setReg64_mem_eq st _ _) a) hNe
  | mov8RR _ _ | mov8Imm _ _ | neg8 _ | not8 _ | inc8 _ | dec8 _ =>
      simp only [execMemInstr, Option.some.injEq] at hExec; subst hExec
      exact absurd (congrFun (setReg8_mem_eq st _ _) a) hNe
  | movzx8 _ _ | movzx16 _ _ | movsxd _ _ =>
      simp only [execMemInstr, Option.some.injEq] at hExec; subst hExec
      exact absurd (congrFun (setReg64_mem_eq st _ _) a) hNe
  | aluRR sz op _ _ =>
      cases sz <;> cases op <;> simp only [execMemInstr] at hExec <;>
        (try split at hExec) <;> simp only [Option.some.injEq] at hExec <;> subst hExec <;>
        first
        | exact absurd rfl hNe
        | exact absurd (congrFun (setReg64_mem_eq st _ _) a) hNe
  | aluRI sz op dst _ =>
      cases sz <;> cases op <;> cases dst <;> simp only [execMemInstr] at hExec <;>
        (try split at hExec) <;> simp only [Option.some.injEq] at hExec <;> subst hExec <;>
        exact absurd rfl hNe
  | alu8RR op _ _ | alu8RI op _ _ =>
      cases op <;> simp only [execMemInstr, Option.some.injEq] at hExec <;> subst hExec <;>
        first
        | exact absurd rfl hNe
        | exact absurd (congrFun (setReg8_mem_eq st _ _) a) hNe
  | testRR sz _ _ | testRI sz _ _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hExec <;> subst hExec <;>
        exact absurd rfl hNe
  | test8RR _ _ | test8RI _ _ | nop | jcc _ _ | jmp _ | ret =>
      simp only [execMemInstr, Option.some.injEq] at hExec; subst hExec
      exact absurd rfl hNe
  | shift sz _ _ _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hExec <;> subst hExec <;>
        exact absurd (congrFun (setReg64_mem_eq st _ _) a) hNe
  | cmov sz cc _ _ =>
      cases sz <;> simp only [execMemInstr] at hExec <;>
        (cases hc : evalCond cc st.flags <;> simp only [hc] at hExec)
      all_goals first
        | (cases hExec; done)
        | (injection hExec with hst; subst hst;
           simp only [setReg32, setReg64_mem_eq] at hNe; exact absurd rfl hNe)
  | setcc cc _ =>
      simp only [execMemInstr] at hExec
      cases hc : evalCond cc st.flags <;> simp only [hc] at hExec
      · cases hExec
      · injection hExec with hst; subst hst
        exact absurd (congrFun (setReg8_mem_eq st _ _) a) hNe
  | load sz _ _ | loadSx8 sz _ _ | loadSx16 sz _ _ | imul2M sz _ _ | imul3M sz _ _ _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hExec <;> subst hExec <;>
        (simp only [setReg32, setReg64_mem_eq, readMem8Checked_mem_eq,
          readMem16Checked_mem_eq, readMem32Checked_mem_eq, readMem64Checked_mem_eq] at hNe;
         exact absurd rfl hNe)
  | load16 _ _ | loadZx8 _ _ | loadZx16 _ _ | loadSxd _ _ =>
      simp only [execMemInstr, Option.some.injEq] at hExec; subst hExec
      simp only [setReg16, setReg64_mem_eq, readMem8Checked_mem_eq,
        readMem16Checked_mem_eq, readMem32Checked_mem_eq] at hNe
      exact absurd rfl hNe
  | load8 _ _ =>
      simp only [execMemInstr, Option.some.injEq] at hExec; subst hExec
      simp only [setReg8_mem_eq, readMem8Checked_mem_eq] at hNe
      exact absurd rfl hNe
  | aluRM sz op _ _ =>
      cases sz <;> cases op <;> simp only [execMemInstr, Option.some.injEq] at hExec <;> subst hExec <;>
        (simp only [setReg32, setReg64_mem_eq, readMem32Checked_mem_eq, readMem64Checked_mem_eq] at hNe;
         exact absurd rfl hNe)
  | alu8RM op _ _ =>
      cases op <;> simp only [execMemInstr, Option.some.injEq] at hExec <;> subst hExec <;>
        (simp only [setReg8_mem_eq, readMem8Checked_mem_eq] at hNe; exact absurd rfl hNe)
  | testMR sz _ _ | testMI sz _ _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at hExec <;> subst hExec <;>
        (simp only [readMem32Checked_mem_eq, readMem64Checked_mem_eq] at hNe; exact absurd rfl hNe)
  | test8MR _ _ | test8MI _ _ =>
      simp only [execMemInstr, Option.some.injEq] at hExec; subst hExec
      simp only [readMem8Checked_mem_eq] at hNe; exact absurd rfl hNe
  | cmovM sz cc _ _ =>
      cases sz <;> simp only [execMemInstr] at hExec <;> split at hExec
      all_goals first
        | (cases hExec; done)
        | (injection hExec with hst; subst hst;
           simp only [setReg32, setReg64_mem_eq, readMem32Checked_mem_eq, readMem64Checked_mem_eq] at hNe;
           exact absurd rfl hNe)
  | push _ =>
      simp only [execMemInstr] at hExec
      split at hExec
      · injection hExec with hst; subst hst; exact absurd rfl hNe
      · cases hExec
  | pop _ =>
      simp only [execMemInstr] at hExec
      split at hExec
      · injection hExec with hst; subst hst
        exact absurd (congrFun (setReg64_mem_eq _ _ _) a) hNe
      · cases hExec

/-- **Memory-Mutation Write-Trace Completeness (`stepX86MemLogged_mem_change_logged`)**:
Any single-step mutation of byte `a` (`s2.2.mem a ≠ s1.2.mem a`) under `stepX86MemLogged`
MUST be witnessed by an `IssuedAccess.write` entry in `acc` touching `a`. -/
theorem stepX86MemLogged_mem_change_logged
    {code : List UInt8} {s1 s2 : X86MemExecState} {acc : List IssuedAccess} {a : BitVec 64}
    (hStep : stepX86MemLogged code s1 s2 acc)
    (hNe : s2.2.mem a ≠ s1.2.mem a) :
    ∃ x ∈ acc, x.kind = .write ∧ accessTouchesAddr x a := by
  rcases hStep with ⟨prog, _, di, _, hBody⟩
  cases hins : di.instr with
  | ret => simp only [hins] at hBody
  | jmp _ =>
      simp only [hins] at hBody
      rw [hBody.2.1] at hNe; exact absurd rfl hNe
  | jcc _ _ =>
      simp only [hins] at hBody
      rcases hBody with ⟨_, _, _, hstEq, _⟩
      rw [hstEq] at hNe; exact absurd rfl hNe
  | _ =>
      simp only [hins] at hBody
      rw [hBody.2.2]
      exact execMemInstr_mem_change_logged hBody.1 hNe

/-! ### 9.3 Real x86_64 Binary 3-Tier Packet Processor (`VerifiedX86PktProcessor3Tier`) -/

/-- Canonical System V AMD64 initial state for an x86_64 packet processor `(rdi = bufPtr, rsi = pktLen)`
with read authorization strictly restricted to `[bufPtr, bufPtr + pktLen)`. -/
@[simp] def mkX86PktInit (bufPtr : BitVec 64) (pktLen : Nat) (m : Mem) : MemAbiInitState :=
  defaultMemAbiInit bufPtr (BitVec.ofNat 64 pktLen) 0#64 0#64 m
    [(bufPtr, BitVec.ofNat 64 pktLen)]

/-- **Real x86_64 Binary 3-Tier Verified Packet Processor (`VerifiedX86PktProcessor3Tier`)**:
Upgrades `VerifiedPktProcessor3Tier` so that execution and the Tier-3 `List IssuedAccess` trace
are derived directly from executing real x86_64 machine bytes `code : List UInt8` via
`execX86MemAbiLogged` — making self-reported `[]` traces impossible! -/
structure VerifiedX86PktProcessor3Tier where
  code       : List UInt8
  fuelOfLen  : Nat → Nat
  writableOf : BitVec 64 → Nat → List MemRange
  terminates :
    ∀ (bufPtr : BitVec 64) (pktLen : Nat) (m : Mem),
      bufPtr.toNat + pktLen ≤ 2 ^ 64 → pktLen < 2 ^ 62 →
      ∃ post acc,
        execX86MemAbiLogged code (writableOf bufPtr pktLen) (fuelOfLen pktLen)
          (mkX86PktInit bufPtr pktLen m) = some (post, acc)
  write_isolated :
    ∀ (bufPtr : BitVec 64) (pktLen : Nat) (m : Mem) (post : MemAbiPostState)
      (acc : List IssuedAccess),
      bufPtr.toNat + pktLen ≤ 2 ^ 64 → pktLen < 2 ^ 62 →
      execX86MemAbiLogged code (writableOf bufPtr pktLen) (fuelOfLen pktLen)
        (mkX86PktInit bufPtr pktLen m) = some (post, acc) →
      ∀ a : BitVec 64, ¬ byteInCpuBuf a bufPtr pktLen → post.mem a = m a
  read_independent :
    ∀ (bufPtr : BitVec 64) (pktLen : Nat) (m1 m2 : Mem)
      (post1 post2 : MemAbiPostState) (acc1 acc2 : List IssuedAccess),
      bufPtr.toNat + pktLen ≤ 2 ^ 64 → pktLen < 2 ^ 62 →
      (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen → m1 a = m2 a) →
      execX86MemAbiLogged code (writableOf bufPtr pktLen) (fuelOfLen pktLen)
        (mkX86PktInit bufPtr pktLen m1) = some (post1, acc1) →
      execX86MemAbiLogged code (writableOf bufPtr pktLen) (fuelOfLen pktLen)
        (mkX86PktInit bufPtr pktLen m2) = some (post2, acc2) →
      post1.rax = post2.rax ∧
      (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen → post1.mem a = post2.mem a) ∧
      acc1 = acc2
  accesses_in_cpu_buf :
    ∀ (bufPtr : BitVec 64) (pktLen : Nat) (m : Mem) (post : MemAbiPostState)
      (acc : List IssuedAccess),
      bufPtr.toNat + pktLen ≤ 2 ^ 64 → pktLen < 2 ^ 62 →
      execX86MemAbiLogged code (writableOf bufPtr pktLen) (fuelOfLen pktLen)
        (mkX86PktInit bufPtr pktLen m) = some (post, acc) →
      ∀ x ∈ acc, accessInsideCpuBuf x bufPtr pktLen

/-- Execute a `VerifiedX86PktProcessor3Tier` directly via `execX86MemAbiLogged`. -/
def VerifiedX86PktProcessor3Tier.run (p : VerifiedX86PktProcessor3Tier)
    (bufPtr : BitVec 64) (pktLen : Nat) (m : Mem) :
    BitVec 64 × Mem × List IssuedAccess :=
  if bufPtr.toNat + pktLen ≤ 2 ^ 64 ∧ pktLen < 2 ^ 62 then
    match execX86MemAbiLogged p.code (p.writableOf bufPtr pktLen) (p.fuelOfLen pktLen)
            (mkX86PktInit bufPtr pktLen m) with
    | some (post, acc) => (post.rax, post.mem, acc)
    | none => (0#64, m, [])
  else
    (0#64, m, [])

/-- Bridge from a real x86_64 machine-code `VerifiedX86PktProcessor3Tier` to
`VerifiedPktProcessor3Tier`. -/
def VerifiedX86PktProcessor3Tier.toVerifiedPktProcessor3Tier
    (p : VerifiedX86PktProcessor3Tier) : VerifiedPktProcessor3Tier where
  run := p.run
  write_isolated := by
    intro bufPtr pktLen m a hNotIn
    unfold VerifiedX86PktProcessor3Tier.run
    split
    · next hOk =>
        cases hExec : execX86MemAbiLogged p.code (p.writableOf bufPtr pktLen) (p.fuelOfLen pktLen)
            (mkX86PktInit bufPtr pktLen m) with
        | none => rfl
        | some res => exact p.write_isolated bufPtr pktLen m res.1 res.2 hOk.1 hOk.2 hExec a hNotIn
    · rfl
  read_independent := by
    intro bufPtr pktLen m1 m2 hAgree
    unfold VerifiedX86PktProcessor3Tier.run
    split
    · next hOk =>
        rcases p.terminates bufPtr pktLen m1 hOk.1 hOk.2 with ⟨post1, acc1, h1⟩
        rcases p.terminates bufPtr pktLen m2 hOk.1 hOk.2 with ⟨post2, acc2, h2⟩
        rw [h1, h2]
        exact p.read_independent bufPtr pktLen m1 m2 post1 post2 acc1 acc2 hOk.1 hOk.2 hAgree h1 h2
    · exact ⟨rfl, hAgree, rfl⟩
  accesses_in_cpu_buf := by
    intro bufPtr pktLen m acc hMem
    unfold VerifiedX86PktProcessor3Tier.run at hMem
    split at hMem
    · next hOk =>
        cases hExec : execX86MemAbiLogged p.code (p.writableOf bufPtr pktLen) (p.fuelOfLen pktLen)
            (mkX86PktInit bufPtr pktLen m) with
        | none => rw [hExec] at hMem; cases hMem
        | some res =>
            rw [hExec] at hMem
            exact p.accesses_in_cpu_buf bufPtr pktLen m res.1 res.2 hOk.1 hOk.2 hExec acc hMem
    · cases hMem

/-- **Full-Cycle Real-x86_64 3-Tier Device-Memory Isolation Theorem
(`virtio_rx_full_cycle_x86_3tier_device_mem_isolated`)**:
End-to-end composition of:
1. `virtio_rx_consume_validate` (119-byte x86_64 DMA consume + `lfence`),
2. **Real x86_64 binary `proc.code`** executed via `execX86MemAbiLogged` (producing an
   instruction-derived `procTrace : List IssuedAccess`, impossible to forge), and
3. `virtio_rx_recycle_avail` (84-byte x86_64 DMA recycle + `sfence`),
proving full ownership conservation, DMA ordering, Tier-1 write isolation, Tier-2
non-interference, and Tier-3 instruction-derived zero-device-access isolation! -/
theorem virtio_rx_full_cycle_x86_3tier_device_mem_isolated
    (initConsume : MemAbiInitState)
    (availBase shadowBase : BitVec 64)
    (devOracle : Nat → BitVec 64 → UInt8)
    (pollHyp : SingleCorePollModeHyp)
    (layout : VirtioRxRingLayout initConsume.rdi availBase initConsume.rsi shadowBase initConsume.rdx)
    (proc : VerifiedX86PktProcessor3Tier)
    (hpreC : virtioConsumePrecond initConsume pollHyp)
    (hWf0 : ownerTableWellFormed initConsume.mem0 initConsume.rsi)
    (hCapFits : ∀ j : Fin 256, initConsume.rcx.toInt ≤ ((layout.pktBufCap j).toNat : Int))
    (hnwA : noWrapB (availBase, AVAIL_RING_BYTES) = true)
    (hnwSh : noWrapB (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdAO : rangesDisjointB (availBase, AVAIL_RING_BYTES) (initConsume.rsi, OWNER_TABLE_BYTES) = true)
    (hdASh : rangesDisjointB (availBase, AVAIL_RING_BYTES) (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdOSh : rangesDisjointB (initConsume.rsi, OWNER_TABLE_BYTES) (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdARZ : rangesDisjointB (availBase, AVAIL_RING_BYTES) (initConsume.rsp0 - 128#64, 128#64) = true)
    (hdShRZ : rangesDisjointB (shadowBase, SHADOW_IDX_BYTES) (initConsume.rsp0 - 128#64, 128#64) = true)
    (hdAU : rangesDisjointB (availBase, AVAIL_RING_BYTES) (initConsume.rdi, USED_RING_BYTES) = true)
    (hdShU : rangesDisjointB (shadowBase, SHADOW_IDX_BYTES) (initConsume.rdi, USED_RING_BYTES) = true)
    (hNonEmpty : readU16 (devOracle 0) (initConsume.rdi + 2#64) ≠ readU16 initConsume.mem0 initConsume.rdx)
    (hIdLt : (readU32 (devOracle 1) (initConsume.rdi + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256)))).toNat < 256)
    (hDevOwned : initConsume.mem0 (initConsume.rsi + BitVec.zeroExtend 64 (readU32 (devOracle 1) (initConsume.rdi + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256))))) = 1)
    (hLenOk : (BitVec.zeroExtend 64 (readU32 (devOracle 2) (initConsume.rdi + BitVec.ofNat 64 (8 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256))))).toInt ≤ initConsume.rcx.toInt) :
    let usedBase := initConsume.rdi
    let ownerBase := initConsume.rsi
    let stateOutBase := initConsume.rdx
    let elemId := readU32 (devOracle 1) (usedBase + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 stateOutBase).toNat % 256)))
    let d : Fin 256 := ⟨elemId.toNat, hIdLt⟩
    let cfgC : DmaConfig :=
      { usedRingBase := some usedBase, availRingBase := none,
        mmioNotifyAddr := none, devOracle := devOracle }
    let cfgR : DmaConfig :=
      { usedRingBase := none, availRingBase := some availBase,
        mmioNotifyAddr := none, devOracle := devOracle }
    let writableC : List MemRange := [(ownerBase, OWNER_TABLE_BYTES), (stateOutBase, STATE_OUT_BYTES)]
    let writableR : List MemRange :=
      [(availBase, AVAIL_RING_BYTES), (ownerBase, OWNER_TABLE_BYTES), (shadowBase, SHADOW_IDX_BYTES)]
    ∃ (postC postR : DmaPostState) (postP : MemAbiPostState) (procTrace : List IssuedAccess),
      execVirtioDmaAbi cfgC virtioRxConsumeValidateBytes writableC 32 initConsume = some postC ∧
      postC.abi.rax = 1#64 ∧
      let pktLen := readU64 postC.abi.mem (stateOutBase + 16#64)
      let bufPtr := layout.pktBufBase d
      execX86MemAbiLogged proc.code (proc.writableOf bufPtr pktLen.toNat)
        (proc.fuelOfLen pktLen.toNat) (mkX86PktInit bufPtr pktLen.toNat postC.abi.mem) =
        some (postP, procTrace) ∧
      let initRecycle : MemAbiInitState :=
        { initConsume with
          rdi := availBase, rsi := ownerBase, rdx := shadowBase,
          rcx := readU64 postC.abi.mem (stateOutBase + 8#64),
          mem0 := postP.mem }
      execVirtioDmaAbi cfgR virtioRxRecycleAvailBytes writableR 24 initRecycle = some postR ∧
      postR.abi.rax = 1#64 ∧
      let owner0 := ownerTableOf initConsume.mem0 ownerBase
      let owner1 := ownerTableOf postP.mem ownerBase
      let owner2 := ownerTableOf postR.abi.mem ownerBase
      -- Ownership conservation & DMA ordering
      cpuOwnedCount owner0 + deviceOwnedCount owner0 = 256 ∧
      cpuOwnedCount owner1 + deviceOwnedCount owner1 = 256 ∧
      cpuOwnedCount owner2 + deviceOwnedCount owner2 = 256 ∧
      owner0 d = .device ∧ owner1 d = .cpu ∧ owner2 d = .device ∧ owner2 = owner0 ∧
      zeroDoubleFetch postC.trace ∧
      dmaAcquireOrdered postC.trace ∧
      dmaReleaseBarrierOrdered postR.trace ∧
      -- Tier 1: write isolation
      (∀ a : BitVec 64, ¬ byteInCpuBuf a bufPtr pktLen.toNat → postP.mem a = postC.abi.mem a) ∧
      -- Tier 3: instruction-derived access trace strictly inside [bufPtr, bufPtr + pktLen)
      -- with ZERO reads or writes to any device-owned buffer, used/avail ring, owner_table, shadow, or state_out
      (∀ acc ∈ procTrace, accessInsideCpuBuf acc bufPtr pktLen.toNat) ∧
      (∀ j : Fin 256, owner1 j = .device → ∀ a : BitVec 64,
        inRange a (layout.pktBufBase j, layout.pktBufCap j) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (usedBase, USED_RING_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (availBase, AVAIL_RING_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (ownerBase, OWNER_TABLE_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (shadowBase, SHADOW_IDX_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (stateOutBase, STATE_OUT_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) := by
  intro usedBase ownerBase stateOutBase elemId d cfgC cfgR writableC writableR
  let proc3 : VerifiedPktProcessor3Tier := proc.toVerifiedPktProcessor3Tier
  rcases virtio_rx_full_cycle_3tier_device_mem_isolated initConsume availBase shadowBase devOracle
      pollHyp layout proc3 hpreC hWf0 hCapFits hnwA hnwSh hdAO hdASh hdOSh hdARZ hdShRZ hdAU hdShU
      hNonEmpty hIdLt hDevOwned hLenOk with
    ⟨postC, postR, hExecC, hRaxC, hExecR, hRaxR, hPktLenLe,
     hCons0, hCons1, hCons2, hOwn0d, hOwn1d, hOwn2d, hOwn2Eq,
     _, _, _, _, _, _,
     hZdfC, hAcqC, hOrdR,
     hT1, _, _, _, _, _,
     hT3All, hT3Dev, hT3Used, hT3Avail, hT3Owner, hT3Shadow, hT3StateOut⟩
  -- Derive `pktLen.toNat < 2^62` from `pktLen = zeroExtend 64 (elemLen : BitVec 32)`
  rcases virtio_rx_consume_validate_sound initConsume devOracle pollHyp hpreC with
    ⟨postC2, hExecC2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hC5⟩
  have hPostC2Eq : postC2 = postC := Option.some.inj (hExecC2.symm.trans hExecC)
  rw [hPostC2Eq] at hC5
  rcases hC5 hNonEmpty hIdLt hDevOwned hLenOk with ⟨_, _, _, _, _, _, _, _, hOutLenC, _, _⟩
  let pktLen := readU64 postC.abi.mem (stateOutBase + 16#64)
  let bufPtr := layout.pktBufBase d
  have hPktLenLt62 : pktLen.toNat < 2 ^ 62 := by
    have hEq : pktLen = BitVec.zeroExtend 64 (readU32 (devOracle 2)
        (initConsume.rdi + BitVec.ofNat 64 (8 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256)))) :=
      hOutLenC
    rw [hEq, BitVec.toNat_setWidth]
    have hlt32 := (readU32 (devOracle 2)
      (initConsume.rdi + BitVec.ofNat 64 (8 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256)))).isLt
    have hmod : (readU32 (devOracle 2)
      (initConsume.rdi + BitVec.ofNat 64 (8 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256)))).toNat % 2 ^ 64 =
      (readU32 (devOracle 2)
      (initConsume.rdi + BitVec.ofNat 64 (8 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256)))).toNat :=
      Nat.mod_eq_of_lt (by omega)
    omega
  have hBufNoWrap : bufPtr.toNat + pktLen.toNat ≤ 2 ^ 64 := by
    have hCapNw := noWrapB_toNat_le (layout.pktBufBase d) (layout.pktBufCap d) (layout.pktBufNoWrap d)
    have hLe : pktLen.toNat ≤ (layout.pktBufCap d).toNat := hPktLenLe
    dsimp only [bufPtr]
    omega
  rcases proc.terminates bufPtr pktLen.toNat postC.abi.mem hBufNoWrap hPktLenLt62 with
    ⟨postP, procTrace, hExecP⟩
  have hRunEq : proc3.run bufPtr pktLen.toNat postC.abi.mem = (postP.rax, postP.mem, procTrace) := by
    simp only [proc3, VerifiedX86PktProcessor3Tier.toVerifiedPktProcessor3Tier,
      VerifiedX86PktProcessor3Tier.run, hBufNoWrap, hPktLenLt62, and_self, ↓reduceIte, hExecP]
  rw [hRunEq] at hExecR hCons1 hOwn1d hT1 hT3All hT3Dev hT3Used hT3Avail hT3Owner hT3Shadow hT3StateOut
  exact ⟨postC, postR, postP, procTrace,
    hExecC, hRaxC, hExecP, hExecR, hRaxR,
    hCons0, hCons1, hCons2, hOwn0d, hOwn1d, hOwn2d, hOwn2Eq,
    hZdfC, hAcqC, hOrdR,
    hT1, hT3All, hT3Dev, hT3Used, hT3Avail, hT3Owner, hT3Shadow, hT3StateOut⟩

/-! ### 9.4 Concrete Real x86_64 Instantiation: Verbatim 47-Byte `fnv1a_hash_u8` Binary -/

/-- Exact 47-byte standalone PIC x86_64 machine code of `fnv1a_hash_u8` (verbatim identical to
`X86_64Fnv1aSem.fnv1aHashU8Bytes`):
```
0x00: 48 b8 25 23 22 84 e4 9c f2 cb  movabsq $0xcbf29ce484222325, %rax
0x0a: 48 85 f6                       testq   %rsi, %rsi
0x0d: 7e 1f                          jle     0x2e
0x0f: 49 b8 b3 01 00 00 00 01 00 00  movabsq $0x00000100000001b3, %r8
0x19: 31 c9                          xorl    %ecx, %ecx
0x1b: 0f b6 14 0f                    movzbl  (%rdi,%rcx), %edx
0x1f: 48 31 d0                       xorq    %rdx, %rax
0x22: 49 0f af c0                    imulq   %r8, %rax
0x26: 48 ff c1                       incq    %rcx
0x29: 48 39 f1                       cmpq    %rsi, %rcx
0x2c: 72 ed                          jb      0x1b
0x2e: c3                             retq
``` -/
def fnv1aHashU8Bytes47 : List UInt8 :=
  [0x48, 0xB8, 0x25, 0x23, 0x22, 0x84, 0xE4, 0x9C, 0xF2, 0xCB,
   0x48, 0x85, 0xF6,
   0x7E, 0x1F,
   0x49, 0xB8, 0xB3, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
   0x31, 0xC9,
   0x0F, 0xB6, 0x14, 0x0F,
   0x48, 0x31, 0xD0,
   0x49, 0x0F, 0xAF, 0xC0,
   0x48, 0xFF, 0xC1,
   0x48, 0x39, 0xF1,
   0x72, 0xED,
   0xC3]

/-- Exact 12-instruction `X86_64MemSem.DecodedMemInstr` list decoded from `fnv1aHashU8Bytes47`. -/
def fnv1aDecodedMemProg : List DecodedMemInstr := [
  ⟨0x00, 0x0A, .movImm .w64 .rax 0xcbf29ce484222325#64⟩,
  ⟨0x0A, 0x0D, .testRR .w64 .rsi .rsi⟩,
  ⟨0x0D, 0x0F, .jcc .le 0x2E⟩,
  ⟨0x0F, 0x19, .movImm .w64 .r8 0x00000100000001b3#64⟩,
  ⟨0x19, 0x1B, .aluRR .w32 .xor .rcx .rcx⟩,
  ⟨0x1B, 0x1F, .loadZx8 .rdx { base := some .rdi, index := some (.rcx, 0), disp := none }⟩,
  ⟨0x1F, 0x22, .aluRR .w64 .xor .rax .rdx⟩,
  ⟨0x22, 0x26, .imul2 .w64 .rax .r8⟩,
  ⟨0x26, 0x29, .inc .w64 .rcx⟩,
  ⟨0x29, 0x2C, .aluRR .w64 .cmp .rcx .rsi⟩,
  ⟨0x2C, 0x2E, .jcc .b 0x1B⟩,
  ⟨0x2E, 0x2F, .ret⟩
]

/-! Factored per-instruction decode lemmas for `fnv1aHashU8Bytes47` (low stack depth for `nanoda_bin`). -/

private def fnv47Tail0A : List UInt8 :=
  [0x48, 0x85, 0xF6, 0x7E, 0x1F,
   0x49, 0xB8, 0xB3, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
   0x31, 0xC9, 0x0F, 0xB6, 0x14, 0x0F, 0x48, 0x31, 0xD0,
   0x49, 0x0F, 0xAF, 0xC0, 0x48, 0xFF, 0xC1, 0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]
private def fnv47Tail0D : List UInt8 :=
  [0x7E, 0x1F, 0x49, 0xB8, 0xB3, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
   0x31, 0xC9, 0x0F, 0xB6, 0x14, 0x0F, 0x48, 0x31, 0xD0,
   0x49, 0x0F, 0xAF, 0xC0, 0x48, 0xFF, 0xC1, 0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]
private def fnv47Tail0F : List UInt8 :=
  [0x49, 0xB8, 0xB3, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
   0x31, 0xC9, 0x0F, 0xB6, 0x14, 0x0F, 0x48, 0x31, 0xD0,
   0x49, 0x0F, 0xAF, 0xC0, 0x48, 0xFF, 0xC1, 0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]
private def fnv47Tail19 : List UInt8 :=
  [0x31, 0xC9, 0x0F, 0xB6, 0x14, 0x0F, 0x48, 0x31, 0xD0,
   0x49, 0x0F, 0xAF, 0xC0, 0x48, 0xFF, 0xC1, 0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]
private def fnv47Tail1B : List UInt8 :=
  [0x0F, 0xB6, 0x14, 0x0F, 0x48, 0x31, 0xD0,
   0x49, 0x0F, 0xAF, 0xC0, 0x48, 0xFF, 0xC1, 0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]
private def fnv47Tail1F : List UInt8 :=
  [0x48, 0x31, 0xD0, 0x49, 0x0F, 0xAF, 0xC0, 0x48, 0xFF, 0xC1, 0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]
private def fnv47Tail22 : List UInt8 :=
  [0x49, 0x0F, 0xAF, 0xC0, 0x48, 0xFF, 0xC1, 0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]
private def fnv47Tail26 : List UInt8 :=
  [0x48, 0xFF, 0xC1, 0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]
private def fnv47Tail29 : List UInt8 := [0x48, 0x39, 0xF1, 0x72, 0xED, 0xC3]
private def fnv47Tail2C : List UInt8 := [0x72, 0xED, 0xC3]
private def fnv47Tail2E : List UInt8 := [0xC3]

set_option maxRecDepth 2000 in
private theorem decodeOne_movabs_rax (pc totalLen : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8)
    (rest : List UInt8) :
    decodeOne pc totalLen (0x48 :: 0xB8 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) =
      some ({ offset := pc, nextPc := pc + 10,
              instr := .movImm .w64 .rax (BitVec.ofNat 64
                ((b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) +
                 (b4.toNat + b5.toNat * 256 + b6.toNat * 65536 + b7.toNat * 16777216) * 4294967296)) },
            rest) := rfl

set_option maxRecDepth 2000 in
private theorem decodeOne_movabs_r8 (pc totalLen : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8)
    (rest : List UInt8) :
    decodeOne pc totalLen (0x49 :: 0xB8 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) =
      some ({ offset := pc, nextPc := pc + 10,
              instr := .movImm .w64 .r8 (BitVec.ofNat 64
                ((b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) +
                 (b4.toNat + b5.toNat * 256 + b6.toNat * 65536 + b7.toNat * 16777216) * 4294967296)) },
            rest) := rfl

private theorem dec_fnv47_00 :
    decodeOne 0x00 47 fnv1aHashU8Bytes47 =
      some (⟨0x00, 0x0A, .movImm .w64 .rax 0xcbf29ce484222325#64⟩, fnv47Tail0A) :=
  decodeOne_movabs_rax 0x00 47 0x25 0x23 0x22 0x84 0xE4 0x9C 0xF2 0xCB fnv47Tail0A
private theorem dec_fnv47_0A :
    decodeOne 0x0A 47 fnv47Tail0A =
      some (⟨0x0A, 0x0D, .testRR .w64 .rsi .rsi⟩, fnv47Tail0D) := rfl
private theorem dec_fnv47_0D :
    decodeOne 0x0D 47 fnv47Tail0D =
      some (⟨0x0D, 0x0F, .jcc .le 0x2E⟩, fnv47Tail0F) := rfl
private theorem dec_fnv47_0F :
    decodeOne 0x0F 47 fnv47Tail0F =
      some (⟨0x0F, 0x19, .movImm .w64 .r8 0x00000100000001b3#64⟩, fnv47Tail19) :=
  decodeOne_movabs_r8 0x0F 47 0xB3 0x01 0x00 0x00 0x00 0x01 0x00 0x00 fnv47Tail19
private theorem dec_fnv47_19 :
    decodeOne 0x19 47 fnv47Tail19 =
      some (⟨0x19, 0x1B, .aluRR .w32 .xor .rcx .rcx⟩, fnv47Tail1B) := rfl
private theorem dec_fnv47_1B :
    decodeOne 0x1B 47 fnv47Tail1B =
      some (⟨0x1B, 0x1F, .loadZx8 .rdx { base := some .rdi, index := some (.rcx, 0), disp := none }⟩,
        fnv47Tail1F) := rfl
private theorem dec_fnv47_1F :
    decodeOne 0x1F 47 fnv47Tail1F =
      some (⟨0x1F, 0x22, .aluRR .w64 .xor .rax .rdx⟩, fnv47Tail22) := rfl
private theorem dec_fnv47_22 :
    decodeOne 0x22 47 fnv47Tail22 =
      some (⟨0x22, 0x26, .imul2 .w64 .rax .r8⟩, fnv47Tail26) := rfl
private theorem dec_fnv47_26 :
    decodeOne 0x26 47 fnv47Tail26 =
      some (⟨0x26, 0x29, .inc .w64 .rcx⟩, fnv47Tail29) := rfl
private theorem dec_fnv47_29 :
    decodeOne 0x29 47 fnv47Tail29 =
      some (⟨0x29, 0x2C, .aluRR .w64 .cmp .rcx .rsi⟩, fnv47Tail2C) := rfl
private theorem dec_fnv47_2C :
    decodeOne 0x2C 47 fnv47Tail2C =
      some (⟨0x2C, 0x2E, .jcc .b 0x1B⟩, fnv47Tail2E) := rfl
private theorem dec_fnv47_2E :
    decodeOne 0x2E 47 fnv47Tail2E =
      some (⟨0x2E, 0x2F, .ret⟩, []) := rfl

private theorem decodeLoop_cons_step {f pc totalLen : Nat} {b : UInt8} {bs rest : List UInt8}
    {di : DecodedMemInstr} {tail : List DecodedMemInstr}
    (h1 : decodeOne pc totalLen (b :: bs) = some (di, rest))
    (h2 : decodeLoop f di.nextPc totalLen rest = some tail) :
    decodeLoop (f + 1) pc totalLen (b :: bs) = some (di :: tail) := by
  simp only [decodeLoop, h1, h2]

theorem decodeProgram_fnv1aHashU8Bytes47 :
    decodeProgram fnv1aHashU8Bytes47 = some fnv1aDecodedMemProg := by
  unfold decodeProgram fnv1aDecodedMemProg
  refine decodeLoop_cons_step dec_fnv47_00 ?_
  refine decodeLoop_cons_step dec_fnv47_0A ?_
  refine decodeLoop_cons_step dec_fnv47_0D ?_
  refine decodeLoop_cons_step dec_fnv47_0F ?_
  refine decodeLoop_cons_step dec_fnv47_19 ?_
  refine decodeLoop_cons_step dec_fnv47_1B ?_
  refine decodeLoop_cons_step dec_fnv47_1F ?_
  refine decodeLoop_cons_step dec_fnv47_22 ?_
  refine decodeLoop_cons_step dec_fnv47_26 ?_
  refine decodeLoop_cons_step dec_fnv47_29 ?_
  refine decodeLoop_cons_step dec_fnv47_2C ?_
  refine decodeLoop_cons_step dec_fnv47_2E rfl

/-- Structural-recursion helper for `fnv1aFoldFrom` (`prime` parametric so kernel `isDefEq` never
unrolls `Nat.mul` on the 64-bit FNV prime `1099511628211`). -/
def fnv1aFoldAux (prime : BitVec 64) (m : Mem) (bufPtr : BitVec 64) (rem : Nat) :
    Nat → BitVec 64 → BitVec 64 :=
  Nat.rec (fun _ h => h)
    (fun _ ih idx h =>
      ih (idx + 1) ((h ^^^ BitVec.zeroExtend 64 (m (bufPtr + BitVec.ofNat 64 idx)).toBitVec) * prime))
    rem

/-- Functional 64-bit FNV-1a forward fold starting at offset `idx` for `rem` remaining bytes. -/
def fnv1aFoldFrom (m : Mem) (bufPtr : BitVec 64) (idx rem : Nat) (h : BitVec 64) : BitVec 64 :=
  fnv1aFoldAux 0x00000100000001b3#64 m bufPtr rem idx h

/-- Structural-recursion helper for `fnv1aExpectedTraceFrom` (`rem` first so Lean compiles to `Nat.rec`). -/
def fnv1aExpectedTraceAux (bufPtr : BitVec 64) : Nat → Nat → List IssuedAccess
  | 0, _ => []
  | rem + 1, idx =>
      IssuedAccess.read (bufPtr + BitVec.ofNat 64 idx) 1 ::
        fnv1aExpectedTraceAux bufPtr rem (idx + 1)

/-- Exact expected instruction-derived trace for `fnv1a_hash_u8` from offset `idx` for `rem` bytes. -/
def fnv1aExpectedTraceFrom (bufPtr : BitVec 64) (idx rem : Nat) : List IssuedAccess :=
  fnv1aExpectedTraceAux bufPtr rem idx

private theorem inRangeSpanB_byte_at_idx {bufPtr : BitVec 64} {idx pktLen : Nat}
    (hIdx : idx < pktLen) (hLen : pktLen < 2 ^ 62) :
    inRangeSpanB (bufPtr + BitVec.ofNat 64 idx) 1 (bufPtr, BitVec.ofNat 64 pktLen) = true := by
  simp only [inRangeSpanB, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have hLenNat : (BitVec.ofNat 64 pktLen).toNat = pktLen := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hIdxNat : (BitVec.ofNat 64 idx).toNat = idx := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hle1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 pktLen := by
    show (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 pktLen).toNat; omega
  have hsub : (BitVec.ofNat 64 pktLen - 1#64).toNat = pktLen - 1 := by
    rw [BitVec.toNat_sub_of_le hle1, hLenNat, h1]
  have hre : (bufPtr + BitVec.ofNat 64 idx) - bufPtr = BitVec.ofNat 64 idx := by bv_omega
  rw [hre, hsub, hIdxNat, hLenNat, h1]
  omega

private theorem fnv47_cmp_ult {idx pktLen : Nat} (hLt : idx < pktLen) (hLen : pktLen < 2 ^ 62) :
    BitVec.ult (BitVec.ofNat 64 idx) (BitVec.ofNat 64 pktLen) = true := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact hLt

private theorem fnv47_cmp_not_ult_eq (pktLen : Nat) :
    BitVec.ult (BitVec.ofNat 64 pktLen) (BitVec.ofNat 64 pktLen) = false := by
  simp [BitVec.ult]

private theorem fnv47_test_pos_not_le {pktLen : Nat} (hPos : 0 < pktLen) (hLen : pktLen < 2 ^ 62) :
    evalCond .le (logicFlags (BitVec.ofNat 64 pktLen &&& BitVec.ofNat 64 pktLen)) = some false := by
  rw [BitVec.and_self]
  have hNz : (BitVec.ofNat 64 pktLen == 0#64) = false := by
    apply beq_false_of_ne
    intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at ht
    rw [Nat.mod_eq_of_lt (by omega)] at ht
    change pktLen = 0 at ht
    omega
  have hMsb : (BitVec.ofNat 64 pktLen).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp [evalCond, logicFlags, hNz, hMsb]

/-! O(1) single-step reduction lemmas for `execMemLoopLogged` (fast elaboration & 8 MiB `nanoda_bin`). -/

private theorem stepLog_movImm64 {fuel pc nextPc : Nat} {prog : List DecodedMemInstr}
    {retAddr : BitVec 64} {st : MemState} {dst : Reg} {imm : BitVec 64}
    (hf : findInstr prog pc = some ⟨pc, nextPc, .movImm .w64 dst imm⟩) :
    execMemLoopLogged (fuel + 1) prog pc retAddr st =
      execMemLoopLogged fuel prog nextPc retAddr (setReg64 st dst imm) := by
  simp only [execMemLoopLogged, hf, execMemInstr, instrIssuedAccesses, List.nil_append]
  cases execMemLoopLogged fuel prog nextPc retAddr (setReg64 st dst imm) <;> rfl

private theorem stepLog_testRR64 {fuel pc nextPc : Nat} {prog : List DecodedMemInstr}
    {retAddr : BitVec 64} {st : MemState} {lhs rhs : Reg}
    (hf : findInstr prog pc = some ⟨pc, nextPc, .testRR .w64 lhs rhs⟩) :
    execMemLoopLogged (fuel + 1) prog pc retAddr st =
      execMemLoopLogged fuel prog nextPc retAddr
        { st with flags := logicFlags (getReg64 st lhs &&& getReg64 st rhs) } := by
  simp only [execMemLoopLogged, hf, execMemInstr, instrIssuedAccesses, List.nil_append]
  cases execMemLoopLogged fuel prog nextPc retAddr _ <;> rfl

private theorem stepLog_xor32_self {fuel pc nextPc : Nat} {prog : List DecodedMemInstr}
    {retAddr : BitVec 64} {st : MemState} {r : Reg}
    (hf : findInstr prog pc = some ⟨pc, nextPc, .aluRR .w32 .xor r r⟩) :
    execMemLoopLogged (fuel + 1) prog pc retAddr st =
      execMemLoopLogged fuel prog nextPc retAddr
        { setReg64 st r 0#64 with
          flags := { zf := some true, sf := some false, of := some false, cf := some false } } := by
  have hSelf : regEqb r r = true := by cases r <;> rfl
  simp only [execMemLoopLogged, hf, execMemInstr, hSelf, instrIssuedAccesses, List.nil_append]
  cases execMemLoopLogged fuel prog nextPc retAddr _ <;> rfl

private theorem stepLog_xor64_ne {fuel pc nextPc : Nat} {prog : List DecodedMemInstr}
    {retAddr : BitVec 64} {st : MemState} {dst src : Reg}
    (hf : findInstr prog pc = some ⟨pc, nextPc, .aluRR .w64 .xor dst src⟩)
    (hne : regEqb dst src = false) :
    execMemLoopLogged (fuel + 1) prog pc retAddr st =
      execMemLoopLogged fuel prog nextPc retAddr
        { setReg64 st dst (getReg64 st dst ^^^ getReg64 st src) with
          flags := logicFlags (getReg64 st dst ^^^ getReg64 st src) } := by
  simp only [execMemLoopLogged, hf, execMemInstr, hne, aluEval, instrIssuedAccesses, List.nil_append]
  cases execMemLoopLogged fuel prog nextPc retAddr _ <;> rfl

private theorem stepLog_imul2_64 {fuel pc nextPc : Nat} {prog : List DecodedMemInstr}
    {retAddr : BitVec 64} {st : MemState} {dst src : Reg}
    (hf : findInstr prog pc = some ⟨pc, nextPc, .imul2 .w64 dst src⟩) :
    let a := getReg64 st dst; let b := getReg64 st src; let r := a * b
    let ov := BitVec.signExtend 128 a * BitVec.signExtend 128 b != BitVec.signExtend 128 r
    execMemLoopLogged (fuel + 1) prog pc retAddr st =
      execMemLoopLogged fuel prog nextPc retAddr
        { setReg64 st dst r with flags := { zf := none, sf := none, of := some ov, cf := some ov } } := by
  simp only [execMemLoopLogged, hf, execMemInstr, instrIssuedAccesses, List.nil_append]
  cases execMemLoopLogged fuel prog nextPc retAddr _ <;> rfl

private theorem stepLog_inc64 {fuel pc nextPc : Nat} {prog : List DecodedMemInstr}
    {retAddr : BitVec 64} {st : MemState} {dst : Reg}
    (hf : findInstr prog pc = some ⟨pc, nextPc, .inc .w64 dst⟩) :
    let a := getReg64 st dst
    execMemLoopLogged (fuel + 1) prog pc retAddr st =
      execMemLoopLogged fuel prog nextPc retAddr
        { setReg64 st dst (a + 1#64) with flags := { addFlags a 1#64 with cf := st.flags.cf } } := by
  simp only [execMemLoopLogged, hf, execMemInstr, instrIssuedAccesses, List.nil_append]
  cases execMemLoopLogged fuel prog nextPc retAddr _ <;> rfl

private theorem stepLog_cmp64 {fuel pc nextPc : Nat} {prog : List DecodedMemInstr}
    {retAddr : BitVec 64} {st : MemState} {lhs rhs : Reg}
    (hf : findInstr prog pc = some ⟨pc, nextPc, .aluRR .w64 .cmp lhs rhs⟩) :
    execMemLoopLogged (fuel + 1) prog pc retAddr st =
      execMemLoopLogged fuel prog nextPc retAddr
        { st with flags := subFlags (getReg64 st lhs) (getReg64 st rhs) } := by
  simp only [execMemLoopLogged, hf, execMemInstr, aluEval, instrIssuedAccesses, List.nil_append]
  cases execMemLoopLogged fuel prog nextPc retAddr _ <;> rfl

private theorem stepLog_loadZx8 {fuel pc nextPc : Nat} {prog : List DecodedMemInstr}
    {retAddr : BitVec 64} {st : MemState} {dst : Reg} {ea : MemAddr}
    (hf : findInstr prog pc = some ⟨pc, nextPc, .loadZx8 dst ea⟩) :
    let addr := evalMemAddr st ea
    let p := readMem8Checked st addr
    execMemLoopLogged (fuel + 1) prog pc retAddr st =
      match execMemLoopLogged fuel prog nextPc retAddr (setReg64 p.2 dst (BitVec.zeroExtend 64 p.1)) with
      | none => none
      | some (post, restAcc) => some (post, IssuedAccess.read addr 1 :: restAcc) := by
  simp only [execMemLoopLogged, hf, execMemInstr, instrIssuedAccesses, List.cons_append, List.nil_append]

private theorem stepLog_jcc {fuel pc nextPc tgt : Nat} {prog : List DecodedMemInstr}
    {retAddr : BitVec 64} {st : MemState} {cc : CondCode} {b : Bool}
    (hf : findInstr prog pc = some ⟨pc, nextPc, .jcc cc tgt⟩)
    (hc : evalCond cc st.flags = some b) :
    execMemLoopLogged (fuel + 1) prog pc retAddr st =
      execMemLoopLogged fuel prog (if b then tgt else nextPc) retAddr st := by
  cases b <;> simp only [execMemLoopLogged, hf, hc, Bool.cond_true, Bool.cond_false, ↓reduceIte,
    Bool.false_eq_true]

private theorem stepLog_ret_ok {fuel pc nextPc : Nat} {prog : List DecodedMemInstr}
    {retAddr : BitVec 64} {st : MemState}
    (hf : findInstr prog pc = some ⟨pc, nextPc, .ret⟩)
    (hr : st.rspDirty = false) (hs : st.stack = []) (ha : st.stackAlloc = 0) (hfl : st.fault = false) :
    execMemLoopLogged (fuel + 1) prog pc retAddr st =
      some ({
        rax := st.rax, rbx := st.rbx, rbp := st.rbp,
        r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
        rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem
      }, []) := by
  simp only [execMemLoopLogged, hf, hr, hs, ha, hfl, Bool.cond_false]

private theorem fnv47_find_00 : findInstr fnv1aDecodedMemProg 0x00 = some ⟨0x00, 0x0A, .movImm .w64 .rax 0xcbf29ce484222325#64⟩ := rfl
private theorem fnv47_find_0A : findInstr fnv1aDecodedMemProg 0x0A = some ⟨0x0A, 0x0D, .testRR .w64 .rsi .rsi⟩ := rfl
private theorem fnv47_find_0D : findInstr fnv1aDecodedMemProg 0x0D = some ⟨0x0D, 0x0F, .jcc .le 0x2E⟩ := rfl
private theorem fnv47_find_0F : findInstr fnv1aDecodedMemProg 0x0F = some ⟨0x0F, 0x19, .movImm .w64 .r8 0x00000100000001b3#64⟩ := rfl
private theorem fnv47_find_19 : findInstr fnv1aDecodedMemProg 0x19 = some ⟨0x19, 0x1B, .aluRR .w32 .xor .rcx .rcx⟩ := rfl
private theorem fnv47_find_1B : findInstr fnv1aDecodedMemProg 0x1B = some ⟨0x1B, 0x1F, .loadZx8 .rdx { base := some .rdi, index := some (.rcx, 0), disp := none }⟩ := rfl
private theorem fnv47_find_1F : findInstr fnv1aDecodedMemProg 0x1F = some ⟨0x1F, 0x22, .aluRR .w64 .xor .rax .rdx⟩ := rfl
private theorem fnv47_find_22 : findInstr fnv1aDecodedMemProg 0x22 = some ⟨0x22, 0x26, .imul2 .w64 .rax .r8⟩ := rfl
private theorem fnv47_find_26 : findInstr fnv1aDecodedMemProg 0x26 = some ⟨0x26, 0x29, .inc .w64 .rcx⟩ := rfl
private theorem fnv47_find_29 : findInstr fnv1aDecodedMemProg 0x29 = some ⟨0x29, 0x2C, .aluRR .w64 .cmp .rcx .rsi⟩ := rfl
private theorem fnv47_find_2C : findInstr fnv1aDecodedMemProg 0x2C = some ⟨0x2C, 0x2E, .jcc .b 0x1B⟩ := rfl
private theorem fnv47_find_2E : findInstr fnv1aDecodedMemProg 0x2E = some ⟨0x2E, 0x2F, .ret⟩ := rfl

private theorem fnv47_alu_4steps {fuel : Nat} {retAddr : BitVec 64} (st : MemState) :
    execMemLoopLogged (fuel + 4) fnv1aDecodedMemProg 0x1F retAddr st =
      execMemLoopLogged fuel fnv1aDecodedMemProg 0x2C retAddr
        { st with
          rax := (st.rax ^^^ st.rdx) * st.r8,
          rcx := st.rcx + 1#64,
          flags := subFlags (st.rcx + 1#64) st.rsi } := by
  rw [stepLog_xor64_ne fnv47_find_1F rfl]
  rw [stepLog_imul2_64 fnv47_find_22]
  rw [stepLog_inc64 fnv47_find_26]
  rw [stepLog_cmp64 fnv47_find_29]
  rfl

private theorem readMem8Checked_ok (st : MemState) (addr : BitVec 64)
    (ha : st.stackAlloc = 0) (hf : st.fault = false) (hcan : canReadCaller st addr 1 = true) :
    readMem8Checked st addr = (readU8Bv st.mem addr, st) := by
  cases st
  dsimp only at ha hf
  subst ha
  subst hf
  simp only [readMem8Checked, hcan, Bool.not_true, Bool.or_false]

private theorem fnv47_body_one_iter {fuel : Nat} {retAddr : BitVec 64}
    (bufPtr : BitVec 64) (pktLen idx : Nat) (h : BitVec 64) (m : Mem) (st : MemState)
    (hIdxLt : idx < pktLen) (hLen : pktLen < 2 ^ 62)
    (hrdi : st.rdi = bufPtr) (hrsi : st.rsi = BitVec.ofNat 64 pktLen)
    (hrcx : st.rcx = BitVec.ofNat 64 idx) (hrax : st.rax = h)
    (hr8 : st.r8 = 0x00000100000001b3#64) (hmem : st.mem = m)
    (hread : st.readable = [(bufPtr, BitVec.ofNat 64 pktLen)])
    (hwrit : st.writable = []) (hstackAlloc : st.stackAlloc = 0)
    (hfault : st.fault = false) :
    execMemLoopLogged (fuel + 5) fnv1aDecodedMemProg 0x1B retAddr st =
      (match execMemLoopLogged fuel fnv1aDecodedMemProg 0x2C retAddr
          { st with
            rax := (h ^^^ BitVec.zeroExtend 64 (m (bufPtr + BitVec.ofNat 64 idx)).toBitVec) *
              0x00000100000001b3#64,
            rcx := BitVec.ofNat 64 (idx + 1),
            rdx := BitVec.zeroExtend 64 (m (bufPtr + BitVec.ofNat 64 idx)).toBitVec,
            rsi := BitVec.ofNat 64 pktLen,
            r8 := 0x00000100000001b3#64,
            flags := subFlags (BitVec.ofNat 64 (idx + 1)) (BitVec.ofNat 64 pktLen) } with
       | none => none
       | some (post, restAcc) =>
           some (post, IssuedAccess.read (bufPtr + BitVec.ofNat 64 idx) 1 :: restAcc)) := by
  have hInSp : inRangeSpanB (bufPtr + BitVec.ofNat 64 idx) 1 (bufPtr, BitVec.ofNat 64 pktLen) = true :=
    inRangeSpanB_byte_at_idx hIdxLt hLen
  have hIncEq : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
    rw [← BitVec.ofNat_add]
  have hFuel : fuel + 5 = (fuel + 4) + 1 := by omega
  rw [hFuel, stepLog_loadZx8 fnv47_find_1B]
  have hAddr : evalMemAddr st { base := some .rdi, index := some (.rcx, 0), disp := none } =
      bufPtr + BitVec.ofNat 64 idx := by
    simp only [evalMemAddr, getReg64, hrdi, hrcx]
  have hCan : canReadCaller st (bufPtr + BitVec.ofNat 64 idx) 1 = true := by
    simp only [canReadCaller, inAnyRangeSpanB, hread, hwrit, hInSp, Bool.or_false]
  have hRead8 : readMem8Checked st (bufPtr + BitVec.ofNat 64 idx) =
      ((m (bufPtr + BitVec.ofNat 64 idx)).toBitVec, st) := by
    rw [readMem8Checked_ok st _ hstackAlloc hfault hCan, hmem]; rfl
  rw [hAddr, hRead8, fnv47_alu_4steps]
  dsimp only [setReg64]
  rw [hrax, hr8, hrcx, hrsi, hIncEq]

private theorem fnv47_jcc_exit {fuel : Nat} {retAddr : BitVec 64} {st : MemState}
    (hCond : evalCond .b st.flags = some false)
    (hrsp : st.rspDirty = false) (hstack : st.stack = [])
    (hstackAlloc : st.stackAlloc = 0) (hfault : st.fault = false) :
    execMemLoopLogged (fuel + 2) fnv1aDecodedMemProg 0x2C retAddr st =
      some ({ rax := st.rax, rbx := st.rbx, rbp := st.rbp,
              r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
              rsp := st.rsp + 8#64, retPc := retAddr,
              flags := st.flags, mem := st.mem }, []) := by
  have h1 : fuel + 2 = (fuel + 1) + 1 := by omega
  rw [h1, stepLog_jcc fnv47_find_2C hCond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact stepLog_ret_ok fnv47_find_2E hrsp hstack hstackAlloc hfault

private theorem fnv47_jcc_loop {fuel : Nat} {retAddr : BitVec 64} {st : MemState}
    (hCond : evalCond .b st.flags = some true) :
    execMemLoopLogged (fuel + 1) fnv1aDecodedMemProg 0x2C retAddr st =
      execMemLoopLogged fuel fnv1aDecodedMemProg 0x1B retAddr st := by
  rw [stepLog_jcc fnv47_find_2C hCond]
  simp only [↓reduceIte]

private theorem fnv1aFoldAux_succ (prime : BitVec 64) (m : Mem) (bufPtr : BitVec 64)
    (idx rem : Nat) (h : BitVec 64) :
    fnv1aFoldAux prime m bufPtr (rem + 1) idx h =
      fnv1aFoldAux prime m bufPtr rem (idx + 1)
        ((h ^^^ BitVec.zeroExtend 64 (m (bufPtr + BitVec.ofNat 64 idx)).toBitVec) * prime) := rfl

private theorem fnv1aFoldFrom_succ (m : Mem) (bufPtr : BitVec 64) (idx rem : Nat) (h : BitVec 64) :
    fnv1aFoldFrom m bufPtr idx (rem + 1) h =
      fnv1aFoldFrom m bufPtr (idx + 1) rem
        ((h ^^^ BitVec.zeroExtend 64 (m (bufPtr + BitVec.ofNat 64 idx)).toBitVec) *
         0x00000100000001b3#64) :=
  fnv1aFoldAux_succ 0x00000100000001b3#64 m bufPtr idx rem h

private theorem fnv1aExpectedTraceFrom_succ (bufPtr : BitVec 64) (idx rem : Nat) :
    fnv1aExpectedTraceFrom bufPtr idx (rem + 1) =
      IssuedAccess.read (bufPtr + BitVec.ofNat 64 idx) 1 ::
        fnv1aExpectedTraceFrom bufPtr (idx + 1) rem := rfl

private theorem fnv47_body_step_loop (bufPtr : BitVec 64) (pktLen : Nat) (m : Mem)
    (hLen : pktLen < 2 ^ 62) :
    ∀ (rem idx : Nat) (h : BitVec 64) (st : MemState),
      0 < rem → idx + rem = pktLen →
      st.rdi = bufPtr →
      st.rsi = BitVec.ofNat 64 pktLen →
      st.rcx = BitVec.ofNat 64 idx →
      st.rax = h →
      st.r8 = 0x00000100000001b3#64 →
      st.mem = m →
      st.readable = [(bufPtr, BitVec.ofNat 64 pktLen)] →
      st.writable = [] →
      st.stackAlloc = 0 →
      st.stack = [] →
      st.rspDirty = false →
      st.fault = false →
      ∃ post : MemAbiPostState,
        execMemLoopLogged (1 + 6 * rem) fnv1aDecodedMemProg 0x1B 0x0000000000401000#64 st =
          some (post, fnv1aExpectedTraceFrom bufPtr idx rem) ∧
        post.rax = fnv1aFoldFrom m bufPtr idx rem h ∧
        post.mem = m := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hPos; omega
  | succ r ih =>
      intro idx h st _ hSum hrdi hrsi hrcx hrax hr8 hmem hread hwrit hstackAlloc hstack hrsp hfault
      have hIdxLt : idx < pktLen := by omega
      have hFuel : 1 + 6 * (r + 1) = ((1 + 6 * r) + 1) + 5 := by omega
      rw [hFuel, fnv47_body_one_iter bufPtr pktLen idx h m st hIdxLt hLen
        hrdi hrsi hrcx hrax hr8 hmem hread hwrit hstackAlloc hfault]
      cases r with
      | zero =>
          have hEqLen : idx + 1 = pktLen := by omega
          have hNotUlt : BitVec.ult (BitVec.ofNat 64 (idx + 1)) (BitVec.ofNat 64 pktLen) = false := by
            rw [hEqLen]; exact fnv47_cmp_not_ult_eq pktLen
          have hCond : evalCond .b (subFlags (BitVec.ofNat 64 (idx + 1)) (BitVec.ofNat 64 pktLen)) = some false := by
            simp only [evalCond, subFlags, hNotUlt]
          have hFuel2 : 1 + 6 * 0 + 1 = 0 + 2 := rfl
          rw [hFuel2, fnv47_jcc_exit (fuel := 0)]
          · rw [fnv1aExpectedTraceFrom_succ, fnv1aFoldFrom_succ]
            exact ⟨_, rfl, rfl, hmem⟩
          · exact hCond
          · exact hrsp
          · exact hstack
          · exact hstackAlloc
          · exact hfault
      | succ r' =>
          have hNextLt : idx + 1 < pktLen := by omega
          have hUlt : BitVec.ult (BitVec.ofNat 64 (idx + 1)) (BitVec.ofNat 64 pktLen) = true :=
            fnv47_cmp_ult hNextLt hLen
          have hCond : evalCond .b (subFlags (BitVec.ofNat 64 (idx + 1)) (BitVec.ofNat 64 pktLen)) = some true := by
            simp only [evalCond, subFlags, hUlt]
          rw [fnv47_jcc_loop hCond]
          rcases ih (idx + 1)
              ((h ^^^ BitVec.zeroExtend 64 (m (bufPtr + BitVec.ofNat 64 idx)).toBitVec) *
               0x00000100000001b3#64)
              { st with
                rax := (h ^^^ BitVec.zeroExtend 64 (m (bufPtr + BitVec.ofNat 64 idx)).toBitVec) *
                  0x00000100000001b3#64,
                rcx := BitVec.ofNat 64 (idx + 1),
                rdx := BitVec.zeroExtend 64 (m (bufPtr + BitVec.ofNat 64 idx)).toBitVec,
                rsi := BitVec.ofNat 64 pktLen,
                r8 := 0x00000100000001b3#64,
                flags := subFlags (BitVec.ofNat 64 (idx + 1)) (BitVec.ofNat 64 pktLen) }
              (Nat.succ_pos r') (by omega) hrdi rfl rfl rfl rfl hmem hread hwrit
              hstackAlloc hstack hrsp hfault with
            ⟨post, hRec, hPostRax, hPostMem⟩
          rw [hRec, fnv1aExpectedTraceFrom_succ, fnv1aFoldFrom_succ]
          exact ⟨post, rfl, hPostRax, hPostMem⟩

private theorem fnv47_entry_zero {fuel : Nat} (bufPtr : BitVec 64) (m : Mem) :
    execMemLoopLogged (fuel + 4) fnv1aDecodedMemProg 0x00 (mkX86PktInit bufPtr 0 m).retAddr
      (initMemStateFromAbi [] (mkX86PktInit bufPtr 0 m)) =
      some ({ rax := 0xcbf29ce484222325#64, rbx := 0#64, rbp := 0#64,
              r12 := 0#64, r13 := 0#64, r14 := 0#64, r15 := 0#64,
              rsp := 0x00007fffffffe000#64 + 8#64, retPc := 0x0000000000401000#64,
              flags := logicFlags (0#64 &&& 0#64), mem := m }, []) := by
  have h1 : fuel + 4 = ((fuel + 1) + 1) + 1 + 1 := by omega
  rw [h1, stepLog_movImm64 fnv47_find_00, stepLog_testRR64 fnv47_find_0A]
  dsimp only [getReg64, setReg64, initMemStateFromAbi, mkX86PktInit, defaultMemAbiInit]
  rw [stepLog_jcc (b := true) fnv47_find_0D rfl]
  simp only [↓reduceIte]
  exact stepLog_ret_ok fnv47_find_2E rfl rfl rfl rfl

private theorem fnv47_entry_pos {fuel : Nat} (bufPtr : BitVec 64) (pktLen : Nat) (m : Mem)
    (hNotLe : evalCond .le (logicFlags (BitVec.ofNat 64 pktLen &&& BitVec.ofNat 64 pktLen)) = some false) :
    execMemLoopLogged (fuel + 5) fnv1aDecodedMemProg 0x00 (mkX86PktInit bufPtr pktLen m).retAddr
      (initMemStateFromAbi [] (mkX86PktInit bufPtr pktLen m)) =
      execMemLoopLogged fuel fnv1aDecodedMemProg 0x1B 0x0000000000401000#64
        { initMemStateFromAbi [] (mkX86PktInit bufPtr pktLen m) with
          rax := 0xcbf29ce484222325#64,
          r8 := 0x00000100000001b3#64,
          rcx := 0#64,
          flags := logicFlags 0#64 } := by
  have h1 : fuel + 5 = (((fuel + 1) + 1) + 1) + 1 + 1 := by omega
  rw [h1, stepLog_movImm64 fnv47_find_00, stepLog_testRR64 fnv47_find_0A]
  dsimp only [getReg64, setReg64, initMemStateFromAbi, mkX86PktInit, defaultMemAbiInit]
  rw [stepLog_jcc fnv47_find_0D hNotLe]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [stepLog_movImm64 fnv47_find_0F, stepLog_xor32_self fnv47_find_19]
  rfl

/-- Exact instrumented execution theorem for the verbatim 47-byte `fnv1a_hash_u8` x86_64 binary
for ALL `bufPtr`, ALL `pktLen < 2^62`, and ALL initial memories `m`. -/
theorem execX86MemAbiLogged_fnv1aHashU8Bytes47
    (bufPtr : BitVec 64) (pktLen : Nat) (m : Mem) (hLen : pktLen < 2 ^ 62) :
    ∃ post : MemAbiPostState,
      execX86MemAbiLogged fnv1aHashU8Bytes47 [] (6 + 6 * pktLen) (mkX86PktInit bufPtr pktLen m) =
        some (post, fnv1aExpectedTraceFrom bufPtr 0 pktLen) ∧
      post.rax = fnv1aFoldFrom m bufPtr 0 pktLen 0xcbf29ce484222325#64 ∧
      post.mem = m := by
  simp only [execX86MemAbiLogged, decodeProgram_fnv1aHashU8Bytes47]
  cases pktLen with
  | zero =>
      have hFuel0 : 6 + 6 * 0 = 2 + 4 := rfl
      rw [hFuel0, fnv47_entry_zero (fuel := 2)]
      exact ⟨_, rfl, rfl, rfl⟩
  | succ k =>
      have hNotLe := fnv47_test_pos_not_le (Nat.succ_pos k) hLen
      have hFuel : 6 + 6 * (k + 1) = (1 + 6 * (k + 1)) + 5 := by omega
      rw [hFuel, fnv47_entry_pos bufPtr (k + 1) m hNotLe]
      exact fnv47_body_step_loop bufPtr (k + 1) m hLen (k + 1) 0 0xcbf29ce484222325#64 _
        (Nat.succ_pos k) (Nat.zero_add (k + 1)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem fnv1aFoldFrom_read_independent (bufPtr : BitVec 64) (pktLen : Nat)
    (hnw : bufPtr.toNat + pktLen ≤ 2 ^ 64) (m1 m2 : Mem)
    (hAgree : ∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen → m1 a = m2 a) :
    ∀ (rem idx : Nat) (h : BitVec 64), idx + rem ≤ pktLen →
      fnv1aFoldFrom m1 bufPtr idx rem h = fnv1aFoldFrom m2 bufPtr idx rem h := by
  intro rem
  induction rem with
  | zero => intro _ _ _; rfl
  | succ r ih =>
      intro idx h hle
      rw [fnv1aFoldFrom_succ, fnv1aFoldFrom_succ]
      have hIn : byteInCpuBuf (bufPtr + BitVec.ofNat 64 idx) bufPtr pktLen :=
        addr_in_cpu_buf (by omega) hnw
      rw [hAgree _ hIn]
      exact ih (idx + 1) _ (by omega)

private theorem fnv1aExpectedTraceFrom_in_cpu_buf (bufPtr : BitVec 64) (pktLen : Nat)
    (hnw : bufPtr.toNat + pktLen ≤ 2 ^ 64) :
    ∀ (rem idx : Nat), idx + rem ≤ pktLen →
      ∀ x ∈ fnv1aExpectedTraceFrom bufPtr idx rem, accessInsideCpuBuf x bufPtr pktLen := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hx; cases hx
  | succ r ih =>
      intro idx hle x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact addr_access_in_cpu_buf .read (by omega) hnw
      · exact ih (idx + 1) (by omega) x hx'

/-- **Constructive Real-x86_64 3-Tier Packet Processor (`fnv1aX86PktProcessor3Tier`)**:
Instantiates `VerifiedX86PktProcessor3Tier` directly on the verbatim 47-byte `fnv1a_hash_u8`
x86_64 machine code (`fnv1aHashU8Bytes47`), proving that every actual `movzbl (%rdi,%rcx), %edx`
instruction executed by the 47-byte binary stays strictly inside `[bufPtr, bufPtr + pktLen)`. -/
def fnv1aX86PktProcessor3Tier : VerifiedX86PktProcessor3Tier where
  code := fnv1aHashU8Bytes47
  fuelOfLen := fun n => 6 + 6 * n
  writableOf := fun _ _ => []
  terminates := by
    intro bufPtr pktLen m _ hLen
    rcases execX86MemAbiLogged_fnv1aHashU8Bytes47 bufPtr pktLen m hLen with ⟨post, hExec, _, _⟩
    exact ⟨post, fnv1aExpectedTraceFrom bufPtr 0 pktLen, hExec⟩
  write_isolated := by
    intro bufPtr pktLen m post acc _ hLen hExec a _
    rcases execX86MemAbiLogged_fnv1aHashU8Bytes47 bufPtr pktLen m hLen with ⟨post', hExec', _, hMem'⟩
    have hEq := Option.some.inj (hExec.symm.trans hExec')
    injection hEq with hP _
    rw [hP, hMem']
  read_independent := by
    intro bufPtr pktLen m1 m2 post1 post2 acc1 acc2 hnw hLen hAgree h1 h2
    rcases execX86MemAbiLogged_fnv1aHashU8Bytes47 bufPtr pktLen m1 hLen with ⟨p1, hp1, hRax1, hMem1⟩
    rcases execX86MemAbiLogged_fnv1aHashU8Bytes47 bufPtr pktLen m2 hLen with ⟨p2, hp2, hRax2, hMem2⟩
    have hEq1 := Option.some.inj (h1.symm.trans hp1)
    have hEq2 := Option.some.inj (h2.symm.trans hp2)
    injection hEq1 with hP1 hA1
    injection hEq2 with hP2 hA2
    rw [hP1, hP2, hA1, hA2, hRax1, hRax2, hMem1, hMem2]
    exact ⟨fnv1aFoldFrom_read_independent bufPtr pktLen hnw m1 m2 hAgree pktLen 0 _ (by omega),
           hAgree, rfl⟩
  accesses_in_cpu_buf := by
    intro bufPtr pktLen m post acc hnw hLen hExec x hx
    rcases execX86MemAbiLogged_fnv1aHashU8Bytes47 bufPtr pktLen m hLen with ⟨p', hp', _, _⟩
    have hEq := Option.some.inj (hExec.symm.trans hp')
    injection hEq with _ hA
    rw [hA] at hx
    exact fnv1aExpectedTraceFrom_in_cpu_buf bufPtr pktLen hnw pktLen 0 (by omega) x hx

/-- Concrete non-vacuity witness: running the real 47-byte `fnv1aHashU8Bytes47` binary via
`execX86MemAbiLogged` on a 2-byte packet at `0x40000#64` emits the exact 2-entry
instruction-derived trace `[IssuedAccess.read 0x40000 1, IssuedAccess.read 0x40001 1]`. -/
theorem fnv1aX86PktProcessor3Tier_nonvacuous :
    ∃ post : MemAbiPostState,
      execX86MemAbiLogged fnv1aHashU8Bytes47 [] (6 + 6 * 2) (mkX86PktInit 0x40000#64 2 emptyMem) =
        some (post, [IssuedAccess.read 0x40000#64 1, IssuedAccess.read 0x40001#64 1]) ∧
      post.mem = emptyMem := by
  rcases execX86MemAbiLogged_fnv1aHashU8Bytes47 0x40000#64 2 emptyMem (by omega) with
    ⟨post, hExec, _, hMem⟩
  exact ⟨post, hExec, hMem⟩

/-! ### 9.5 Real x86_64 Machine-Code Negative Control (`neg_x86_forbidden_load_and_discard_refuted`) -/

/-- Real 6-byte x86_64 machine code that loads 1 byte from `(%rdx)` (forbidden device address),
immediately discards it by zeroing `%eax`, and returns `0`:
```
0x00: 0F B6 02    movzbl (%rdx), %eax
0x03: 31 C0       xorl   %eax, %eax
0x05: C3          retq
``` -/
def forbiddenLoadDiscardX86Bytes : List UInt8 :=
  [0x0F, 0xB6, 0x02, 0x31, 0xC0, 0xC3]

def forbiddenLoadDiscardDecodedProg : List DecodedMemInstr := [
  ⟨0x00, 0x03, .loadZx8 .rax { base := some .rdx, index := none, disp := none }⟩,
  ⟨0x03, 0x05, .aluRR .w32 .xor .rax .rax⟩,
  ⟨0x05, 0x06, .ret⟩
]

private theorem dec_forb_00 :
    decodeOne 0x00 6 forbiddenLoadDiscardX86Bytes =
      some (⟨0x00, 0x03, .loadZx8 .rax { base := some .rdx, index := none, disp := none }⟩,
        [0x31, 0xC0, 0xC3]) := rfl
private theorem dec_forb_03 :
    decodeOne 0x03 6 [0x31, 0xC0, 0xC3] =
      some (⟨0x03, 0x05, .aluRR .w32 .xor .rax .rax⟩, [0xC3]) := rfl
private theorem dec_forb_05 :
    decodeOne 0x05 6 [0xC3] = some (⟨0x05, 0x06, .ret⟩, []) := rfl

theorem decodeProgram_forbiddenLoadDiscardX86Bytes :
    decodeProgram forbiddenLoadDiscardX86Bytes = some forbiddenLoadDiscardDecodedProg := by
  unfold decodeProgram forbiddenLoadDiscardDecodedProg
  refine decodeLoop_cons_step dec_forb_00 ?_
  refine decodeLoop_cons_step dec_forb_03 ?_
  refine decodeLoop_cons_step dec_forb_05 rfl

/-- Initial state where `%rdx = devAddr` is hardware-readable (modeling Ring-0 flat memory
without per-descriptor hardware isolation) alongside `[bufPtr, bufPtr + pktLen)`. -/
@[simp] def mkForbiddenLoadInit (bufPtr : BitVec 64) (pktLen : Nat) (devAddr : BitVec 64)
    (m : Mem) : MemAbiInitState :=
  defaultMemAbiInit bufPtr (BitVec.ofNat 64 pktLen) devAddr 0#64 m
    [(bufPtr, BitVec.ofNat 64 pktLen), (devAddr, 1#64)]

private theorem inRangeSpanB_self_1 (addr : BitVec 64) :
    inRangeSpanB addr 1 (addr, 1#64) = true := by
  simp [inRangeSpanB]

private theorem forb_find_00 : findInstr forbiddenLoadDiscardDecodedProg 0x00 =
    some ⟨0x00, 0x03, .loadZx8 .rax { base := some .rdx, index := none, disp := none }⟩ := rfl
private theorem forb_find_03 : findInstr forbiddenLoadDiscardDecodedProg 0x03 =
    some ⟨0x03, 0x05, .aluRR .w32 .xor .rax .rax⟩ := rfl
private theorem forb_find_05 : findInstr forbiddenLoadDiscardDecodedProg 0x05 =
    some ⟨0x05, 0x06, .ret⟩ := rfl

theorem execX86MemAbiLogged_forbiddenLoadDiscardX86
    (bufPtr : BitVec 64) (pktLen : Nat) (devAddr : BitVec 64) (m : Mem) :
    ∃ post : MemAbiPostState,
      execX86MemAbiLogged forbiddenLoadDiscardX86Bytes [] 4
        (mkForbiddenLoadInit bufPtr pktLen devAddr m) =
        some (post, [IssuedAccess.read devAddr 1]) ∧
      post.rax = 0#64 ∧
      post.mem = m := by
  have hSpan : inRangeSpanB devAddr 1 (devAddr, 1#64) = true := inRangeSpanB_self_1 devAddr
  simp only [execX86MemAbiLogged, decodeProgram_forbiddenLoadDiscardX86Bytes]
  rw [stepLog_loadZx8 forb_find_00]
  have hAddr : evalMemAddr (initMemStateFromAbi [] (mkForbiddenLoadInit bufPtr pktLen devAddr m))
      { base := some .rdx, index := none, disp := none } = devAddr := rfl
  have hRead : readMem8Checked (initMemStateFromAbi [] (mkForbiddenLoadInit bufPtr pktLen devAddr m)) devAddr =
      ((m devAddr).toBitVec, initMemStateFromAbi [] (mkForbiddenLoadInit bufPtr pktLen devAddr m)) := by
    simp only [readMem8Checked, canReadCaller, inAnyRangeSpanB, readU8Bv,
      initMemStateFromAbi, mkForbiddenLoadInit, defaultMemAbiInit, hSpan,
      Bool.or_true, Bool.or_false, Bool.not_true]
  rw [hAddr, hRead]
  rw [stepLog_xor32_self forb_find_03]
  rw [stepLog_ret_ok (fuel := 1) forb_find_05 rfl rfl rfl rfl]
  exact ⟨_, rfl, rfl, rfl⟩

/-- **Real x86_64 Machine-Code Negative Control (`neg_x86_forbidden_load_and_discard_refuted`)**:
Mathematically proves over the REAL 6-byte x86_64 binary `forbiddenLoadDiscardX86Bytes`
(`movzbl (%rdx), %eax; xorl %eax, %eax; retq`) at `devAddr = 0x50000#64` outside CPU buffer
`[0x40000#64, 0x40040#64)` that:
1. Its memory effect satisfies **Tier 1** (write-isolated: `post.mem = m` for every `m`), AND
2. Its observable output satisfies **Tier 2** (read-independent: `post.rax = 0#64`, `post.mem = m`,
   and trace `[IssuedAccess.read 0x50000#64 1]` are 100% invariant to arbitrary device-memory changes),
3. YET **EVERY** `execX86MemAbiLogged` execution (and its `execX86MemLogged` multi-step trace)
   **FORCIBLY** contains `IssuedAccess.read 0x50000#64 1` (impossible to dodge by returning `[]`!),
   refuting `tier3AccessesInCpuBuf`! -/
theorem neg_x86_forbidden_load_and_discard_refuted :
    let devAddr : BitVec 64 := 0x50000#64
    let bufPtr  : BitVec 64 := 0x40000#64
    let pktLen  : Nat := 64
    -- 1. Real x86_64 execution succeeds for EVERY memory `m`, satisfies Tier 1 & Tier 2,
    --    and FORCIBLY emits `IssuedAccess.read 0x50000#64 1` in its instruction-derived trace:
    (∀ (m : Mem) (post : MemAbiPostState) (acc : List IssuedAccess),
      execX86MemAbiLogged forbiddenLoadDiscardX86Bytes [] 4
        (mkForbiddenLoadInit bufPtr pktLen devAddr m) = some (post, acc) →
        post.rax = 0#64 ∧
        post.mem = m ∧
        IssuedAccess.read devAddr 1 ∈ acc ∧
        ¬ (∀ x ∈ acc, accessInsideCpuBuf x bufPtr pktLen)) ∧
    -- 2. Tier 2 (read-independence across arbitrary device-memory mutations) holds on the real x86_64 binary:
    (∀ (m1 m2 : Mem) (p1 p2 : MemAbiPostState) (a1 a2 : List IssuedAccess),
      execX86MemAbiLogged forbiddenLoadDiscardX86Bytes [] 4
        (mkForbiddenLoadInit bufPtr pktLen devAddr m1) = some (p1, a1) →
      execX86MemAbiLogged forbiddenLoadDiscardX86Bytes [] 4
        (mkForbiddenLoadInit bufPtr pktLen devAddr m2) = some (p2, a2) →
      p1.rax = p2.rax ∧ a1 = a2) ∧
    -- 3. Concrete witness: real `execX86MemLogged` multi-step trace forcibly contains `IssuedAccess.read 0x50000#64 1`:
    (∃ (n : Nat) (sRet : X86MemExecState) (acc : List IssuedAccess),
      execX86MemLogged forbiddenLoadDiscardX86Bytes n
        (0, initMemStateFromAbi [] (mkForbiddenLoadInit bufPtr pktLen devAddr emptyMem)) sRet acc ∧
      IssuedAccess.read devAddr 1 ∈ acc ∧
      ¬ (∀ x ∈ acc, accessInsideCpuBuf x bufPtr pktLen)) := by
  intro devAddr bufPtr pktLen
  have hForb : ¬ byteInCpuBuf devAddr bufPtr pktLen := by
    intro ⟨_, hlt, _⟩
    exact absurd hlt (by decide)
  have hRefute : ∀ x : IssuedAccess, x = IssuedAccess.read devAddr 1 →
      ¬ accessInsideCpuBuf x bufPtr pktLen := by
    intro x hx hIn
    subst hx
    have hTouch : accessTouchesAddr (IssuedAccess.read devAddr 1) devAddr :=
      ⟨0, Nat.zero_lt_one, by simp⟩
    exact hForb (accessInsideCpuBuf_byte_in_buf hIn hTouch)
  refine ⟨?_, ?_, ?_⟩
  · intro m post acc hExec
    rcases execX86MemAbiLogged_forbiddenLoadDiscardX86 bufPtr pktLen devAddr m with
      ⟨p', hp', hRax', hMem'⟩
    have hEq := Option.some.inj (hExec.symm.trans hp')
    injection hEq with hP hA
    rw [hP, hA]
    refine ⟨hRax', hMem', List.Mem.head _, ?_⟩
    intro hAll
    exact hRefute _ rfl (hAll _ (List.Mem.head _))
  · intro m1 m2 p1 p2 a1 a2 h1 h2
    rcases execX86MemAbiLogged_forbiddenLoadDiscardX86 bufPtr pktLen devAddr m1 with
      ⟨p1', hp1', hRax1', _⟩
    rcases execX86MemAbiLogged_forbiddenLoadDiscardX86 bufPtr pktLen devAddr m2 with
      ⟨p2', hp2', hRax2', _⟩
    have hEq1 := Option.some.inj (h1.symm.trans hp1')
    have hEq2 := Option.some.inj (h2.symm.trans hp2')
    injection hEq1 with hP1 hA1
    injection hEq2 with hP2 hA2
    rw [hP1, hP2, hA1, hA2, hRax1', hRax2']
    exact ⟨rfl, rfl⟩
  · rcases execX86MemAbiLogged_forbiddenLoadDiscardX86 bufPtr pktLen devAddr emptyMem with
      ⟨post, hExec, _, _⟩
    rcases execX86MemAbiLogged_to_execX86MemLogged hExec with ⟨n, sRet, _, hRel, _, _⟩
    refine ⟨n, sRet, [IssuedAccess.read devAddr 1], hRel, List.Mem.head _, ?_⟩
    intro hAll
    exact hRefute _ rfl (hAll _ (List.Mem.head _))

/-! ### 9.6 Full-Cycle Real-x86_64 All-3-Tiers Theorem (`virtio_rx_full_cycle_x86_all_3tiers_device_mem_isolated`) -/

/-- **Full-Cycle Real-x86_64 All-3-Tiers Device-Memory Isolation Theorem
(`virtio_rx_full_cycle_x86_all_3tiers_device_mem_isolated`)**:
Exposes ALL THREE memory-ownership tiers explicitly and separately on the real x86_64 binary
`proc : VerifiedX86PktProcessor3Tier` executed via `execX86MemAbiLogged` between
`virtio_rx_consume_validate` (`lfence`) and `virtio_rx_recycle_avail` (`sfence`):
1. **Tier 1 (Write restriction)**: every byte outside `[bufPtr, bufPtr + pktLen)` is unchanged;
   every device-owned descriptor buffer and `used_ring` are unmutated across all 3 stages;
   full-cycle `memFramePreserved` holds.
2. **Tier 2 (Read-dependence / non-interference on real `execX86MemAbiLogged`)**: for any
   alternative memory `mAlt` agreeing on `[bufPtr, bufPtr + pktLen)` — and specifically for any
   arbitrary mutation of any device-owned descriptor buffer `pktBuf j` (`owner1 j = .device`) —
   `execX86MemAbiLogged` yields identical return value `rax`, identical post-state bytes inside
   `[bufPtr, bufPtr + pktLen)`, and identical instruction-derived trace `procTrace`.
3. **Tier 3 (Execution-level issued-access restriction)**: every access in the instruction-derived
   `procTrace` lies strictly inside `[bufPtr, bufPtr + pktLen)` with zero touches to any
   device-owned descriptor buffer, `used_ring`, `avail_ring`, `owner_table`, `shadow_avail_idx`,
   or `state_out`. -/
theorem virtio_rx_full_cycle_x86_all_3tiers_device_mem_isolated
    (initConsume : MemAbiInitState)
    (availBase shadowBase : BitVec 64)
    (devOracle : Nat → BitVec 64 → UInt8)
    (pollHyp : SingleCorePollModeHyp)
    (layout : VirtioRxRingLayout initConsume.rdi availBase initConsume.rsi shadowBase initConsume.rdx)
    (proc : VerifiedX86PktProcessor3Tier)
    (hpreC : virtioConsumePrecond initConsume pollHyp)
    (hWf0 : ownerTableWellFormed initConsume.mem0 initConsume.rsi)
    (hCapFits : ∀ j : Fin 256, initConsume.rcx.toInt ≤ ((layout.pktBufCap j).toNat : Int))
    (hnwA : noWrapB (availBase, AVAIL_RING_BYTES) = true)
    (hnwSh : noWrapB (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdAO : rangesDisjointB (availBase, AVAIL_RING_BYTES) (initConsume.rsi, OWNER_TABLE_BYTES) = true)
    (hdASh : rangesDisjointB (availBase, AVAIL_RING_BYTES) (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdOSh : rangesDisjointB (initConsume.rsi, OWNER_TABLE_BYTES) (shadowBase, SHADOW_IDX_BYTES) = true)
    (hdARZ : rangesDisjointB (availBase, AVAIL_RING_BYTES) (initConsume.rsp0 - 128#64, 128#64) = true)
    (hdShRZ : rangesDisjointB (shadowBase, SHADOW_IDX_BYTES) (initConsume.rsp0 - 128#64, 128#64) = true)
    (hdAU : rangesDisjointB (availBase, AVAIL_RING_BYTES) (initConsume.rdi, USED_RING_BYTES) = true)
    (hdShU : rangesDisjointB (shadowBase, SHADOW_IDX_BYTES) (initConsume.rdi, USED_RING_BYTES) = true)
    (hNonEmpty : readU16 (devOracle 0) (initConsume.rdi + 2#64) ≠ readU16 initConsume.mem0 initConsume.rdx)
    (hIdLt : (readU32 (devOracle 1) (initConsume.rdi + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256)))).toNat < 256)
    (hDevOwned : initConsume.mem0 (initConsume.rsi + BitVec.zeroExtend 64 (readU32 (devOracle 1) (initConsume.rdi + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256))))) = 1)
    (hLenOk : (BitVec.zeroExtend 64 (readU32 (devOracle 2) (initConsume.rdi + BitVec.ofNat 64 (8 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256))))).toInt ≤ initConsume.rcx.toInt) :
    let usedBase := initConsume.rdi
    let ownerBase := initConsume.rsi
    let stateOutBase := initConsume.rdx
    let elemId := readU32 (devOracle 1) (usedBase + BitVec.ofNat 64 (4 + 8 * ((readU16 initConsume.mem0 stateOutBase).toNat % 256)))
    let d : Fin 256 := ⟨elemId.toNat, hIdLt⟩
    let cfgC : DmaConfig :=
      { usedRingBase := some usedBase, availRingBase := none,
        mmioNotifyAddr := none, devOracle := devOracle }
    let cfgR : DmaConfig :=
      { usedRingBase := none, availRingBase := some availBase,
        mmioNotifyAddr := none, devOracle := devOracle }
    let writableC : List MemRange := [(ownerBase, OWNER_TABLE_BYTES), (stateOutBase, STATE_OUT_BYTES)]
    let writableR : List MemRange :=
      [(availBase, AVAIL_RING_BYTES), (ownerBase, OWNER_TABLE_BYTES), (shadowBase, SHADOW_IDX_BYTES)]
    ∃ (postC postR : DmaPostState) (postP : MemAbiPostState) (procTrace : List IssuedAccess),
      execVirtioDmaAbi cfgC virtioRxConsumeValidateBytes writableC 32 initConsume = some postC ∧
      postC.abi.rax = 1#64 ∧
      let pktLen := readU64 postC.abi.mem (stateOutBase + 16#64)
      let bufPtr := layout.pktBufBase d
      execX86MemAbiLogged proc.code (proc.writableOf bufPtr pktLen.toNat)
        (proc.fuelOfLen pktLen.toNat) (mkX86PktInit bufPtr pktLen.toNat postC.abi.mem) =
        some (postP, procTrace) ∧
      let initRecycle : MemAbiInitState :=
        { initConsume with
          rdi := availBase, rsi := ownerBase, rdx := shadowBase,
          rcx := readU64 postC.abi.mem (stateOutBase + 8#64),
          mem0 := postP.mem }
      execVirtioDmaAbi cfgR virtioRxRecycleAvailBytes writableR 24 initRecycle = some postR ∧
      postR.abi.rax = 1#64 ∧
      let owner0 := ownerTableOf initConsume.mem0 ownerBase
      let owner1 := ownerTableOf postP.mem ownerBase
      let owner2 := ownerTableOf postR.abi.mem ownerBase
      -- Ownership conservation & DMA ordering
      cpuOwnedCount owner0 + deviceOwnedCount owner0 = 256 ∧
      cpuOwnedCount owner1 + deviceOwnedCount owner1 = 256 ∧
      cpuOwnedCount owner2 + deviceOwnedCount owner2 = 256 ∧
      owner0 d = .device ∧ owner1 d = .cpu ∧ owner2 d = .device ∧ owner2 = owner0 ∧
      zeroDoubleFetch postC.trace ∧
      dmaAcquireOrdered postC.trace ∧
      dmaReleaseBarrierOrdered postR.trace ∧
      -- Tier 1: write restriction
      (∀ a : BitVec 64, ¬ byteInCpuBuf a bufPtr pktLen.toNat → postP.mem a = postC.abi.mem a) ∧
      (∀ j : Fin 256, owner1 j = .device → ∀ a : BitVec 64,
        inRange a (layout.pktBufBase j, layout.pktBufCap j) →
          postC.abi.mem a = initConsume.mem0 a ∧
          postP.mem a = initConsume.mem0 a ∧
          postR.abi.mem a = initConsume.mem0 a) ∧
      (∀ a : BitVec 64, inRange a (usedBase, USED_RING_BYTES) →
        postC.abi.mem a = initConsume.mem0 a ∧
        postP.mem a = initConsume.mem0 a ∧
        postR.abi.mem a = initConsume.mem0 a) ∧
      memFramePreserved initConsume.mem0 postR.abi.mem
        [(ownerBase, OWNER_TABLE_BYTES), (stateOutBase, STATE_OUT_BYTES),
         (layout.pktBufBase d, layout.pktBufCap d), (availBase, AVAIL_RING_BYTES),
         (shadowBase, SHADOW_IDX_BYTES)] ∧
      -- Tier 2: read-dependence / non-interference on real `execX86MemAbiLogged`
      (∀ (mAlt : Mem) (postAlt : MemAbiPostState) (accAlt : List IssuedAccess),
        (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen.toNat → mAlt a = postC.abi.mem a) →
        execX86MemAbiLogged proc.code (proc.writableOf bufPtr pktLen.toNat)
          (proc.fuelOfLen pktLen.toNat) (mkX86PktInit bufPtr pktLen.toNat mAlt) =
          some (postAlt, accAlt) →
        postAlt.rax = postP.rax ∧
        (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen.toNat → postAlt.mem a = postP.mem a) ∧
        accAlt = procTrace) ∧
      (∀ (j : Fin 256), owner1 j = .device →
        ∀ (mAlt : Mem) (postAlt : MemAbiPostState) (accAlt : List IssuedAccess),
        (∀ a : BitVec 64, ¬ inRange a (layout.pktBufBase j, layout.pktBufCap j) →
          mAlt a = postC.abi.mem a) →
        execX86MemAbiLogged proc.code (proc.writableOf bufPtr pktLen.toNat)
          (proc.fuelOfLen pktLen.toNat) (mkX86PktInit bufPtr pktLen.toNat mAlt) =
          some (postAlt, accAlt) →
        postAlt.rax = postP.rax ∧
        (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen.toNat → postAlt.mem a = postP.mem a) ∧
        accAlt = procTrace) ∧
      -- Tier 3: execution-level instruction-derived issued-access restriction
      (∀ acc ∈ procTrace, accessInsideCpuBuf acc bufPtr pktLen.toNat) ∧
      (∀ j : Fin 256, owner1 j = .device → ∀ a : BitVec 64,
        inRange a (layout.pktBufBase j, layout.pktBufCap j) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (usedBase, USED_RING_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (availBase, AVAIL_RING_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (ownerBase, OWNER_TABLE_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (shadowBase, SHADOW_IDX_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) ∧
      (∀ a : BitVec 64, inRange a (stateOutBase, STATE_OUT_BYTES) →
        ∀ acc ∈ procTrace, ¬ accessTouchesAddr acc a) := by
  intro usedBase ownerBase stateOutBase elemId d cfgC cfgR writableC writableR
  let proc3 : VerifiedPktProcessor3Tier := proc.toVerifiedPktProcessor3Tier
  rcases virtio_rx_full_cycle_3tier_device_mem_isolated initConsume availBase shadowBase devOracle
      pollHyp layout proc3 hpreC hWf0 hCapFits hnwA hnwSh hdAO hdASh hdOSh hdARZ hdShRZ hdAU hdShU
      hNonEmpty hIdLt hDevOwned hLenOk with
    ⟨postC, postR, hExecC, hRaxC, hExecR, hRaxR, hPktLenLe,
     hCons0, hCons1, hCons2, hOwn0d, hOwn1d, hOwn2d, hOwn2Eq,
     _, _, _, _, _, _,
     hZdfC, hAcqC, hOrdR,
     hT1, hDevIso, hUsedIso, hFullFrame, _, _,
     hT3All, hT3Dev, hT3Used, hT3Avail, hT3Owner, hT3Shadow, hT3StateOut⟩
  rcases virtio_rx_consume_validate_sound initConsume devOracle pollHyp hpreC with
    ⟨postC2, hExecC2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hC5⟩
  have hPostC2Eq : postC2 = postC := Option.some.inj (hExecC2.symm.trans hExecC)
  rw [hPostC2Eq] at hC5
  rcases hC5 hNonEmpty hIdLt hDevOwned hLenOk with ⟨_, _, _, _, _, _, _, _, hOutLenC, _, _⟩
  let pktLen := readU64 postC.abi.mem (stateOutBase + 16#64)
  let bufPtr := layout.pktBufBase d
  have hPktLenLt62 : pktLen.toNat < 2 ^ 62 := by
    have hEq : pktLen = BitVec.zeroExtend 64 (readU32 (devOracle 2)
        (initConsume.rdi + BitVec.ofNat 64 (8 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256)))) :=
      hOutLenC
    rw [hEq, BitVec.toNat_setWidth]
    have hlt32 := (readU32 (devOracle 2)
      (initConsume.rdi + BitVec.ofNat 64 (8 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256)))).isLt
    have hmod : (readU32 (devOracle 2)
      (initConsume.rdi + BitVec.ofNat 64 (8 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256)))).toNat % 2 ^ 64 =
      (readU32 (devOracle 2)
      (initConsume.rdi + BitVec.ofNat 64 (8 + 8 * ((readU16 initConsume.mem0 initConsume.rdx).toNat % 256)))).toNat :=
      Nat.mod_eq_of_lt (by omega)
    omega
  have hBufNoWrap : bufPtr.toNat + pktLen.toNat ≤ 2 ^ 64 := by
    have hCapNw := noWrapB_toNat_le (layout.pktBufBase d) (layout.pktBufCap d) (layout.pktBufNoWrap d)
    have hLe : pktLen.toNat ≤ (layout.pktBufCap d).toNat := hPktLenLe
    dsimp only [bufPtr]
    omega
  rcases proc.terminates bufPtr pktLen.toNat postC.abi.mem hBufNoWrap hPktLenLt62 with
    ⟨postP, procTrace, hExecP⟩
  have hRunEq : proc3.run bufPtr pktLen.toNat postC.abi.mem = (postP.rax, postP.mem, procTrace) := by
    simp only [proc3, VerifiedX86PktProcessor3Tier.toVerifiedPktProcessor3Tier,
      VerifiedX86PktProcessor3Tier.run, hBufNoWrap, hPktLenLt62, and_self, ↓reduceIte, hExecP]
  rw [hRunEq] at hExecR hCons1 hOwn1d hT1 hDevIso hUsedIso hT3All hT3Dev hT3Used hT3Avail hT3Owner hT3Shadow hT3StateOut
  have hT2Gen : ∀ (mAlt : Mem) (postAlt : MemAbiPostState) (accAlt : List IssuedAccess),
      (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen.toNat → mAlt a = postC.abi.mem a) →
      execX86MemAbiLogged proc.code (proc.writableOf bufPtr pktLen.toNat)
        (proc.fuelOfLen pktLen.toNat) (mkX86PktInit bufPtr pktLen.toNat mAlt) =
        some (postAlt, accAlt) →
      postAlt.rax = postP.rax ∧
      (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen.toNat → postAlt.mem a = postP.mem a) ∧
      accAlt = procTrace :=
    fun mAlt postAlt accAlt hAgree hExecAlt =>
      proc.read_independent bufPtr pktLen.toNat mAlt postC.abi.mem postAlt postP accAlt procTrace
        hBufNoWrap hPktLenLt62 hAgree hExecAlt hExecP
  have hT2Dev : ∀ (j : Fin 256), ownerTableOf postP.mem ownerBase j = .device →
      ∀ (mAlt : Mem) (postAlt : MemAbiPostState) (accAlt : List IssuedAccess),
      (∀ a : BitVec 64, ¬ inRange a (layout.pktBufBase j, layout.pktBufCap j) →
        mAlt a = postC.abi.mem a) →
      execX86MemAbiLogged proc.code (proc.writableOf bufPtr pktLen.toNat)
        (proc.fuelOfLen pktLen.toNat) (mkX86PktInit bufPtr pktLen.toNat mAlt) =
        some (postAlt, accAlt) →
      postAlt.rax = postP.rax ∧
      (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen.toNat → postAlt.mem a = postP.mem a) ∧
      accAlt = procTrace := by
    intro j hjDev mAlt postAlt accAlt hAltOut hExecAlt
    have hne : j ≠ d := by
      intro heq; rw [heq, hOwn1d] at hjDev; cases hjDev
    apply hT2Gen mAlt postAlt accAlt _ hExecAlt
    intro a ha
    apply hAltOut a
    have hInD : inRange a (layout.pktBufBase d, layout.pktBufCap d) :=
      inRange_of_byteInCpuBuf_le hPktLenLe ha
    exact rangesDisjointB_sound _ _ a (layout.pktBufNoWrap d) (layout.pktBufNoWrap j)
      (layout.pktBufPairwiseDisjoint d j hne.symm) hInD
  exact ⟨postC, postR, postP, procTrace,
    hExecC, hRaxC, hExecP, hExecR, hRaxR,
    hCons0, hCons1, hCons2, hOwn0d, hOwn1d, hOwn2d, hOwn2Eq,
    hZdfC, hAcqC, hOrdR,
    hT1, hDevIso, hUsedIso, hFullFrame,
    hT2Gen, hT2Dev,
    hT3All, hT3Dev, hT3Used, hT3Avail, hT3Owner, hT3Shadow, hT3StateOut⟩

/-! ### 9.7 Negative Counterexample 2: Forbidden Device-Byte Read-Dependence Refuted
    (`neg_forbidden_read_depend_refuted` & `neg_x86_forbidden_read_depend_refuted`) -/

/-- Functional processor that reads a forbidden device-owned byte `m devAddr` and returns it
(zero-extended to 64 bits), leaving memory untouched. Satisfies Tier 1 (write restriction),
yet FAILS Tier 2 (read-dependence) AND Tier 3 (issued-access restriction). -/
def forbiddenReadDependProc (devAddr : BitVec 64)
    (_bufPtr : BitVec 64) (_pktLen : Nat) (m : Mem) :
    BitVec 64 × Mem × List IssuedAccess :=
  (BitVec.zeroExtend 64 (m devAddr).toBitVec, m, [IssuedAccess.read devAddr 1])

/-- **Negative Control 2 (Functional — `neg_forbidden_read_depend_refuted`)**:
Proves that a processor whose return value depends on a forbidden device-owned byte
satisfies Tier 1 (`tier1WriteIsolated`), yet FAILS Tier 2 (`¬ tier2ReadIndependent`)
and FAILS Tier 3 (`¬ tier3AccessesInCpuBuf`). -/
theorem neg_forbidden_read_depend_refuted :
    let devAddr : BitVec 64 := 0x50000#64
    tier1WriteIsolated (forbiddenReadDependProc devAddr) ∧
    ¬ tier2ReadIndependent (forbiddenReadDependProc devAddr) ∧
    ¬ tier3AccessesInCpuBuf (forbiddenReadDependProc devAddr) ∧
    (∃ run : BitVec 64 → Nat → Mem → BitVec 64 × Mem × List IssuedAccess,
      tier1WriteIsolated run ∧ ¬ tier2ReadIndependent run ∧ ¬ tier3AccessesInCpuBuf run) := by
  intro devAddr
  let bufPtr : BitVec 64 := 0x40000#64
  let pktLen : Nat := 64
  have hForb : ¬ byteInCpuBuf devAddr bufPtr pktLen := by
    intro ⟨_, hlt, _⟩; exact absurd hlt (by decide)
  have hT1 : tier1WriteIsolated (forbiddenReadDependProc devAddr) := fun _ _ _ _ _ => rfl
  have hNotT2 : ¬ tier2ReadIndependent (forbiddenReadDependProc devAddr) := by
    intro hT2
    let m1 : Mem := emptyMem
    let m2 : Mem := writeU8 emptyMem devAddr 1
    have hAgree : ∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen → m1 a = m2 a := by
      intro a ha
      have hne : a ≠ devAddr := fun heq => hForb (heq ▸ ha)
      simp [m1, m2, writeU8, beq_false_of_ne hne]
    have hEq := (hT2 bufPtr pktLen m1 m2 hAgree).1
    have hVal : (forbiddenReadDependProc devAddr bufPtr pktLen m1).1 ≠
                (forbiddenReadDependProc devAddr bufPtr pktLen m2).1 := by
      simp [forbiddenReadDependProc, m1, m2, emptyMem, writeU8]
    exact hVal hEq
  have hNotT3 : ¬ tier3AccessesInCpuBuf (forbiddenReadDependProc devAddr) := by
    intro hT3
    have hAcc := hT3 bufPtr pktLen emptyMem (IssuedAccess.read devAddr 1) (List.Mem.head _)
    have hTouch : accessTouchesAddr (IssuedAccess.read devAddr 1) devAddr :=
      ⟨0, Nat.zero_lt_one, by simp⟩
    exact hForb (accessInsideCpuBuf_byte_in_buf hAcc hTouch)
  exact ⟨hT1, hNotT2, hNotT3, ⟨forbiddenReadDependProc devAddr, hT1, hNotT2, hNotT3⟩⟩

/-- Real 4-byte x86_64 machine code that loads 1 byte from `(%rdx)` (forbidden device address)
and returns it directly in `%eax`:
```
0x00: 0F B6 02    movzbl (%rdx), %eax
0x03: C3          retq
``` -/
def forbiddenReadDependX86Bytes : List UInt8 :=
  [0x0F, 0xB6, 0x02, 0xC3]

def forbiddenReadDependDecodedProg : List DecodedMemInstr := [
  ⟨0x00, 0x03, .loadZx8 .rax { base := some .rdx, index := none, disp := none }⟩,
  ⟨0x03, 0x04, .ret⟩
]

private theorem dec_rdep_00 :
    decodeOne 0x00 4 forbiddenReadDependX86Bytes =
      some (⟨0x00, 0x03, .loadZx8 .rax { base := some .rdx, index := none, disp := none }⟩,
        [0xC3]) := rfl
private theorem dec_rdep_03 :
    decodeOne 0x03 4 [0xC3] = some (⟨0x03, 0x04, .ret⟩, []) := rfl

theorem decodeProgram_forbiddenReadDependX86Bytes :
    decodeProgram forbiddenReadDependX86Bytes = some forbiddenReadDependDecodedProg := by
  unfold decodeProgram forbiddenReadDependDecodedProg
  refine decodeLoop_cons_step dec_rdep_00 ?_
  refine decodeLoop_cons_step dec_rdep_03 rfl

private theorem rdep_find_00 : findInstr forbiddenReadDependDecodedProg 0x00 =
    some ⟨0x00, 0x03, .loadZx8 .rax { base := some .rdx, index := none, disp := none }⟩ := rfl
private theorem rdep_find_03 : findInstr forbiddenReadDependDecodedProg 0x03 =
    some ⟨0x03, 0x04, .ret⟩ := rfl

theorem execX86MemAbiLogged_forbiddenReadDependX86
    (bufPtr : BitVec 64) (pktLen : Nat) (devAddr : BitVec 64) (m : Mem) :
    ∃ post : MemAbiPostState,
      execX86MemAbiLogged forbiddenReadDependX86Bytes [] 3
        (mkForbiddenLoadInit bufPtr pktLen devAddr m) =
        some (post, [IssuedAccess.read devAddr 1]) ∧
      post.rax = BitVec.zeroExtend 64 (m devAddr).toBitVec ∧
      post.mem = m := by
  have hSpan : inRangeSpanB devAddr 1 (devAddr, 1#64) = true := inRangeSpanB_self_1 devAddr
  simp only [execX86MemAbiLogged, decodeProgram_forbiddenReadDependX86Bytes]
  rw [stepLog_loadZx8 rdep_find_00]
  have hAddr : evalMemAddr (initMemStateFromAbi [] (mkForbiddenLoadInit bufPtr pktLen devAddr m))
      { base := some .rdx, index := none, disp := none } = devAddr := rfl
  have hRead : readMem8Checked (initMemStateFromAbi [] (mkForbiddenLoadInit bufPtr pktLen devAddr m)) devAddr =
      ((m devAddr).toBitVec, initMemStateFromAbi [] (mkForbiddenLoadInit bufPtr pktLen devAddr m)) := by
    simp only [readMem8Checked, canReadCaller, inAnyRangeSpanB, readU8Bv,
      initMemStateFromAbi, mkForbiddenLoadInit, defaultMemAbiInit, hSpan,
      Bool.or_true, Bool.or_false, Bool.not_true]
  rw [hAddr, hRead]
  rw [stepLog_ret_ok (fuel := 1) rdep_find_03 rfl rfl rfl rfl]
  exact ⟨_, rfl, rfl, rfl⟩

/-- **Real x86_64 Machine-Code Negative Control 2 (`neg_x86_forbidden_read_depend_refuted`)**:
Proves over the real 4-byte x86_64 binary `forbiddenReadDependX86Bytes` (`movzbl (%rdx), %eax; retq`)
that it satisfies Tier 1 (write restriction: `post.mem = m`), yet:
1. **FAILS Tier 2 (read-dependence restriction)**: there exist memories `m1`, `m2` agreeing on every
   byte in `[0x40000#64, 0x40040#64)` whose real x86_64 executions return distinct `rax` values
   (`0#64 ≠ 1#64`).
2. **FAILS Tier 3 (issued-access restriction)**: its instruction-derived `execX86MemLogged` trace
   forcibly emits `IssuedAccess.read 0x50000#64 1` outside `[0x40000#64, 0x40040#64)`. -/
theorem neg_x86_forbidden_read_depend_refuted :
    let devAddr : BitVec 64 := 0x50000#64
    let bufPtr  : BitVec 64 := 0x40000#64
    let pktLen  : Nat := 64
    -- 1. Tier 1 holds (no memory writes):
    (∀ (m : Mem) (post : MemAbiPostState) (acc : List IssuedAccess),
      execX86MemAbiLogged forbiddenReadDependX86Bytes [] 3
        (mkForbiddenLoadInit bufPtr pktLen devAddr m) = some (post, acc) →
        post.mem = m) ∧
    -- 2. Tier 2 FAILS (concrete read-dependence counterexample):
    (¬ ∀ (m1 m2 : Mem) (p1 p2 : MemAbiPostState) (a1 a2 : List IssuedAccess),
      (∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen → m1 a = m2 a) →
      execX86MemAbiLogged forbiddenReadDependX86Bytes [] 3
        (mkForbiddenLoadInit bufPtr pktLen devAddr m1) = some (p1, a1) →
      execX86MemAbiLogged forbiddenReadDependX86Bytes [] 3
        (mkForbiddenLoadInit bufPtr pktLen devAddr m2) = some (p2, a2) →
      p1.rax = p2.rax) ∧
    -- 3. Tier 3 FAILS (instruction-derived trace forcibly contains `IssuedAccess.read 0x50000#64 1`):
    (∃ (n : Nat) (sRet : X86MemExecState) (acc : List IssuedAccess),
      execX86MemLogged forbiddenReadDependX86Bytes n
        (0, initMemStateFromAbi [] (mkForbiddenLoadInit bufPtr pktLen devAddr emptyMem)) sRet acc ∧
      IssuedAccess.read devAddr 1 ∈ acc ∧
      ¬ (∀ x ∈ acc, accessInsideCpuBuf x bufPtr pktLen)) := by
  intro devAddr bufPtr pktLen
  have hForb : ¬ byteInCpuBuf devAddr bufPtr pktLen := by
    intro ⟨_, hlt, _⟩; exact absurd hlt (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro m post acc hExec
    rcases execX86MemAbiLogged_forbiddenReadDependX86 bufPtr pktLen devAddr m with
      ⟨p', hp', _, hMem'⟩
    have hEq := Option.some.inj (hExec.symm.trans hp')
    have hP : post = p' := congrArg Prod.fst hEq
    rw [hP, hMem']
  · intro hT2
    let m1 : Mem := emptyMem
    let m2 : Mem := writeU8 emptyMem devAddr 1
    have hAgree : ∀ a : BitVec 64, byteInCpuBuf a bufPtr pktLen → m1 a = m2 a := by
      intro a ha
      have hne : a ≠ devAddr := fun heq => hForb (heq ▸ ha)
      simp [m1, m2, writeU8, beq_false_of_ne hne]
    rcases execX86MemAbiLogged_forbiddenReadDependX86 bufPtr pktLen devAddr m1 with
      ⟨p1, hp1, hRax1, _⟩
    rcases execX86MemAbiLogged_forbiddenReadDependX86 bufPtr pktLen devAddr m2 with
      ⟨p2, hp2, hRax2, _⟩
    have hRaxEq := hT2 m1 m2 p1 p2 _ _ hAgree hp1 hp2
    rw [hRax1, hRax2] at hRaxEq
    have hNe : BitVec.zeroExtend 64 (m1 devAddr).toBitVec ≠
               BitVec.zeroExtend 64 (m2 devAddr).toBitVec := by
      simp [m1, m2, emptyMem, writeU8]
    exact hNe hRaxEq
  · rcases execX86MemAbiLogged_forbiddenReadDependX86 bufPtr pktLen devAddr emptyMem with
      ⟨post, hExec, _, _⟩
    rcases execX86MemAbiLogged_to_execX86MemLogged hExec with ⟨n, sRet, _, hRel, _, _⟩
    refine ⟨n, sRet, [IssuedAccess.read devAddr 1], hRel, List.Mem.head _, ?_⟩
    intro hAll
    have hIn := hAll _ (List.Mem.head _)
    have hTouch : accessTouchesAddr (IssuedAccess.read devAddr 1) devAddr :=
      ⟨0, Nat.zero_lt_one, by simp⟩
    exact hForb (accessInsideCpuBuf_byte_in_buf hIn hTouch)

/-! ### 9.8 Negative Counterexample 3: Forbidden Write Outside CPU Buffer Refuted
    (`neg_forbidden_write_outside_refuted` & `neg_x86_forbidden_write_outside_refuted`) -/

/-- Functional processor that writes `0xFF` to a forbidden device-owned byte `devAddr` outside
`[bufPtr, bufPtr + pktLen)`. FAILS Tier 1 (write restriction) AND Tier 3 (issued-access restriction). -/
def forbiddenWriteOutsideProc (devAddr : BitVec 64)
    (_bufPtr : BitVec 64) (_pktLen : Nat) (m : Mem) :
    BitVec 64 × Mem × List IssuedAccess :=
  (0#64, writeU8 m devAddr 0xFF, [IssuedAccess.write devAddr 1])

/-- **Negative Control 3 (Functional — `neg_forbidden_write_outside_refuted`)**:
Proves that a processor writing outside `[bufPtr, bufPtr + pktLen)` FAILS Tier 1
(`¬ tier1WriteIsolated`) AND FAILS Tier 3 (`¬ tier3AccessesInCpuBuf`). -/
theorem neg_forbidden_write_outside_refuted :
    let devAddr : BitVec 64 := 0x50000#64
    ¬ tier1WriteIsolated (forbiddenWriteOutsideProc devAddr) ∧
    ¬ tier3AccessesInCpuBuf (forbiddenWriteOutsideProc devAddr) := by
  intro devAddr
  let bufPtr : BitVec 64 := 0x40000#64
  let pktLen : Nat := 64
  have hForb : ¬ byteInCpuBuf devAddr bufPtr pktLen := by
    intro ⟨_, hlt, _⟩; exact absurd hlt (by decide)
  constructor
  · intro hT1
    have hEq := hT1 bufPtr pktLen emptyMem devAddr hForb
    have hNe : (forbiddenWriteOutsideProc devAddr bufPtr pktLen emptyMem).2.1 devAddr ≠
               emptyMem devAddr := by
      simp [forbiddenWriteOutsideProc, writeU8, emptyMem]
    exact hNe hEq
  · intro hT3
    have hAcc := hT3 bufPtr pktLen emptyMem (IssuedAccess.write devAddr 1) (List.Mem.head _)
    have hTouch : accessTouchesAddr (IssuedAccess.write devAddr 1) devAddr :=
      ⟨0, Nat.zero_lt_one, by simp⟩
    exact hForb (accessInsideCpuBuf_byte_in_buf hAcc hTouch)

/-- Real 6-byte x86_64 machine code that writes `0xFF` to `(%rdx)` (forbidden device address)
and returns `0`:
```
0x00: C6 02 FF    movb  $0xff, (%rdx)
0x03: 31 C0       xorl  %eax, %eax
0x05: C3          retq
``` -/
def forbiddenWriteOutsideX86Bytes : List UInt8 :=
  [0xC6, 0x02, 0xFF, 0x31, 0xC0, 0xC3]

def forbiddenWriteOutsideDecodedProg : List DecodedMemInstr := [
  ⟨0x00, 0x03, .store8Imm { base := some .rdx, index := none, disp := none } 0xFF#8⟩,
  ⟨0x03, 0x05, .aluRR .w32 .xor .rax .rax⟩,
  ⟨0x05, 0x06, .ret⟩
]

private theorem dec_wout_00 :
    decodeOne 0x00 6 forbiddenWriteOutsideX86Bytes =
      some (⟨0x00, 0x03, .store8Imm { base := some .rdx, index := none, disp := none } 0xFF#8⟩,
        [0x31, 0xC0, 0xC3]) := rfl
private theorem dec_wout_03 :
    decodeOne 0x03 6 [0x31, 0xC0, 0xC3] =
      some (⟨0x03, 0x05, .aluRR .w32 .xor .rax .rax⟩, [0xC3]) := rfl
private theorem dec_wout_05 :
    decodeOne 0x05 6 [0xC3] = some (⟨0x05, 0x06, .ret⟩, []) := rfl

theorem decodeProgram_forbiddenWriteOutsideX86Bytes :
    decodeProgram forbiddenWriteOutsideX86Bytes = some forbiddenWriteOutsideDecodedProg := by
  unfold decodeProgram forbiddenWriteOutsideDecodedProg
  refine decodeLoop_cons_step dec_wout_00 ?_
  refine decodeLoop_cons_step dec_wout_03 ?_
  refine decodeLoop_cons_step dec_wout_05 rfl

private theorem wout_find_00 : findInstr forbiddenWriteOutsideDecodedProg 0x00 =
    some ⟨0x00, 0x03, .store8Imm { base := some .rdx, index := none, disp := none } 0xFF#8⟩ := rfl
private theorem wout_find_03 : findInstr forbiddenWriteOutsideDecodedProg 0x03 =
    some ⟨0x03, 0x05, .aluRR .w32 .xor .rax .rax⟩ := rfl
private theorem wout_find_05 : findInstr forbiddenWriteOutsideDecodedProg 0x05 =
    some ⟨0x05, 0x06, .ret⟩ := rfl

private theorem stepLog_store8Imm {fuel pc nextPc : Nat} {prog : List DecodedMemInstr}
    {retAddr : BitVec 64} {st : MemState} {ea : MemAddr} {imm : BitVec 8}
    (hf : findInstr prog pc = some ⟨pc, nextPc, .store8Imm ea imm⟩) :
    let addr := evalMemAddr st ea
    execMemLoopLogged (fuel + 1) prog pc retAddr st =
      match execMemLoopLogged fuel prog nextPc retAddr (writeMem8Checked st addr imm) with
      | none => none
      | some (post, restAcc) => some (post, IssuedAccess.write addr 1 :: restAcc) := by
  simp only [execMemLoopLogged, hf, execMemInstr, instrIssuedAccesses, List.cons_append, List.nil_append]

theorem execX86MemAbiLogged_forbiddenWriteOutsideX86
    (bufPtr : BitVec 64) (pktLen : Nat) (devAddr : BitVec 64) (m : Mem) :
    ∃ post : MemAbiPostState,
      execX86MemAbiLogged forbiddenWriteOutsideX86Bytes
        [(bufPtr, BitVec.ofNat 64 pktLen), (devAddr, 1#64)] 4
        (mkForbiddenLoadInit bufPtr pktLen devAddr m) =
        some (post, [IssuedAccess.write devAddr 1]) ∧
      post.rax = 0#64 ∧
      post.mem = writeU8 m devAddr 0xFF := by
  have hSpan : inRangeSpanB devAddr 1 (devAddr, 1#64) = true := inRangeSpanB_self_1 devAddr
  simp only [execX86MemAbiLogged, decodeProgram_forbiddenWriteOutsideX86Bytes]
  rw [stepLog_store8Imm wout_find_00]
  have hAddr : evalMemAddr
      (initMemStateFromAbi [(bufPtr, BitVec.ofNat 64 pktLen), (devAddr, 1#64)]
        (mkForbiddenLoadInit bufPtr pktLen devAddr m))
      { base := some .rdx, index := none, disp := none } = devAddr := rfl
  have hWrite : writeMem8Checked
      (initMemStateFromAbi [(bufPtr, BitVec.ofNat 64 pktLen), (devAddr, 1#64)]
        (mkForbiddenLoadInit bufPtr pktLen devAddr m)) devAddr 0xFF#8 =
      { initMemStateFromAbi [(bufPtr, BitVec.ofNat 64 pktLen), (devAddr, 1#64)]
          (mkForbiddenLoadInit bufPtr pktLen devAddr m) with
        mem := writeU8 m devAddr 0xFF } := by
    simp only [writeMem8Checked, inAnyRangeSpanB, writeU8BvCond,
      initMemStateFromAbi, mkForbiddenLoadInit, defaultMemAbiInit, hSpan,
      Bool.or_true, Bool.or_false, Bool.not_true]
    rfl
  rw [hAddr, hWrite]
  rw [stepLog_xor32_self wout_find_03]
  rw [stepLog_ret_ok (fuel := 1) wout_find_05 rfl rfl rfl rfl]
  exact ⟨_, rfl, rfl, rfl⟩

/-- **Real x86_64 Machine-Code Negative Control 3 (`neg_x86_forbidden_write_outside_refuted`)**:
Proves over the real 6-byte x86_64 binary `forbiddenWriteOutsideX86Bytes`
(`movb $0xff, (%rdx); xorl %eax, %eax; retq`) at `devAddr = 0x50000#64 ∉ [0x40000#64, 0x40040#64)` that:
1. **FAILS Tier 1 (write restriction)**: mutates `post.mem 0x50000#64 = 0xFF ≠ 0 = emptyMem 0x50000#64`,
   refuting `∀ a, ¬ byteInCpuBuf a bufPtr pktLen → post.mem a = emptyMem a`.
2. **FAILS Tier 3 (issued-access restriction)**: its instruction-derived `execX86MemLogged` trace
   forcibly contains `IssuedAccess.write 0x50000#64 1` outside `[0x40000#64, 0x40040#64)`. -/
theorem neg_x86_forbidden_write_outside_refuted :
    let devAddr : BitVec 64 := 0x50000#64
    let bufPtr  : BitVec 64 := 0x40000#64
    let pktLen  : Nat := 64
    let writable : List MemRange := [(bufPtr, BitVec.ofNat 64 pktLen), (devAddr, 1#64)]
    -- 1. Tier 1 FAILS (device-owned byte is mutated):
    (∀ (post : MemAbiPostState) (acc : List IssuedAccess),
      execX86MemAbiLogged forbiddenWriteOutsideX86Bytes writable 4
        (mkForbiddenLoadInit bufPtr pktLen devAddr emptyMem) = some (post, acc) →
        post.mem devAddr = 0xFF ∧
        ¬ (∀ a : BitVec 64, ¬ byteInCpuBuf a bufPtr pktLen → post.mem a = emptyMem a)) ∧
    -- 2. Tier 3 FAILS (instruction-derived trace forcibly contains `IssuedAccess.write 0x50000#64 1`):
    (∃ (n : Nat) (sRet : X86MemExecState) (acc : List IssuedAccess),
      execX86MemLogged forbiddenWriteOutsideX86Bytes n
        (0, initMemStateFromAbi writable (mkForbiddenLoadInit bufPtr pktLen devAddr emptyMem)) sRet acc ∧
      IssuedAccess.write devAddr 1 ∈ acc ∧
      ¬ (∀ x ∈ acc, accessInsideCpuBuf x bufPtr pktLen)) := by
  intro devAddr bufPtr pktLen writable
  have hForb : ¬ byteInCpuBuf devAddr bufPtr pktLen := by
    intro ⟨_, hlt, _⟩; exact absurd hlt (by decide)
  constructor
  · intro post acc hExec
    rcases execX86MemAbiLogged_forbiddenWriteOutsideX86 bufPtr pktLen devAddr emptyMem with
      ⟨p', hp', _, hMem'⟩
    have hEq := Option.some.inj (hExec.symm.trans hp')
    have hP : post = p' := congrArg Prod.fst hEq
    rw [hP, hMem']
    refine ⟨by simp [writeU8], ?_⟩
    intro hT1
    have hPres := hT1 devAddr hForb
    simp [writeU8, emptyMem] at hPres
  · rcases execX86MemAbiLogged_forbiddenWriteOutsideX86 bufPtr pktLen devAddr emptyMem with
      ⟨post, hExec, _, _⟩
    rcases execX86MemAbiLogged_to_execX86MemLogged hExec with ⟨n, sRet, _, hRel, _, _⟩
    refine ⟨n, sRet, [IssuedAccess.write devAddr 1], hRel, List.Mem.head _, ?_⟩
    intro hAll
    have hIn := hAll _ (List.Mem.head _)
    have hTouch : accessTouchesAddr (IssuedAccess.write devAddr 1) devAddr :=
      ⟨0, Nat.zero_lt_one, by simp⟩
    exact hForb (accessInsideCpuBuf_byte_in_buf hIn hTouch)

end X86_64VirtioDmaSem
