import NobleMemSem
import X86_64MemSem
import X86_64LoopInv
import X86_64VirtioDmaSem

/-!
# VirtIO 1.0 Split-Ring TX Hot-Path Formal Proof (`NSSA-3B`)

Pure Lean 4.35 kernel formalization and byte-exact x86_64 soundness proof for the VirtIO 1.0
split-virtqueue **TX hot path** (`QSIZE = 256`, `mask = 255`), importing the adversarial
volatile/DMA memory model (`devOracle : Nat → BitVec 64 → UInt8`), `DescOwner` (`cpu | device`),
`DmaEvent` trace, `SingleCorePollModeHyp`, and zero-red-zone x86_64 semantics directly from
`X86_64VirtioDmaSem`:

1. **Two Real Standalone PIC x86_64 VirtIO 1.0 Split-Ring TX Kernels (0 `.rodata`, 0 relocs, 0 spills, 0 red-zone)**:
   - `virtio_tx_reclaim_used` (**96 bytes**):
     `(used_ring_ptr, owner_table_ptr, last_used_idx_ptr, out_desc_id_ptr)`
     Reads `tx_used->idx` ONCE (`readUsedIdx`), returns `0` if equal to `*last_used_idx` (zero mutations).
     Issues hardware **`lfence` (`0F AE E8`)** (`dmaAcquire`).
     Computes `slot = last_used_idx & 255` and reads `tx_used->ring[slot].id` ONCE (copy-out →
     validate → use, ZERO double-fetch!).
     Validates `id < 256` (`-1` on failure, zero mutations) AND `owner_table[id] == device (1)`
     (`-2` on double-completion / CPU-owned descriptor, zero mutations).
     On valid completion: transitions `owner_table[id] : device (1) → cpu (0)`, advances
     `*last_used_idx = (u16)(last_used_idx + 1)` (exact 16-bit wraparound `65535 → 0`), writes
     `*out_desc_id = id`, and returns `1`.
   - `virtio_tx_submit_avail` (**84 bytes**):
     `(avail_ring_ptr, owner_table_ptr, shadow_avail_idx_ptr, desc_id)`
     Validates `desc_id < 256` (unsigned: rejects `< 0` and `≥ 256` → `-1`, zero mutations) AND
     `owner_table[desc_id] == cpu (0)` (`-2`, zero mutations).
     Transitions `owner_table[desc_id] : cpu (0) → device (1)`, computes
     `slot = (*shadow_avail_idx) & 255`, writes `tx_avail->ring[slot] = (u16)desc_id` (`writeAvailRing`),
     issues hardware **`sfence` (`0F AE F8`)** (`dmaReleaseBarrier`) STRICTLY BEFORE writing
     `tx_avail->idx = (u16)(avail_idx + 1)` (`writeAvailIdx`, exact 16-bit wraparound `65535 → 0`),
     updates `*shadow_avail_idx = (u16)(avail_idx + 1)`, and returns `1`.

2. **Flagship Pure-Kernel Theorems (0 `sorryAx`, 0 native axioms, `nanoda_bin` 8 MiB stack + `leanchecker-paranoid --fresh` PASS)**:
   - `virtio_tx_reclaim_used_sound` & `virtio_tx_reclaim_used_is_safe`
   - `virtio_tx_submit_avail_sound` & `virtio_tx_submit_avail_is_safe`
   - `virtio_tx_full_cycle_ownership_conserved`
   - `tx_double_fetch_buggy_refuted`
   - `tx_submit_missing_sfence_refuted`
   - `tx_reclaim_wraparound_65535_to_0` & `tx_submit_wraparound_65535_to_0`
-/

namespace X86_64VirtioTxSem

open NobleMemSem X86_64MemSem X86_64LoopInv X86_64VirtioDmaSem

/-! ## 1. TX Split-Ring Memory Layout Constants -/

def TX_LAST_USED_BYTES   : BitVec 64 := 8#64 -- 1 * u64: [last_used_idx]
def TX_OUT_DESC_ID_BYTES : BitVec 64 := 8#64 -- 1 * u64: [out_desc_id]

/-! ## 2. Local Single-Step Reduction & Arithmetic Helpers (`nanoda_bin` 8 MiB stack safe) -/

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

private theorem step_cmp32Imm {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    {lhs : Reg} {imm : BitVec 32}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .cmp32Imm lhs imm⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with memSt := { st.memSt with flags := subFlags (getReg32 st.memSt lhs) imm } } := by
  simp only [execVirtioDmaLoop, hf, execVirtioDmaInstr]

private theorem step_lfence {cfg : DmaConfig} {fuel pc nextPc : Nat}
    {prog : List DecodedVirtioInstr} {retAddr : BitVec 64} {st : DmaState}
    (hf : findVirtioInstr prog pc = some ⟨pc, nextPc, .lfence⟩) :
    execVirtioDmaLoop cfg (fuel + 1) prog pc retAddr st =
      execVirtioDmaLoop cfg fuel prog nextPc retAddr
        { st with traceRev := .dmaAcquire :: st.traceRev } := by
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

private theorem decodeVirtioDmaLoop_step {f pc totalLen : Nat} {b : UInt8} {bs rest : List UInt8}
    {di : DecodedVirtioInstr} {tail : List DecodedVirtioInstr}
    (h1 : decodeVirtioDmaInstrAt pc totalLen (b :: bs) = some (di, rest))
    (h2 : decodeVirtioDmaLoop f di.nextPc totalLen rest = some tail) :
    decodeVirtioDmaLoop (f + 1) pc totalLen (b :: bs) = some (di :: tail) := by
  simp only [decodeVirtioDmaLoop, h1, h2]

/-! ### Range, Disjointness, Memory & BitVec Helpers -/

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

private theorem writeU8_eq (m : Mem) (a : BitVec 64) (v : UInt8) :
    writeU8 m a v a = v := by simp [writeU8]

private theorem writeU8_ne (m : Mem) (a b : BitVec 64) (v : UInt8) (hne : b ≠ a) :
    writeU8 m a v b = m b := by
  have hb : (b == a) = false := beq_false_of_ne hne
  simp [writeU8, hb]

private theorem writeU8Bv_eq (m : Mem) (a : BitVec 64) (v : BitVec 8) :
    writeU8Bv m a v a = UInt8.ofBitVec v := writeU8_eq m a _

private theorem writeU8Bv_ne (m : Mem) (a b : BitVec 64) (v : BitVec 8) (hne : b ≠ a) :
    writeU8Bv m a v b = m b := writeU8_ne m a b _ hne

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

private theorem readU32_writeU32_self (m : Mem) (a : BitVec 64) (v : BitVec 32) :
    readU32 (writeU32 m a v) a = v := by
  unfold readU32 writeU32
  have h01 : a ≠ a + 1#64 := by bv_omega
  have h02 : a ≠ a + 2#64 := by bv_omega
  have h03 : a ≠ a + 3#64 := by bv_omega
  have h12 : a + 1#64 ≠ a + 2#64 := by bv_omega
  have h13 : a + 1#64 ≠ a + 3#64 := by bv_omega
  have h23 : a + 2#64 ≠ a + 3#64 := by bv_omega
  rw [writeU8Bv_ne _ (a + 3#64) a _ h03,
      writeU8Bv_ne _ (a + 2#64) a _ h02,
      writeU8Bv_ne _ (a + 1#64) a _ h01,
      writeU8Bv_eq,
      writeU8Bv_ne _ (a + 3#64) (a + 1#64) _ h13,
      writeU8Bv_ne _ (a + 2#64) (a + 1#64) _ h12,
      writeU8Bv_eq,
      writeU8Bv_ne _ (a + 3#64) (a + 2#64) _ h23,
      writeU8Bv_eq,
      writeU8Bv_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, getLsbD_bv_shl, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have h8  : (8#32  : BitVec 32).toNat = 8  := rfl
  have h16 : (16#32 : BitVec 32).toNat = 16 := rfl
  have h24 : (24#32 : BitVec 32).toNat = 24 := rfl
  rw [h8, h16, h24]
  by_cases c0 : i < 8
  · simp [c0, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
  · by_cases c1 : i < 16
    · simp [c0, show 8 ≤ i by omega, show i - 8 < 8 by omega, show i - 8 < 32 by omega,
        show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega,
          show 16 ≤ i by omega, show i - 16 < 8 by omega, show i - 16 < 32 by omega,
          show ¬ (24 ≤ i) by omega, show 16 + (i - 16) = i by omega]
      · simp [c0, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega,
          show 16 ≤ i by omega, show ¬ (i - 16 < 8) by omega,
          show 24 ≤ i by omega, show i - 24 < 8 by omega, show i - 24 < 32 by omega,
          show 24 + (i - 24) = i by omega]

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
  have h8  : (8#64  : BitVec 64).toNat = 8  := rfl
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

private theorem signExt32To64_neg1 : signExt32To64 0xffffffff = (-1 : BitVec 64) := by decide
private theorem signExt32To64_neg2 : signExt32To64 0xfffffffe = (-2 : BitVec 64) := by decide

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

/-! ## 3. Real Standalone PIC x86_64 TX Machine Binaries & Factored Decode Proofs -/

/-- TX Kernel 1: `virtio_tx_reclaim_used` (**96 bytes** standalone PIC x86_64,
0 `.rodata`, 0 relocs, 0 stack spills, 0 callee-saved clobbers, `lfence` DMA acquire,
copy-out → validate → use with ZERO double-fetch!). -/
def virtioTxReclaimUsedBytes : List UInt8 :=
  [ 0x0f, 0xb7, 0x47, 0x02,                   -- 0x00: movzwl 2(%rdi), %eax
    0x44, 0x0f, 0xb7, 0x02,                   -- 0x04: movzwl (%rdx), %r8d
    0x44, 0x39, 0xc0,                         -- 0x08: cmpl   %r8d, %eax
    0x74, 0x40,                               -- 0x0b: je     0x4d
    0x0f, 0xae, 0xe8,                         -- 0x0d: lfence
    0x45, 0x89, 0xc1,                         -- 0x10: movl   %r8d, %r9d
    0x41, 0x81, 0xe1, 0xff, 0x00, 0x00, 0x00, -- 0x13: andl   $0xff, %r9d
    0x46, 0x8b, 0x54, 0xcf, 0x04,             -- 0x1a: movl   4(%rdi,%r9,8), %r10d
    0x41, 0x81, 0xfa, 0x00, 0x01, 0x00, 0x00, -- 0x1f: cmpl   $0x100, %r10d
    0x73, 0x28,                               -- 0x26: jae    0x50
    0x42, 0x0f, 0xb6, 0x04, 0x16,             -- 0x28: movzbl (%rsi,%r10), %eax
    0x83, 0xf8, 0x01,                         -- 0x2d: cmpl   $1, %eax
    0x75, 0x26,                               -- 0x30: jne    0x58
    0x42, 0xc6, 0x04, 0x16, 0x00,             -- 0x32: movb   $0, (%rsi,%r10)
    0x41, 0xff, 0xc0,                         -- 0x37: incl   %r8d
    0x41, 0x81, 0xe0, 0xff, 0xff, 0x00, 0x00, -- 0x3a: andl   $0xffff, %r8d
    0x4c, 0x89, 0x02,                         -- 0x41: movq   %r8, (%rdx)
    0x4c, 0x89, 0x11,                         -- 0x44: movq   %r10, (%rcx)
    0xb8, 0x01, 0x00, 0x00, 0x00,             -- 0x47: movl   $1, %eax
    0xc3,                                     -- 0x4c: retq
    0x31, 0xc0,                               -- 0x4d: xorl   %eax, %eax
    0xc3,                                     -- 0x4f: retq
    0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, -- 0x50: movq   $-1, %rax
    0xc3,                                     -- 0x57: retq
    0x48, 0xc7, 0xc0, 0xfe, 0xff, 0xff, 0xff, -- 0x58: movq   $-2, %rax
    0xc3 ]                                    -- 0x5f: retq

/-- TX Kernel 2: `virtio_tx_submit_avail` (**84 bytes** standalone PIC x86_64,
0 `.rodata`, 0 relocs, 0 stack spills, 0 callee-saved clobbers, `sfence` DMA release barrier). -/
def virtioTxSubmitAvailBytes : List UInt8 :=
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

/-- Adversarial Negative Control 1 (**101 bytes**): buggy double-fetch variant of
`virtio_tx_reclaim_used` that re-reads `tx_used->ring[slot].id` at `0x44` AFTER validating `id < 256`! -/
def virtioTxReclaimDoubleFetchBuggyBytes : List UInt8 :=
  [ 0x0f, 0xb7, 0x47, 0x02,                   -- 0x00: movzwl 2(%rdi), %eax
    0x44, 0x0f, 0xb7, 0x02,                   -- 0x04: movzwl (%rdx), %r8d
    0x44, 0x39, 0xc0,                         -- 0x08: cmpl   %r8d, %eax
    0x74, 0x45,                               -- 0x0b: je     0x52
    0x0f, 0xae, 0xe8,                         -- 0x0d: lfence
    0x45, 0x89, 0xc1,                         -- 0x10: movl   %r8d, %r9d
    0x41, 0x81, 0xe1, 0xff, 0x00, 0x00, 0x00, -- 0x13: andl   $0xff, %r9d
    0x46, 0x8b, 0x54, 0xcf, 0x04,             -- 0x1a: movl   4(%rdi,%r9,8), %r10d (FETCH #1)
    0x41, 0x81, 0xfa, 0x00, 0x01, 0x00, 0x00, -- 0x1f: cmpl   $0x100, %r10d
    0x73, 0x2d,                               -- 0x26: jae    0x55
    0x42, 0x0f, 0xb6, 0x04, 0x16,             -- 0x28: movzbl (%rsi,%r10), %eax
    0x83, 0xf8, 0x01,                         -- 0x2d: cmpl   $1, %eax
    0x75, 0x2b,                               -- 0x30: jne    0x5d
    0x42, 0xc6, 0x04, 0x16, 0x00,             -- 0x32: movb   $0, (%rsi,%r10)
    0x41, 0xff, 0xc0,                         -- 0x37: incl   %r8d
    0x41, 0x81, 0xe0, 0xff, 0xff, 0x00, 0x00, -- 0x3a: andl   $0xffff, %r8d
    0x4c, 0x89, 0x02,                         -- 0x41: movq   %r8, (%rdx)
    0x46, 0x8b, 0x54, 0xcf, 0x04,             -- 0x44: movl   4(%rdi,%r9,8), %r10d (BUGGY FETCH #2!)
    0x4c, 0x89, 0x11,                         -- 0x49: movq   %r10, (%rcx)
    0xb8, 0x01, 0x00, 0x00, 0x00,             -- 0x4c: movl   $1, %eax
    0xc3,                                     -- 0x51: retq
    0x31, 0xc0,                               -- 0x52: xorl   %eax, %eax
    0xc3,                                     -- 0x54: retq
    0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, -- 0x55: movq   $-1, %rax
    0xc3,                                     -- 0x5c: retq
    0x48, 0xc7, 0xc0, 0xfe, 0xff, 0xff, 0xff, -- 0x5d: movq   $-2, %rax
    0xc3 ]                                    -- 0x64: retq

/-- Adversarial Negative Control 2 (**84 bytes**): `virtio_tx_submit_avail` with `sfence`
(`0F AE F8` at `0x29`) tampered to `nop; nop; nop` (`90 90 90`). -/
def virtioTxSubmitNoSfenceBuggyBytes : List UInt8 :=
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

/-- Decoded instruction list for `virtioTxReclaimUsedBytes` (26 instructions, 96 bytes). -/
def txReclaimDecoded : List DecodedVirtioInstr :=
  [ ⟨0x00, 0x04, .loadZx16 .rax { base := some .rdi, index := none, disp := some 2#64 }⟩,
    ⟨0x04, 0x08, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩,
    ⟨0x08, 0x0b, .cmp32RR .rax .r8⟩,
    ⟨0x0b, 0x0d, .jcc .e 0x4d⟩,
    ⟨0x0d, 0x10, .lfence⟩,
    ⟨0x10, 0x13, .mov32RR .r9 .r8⟩,
    ⟨0x13, 0x1a, .and32Imm .r9 0xff#32⟩,
    ⟨0x1a, 0x1f, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩,
    ⟨0x1f, 0x26, .cmp32Imm .r10 0x100#32⟩,
    ⟨0x26, 0x28, .jcc .ae 0x50⟩,
    ⟨0x28, 0x2d, .loadZx8 .rax { base := some .rsi, index := some (.r10, 0), disp := none }⟩,
    ⟨0x2d, 0x30, .cmp32Imm .rax 1#32⟩,
    ⟨0x30, 0x32, .jcc .ne 0x58⟩,
    ⟨0x32, 0x37, .store8Imm { base := some .rsi, index := some (.r10, 0), disp := none } 0#8⟩,
    ⟨0x37, 0x3a, .inc32R .r8⟩,
    ⟨0x3a, 0x41, .and32Imm .r8 0xffff#32⟩,
    ⟨0x41, 0x44, .store64 { base := some .rdx, index := none, disp := none } .r8⟩,
    ⟨0x44, 0x47, .store64 { base := some .rcx, index := none, disp := none } .r10⟩,
    ⟨0x47, 0x4c, .mov32Imm .rax 1#32⟩,
    ⟨0x4c, 0x4d, .ret⟩,
    ⟨0x4d, 0x4f, .xor32RR .rax .rax⟩,
    ⟨0x4f, 0x50, .ret⟩,
    ⟨0x50, 0x57, .mov64Imm .rax (signExt32To64 0xffffffff)⟩,
    ⟨0x57, 0x58, .ret⟩,
    ⟨0x58, 0x5f, .mov64Imm .rax (signExt32To64 0xfffffffe)⟩,
    ⟨0x5f, 0x60, .ret⟩ ]

/-! ### Factored Per-Instruction Decode Theorems for `virtio_tx_reclaim_used` (`nanoda_bin` 8 MiB stack safe) -/

private theorem dec_tr00 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x00 96 (0x0f :: 0xb7 :: 0x47 :: 0x02 :: rest) =
      some (⟨0x00, 0x04, .loadZx16 .rax { base := some .rdi, index := none, disp := some 2#64 }⟩, rest) := rfl
private theorem dec_tr04 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x04 96 (0x44 :: 0x0f :: 0xb7 :: 0x02 :: rest) =
      some (⟨0x04, 0x08, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩, rest) := rfl
private theorem dec_tr08 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x08 96 (0x44 :: 0x39 :: 0xc0 :: rest) =
      some (⟨0x08, 0x0b, .cmp32RR .rax .r8⟩, rest) := rfl
private theorem dec_tr0b (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x0b 96 (0x74 :: 0x40 :: rest) =
      some (⟨0x0b, 0x0d, .jcc .e 0x4d⟩, rest) := rfl
private theorem dec_tr0d (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x0d 96 (0x0f :: 0xae :: 0xe8 :: rest) =
      some (⟨0x0d, 0x10, .lfence⟩, rest) := rfl
private theorem dec_tr10 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x10 96 (0x45 :: 0x89 :: 0xc1 :: rest) =
      some (⟨0x10, 0x13, .mov32RR .r9 .r8⟩, rest) := rfl
private theorem dec_tr13 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x13 96 (0x41 :: 0x81 :: 0xe1 :: 0xff :: 0x00 :: 0x00 :: 0x00 :: rest) =
      some (⟨0x13, 0x1a, .and32Imm .r9 0xff#32⟩, rest) := rfl
private theorem dec_tr1a (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x1a 96 (0x46 :: 0x8b :: 0x54 :: 0xcf :: 0x04 :: rest) =
      some (⟨0x1a, 0x1f, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩, rest) := rfl
private theorem dec_tr1f (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x1f 96 (0x41 :: 0x81 :: 0xfa :: 0x00 :: 0x01 :: 0x00 :: 0x00 :: rest) =
      some (⟨0x1f, 0x26, .cmp32Imm .r10 0x100#32⟩, rest) := rfl
private theorem dec_tr26 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x26 96 (0x73 :: 0x28 :: rest) =
      some (⟨0x26, 0x28, .jcc .ae 0x50⟩, rest) := rfl
private theorem dec_tr28 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x28 96 (0x42 :: 0x0f :: 0xb6 :: 0x04 :: 0x16 :: rest) =
      some (⟨0x28, 0x2d, .loadZx8 .rax { base := some .rsi, index := some (.r10, 0), disp := none }⟩, rest) := rfl
private theorem dec_tr2d (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x2d 96 (0x83 :: 0xf8 :: 0x01 :: rest) =
      some (⟨0x2d, 0x30, .cmp32Imm .rax 1#32⟩, rest) := rfl
private theorem dec_tr30 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x30 96 (0x75 :: 0x26 :: rest) =
      some (⟨0x30, 0x32, .jcc .ne 0x58⟩, rest) := rfl
private theorem dec_tr32 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x32 96 (0x42 :: 0xc6 :: 0x04 :: 0x16 :: 0x00 :: rest) =
      some (⟨0x32, 0x37, .store8Imm { base := some .rsi, index := some (.r10, 0), disp := none } 0#8⟩, rest) := rfl
private theorem dec_tr37 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x37 96 (0x41 :: 0xff :: 0xc0 :: rest) =
      some (⟨0x37, 0x3a, .inc32R .r8⟩, rest) := rfl
private theorem dec_tr3a (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x3a 96 (0x41 :: 0x81 :: 0xe0 :: 0xff :: 0xff :: 0x00 :: 0x00 :: rest) =
      some (⟨0x3a, 0x41, .and32Imm .r8 0xffff#32⟩, rest) := rfl
private theorem dec_tr41 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x41 96 (0x4c :: 0x89 :: 0x02 :: rest) =
      some (⟨0x41, 0x44, .store64 { base := some .rdx, index := none, disp := none } .r8⟩, rest) := rfl
private theorem dec_tr44 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x44 96 (0x4c :: 0x89 :: 0x11 :: rest) =
      some (⟨0x44, 0x47, .store64 { base := some .rcx, index := none, disp := none } .r10⟩, rest) := rfl
private theorem dec_tr47 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x47 96 (0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: rest) =
      some (⟨0x47, 0x4c, .mov32Imm .rax 1#32⟩, rest) := rfl
private theorem dec_tr4c (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x4c 96 (0xc3 :: rest) = some (⟨0x4c, 0x4d, .ret⟩, rest) := rfl
private theorem dec_tr4d (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x4d 96 (0x31 :: 0xc0 :: rest) =
      some (⟨0x4d, 0x4f, .xor32RR .rax .rax⟩, rest) := rfl
private theorem dec_tr4f (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x4f 96 (0xc3 :: rest) = some (⟨0x4f, 0x50, .ret⟩, rest) := rfl
private theorem dec_tr50 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x50 96 (0x48 :: 0xc7 :: 0xc0 :: 0xff :: 0xff :: 0xff :: 0xff :: rest) =
      some (⟨0x50, 0x57, .mov64Imm .rax (signExt32To64 0xffffffff)⟩, rest) := rfl
private theorem dec_tr57 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x57 96 (0xc3 :: rest) = some (⟨0x57, 0x58, .ret⟩, rest) := rfl
private theorem dec_tr58 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x58 96 (0x48 :: 0xc7 :: 0xc0 :: 0xfe :: 0xff :: 0xff :: 0xff :: rest) =
      some (⟨0x58, 0x5f, .mov64Imm .rax (signExt32To64 0xfffffffe)⟩, rest) := rfl
private theorem dec_tr5f (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x5f 96 (0xc3 :: rest) = some (⟨0x5f, 0x60, .ret⟩, rest) := rfl

theorem decodeVirtioDmaProgram_tx_reclaim :
    decodeVirtioDmaProgram virtioTxReclaimUsedBytes = some txReclaimDecoded := by
  unfold decodeVirtioDmaProgram virtioTxReclaimUsedBytes txReclaimDecoded
  change decodeVirtioDmaLoop 96 0 96 _ = some _
  apply decodeVirtioDmaLoop_step (dec_tr00 _)
  apply decodeVirtioDmaLoop_step (dec_tr04 _)
  apply decodeVirtioDmaLoop_step (dec_tr08 _)
  apply decodeVirtioDmaLoop_step (dec_tr0b _)
  apply decodeVirtioDmaLoop_step (dec_tr0d _)
  apply decodeVirtioDmaLoop_step (dec_tr10 _)
  apply decodeVirtioDmaLoop_step (dec_tr13 _)
  apply decodeVirtioDmaLoop_step (dec_tr1a _)
  apply decodeVirtioDmaLoop_step (dec_tr1f _)
  apply decodeVirtioDmaLoop_step (dec_tr26 _)
  apply decodeVirtioDmaLoop_step (dec_tr28 _)
  apply decodeVirtioDmaLoop_step (dec_tr2d _)
  apply decodeVirtioDmaLoop_step (dec_tr30 _)
  apply decodeVirtioDmaLoop_step (dec_tr32 _)
  apply decodeVirtioDmaLoop_step (dec_tr37 _)
  apply decodeVirtioDmaLoop_step (dec_tr3a _)
  apply decodeVirtioDmaLoop_step (dec_tr41 _)
  apply decodeVirtioDmaLoop_step (dec_tr44 _)
  apply decodeVirtioDmaLoop_step (dec_tr47 _)
  apply decodeVirtioDmaLoop_step (dec_tr4c _)
  apply decodeVirtioDmaLoop_step (dec_tr4d _)
  apply decodeVirtioDmaLoop_step (dec_tr4f _)
  apply decodeVirtioDmaLoop_step (dec_tr50 _)
  apply decodeVirtioDmaLoop_step (dec_tr57 _)
  apply decodeVirtioDmaLoop_step (dec_tr58 _)
  apply decodeVirtioDmaLoop_step (dec_tr5f _)
  rfl

theorem virtioTxSubmitAvailBytes_eq_recycle :
    virtioTxSubmitAvailBytes = virtioRxRecycleAvailBytes := rfl

theorem virtioTxSubmitNoSfenceBuggyBytes_eq_recycle :
    virtioTxSubmitNoSfenceBuggyBytes = virtioRxRecycleNoSfenceBuggyBytes := rfl

/-! ## 4. Flagship Theorem 1: `virtio_tx_reclaim_used_sound` -/

/-- Memory-layout & single-core poll-mode precondition for `virtio_tx_reclaim_used`. -/
def virtioTxReclaimPrecond (init : MemAbiInitState) (pollHyp : SingleCorePollModeHyp) : Prop :=
  let usedR     : MemRange := (init.rdi, USED_RING_BYTES)
  let ownerR    : MemRange := (init.rsi, OWNER_TABLE_BYTES)
  let lastUsedR : MemRange := (init.rdx, TX_LAST_USED_BYTES)
  let outIdR    : MemRange := (init.rcx, TX_OUT_DESC_ID_BYTES)
  let rzR       : MemRange := (init.rsp0 - 128#64, 128#64)
  pollHyp.valid ∧
  init.readable = [usedR] ∧
  noWrapB usedR = true ∧
  noWrapB ownerR = true ∧
  noWrapB lastUsedR = true ∧
  noWrapB outIdR = true ∧
  noWrapB rzR = true ∧
  rangesDisjointB usedR ownerR = true ∧
  rangesDisjointB usedR lastUsedR = true ∧
  rangesDisjointB usedR outIdR = true ∧
  rangesDisjointB ownerR lastUsedR = true ∧
  rangesDisjointB ownerR outIdR = true ∧
  rangesDisjointB lastUsedR outIdR = true ∧
  rangesDisjointB usedR rzR = true ∧
  rangesDisjointB ownerR rzR = true ∧
  rangesDisjointB lastUsedR rzR = true ∧
  rangesDisjointB outIdR rzR = true

/-- Top-level DMA safety property for any candidate `virtio_tx_reclaim_used` binary:
under ANY adversarial `devOracle`, zero double-fetch holds, `lfence` acquire ordering holds,
AND whenever it returns `1` (`VALID_TX_RECLAIM`), the committed `*out_desc_id < 256`! -/
def virtioTxReclaimUsedSafe (bytes : List UInt8) : Prop :=
  ∀ (init : MemAbiInitState) (devOracle : Nat → BitVec 64 → UInt8)
    (pollHyp : SingleCorePollModeHyp),
    virtioTxReclaimPrecond init pollHyp →
    let cfg : DmaConfig :=
      { usedRingBase := some init.rdi, availRingBase := none,
        mmioNotifyAddr := none, devOracle := devOracle }
    let writable : List MemRange :=
      [(init.rsi, OWNER_TABLE_BYTES), (init.rdx, TX_LAST_USED_BYTES), (init.rcx, TX_OUT_DESC_ID_BYTES)]
    ∃ post : DmaPostState,
      execVirtioDmaAbi cfg bytes writable 32 init = some post ∧
      zeroDoubleFetch post.trace ∧
      dmaAcquireOrdered post.trace ∧
      (post.abi.rax = 1#64 → (readU64 post.abi.mem init.rcx).toNat < 256)

/-- **Flagship Theorem 1 (`virtio_tx_reclaim_used_sound`)**:
For EVERY universally quantified System V AMD64 initial state `init` (arbitrary GPRs, arbitrary
poison flags, arbitrary CPU memory `mem0`), EVERY adversarial device oracle
`devOracle : Nat → BitVec 64 → UInt8`, and EVERY valid `SingleCorePollModeHyp`:
1. Zero double-fetch (`tx_used.idx` and `tx_used.ring[slot].id` each read AT MOST ONCE!)
   and strict `lfence` (`dmaAcquire`) ordering before element reads.
2. Exact 4-way behavior:
   - empty (`usedIdx = lastUsed`) → returns `0`, zero mutations, `dmaReadSeq = 1`
   - invalid `id >= 256` → returns `-1`, zero mutations, `dmaReadSeq = 2`
   - invalid `owner[id] != device (1)` → returns `-2`, zero mutations, `dmaReadSeq = 2`
   - valid completion → returns `1`, flips ONLY `owner_table[id] : 1 → 0` (`device → cpu`),
     advances `*last_used_idx` with exact 16-bit wraparound `(lastUsed + 1) % 65536` (`65535 → 0`),
     writes validated `id < 256` into `*out_desc_id`, `dmaReadSeq = 2`.
3. Frame preservation outside `[owner_table, last_used_idx, out_desc_id]`, all 6 callee-saved GPRs
   + `rsp = rsp0 + 8` strictly preserved, zero red-zone accesses! -/
theorem virtio_tx_reclaim_used_sound
    (init : MemAbiInitState)
    (devOracle : Nat → BitVec 64 → UInt8)
    (pollHyp : SingleCorePollModeHyp)
    (hpre : virtioTxReclaimPrecond init pollHyp) :
    let usedBase := init.rdi
    let ownerBase := init.rsi
    let lastUsedBase := init.rdx
    let outDescIdBase := init.rcx
    let cfg : DmaConfig :=
      { usedRingBase := some usedBase, availRingBase := none,
        mmioNotifyAddr := none, devOracle := devOracle }
    let writable : List MemRange :=
      [(ownerBase, OWNER_TABLE_BYTES), (lastUsedBase, TX_LAST_USED_BYTES),
       (outDescIdBase, TX_OUT_DESC_ID_BYTES)]
    let lastUsed := readU16 init.mem0 lastUsedBase
    let usedIdx := readU16 (devOracle 0) (usedBase + 2#64)
    let slot := lastUsed.toNat % 256
    let idAddr := usedBase + BitVec.ofNat 64 (4 + 8 * slot)
    let elemId := readU32 (devOracle 1) idAddr
    ∃ post : DmaPostState,
      execVirtioDmaAbi cfg virtioTxReclaimUsedBytes writable 32 init = some post ∧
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
        post.abi.rax = (-1 : BitVec 64) ∧ post.abi.mem = init.mem0 ∧ post.dmaReadSeq = 2) ∧
      (usedIdx ≠ lastUsed → elemId.toNat < 256 →
        init.mem0 (ownerBase + BitVec.zeroExtend 64 elemId) ≠ 1 →
        post.abi.rax = (-2 : BitVec 64) ∧ post.abi.mem = init.mem0 ∧ post.dmaReadSeq = 2) ∧
      (usedIdx ≠ lastUsed → ∀ hIdLt : elemId.toNat < 256,
        init.mem0 (ownerBase + BitVec.zeroExtend 64 elemId) = 1 →
        post.abi.rax = 1#64 ∧
        post.dmaReadSeq = 2 ∧
        post.trace = [.readUsedIdx (usedBase + 2#64) usedIdx,
                      .dmaAcquire,
                      .readUsedElem slot .id idAddr elemId] ∧
        post.abi.mem (ownerBase + BitVec.zeroExtend 64 elemId) = 0 ∧
        (∀ j : Fin 256, j.val ≠ elemId.toNat →
          post.abi.mem (ownerBase + BitVec.ofNat 64 j.val) =
            init.mem0 (ownerBase + BitVec.ofNat 64 j.val)) ∧
        ownerTableOf post.abi.mem ownerBase =
          updateOwner (ownerTableOf init.mem0 ownerBase) ⟨elemId.toNat, hIdLt⟩ .cpu ∧
        readU64 post.abi.mem lastUsedBase = BitVec.ofNat 64 ((lastUsed.toNat + 1) % 65536) ∧
        readU64 post.abi.mem outDescIdBase = BitVec.zeroExtend 64 elemId ∧
        (readU64 post.abi.mem outDescIdBase).toNat < 256) := by
  intro usedBase ownerBase lastUsedBase outDescIdBase cfg writable lastUsed usedIdx slot idAddr elemId
  rcases hpre with
    ⟨_, hrd, hnwU, hnwO, hnwL, hnwI, hnwRZ,
     hdUO, hdUL, hdUI, hdOL, hdOI, hdLI, hdURZ, hdORZ, hdLRZ, hdIRZ⟩
  let usedR     : MemRange := (usedBase, USED_RING_BYTES)
  let ownerR    : MemRange := (ownerBase, OWNER_TABLE_BYTES)
  let lastUsedR : MemRange := (lastUsedBase, TX_LAST_USED_BYTES)
  let outIdR    : MemRange := (outDescIdBase, TX_OUT_DESC_ID_BYTES)
  let rzR       : MemRange := (init.rsp0 - 128#64, 128#64)
  have hInU_idx : inRangeSpanB (usedBase + 2#64) 2 usedR = true :=
    inRangeSpanB_add_of_bounds usedBase 2 2 2052 (by omega) (by omega)
  have hNotRZ_idx : inRangeSpanB (usedBase + 2#64) 2 rzR = false :=
    not_inRangeSpanB_of_disjoint usedR rzR _ 2 (by omega) (by omega) hnwU hnwRZ hdURZ hInU_idx
  have hOff_idx : (usedBase + 2#64 - usedBase).toNat = 2 := by
    have : usedBase + 2#64 - usedBase = 2#64 := by bv_omega
    rw [this]; rfl
  have hInL_2 : inRangeSpanB lastUsedBase 2 lastUsedR = true := by
    have h := inRangeSpanB_add_of_bounds lastUsedBase 0 2 8 (by omega) (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  have hNotU_l2 : inRangeSpanB lastUsedBase 2 usedR = false :=
    not_inRangeSpanB_of_disjoint lastUsedR usedR _ 2 (by omega) (by omega) hnwL hnwU
      (rangesDisjointB_symm usedR lastUsedR hdUL) hInL_2
  have hNotRZ_l2 : inRangeSpanB lastUsedBase 2 rzR = false :=
    not_inRangeSpanB_of_disjoint lastUsedR rzR _ 2 (by omega) (by omega) hnwL hnwRZ hdLRZ hInL_2
  have hdec := decodeVirtioDmaProgram_tx_reclaim
  -- Steps 0..2: load tx_used->idx, load *last_used_idx, cmpl
  have hStep012 : ∀ f,
      execVirtioDmaLoop cfg (f + 4) txReclaimDecoded 0x00 init.retAddr (initDmaState writable init) =
      let st3 : DmaState :=
        { memSt := { initMemStateFromAbi writable init with
                     rax := BitVec.zeroExtend 64 usedIdx,
                     r8  := BitVec.zeroExtend 64 lastUsed,
                     flags := subFlags (BitVec.zeroExtend 32 usedIdx) (BitVec.zeroExtend 32 lastUsed) },
          dmaReadSeq := 1,
          traceRev := [.readUsedIdx (usedBase + 2#64) usedIdx],
          redZoneClean := true }
      execVirtioDmaLoop cfg (f + 1) txReclaimDecoded 0x0b init.retAddr st3 := by
    intro f
    rw [show f + 4 = (f + 3) + 1 by omega]
    rw [step_loadZx16 (by rfl : findVirtioInstr txReclaimDecoded 0x00 =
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
    rw [step_loadZx16 (by rfl : findVirtioInstr txReclaimDecoded 0x04 =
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
        isRedZoneAccess, canReadCaller, writable, inAnyRangeSpanB, hInL_2, hNotU_l2, hNotRZ_l2,
        Bool.or_false, Bool.or_true, Bool.true_or, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte, lastUsedBase, lastUsed, usedR, lastUsedR, rzR]
    dsimp only; rw [hread2]
    rw [show f + 2 = (f + 1) + 1 by omega]
    rw [step_cmp32RR (by rfl : findVirtioInstr txReclaimDecoded 0x08 =
          some ⟨0x08, 0x0b, .cmp32RR .rax .r8⟩)]
    simp only [setReg64, getReg32, getReg64, extract32_zext64_16]
  -- Split on empty ring (`usedIdx = lastUsed`)
  by_cases hEmpty : usedIdx = lastUsed
  · -- Case 1: Empty ring -> return 0
    have hEq32 : (BitVec.zeroExtend 32 usedIdx == BitVec.zeroExtend 32 lastUsed) = true := by
      rw [hEmpty]; simp
    have hExec : execVirtioDmaAbi cfg virtioTxReclaimUsedBytes writable 32 init =
        some {
          abi := { rax := 0#64, rbx := init.rbx0, rbp := init.rbp0,
                   r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
                   rsp := init.rsp0 + 8#64, retPc := init.retAddr,
                   flags := logicFlags 0#32, mem := init.mem0 },
          trace := [.readUsedIdx (usedBase + 2#64) usedIdx],
          dmaReadSeq := 1 } := by
      unfold execVirtioDmaAbi; rw [hdec]; dsimp only
      change execVirtioDmaLoop cfg (28 + 4) txReclaimDecoded 0x00 init.retAddr (initDmaState writable init) = _
      rw [hStep012 28]; dsimp only
      rw [step_jcc (by rfl : findVirtioInstr txReclaimDecoded 0x0b = some ⟨0x0b, 0x0d, .jcc .e 0x4d⟩)
            (by rw [evalCond_e_subFlags32, hEq32])]
      simp only [↓reduceIte]
      change execVirtioDmaLoop cfg (27 + 1) _ _ _ _ = _
      rw [step_xor32RR (by rfl : findVirtioInstr txReclaimDecoded 0x4d = some ⟨0x4d, 0x4f, .xor32RR .rax .rax⟩)]
      change execVirtioDmaLoop cfg (26 + 1) _ _ _ _ = _
      rw [step_ret_ok (by rfl : findVirtioInstr txReclaimDecoded 0x4f = some ⟨0x4f, 0x50, .ret⟩)
            rfl rfl rfl rfl rfl]
      simp [setReg32, setReg64, getReg32, getReg64, BitVec.xor_self]
    refine ⟨_, hExec, ?_, ?_, memFramePreserved_refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp [zeroDoubleFetch, countReadUsedIdx, countReadUsedId, countReadUsedLen]
    · intro k sl fl a v hk; cases k <;> simp at hk
    · intro _; exact ⟨rfl, rfl, rfl, rfl⟩
    · intro hne; exact absurd hEmpty hne
    · intro hne; exact absurd hEmpty hne
    · intro hne; exact absurd hEmpty hne
  · -- Non-empty ring: lfence, slot = lastUsed & 255, read tx_used->ring[slot].id ONCE!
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
    have hIdAddrEq : usedBase + (BitVec.ofNat 64 slot <<< 3#64) + 4#64 = idAddr := by
      rw [bv64_zext_u32_shl3 slot hSlotLt]
      dsimp only [idAddr]
      have h4 : BitVec.ofNat 64 (4 + 8 * slot) = BitVec.ofNat 64 (8 * slot) + 4#64 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; omega
      rw [h4, BitVec.add_assoc]
    have hSlotBv : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 lastUsed &&& 0xff#32) = BitVec.ofNat 64 slot := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, bv32_and_ff_toNat, BitVec.toNat_ofNat]
    let trAfterReadRev : List DmaEvent :=
      [.readUsedElem slot .id idAddr elemId,
       .dmaAcquire,
       .readUsedIdx (usedBase + 2#64) usedIdx]
    have hTrZdf : zeroDoubleFetch trAfterReadRev.reverse := by
      simp [trAfterReadRev, zeroDoubleFetch, countReadUsedIdx, countReadUsedId, countReadUsedLen]
    have hTrAcq : dmaAcquireOrdered trAfterReadRev.reverse := by
      intro k sl fl a v hk
      match k with
      | 0 => simp [trAfterReadRev] at hk
      | 1 => simp [trAfterReadRev] at hk
      | 2 => exact ⟨0, 1, usedBase + 2#64, usedIdx, by omega, by omega, rfl, rfl⟩
      | k + 3 => simp [trAfterReadRev] at hk
    -- Step from pc = 0x00 through pc = 0x26 (after cmpl $0x100, %r10d)
    have hStepTo26 : ∀ f,
        execVirtioDmaLoop cfg (f + 10) txReclaimDecoded 0x00 init.retAddr (initDmaState writable init) =
        let st26 : DmaState :=
          { memSt := { initMemStateFromAbi writable init with
                       rax := BitVec.zeroExtend 64 usedIdx,
                       r8  := BitVec.zeroExtend 64 lastUsed,
                       r9  := BitVec.ofNat 64 slot,
                       r10 := BitVec.zeroExtend 64 elemId,
                       flags := subFlags elemId 0x100#32 },
            dmaReadSeq := 2,
            traceRev := trAfterReadRev,
            redZoneClean := true }
        execVirtioDmaLoop cfg (f + 1) txReclaimDecoded 0x26 init.retAddr st26 := by
      intro f
      rw [show f + 10 = (f + 6) + 4 by omega, hStep012 (f + 6)]
      dsimp only
      rw [step_jcc (by rfl : findVirtioInstr txReclaimDecoded 0x0b = some ⟨0x0b, 0x0d, .jcc .e 0x4d⟩)
            (by rw [evalCond_e_subFlags32, hNe32])]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show f + 6 = (f + 5) + 1 by omega]
      rw [step_lfence (by rfl : findVirtioInstr txReclaimDecoded 0x0d = some ⟨0x0d, 0x10, .lfence⟩)]
      rw [show f + 5 = (f + 4) + 1 by omega]
      rw [step_mov32RR (by rfl : findVirtioInstr txReclaimDecoded 0x10 = some ⟨0x10, 0x13, .mov32RR .r9 .r8⟩)]
      rw [show f + 4 = (f + 3) + 1 by omega]
      rw [step_and32Imm (by rfl : findVirtioInstr txReclaimDecoded 0x13 = some ⟨0x13, 0x1a, .and32Imm .r9 0xff#32⟩)]
      simp only [setReg32, setReg64, getReg32, getReg64, extract32_zext64_16, extract32_zext64_32, hSlotBv]
      rw [show f + 3 = (f + 2) + 1 by omega]
      rw [step_load32 (by rfl : findVirtioInstr txReclaimDecoded 0x1a =
            some ⟨0x1a, 0x1f, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩)]
      have hreadId : ∀ fls, readMem32Dma cfg
          { memSt := { initMemStateFromAbi writable init with
                       rax := BitVec.zeroExtend 64 usedIdx,
                       r8  := BitVec.zeroExtend 64 lastUsed,
                       r9  := BitVec.ofNat 64 slot,
                       flags := fls },
            dmaReadSeq := 1,
            traceRev := [.dmaAcquire, .readUsedIdx (usedBase + 2#64) usedIdx],
            redZoneClean := true }
          { base := some .rdi, index := some (.r9, 3), disp := some 4#64 } =
          (elemId,
           { memSt := { initMemStateFromAbi writable init with
                        rax := BitVec.zeroExtend 64 usedIdx,
                        r8  := BitVec.zeroExtend 64 lastUsed,
                        r9  := BitVec.ofNat 64 slot,
                        flags := fls },
             dmaReadSeq := 2,
             traceRev := trAfterReadRev,
             redZoneClean := true }) := by
        intro fls
        unfold readMem32Dma
        simp only [cfg, evalMemAddr, getReg64, initMemStateFromAbi, hIdAddrEq,
          isRedZoneAccess, canReadCaller, hrd, inAnyRangeSpanB, hInU_id, hNotRZ_id, hOff_id,
          Bool.or_false, Bool.true_or, Bool.not_true, Bool.not_false, Bool.and_true, ↓reduceIte,
          usedBase, idAddr, elemId, usedR, rzR, trAfterReadRev]
        have hc1 : (4 ≤ 4 + 8 * slot && 4 + 8 * slot < 2052 && (4 + 8 * slot - 4) % 8 == 0) = true := by
          have : 4 ≤ 4 + 8 * slot := by omega
          have : 4 + 8 * slot < 2052 := by omega
          have : (4 + 8 * slot - 4) % 8 = 0 := by omega
          simp [*]
        have hdiv : (4 + 8 * slot - 4) / 8 = slot := by omega
        simp only [hc1, ↓reduceIte, hdiv]
      dsimp only; rw [hreadId]
      simp only [setReg32, setReg64]
      rw [show f + 2 = (f + 1) + 1 by omega]
      rw [step_cmp32Imm (by rfl : findVirtioInstr txReclaimDecoded 0x1f =
            some ⟨0x1f, 0x26, .cmp32Imm .r10 0x100#32⟩)]
      simp only [getReg32, getReg64, extract32_zext64_32]
    -- Split on elemId.toNat < 256
    by_cases hIdLt : elemId.toNat < 256
    · -- elemId < 256: branch at 0x26 NOT taken! Read owner_table[elemId]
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
      have hStepTo30 : ∀ f,
          execVirtioDmaLoop cfg (f + 13) txReclaimDecoded 0x00 init.retAddr (initDmaState writable init) =
          let st30 : DmaState :=
            { memSt := { initMemStateFromAbi writable init with
                         rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                         r8  := BitVec.zeroExtend 64 lastUsed,
                         r9  := BitVec.ofNat 64 slot,
                         r10 := BitVec.zeroExtend 64 elemId,
                         flags := subFlags (BitVec.zeroExtend 32 ownerByte.toBitVec) 1#32 },
              dmaReadSeq := 2,
              traceRev := trAfterReadRev,
              redZoneClean := true }
          execVirtioDmaLoop cfg (f + 1) txReclaimDecoded 0x30 init.retAddr st30 := by
        intro f
        rw [show f + 13 = (f + 3) + 10 by omega, hStepTo26 (f + 3)]
        dsimp only
        rw [step_jcc (by rfl : findVirtioInstr txReclaimDecoded 0x26 = some ⟨0x26, 0x28, .jcc .ae 0x50⟩) hJaeFalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show f + 3 = (f + 2) + 1 by omega]
        rw [step_loadZx8 (by rfl : findVirtioInstr txReclaimDecoded 0x28 =
              some ⟨0x28, 0x2d, .loadZx8 .rax { base := some .rsi, index := some (.r10, 0), disp := none }⟩)]
        have hreadOwn : readMem8Dma cfg
            { memSt := { initMemStateFromAbi writable init with
                         rax := BitVec.zeroExtend 64 usedIdx,
                         r8  := BitVec.zeroExtend 64 lastUsed,
                         r9  := BitVec.ofNat 64 slot,
                         r10 := BitVec.zeroExtend 64 elemId,
                         flags := subFlags elemId 0x100#32 },
              dmaReadSeq := 2, traceRev := trAfterReadRev, redZoneClean := true }
            { base := some .rsi, index := some (.r10, 0), disp := none } =
            (ownerByte.toBitVec,
             { memSt := { initMemStateFromAbi writable init with
                          rax := BitVec.zeroExtend 64 usedIdx,
                          r8  := BitVec.zeroExtend 64 lastUsed,
                          r9  := BitVec.ofNat 64 slot,
                          r10 := BitVec.zeroExtend 64 elemId,
                          flags := subFlags elemId 0x100#32 },
               dmaReadSeq := 2, traceRev := trAfterReadRev, redZoneClean := true }) := by
          unfold readMem8Dma
          simp only [cfg, evalMemAddr, getReg64, initMemStateFromAbi, targetsUsedRing,
            isRedZoneAccess, canReadCaller, writable, inAnyRangeSpanB, hInO_id, hNotU_o, hNotRZ_o,
            Bool.or_false, Bool.or_true, Bool.true_or, Bool.not_true, Bool.not_false, Bool.and_true,
            Bool.false_eq_true, ↓reduceIte, readU8Bv, ownerBase, ownerByte, ownerR, usedR, rzR]
        dsimp only; rw [hreadOwn]
        rw [show f + 2 = (f + 1) + 1 by omega]
        rw [step_cmp32Imm (by rfl : findVirtioInstr txReclaimDecoded 0x2d =
              some ⟨0x2d, 0x30, .cmp32Imm .rax 1#32⟩)]
        simp only [setReg64, getReg32, getReg64, extract32_zext64_8]
      -- Split on ownerByte = 1 (device-owned)
      by_cases hOwn1 : ownerByte = 1
      · -- Case 4: Valid TX reclaim -> flip owner 1 -> 0, advance *last_used_idx, write *out_desc_id, return 1!
        have hJneFalse : evalCond .ne (subFlags (BitVec.zeroExtend 32 ownerByte.toBitVec) 1#32) = some false := by
          rw [evalCond_ne_subFlags32, hOwn1]; rfl
        have hInL8 : inRangeSpanB lastUsedBase 8 lastUsedR = true := by
          have h := inRangeSpanB_add_of_bounds lastUsedBase 0 8 8 (by omega) (by omega)
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
          exact h
        have hInI8 : inRangeSpanB outDescIdBase 8 outIdR = true := by
          have h := inRangeSpanB_add_of_bounds outDescIdBase 0 8 8 (by omega) (by omega)
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
          exact h
        have hNotRZ_l8 : inRangeSpanB lastUsedBase 8 rzR = false :=
          not_inRangeSpanB_of_disjoint lastUsedR rzR _ 8 (by omega) (by omega) hnwL hnwRZ hdLRZ hInL8
        have hNotRZ_i8 : inRangeSpanB outDescIdBase 8 rzR = false :=
          not_inRangeSpanB_of_disjoint outIdR rzR _ 8 (by omega) (by omega) hnwI hnwRZ hdIRZ hInI8
        let nextLastUsed : BitVec 64 := BitVec.ofNat 64 ((lastUsed.toNat + 1) % 65536)
        let mem1 : Mem := writeU8Bv init.mem0 (ownerBase + BitVec.zeroExtend 64 elemId) 0#8
        let mem2 : Mem := writeU64 mem1 lastUsedBase nextLastUsed
        let mem3 : Mem := writeU64 mem2 outDescIdBase (BitVec.zeroExtend 64 elemId)
        have hNextEq : BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 lastUsed + 1#32) &&& 0xffff#32) = nextLastUsed := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, bv32_inc_and_ffff_toNat]
          simp only [nextLastUsed, BitVec.toNat_ofNat]
        have hExec : execVirtioDmaAbi cfg virtioTxReclaimUsedBytes writable 32 init =
            some {
              abi := { rax := 1#64, rbx := init.rbx0, rbp := init.rbp0,
                       r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
                       rsp := init.rsp0 + 8#64, retPc := init.retAddr,
                       flags := logicFlags ((BitVec.zeroExtend 32 lastUsed + 1#32) &&& 0xffff#32),
                       mem := mem3 },
              trace := trAfterReadRev.reverse,
              dmaReadSeq := 2 } := by
          unfold execVirtioDmaAbi; rw [hdec]; dsimp only
          change execVirtioDmaLoop cfg (19 + 13) txReclaimDecoded 0x00 init.retAddr (initDmaState writable init) = _
          rw [hStepTo30 19]; dsimp only
          rw [step_jcc (by rfl : findVirtioInstr txReclaimDecoded 0x30 = some ⟨0x30, 0x32, .jcc .ne 0x58⟩) hJneFalse]
          simp only [Bool.false_eq_true, ↓reduceIte]
          change execVirtioDmaLoop cfg (18 + 1) _ _ _ _ = _
          rw [step_store8Imm (by rfl : findVirtioInstr txReclaimDecoded 0x32 =
                some ⟨0x32, 0x37, .store8Imm { base := some .rsi, index := some (.r10, 0), disp := none } 0#8⟩)]
          have hW1 : ∀ fls, writeMem8Dma
              { memSt := { initMemStateFromAbi writable init with
                           rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                           r8  := BitVec.zeroExtend 64 lastUsed, r9 := BitVec.ofNat 64 slot,
                           r10 := BitVec.zeroExtend 64 elemId,
                           flags := fls },
                dmaReadSeq := 2, traceRev := trAfterReadRev, redZoneClean := true }
              { base := some .rsi, index := some (.r10, 0), disp := none } 0#8 =
              { memSt := { initMemStateFromAbi writable init with
                           rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                           r8  := BitVec.zeroExtend 64 lastUsed, r9 := BitVec.ofNat 64 slot,
                           r10 := BitVec.zeroExtend 64 elemId,
                           flags := fls, mem := mem1 },
                dmaReadSeq := 2, traceRev := trAfterReadRev, redZoneClean := true } := by
            intro fls; unfold writeMem8Dma
            simp only [evalMemAddr, getReg64, initMemStateFromAbi, isRedZoneAccess, writable,
              inAnyRangeSpanB, hInO_id, hNotRZ_o, Bool.or_false, Bool.true_or, Bool.not_false,
              Bool.not_true, Bool.and_true, writeU8BvCond, writeU8Cond_true,
              ownerBase, ownerR, rzR, mem1, writeU8Bv]
          rw [hW1]
          change execVirtioDmaLoop cfg (17 + 1) _ _ _ _ = _
          rw [step_inc32R (by rfl : findVirtioInstr txReclaimDecoded 0x37 = some ⟨0x37, 0x3a, .inc32R .r8⟩)]
          change execVirtioDmaLoop cfg (16 + 1) _ _ _ _ = _
          rw [step_and32Imm (by rfl : findVirtioInstr txReclaimDecoded 0x3a = some ⟨0x3a, 0x41, .and32Imm .r8 0xffff#32⟩)]
          simp only [setReg32, setReg64, getReg32, getReg64, extract32_zext64_16, extract32_zext64_32, hNextEq]
          change execVirtioDmaLoop cfg (15 + 1) _ _ _ _ = _
          rw [step_store64 (by rfl : findVirtioInstr txReclaimDecoded 0x41 =
                some ⟨0x41, 0x44, .store64 { base := some .rdx, index := none, disp := none } .r8⟩)]
          have hW2 : ∀ fls, writeMem64Dma
              { memSt := { initMemStateFromAbi writable init with
                           rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                           r8  := nextLastUsed, r9 := BitVec.ofNat 64 slot,
                           r10 := BitVec.zeroExtend 64 elemId,
                           flags := fls, mem := mem1 },
                dmaReadSeq := 2, traceRev := trAfterReadRev, redZoneClean := true }
              { base := some .rdx, index := none, disp := none } nextLastUsed =
              { memSt := { initMemStateFromAbi writable init with
                           rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                           r8  := nextLastUsed, r9 := BitVec.ofNat 64 slot,
                           r10 := BitVec.zeroExtend 64 elemId,
                           flags := fls, mem := mem2 },
                dmaReadSeq := 2, traceRev := trAfterReadRev, redZoneClean := true } := by
            intro fls; unfold writeMem64Dma
            simp only [evalMemAddr, getReg64, initMemStateFromAbi, isRedZoneAccess, writable,
              inAnyRangeSpanB, hInL8, hNotRZ_l8, Bool.or_false, Bool.or_true, Bool.true_or,
              Bool.not_false, Bool.not_true, Bool.and_true, writeU64Cond, writeU8BvCond,
              writeU8Cond_true, lastUsedBase, lastUsedR, rzR, mem2, writeU64, writeU8Bv]
          simp only [getReg64]; rw [hW2]
          change execVirtioDmaLoop cfg (14 + 1) _ _ _ _ = _
          rw [step_store64 (by rfl : findVirtioInstr txReclaimDecoded 0x44 =
                some ⟨0x44, 0x47, .store64 { base := some .rcx, index := none, disp := none } .r10⟩)]
          have hW3 : ∀ fls, writeMem64Dma
              { memSt := { initMemStateFromAbi writable init with
                           rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                           r8  := nextLastUsed, r9 := BitVec.ofNat 64 slot,
                           r10 := BitVec.zeroExtend 64 elemId,
                           flags := fls, mem := mem2 },
                dmaReadSeq := 2, traceRev := trAfterReadRev, redZoneClean := true }
              { base := some .rcx, index := none, disp := none } (BitVec.zeroExtend 64 elemId) =
              { memSt := { initMemStateFromAbi writable init with
                           rax := BitVec.zeroExtend 64 ownerByte.toBitVec,
                           r8  := nextLastUsed, r9 := BitVec.ofNat 64 slot,
                           r10 := BitVec.zeroExtend 64 elemId,
                           flags := fls, mem := mem3 },
                dmaReadSeq := 2, traceRev := trAfterReadRev, redZoneClean := true } := by
            intro fls; unfold writeMem64Dma
            simp only [evalMemAddr, getReg64, initMemStateFromAbi, isRedZoneAccess, writable,
              inAnyRangeSpanB, hInI8, hNotRZ_i8, Bool.or_false, Bool.or_true,
              Bool.not_false, Bool.not_true, Bool.and_true, writeU64Cond, writeU8BvCond,
              writeU8Cond_true, outDescIdBase, outIdR, rzR, mem3, writeU64, writeU8Bv]
          simp only [getReg64]; rw [hW3]
          change execVirtioDmaLoop cfg (13 + 1) _ _ _ _ = _
          rw [step_mov32Imm (by rfl : findVirtioInstr txReclaimDecoded 0x47 = some ⟨0x47, 0x4c, .mov32Imm .rax 1#32⟩)]
          change execVirtioDmaLoop cfg (12 + 1) _ _ _ _ = _
          rw [step_ret_ok (by rfl : findVirtioInstr txReclaimDecoded 0x4c = some ⟨0x4c, 0x4d, .ret⟩)
                rfl rfl rfl rfl rfl]
          rfl
        have hFrame := execVirtioDmaAbi_frame_preserved hExec
        -- Non-aliasing post-state readbacks
        have hOwnNotL (j : Fin 256) (k : Nat) (hk : k < 8) :
            ownerBase + BitVec.ofNat 64 j.val ≠ lastUsedBase + BitVec.ofNat 64 k :=
          bytes_ne_of_disjoint_ranges hnwO hnwL hdOL
            (inRange_of_add_lt ownerBase j.val 256 (by omega) j.isLt)
            (inRange_of_add_lt lastUsedBase k 8 (by omega) hk)
        have hOwnNotI (j : Fin 256) (k : Nat) (hk : k < 8) :
            ownerBase + BitVec.ofNat 64 j.val ≠ outDescIdBase + BitVec.ofNat 64 k :=
          bytes_ne_of_disjoint_ranges hnwO hnwI hdOI
            (inRange_of_add_lt ownerBase j.val 256 (by omega) j.isLt)
            (inRange_of_add_lt outDescIdBase k 8 (by omega) hk)
        have hMem3Own (j : Fin 256) :
            mem3 (ownerBase + BitVec.ofNat 64 j.val) = mem1 (ownerBase + BitVec.ofNat 64 j.val) := by
          dsimp only [mem3, mem2]
          rw [writeU64_at_ne _ _ _ _ (hOwnNotI j), writeU64_at_ne _ _ _ _ (hOwnNotL j)]
        have hOwnFlip : mem3 (ownerBase + BitVec.zeroExtend 64 elemId) = 0 := by
          rw [hIdBvEq, hMem3Own ⟨elemId.toNat, hIdLt⟩, ← hIdBvEq]
          dsimp only [mem1]; rw [writeU8Bv_eq]; rfl
        have hOwnOther : ∀ j : Fin 256, j.val ≠ elemId.toNat →
            mem3 (ownerBase + BitVec.ofNat 64 j.val) = init.mem0 (ownerBase + BitVec.ofNat 64 j.val) := by
          intro j hjne
          rw [hMem3Own j]
          dsimp only [mem1]
          apply writeU8Bv_ne
          intro heq
          rw [hIdBvEq] at heq
          have hsub : BitVec.ofNat 64 j.val = BitVec.ofNat 64 elemId.toNat := by bv_omega
          have htn := congrArg BitVec.toNat hsub
          simp only [BitVec.toNat_ofNat] at htn
          rw [Nat.mod_eq_of_lt (by omega : j.val < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : elemId.toNat < 2 ^ 64)] at htn
          exact hjne htn
        have hOwnMap : ownerTableOf mem3 ownerBase =
            updateOwner (ownerTableOf init.mem0 ownerBase) ⟨elemId.toNat, hIdLt⟩ .cpu := by
          funext j
          simp only [ownerTableOf, updateOwner]
          by_cases hjeq : j = ⟨elemId.toNat, hIdLt⟩
          · subst hjeq
            have h1 : ownerBase + BitVec.ofNat 64 elemId.toNat = ownerBase + BitVec.zeroExtend 64 elemId := by
              rw [hIdBvEq]
            simp only [↓reduceIte, h1, hOwnFlip, ownerOfByte]; rfl
          · have hjne : j.val ≠ elemId.toNat := fun hv => hjeq (Fin.ext hv)
            simp only [hjeq, ↓reduceIte, hOwnOther j hjne]
        have hReadLastUsed : readU64 mem3 lastUsedBase = nextLastUsed := by
          dsimp only [mem3, mem2]
          rw [readU64_writeU64_disjoint _ _ _ _ (fun j k hj hk =>
            bytes_ne_of_disjoint_ranges hnwL hnwI hdLI
              (inRange_of_add_lt lastUsedBase j 8 (by omega) hj)
              (inRange_of_add_lt outDescIdBase k 8 (by omega) hk))]
          exact readU64_writeU64_self _ _ _
        have hReadOutId : readU64 mem3 outDescIdBase = BitVec.zeroExtend 64 elemId :=
          readU64_writeU64_self _ _ _
        have hOutIdLt : (readU64 mem3 outDescIdBase).toNat < 256 := by
          rw [hReadOutId, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hIdLt
        refine ⟨_, hExec, hTrZdf, hTrAcq, hFrame, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · intro he; exact absurd he hEmpty
        · intro _ hge; omega
        · intro _ _ hne; exact absurd hOwn1 hne
        · intro _ _ _
          exact ⟨rfl, rfl, rfl, hOwnFlip, hOwnOther, hOwnMap, hReadLastUsed, hReadOutId, hOutIdLt⟩
      · -- Case 3: owner[id] != 1 (already CPU-owned / double-completion) -> return -2, zero mutations!
        have hJneTrue : evalCond .ne (subFlags (BitVec.zeroExtend 32 ownerByte.toBitVec) 1#32) = some true := by
          rw [evalCond_ne_subFlags32]
          have hne32 : BitVec.zeroExtend 32 ownerByte.toBitVec ≠ 1#32 := by
            intro heq
            apply hOwn1
            apply UInt8.eq_of_toBitVec_eq
            apply BitVec.eq_of_toNat_eq
            have h1 := congrArg BitVec.toNat heq
            have hb := ownerByte.toBitVec.isLt
            simp only [BitVec.toNat_setWidth] at h1
            rw [Nat.mod_eq_of_lt (by omega : ownerByte.toBitVec.toNat < 2 ^ 32)] at h1
            exact h1
          simp [bne, beq_false_of_ne hne32]
        have hExec : execVirtioDmaAbi cfg virtioTxReclaimUsedBytes writable 32 init =
            some {
              abi := { rax := (-2 : BitVec 64), rbx := init.rbx0, rbp := init.rbp0,
                       r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
                       rsp := init.rsp0 + 8#64, retPc := init.retAddr,
                       flags := subFlags (BitVec.zeroExtend 32 ownerByte.toBitVec) 1#32,
                       mem := init.mem0 },
              trace := trAfterReadRev.reverse,
              dmaReadSeq := 2 } := by
          unfold execVirtioDmaAbi; rw [hdec]; dsimp only
          change execVirtioDmaLoop cfg (19 + 13) txReclaimDecoded 0x00 init.retAddr (initDmaState writable init) = _
          rw [hStepTo30 19]; dsimp only
          rw [step_jcc (by rfl : findVirtioInstr txReclaimDecoded 0x30 = some ⟨0x30, 0x32, .jcc .ne 0x58⟩) hJneTrue]
          simp only [↓reduceIte]
          change execVirtioDmaLoop cfg (18 + 1) _ _ _ _ = _
          rw [step_mov64Imm (by rfl : findVirtioInstr txReclaimDecoded 0x58 =
                some ⟨0x58, 0x5f, .mov64Imm .rax (signExt32To64 0xfffffffe)⟩)]
          change execVirtioDmaLoop cfg (17 + 1) _ _ _ _ = _
          rw [step_ret_ok (by rfl : findVirtioInstr txReclaimDecoded 0x5f = some ⟨0x5f, 0x60, .ret⟩)
                rfl rfl rfl rfl rfl]
          simp [setReg64]
        refine ⟨_, hExec, hTrZdf, hTrAcq, memFramePreserved_refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · intro he; exact absurd he hEmpty
        · intro _ hge; omega
        · intro _ _ _; exact ⟨rfl, rfl, rfl⟩
        · intro _ _ h1; exact absurd h1 hOwn1
    · -- Case 2: elemId >= 256 -> return -1, zero mutations!
      have hJaeTrue : evalCond .ae (subFlags elemId 0x100#32) = some true := by
        rw [evalCond_ae_subFlags32]
        have h256 : (0x100#32 : BitVec 32).toNat = 256 := rfl
        rw [h256]; simp [show 256 ≤ elemId.toNat by omega]
      have hExec : execVirtioDmaAbi cfg virtioTxReclaimUsedBytes writable 32 init =
          some {
            abi := { rax := (-1 : BitVec 64), rbx := init.rbx0, rbp := init.rbp0,
                     r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
                     rsp := init.rsp0 + 8#64, retPc := init.retAddr,
                     flags := subFlags elemId 0x100#32, mem := init.mem0 },
            trace := trAfterReadRev.reverse,
            dmaReadSeq := 2 } := by
        unfold execVirtioDmaAbi; rw [hdec]; dsimp only
        change execVirtioDmaLoop cfg (22 + 10) txReclaimDecoded 0x00 init.retAddr (initDmaState writable init) = _
        rw [hStepTo26 22]; dsimp only
        rw [step_jcc (by rfl : findVirtioInstr txReclaimDecoded 0x26 = some ⟨0x26, 0x28, .jcc .ae 0x50⟩) hJaeTrue]
        simp only [↓reduceIte]
        change execVirtioDmaLoop cfg (21 + 1) _ _ _ _ = _
        rw [step_mov64Imm (by rfl : findVirtioInstr txReclaimDecoded 0x50 =
              some ⟨0x50, 0x57, .mov64Imm .rax (signExt32To64 0xffffffff)⟩)]
        change execVirtioDmaLoop cfg (20 + 1) _ _ _ _ = _
        rw [step_ret_ok (by rfl : findVirtioInstr txReclaimDecoded 0x57 = some ⟨0x57, 0x58, .ret⟩)
              rfl rfl rfl rfl rfl]
        simp [setReg64]
      refine ⟨_, hExec, hTrZdf, hTrAcq, memFramePreserved_refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · intro he; exact absurd he hEmpty
      · intro _ _; exact ⟨rfl, rfl, rfl⟩
      · intro _ hlt; exact absurd hlt hIdLt
      · intro _ hlt; exact absurd hlt hIdLt

/-- Corollary: `virtioTxReclaimUsedBytes` satisfies `virtioTxReclaimUsedSafe`. -/
theorem virtio_tx_reclaim_used_is_safe :
    virtioTxReclaimUsedSafe virtioTxReclaimUsedBytes := by
  intro init devOracle pollHyp hpre
  rcases virtio_tx_reclaim_used_sound init devOracle pollHyp hpre with
    ⟨post, hexec, hzdf, hacq, _, _, _, _, _, _, _, _, _, hC1, hC2, hC3, hC4⟩
  refine ⟨post, hexec, hzdf, hacq, ?_⟩
  intro hrax
  let lastUsed := readU16 init.mem0 init.rdx
  let usedIdx := readU16 (devOracle 0) (init.rdi + 2#64)
  let slot := lastUsed.toNat % 256
  let elemId := readU32 (devOracle 1) (init.rdi + BitVec.ofNat 64 (4 + 8 * slot))
  by_cases hE : usedIdx = lastUsed
  · have h0 := (hC1 hE).1; rw [h0] at hrax; exact absurd hrax (by decide)
  · by_cases hId : elemId.toNat < 256
    · by_cases hOwn : init.mem0 (init.rsi + BitVec.zeroExtend 64 elemId) = 1
      · exact (hC4 hE hId hOwn).2.2.2.2.2.2.2.2
      · have h2 := (hC3 hE hId hOwn).1; rw [h2] at hrax; exact absurd hrax (by decide)
    · have hGe : 256 ≤ elemId.toNat := by omega
      have h1 := (hC2 hE hGe).1; rw [h1] at hrax; exact absurd hrax (by decide)

/-! ## 5. Flagship Theorem 2: `virtio_tx_submit_avail_sound` -/

/-- Memory-layout & single-core poll-mode precondition for `virtio_tx_submit_avail`. -/
def virtioTxSubmitPrecond (init : MemAbiInitState) (pollHyp : SingleCorePollModeHyp) : Prop :=
  virtioRecyclePrecond init pollHyp

/-- Top-level DMA release-barrier & ownership safety property for `virtio_tx_submit_avail`. -/
def virtioTxSubmitAvailSafe (bytes : List UInt8) : Prop :=
  virtioRecycleAvailSafe bytes

/-- **Flagship Theorem 2 (`virtio_tx_submit_avail_sound`)**:
For EVERY initial state `init`, EVERY `desc_id = init.rcx`, and EVERY valid `SingleCorePollModeHyp`:
1. Out-of-range `desc_id >= 256` (unsigned: rejects `< 0` and `≥ 256`) returns `-1`, zero mutations, empty trace.
2. Already device-owned (`owner[desc_id] != 0`) returns `-2`, zero mutations, empty trace.
3. Valid CPU-owned `desc_id < 256` returns `1`, flips ONLY `owner[desc_id] : 0 → 1` (`cpu → device`),
   writes `tx_avail->ring[slot] = (u16)desc_id`, issues hardware **`sfence` (`dmaReleaseBarrier`)**
   STRICTLY AFTER `writeAvailRing` and STRICTLY BEFORE `writeAvailIdx`, writes
   `tx_avail->idx = (u16)((shadowAvail + 1) % 65536)` (exact `65535 → 0` wraparound!), updates
   `*shadow_avail_idx`, preserves frame outside `[avail_ring, owner_table, shadow_avail_idx]`,
   and preserves all 6 callee-saved GPRs + `rsp = rsp0 + 8` with zero red-zone accesses! -/
theorem virtio_tx_submit_avail_sound
    (init : MemAbiInitState)
    (devOracle : Nat → BitVec 64 → UInt8)
    (pollHyp : SingleCorePollModeHyp)
    (hpre : virtioTxSubmitPrecond init pollHyp) :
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
      execVirtioDmaAbi cfg virtioTxSubmitAvailBytes writable 24 init = some post ∧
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
  rw [virtioTxSubmitAvailBytes_eq_recycle]
  exact virtio_rx_recycle_avail_sound init devOracle pollHyp hpre

/-- Corollary: `virtioTxSubmitAvailBytes` satisfies `virtioTxSubmitAvailSafe`. -/
theorem virtio_tx_submit_avail_is_safe :
    virtioTxSubmitAvailSafe virtioTxSubmitAvailBytes := by
  unfold virtioTxSubmitAvailSafe
  rw [virtioTxSubmitAvailBytes_eq_recycle]
  exact virtio_rx_recycle_avail_is_safe

/-! ## 6. Flagship Theorem 3: `virtio_tx_full_cycle_ownership_conserved` -/

/-- **Flagship Theorem 3 (`virtio_tx_full_cycle_ownership_conserved`)**:
Composes a full VirtIO 1.0 TX split-ring lifecycle:
  1. `virtio_tx_submit_avail`: CPU hands CPU-owned descriptor `d` (`owner0 d = .cpu`) to the
     device (`owner1 d = .device`) with `sfence` strictly before `tx_avail->idx` write.
  2. Device transmits asynchronously (adversarial `devOracle` posts completion for `d` in `tx_used`).
  3. `virtio_tx_reclaim_used`: CPU reclaims completed descriptor `d` (`lfence`, single read,
     `owner2 d = .cpu`, `*out_desc_id = d`, `*last_used_idx` wrapped mod 65536).

Proves:
- Exact descriptor conservation `cpuOwnedCount + deviceOwnedCount = 256` at EVERY stage (`0`, `1`, `2`).
- Exact count transitions (`device + 1 / cpu - 1` on submit; exact restoration `owner2 = owner0` on reclaim).
- `ownerTableWellFormed` preserved at every stage.
- Combined DMA safety (`dmaReleaseBarrierOrdered` on submit, `zeroDoubleFetch` & `dmaAcquireOrdered` on reclaim).
- Reclaimed `*out_desc_id` equals the submitted `desc_id`.
- Full-cycle frame preservation outside `[avail_ring, owner_table, shadow_avail_idx, last_used_idx, out_desc_id]`. -/
theorem virtio_tx_full_cycle_ownership_conserved
    (initSubmit : MemAbiInitState)
    (usedBase lastUsedBase outDescIdBase : BitVec 64)
    (devOracle : Nat → BitVec 64 → UInt8)
    (pollHyp : SingleCorePollModeHyp)
    (hpreS : virtioTxSubmitPrecond initSubmit pollHyp)
    (hWf0 : ownerTableWellFormed initSubmit.mem0 initSubmit.rsi)
    -- Valid CPU-owned descriptor submitted by CPU
    (hDescLt : initSubmit.rcx.toNat < 256)
    (hCpuOwned : initSubmit.mem0 (initSubmit.rsi + initSubmit.rcx) = 0)
    -- Non-wrapping & disjointness for reclaim stage and cross-stage regions
    (hnwU : noWrapB (usedBase, USED_RING_BYTES) = true)
    (hnwL : noWrapB (lastUsedBase, TX_LAST_USED_BYTES) = true)
    (hnwI : noWrapB (outDescIdBase, TX_OUT_DESC_ID_BYTES) = true)
    (hdUO : rangesDisjointB (usedBase, USED_RING_BYTES) (initSubmit.rsi, OWNER_TABLE_BYTES) = true)
    (hdUL : rangesDisjointB (usedBase, USED_RING_BYTES) (lastUsedBase, TX_LAST_USED_BYTES) = true)
    (hdUI : rangesDisjointB (usedBase, USED_RING_BYTES) (outDescIdBase, TX_OUT_DESC_ID_BYTES) = true)
    (hdOL : rangesDisjointB (initSubmit.rsi, OWNER_TABLE_BYTES) (lastUsedBase, TX_LAST_USED_BYTES) = true)
    (hdOI : rangesDisjointB (initSubmit.rsi, OWNER_TABLE_BYTES) (outDescIdBase, TX_OUT_DESC_ID_BYTES) = true)
    (hdLI : rangesDisjointB (lastUsedBase, TX_LAST_USED_BYTES) (outDescIdBase, TX_OUT_DESC_ID_BYTES) = true)
    (hdURZ : rangesDisjointB (usedBase, USED_RING_BYTES) (initSubmit.rsp0 - 128#64, 128#64) = true)
    (hdLRZ : rangesDisjointB (lastUsedBase, TX_LAST_USED_BYTES) (initSubmit.rsp0 - 128#64, 128#64) = true)
    (hdIRZ : rangesDisjointB (outDescIdBase, TX_OUT_DESC_ID_BYTES) (initSubmit.rsp0 - 128#64, 128#64) = true)
    -- Submit-writable ranges disjoint from `lastUsedBase` so `lastUsed` is unchanged by submit
    (hdAL : rangesDisjointB (initSubmit.rdi, AVAIL_RING_BYTES) (lastUsedBase, TX_LAST_USED_BYTES) = true)
    (hdShL : rangesDisjointB (initSubmit.rdx, SHADOW_IDX_BYTES) (lastUsedBase, TX_LAST_USED_BYTES) = true)
    -- Device completion witness for the submitted descriptor `d`
    (hNonEmpty : readU16 (devOracle 0) (usedBase + 2#64) ≠ readU16 initSubmit.mem0 lastUsedBase)
    (hDevCompletesD :
      readU32 (devOracle 1) (usedBase + BitVec.ofNat 64 (4 + 8 * ((readU16 initSubmit.mem0 lastUsedBase).toNat % 256))) =
        BitVec.ofNat 32 initSubmit.rcx.toNat) :
    let availBase := initSubmit.rdi
    let ownerBase := initSubmit.rsi
    let shadowBase := initSubmit.rdx
    let d : Fin 256 := ⟨initSubmit.rcx.toNat, hDescLt⟩
    let cfgS : DmaConfig :=
      { usedRingBase := none, availRingBase := some availBase,
        mmioNotifyAddr := none, devOracle := devOracle }
    let cfgR : DmaConfig :=
      { usedRingBase := some usedBase, availRingBase := none,
        mmioNotifyAddr := none, devOracle := devOracle }
    let writableS : List MemRange :=
      [(availBase, AVAIL_RING_BYTES), (ownerBase, OWNER_TABLE_BYTES), (shadowBase, SHADOW_IDX_BYTES)]
    let writableR : List MemRange :=
      [(ownerBase, OWNER_TABLE_BYTES), (lastUsedBase, TX_LAST_USED_BYTES),
       (outDescIdBase, TX_OUT_DESC_ID_BYTES)]
    ∃ (postS postR : DmaPostState),
      execVirtioDmaAbi cfgS virtioTxSubmitAvailBytes writableS 24 initSubmit = some postS ∧
      postS.abi.rax = 1#64 ∧
      let initReclaim : MemAbiInitState :=
        { initSubmit with
          rdi := usedBase, rsi := ownerBase, rdx := lastUsedBase, rcx := outDescIdBase,
          readable := [(usedBase, USED_RING_BYTES)],
          mem0 := postS.abi.mem }
      execVirtioDmaAbi cfgR virtioTxReclaimUsedBytes writableR 32 initReclaim = some postR ∧
      postR.abi.rax = 1#64 ∧
      readU64 postR.abi.mem outDescIdBase = initSubmit.rcx ∧
      let owner0 := ownerTableOf initSubmit.mem0 ownerBase
      let owner1 := ownerTableOf postS.abi.mem ownerBase
      let owner2 := ownerTableOf postR.abi.mem ownerBase
      -- 1. Ownership conservation at EVERY stage
      cpuOwnedCount owner0 + deviceOwnedCount owner0 = 256 ∧
      cpuOwnedCount owner1 + deviceOwnedCount owner1 = 256 ∧
      cpuOwnedCount owner2 + deviceOwnedCount owner2 = 256 ∧
      -- 2. Exact CPU -> Device -> CPU ownership round-trip & count conservation
      owner0 d = .cpu ∧
      owner1 d = .device ∧
      owner2 d = .cpu ∧
      owner2 = owner0 ∧
      deviceOwnedCount owner1 = deviceOwnedCount owner0 + 1 ∧
      cpuOwnedCount owner1 + 1 = cpuOwnedCount owner0 ∧
      cpuOwnedCount owner2 = cpuOwnedCount owner0 ∧
      deviceOwnedCount owner2 = deviceOwnedCount owner0 ∧
      ownerTableWellFormed postS.abi.mem ownerBase ∧
      ownerTableWellFormed postR.abi.mem ownerBase ∧
      -- 3. Combined DMA safety & ordering across full TX cycle
      dmaReleaseBarrierOrdered postS.trace ∧
      zeroDoubleFetch postR.trace ∧
      dmaAcquireOrdered postR.trace ∧
      memFramePreserved initSubmit.mem0 postR.abi.mem
        [(availBase, AVAIL_RING_BYTES), (ownerBase, OWNER_TABLE_BYTES),
         (shadowBase, SHADOW_IDX_BYTES), (lastUsedBase, TX_LAST_USED_BYTES),
         (outDescIdBase, TX_OUT_DESC_ID_BYTES)] := by
  intro availBase ownerBase shadowBase d cfgS cfgR writableS writableR
  rcases virtio_tx_submit_avail_sound initSubmit devOracle pollHyp hpreS with
    ⟨postS, hExecS, hFrameS, _, _, _, _, _, _, _, _, _, _, hS3⟩
  rcases hS3 hDescLt hCpuOwned with
    ⟨hRaxS, _, hOrdS, hOwnFlipS, hOwnOtherS, hOwnMapS, _, _, _⟩
  rcases hpreS with ⟨hp, hnwA, hnwO, hnwSh, hnwRZ, _, _, _, _, hdORZ, _⟩
  let initReclaim : MemAbiInitState :=
    { initSubmit with
      rdi := usedBase, rsi := ownerBase, rdx := lastUsedBase, rcx := outDescIdBase,
      readable := [(usedBase, USED_RING_BYTES)],
      mem0 := postS.abi.mem }
  have hpreR : virtioTxReclaimPrecond initReclaim pollHyp :=
    ⟨hp, rfl, hnwU, hnwO, hnwL, hnwI, hnwRZ,
     hdUO, hdUL, hdUI, hdOL, hdOI, hdLI, hdURZ, hdORZ, hdLRZ, hdIRZ⟩
  rcases virtio_tx_reclaim_used_sound initReclaim devOracle pollHyp hpreR with
    ⟨postR, hExecR, hZdfR, hAcqR, hFrameR, _, _, _, _, _, _, _, _, _, _, _, hR4⟩
  -- `lastUsed` bytes were untouched by submit because `lastUsedBase` is disjoint from `writableS`
  have hLastByteEq (k : Nat) (hk : k < 8) :
      postS.abi.mem (lastUsedBase + BitVec.ofNat 64 k) = initSubmit.mem0 (lastUsedBase + BitVec.ofNat 64 k) := by
    apply hFrameS
    intro r hr
    have hInL : inRange (lastUsedBase + BitVec.ofNat 64 k) (lastUsedBase, TX_LAST_USED_BYTES) :=
      inRange_of_add_lt lastUsedBase k 8 (by omega) hk
    rcases List.mem_cons.mp hr with rfl | hr
    · exact fun hin => rangesDisjointB_sound _ _ _ hnwA hnwL hdAL hin hInL
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact fun hin => rangesDisjointB_sound _ _ _ hnwO hnwL hdOL hin hInL
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact fun hin => rangesDisjointB_sound _ _ _ hnwSh hnwL hdShL hin hInL
        · cases hr
  have hLastUsedEq : readU16 postS.abi.mem lastUsedBase = readU16 initSubmit.mem0 lastUsedBase := by
    unfold readU16
    have hb0 : postS.abi.mem lastUsedBase = initSubmit.mem0 lastUsedBase := by
      have h := hLastByteEq 0 (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      exact h
    have hb1 : postS.abi.mem (lastUsedBase + 1#64) = initSubmit.mem0 (lastUsedBase + 1#64) :=
      hLastByteEq 1 (by omega)
    rw [hb0, hb1]
  have hNonEmptyR : readU16 (devOracle 0) (usedBase + 2#64) ≠ readU16 initReclaim.mem0 lastUsedBase := by
    dsimp only [initReclaim]; rw [hLastUsedEq]; exact hNonEmpty
  have hElemIdEq :
      readU32 (devOracle 1) (usedBase + BitVec.ofNat 64 (4 + 8 * ((readU16 initReclaim.mem0 lastUsedBase).toNat % 256))) =
        BitVec.ofNat 32 initSubmit.rcx.toNat := by
    dsimp only [initReclaim]; rw [hLastUsedEq]; exact hDevCompletesD
  have hElemIdToNat :
      (readU32 (devOracle 1) (usedBase + BitVec.ofNat 64 (4 + 8 * ((readU16 initReclaim.mem0 lastUsedBase).toNat % 256)))).toNat =
        initSubmit.rcx.toNat := by
    rw [hElemIdEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hElemIdLt :
      (readU32 (devOracle 1) (usedBase + BitVec.ofNat 64 (4 + 8 * ((readU16 initReclaim.mem0 lastUsedBase).toNat % 256)))).toNat < 256 := by
    rw [hElemIdToNat]; exact hDescLt
  have hZextElemEq :
      BitVec.zeroExtend 64
        (readU32 (devOracle 1) (usedBase + BitVec.ofNat 64 (4 + 8 * ((readU16 initReclaim.mem0 lastUsedBase).toNat % 256)))) =
        initSubmit.rcx := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hElemIdToNat, Nat.mod_eq_of_lt (by omega)]
  have hDevOwnedR :
      initReclaim.mem0
        (ownerBase + BitVec.zeroExtend 64
          (readU32 (devOracle 1) (usedBase + BitVec.ofNat 64 (4 + 8 * ((readU16 initReclaim.mem0 lastUsedBase).toNat % 256))))) = 1 := by
    dsimp only [initReclaim]; rw [hZextElemEq]; exact hOwnFlipS
  rcases hR4 hNonEmptyR hElemIdLt hDevOwnedR with
    ⟨hRaxR, _, _, hOwnFlipR, hOwnOtherR, hOwnMapR, _, hOutIdR, _⟩
  have hOutIdEq : readU64 postR.abi.mem outDescIdBase = initSubmit.rcx := by
    rw [hOutIdR, hZextElemEq]
  have hRcxBvEq : initSubmit.rcx = BitVec.ofNat 64 d.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [d, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : initSubmit.rcx.toNat < 2 ^ 64)]
  have hOwner0d : ownerTableOf initSubmit.mem0 ownerBase d = .cpu := by
    simp only [ownerTableOf, ← hRcxBvEq, ownerBase, hCpuOwned, ownerOfByte]; rfl
  have hOwner1d : ownerTableOf postS.abi.mem ownerBase d = .device := by
    rw [hOwnMapS]; simp [updateOwner, d]
  have hFinEq : (⟨(readU32 (devOracle 1) (usedBase + BitVec.ofNat 64 (4 + 8 * ((readU16 initReclaim.mem0 lastUsedBase).toNat % 256)))).toNat, hElemIdLt⟩ : Fin 256) = d :=
    Fin.ext hElemIdToNat
  have hOwner2 : ownerTableOf postR.abi.mem ownerBase = ownerTableOf initSubmit.mem0 ownerBase := by
    funext j
    have hstep := congrFun hOwnMapR j
    change ownerTableOf postR.abi.mem ownerBase j =
      updateOwner (ownerTableOf postS.abi.mem ownerBase) _ .cpu j at hstep
    rw [hFinEq, hOwnMapS] at hstep
    rw [hstep]
    by_cases hjd : j = d
    · subst hjd; simp [updateOwner, hOwner0d]
    · have hne : j ≠ ⟨initSubmit.rcx.toNat, hDescLt⟩ := hjd
      simp [updateOwner, hjd, hne, ownerBase]
  have hCounts1 := owner_update_to_device_counts (ownerTableOf initSubmit.mem0 ownerBase) d hOwner0d
  rw [← hOwnMapS] at hCounts1
  have hWf1 : ownerTableWellFormed postS.abi.mem ownerBase := by
    intro j
    by_cases hjd : j.val = initSubmit.rcx.toNat
    · right
      have hEqAddr : BitVec.ofNat 64 j.val = initSubmit.rcx := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hjd, Nat.mod_eq_of_lt (by omega)]
      rw [hEqAddr]; exact hOwnFlipS
    · rw [hOwnOtherS j hjd]; exact hWf0 j
  have hWf2 : ownerTableWellFormed postR.abi.mem ownerBase := by
    intro j
    by_cases hjd : j.val = (readU32 (devOracle 1) (usedBase + BitVec.ofNat 64 (4 + 8 * ((readU16 initReclaim.mem0 lastUsedBase).toNat % 256)))).toNat
    · left
      have hEqAddr : BitVec.ofNat 64 j.val =
          BitVec.zeroExtend 64 (readU32 (devOracle 1) (usedBase + BitVec.ofNat 64 (4 + 8 * ((readU16 initReclaim.mem0 lastUsedBase).toNat % 256)))) := by
        rw [hjd, hElemIdToNat, hZextElemEq]; exact hRcxBvEq.symm
      rw [hEqAddr]; exact hOwnFlipR
    · rw [hOwnOtherR j hjd]; exact hWf1 j
  have hFrameFull : memFramePreserved initSubmit.mem0 postR.abi.mem
      [(availBase, AVAIL_RING_BYTES), (ownerBase, OWNER_TABLE_BYTES),
       (shadowBase, SHADOW_IDX_BYTES), (lastUsedBase, TX_LAST_USED_BYTES),
       (outDescIdBase, TX_OUT_DESC_ID_BYTES)] := by
    intro a hout
    have hS : postS.abi.mem a = initSubmit.mem0 a := by
      apply hFrameS a
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hout _ (by simp [availBase])
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hout _ (by simp [ownerBase])
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hout _ (by simp [shadowBase])
          · cases hr
    have hR : postR.abi.mem a = postS.abi.mem a := by
      apply hFrameR a
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hout _ (by simp [initReclaim, ownerBase])
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hout _ (by simp [initReclaim])
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hout _ (by simp [initReclaim])
          · cases hr
    exact hR.trans hS
  refine ⟨postS, postR, hExecS, hRaxS, hExecR, hRaxR, hOutIdEq,
    owner_count_conservation _, owner_count_conservation _, owner_count_conservation _,
    hOwner0d, hOwner1d, by rw [hOwner2]; exact hOwner0d, hOwner2,
    hCounts1.1, hCounts1.2, by rw [hOwner2], by rw [hOwner2],
    hWf1, hWf2, hOrdS, hZdfR, hAcqR, hFrameFull⟩

/-! ## 7. Adversarial Fail-Closed Negative Controls & 16-Bit Wraparound Corollaries -/

/-! ### 7.1 `tx_double_fetch_buggy_refuted` -/

def txReclaimBuggyDecoded : List DecodedVirtioInstr :=
  [ ⟨0x00, 0x04, .loadZx16 .rax { base := some .rdi, index := none, disp := some 2#64 }⟩,
    ⟨0x04, 0x08, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩,
    ⟨0x08, 0x0b, .cmp32RR .rax .r8⟩,
    ⟨0x0b, 0x0d, .jcc .e 0x52⟩,
    ⟨0x0d, 0x10, .lfence⟩,
    ⟨0x10, 0x13, .mov32RR .r9 .r8⟩,
    ⟨0x13, 0x1a, .and32Imm .r9 0xff#32⟩,
    ⟨0x1a, 0x1f, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩,
    ⟨0x1f, 0x26, .cmp32Imm .r10 0x100#32⟩,
    ⟨0x26, 0x28, .jcc .ae 0x55⟩,
    ⟨0x28, 0x2d, .loadZx8 .rax { base := some .rsi, index := some (.r10, 0), disp := none }⟩,
    ⟨0x2d, 0x30, .cmp32Imm .rax 1#32⟩,
    ⟨0x30, 0x32, .jcc .ne 0x5d⟩,
    ⟨0x32, 0x37, .store8Imm { base := some .rsi, index := some (.r10, 0), disp := none } 0#8⟩,
    ⟨0x37, 0x3a, .inc32R .r8⟩,
    ⟨0x3a, 0x41, .and32Imm .r8 0xffff#32⟩,
    ⟨0x41, 0x44, .store64 { base := some .rdx, index := none, disp := none } .r8⟩,
    ⟨0x44, 0x49, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩,
    ⟨0x49, 0x4c, .store64 { base := some .rcx, index := none, disp := none } .r10⟩,
    ⟨0x4c, 0x51, .mov32Imm .rax 1#32⟩,
    ⟨0x51, 0x52, .ret⟩,
    ⟨0x52, 0x54, .xor32RR .rax .rax⟩,
    ⟨0x54, 0x55, .ret⟩,
    ⟨0x55, 0x5c, .mov64Imm .rax (signExt32To64 0xffffffff)⟩,
    ⟨0x5c, 0x5d, .ret⟩,
    ⟨0x5d, 0x64, .mov64Imm .rax (signExt32To64 0xfffffffe)⟩,
    ⟨0x64, 0x65, .ret⟩ ]

private theorem dec_tb00 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x00 101 (0x0f :: 0xb7 :: 0x47 :: 0x02 :: rest) =
      some (⟨0x00, 0x04, .loadZx16 .rax { base := some .rdi, index := none, disp := some 2#64 }⟩, rest) := rfl
private theorem dec_tb04 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x04 101 (0x44 :: 0x0f :: 0xb7 :: 0x02 :: rest) =
      some (⟨0x04, 0x08, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩, rest) := rfl
private theorem dec_tb08 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x08 101 (0x44 :: 0x39 :: 0xc0 :: rest) =
      some (⟨0x08, 0x0b, .cmp32RR .rax .r8⟩, rest) := rfl
private theorem dec_tb0b (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x0b 101 (0x74 :: 0x45 :: rest) =
      some (⟨0x0b, 0x0d, .jcc .e 0x52⟩, rest) := rfl
private theorem dec_tb0d (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x0d 101 (0x0f :: 0xae :: 0xe8 :: rest) =
      some (⟨0x0d, 0x10, .lfence⟩, rest) := rfl
private theorem dec_tb10 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x10 101 (0x45 :: 0x89 :: 0xc1 :: rest) =
      some (⟨0x10, 0x13, .mov32RR .r9 .r8⟩, rest) := rfl
private theorem dec_tb13 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x13 101 (0x41 :: 0x81 :: 0xe1 :: 0xff :: 0x00 :: 0x00 :: 0x00 :: rest) =
      some (⟨0x13, 0x1a, .and32Imm .r9 0xff#32⟩, rest) := rfl
private theorem dec_tb1a (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x1a 101 (0x46 :: 0x8b :: 0x54 :: 0xcf :: 0x04 :: rest) =
      some (⟨0x1a, 0x1f, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩, rest) := rfl
private theorem dec_tb1f (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x1f 101 (0x41 :: 0x81 :: 0xfa :: 0x00 :: 0x01 :: 0x00 :: 0x00 :: rest) =
      some (⟨0x1f, 0x26, .cmp32Imm .r10 0x100#32⟩, rest) := rfl
private theorem dec_tb26 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x26 101 (0x73 :: 0x2d :: rest) =
      some (⟨0x26, 0x28, .jcc .ae 0x55⟩, rest) := rfl
private theorem dec_tb28 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x28 101 (0x42 :: 0x0f :: 0xb6 :: 0x04 :: 0x16 :: rest) =
      some (⟨0x28, 0x2d, .loadZx8 .rax { base := some .rsi, index := some (.r10, 0), disp := none }⟩, rest) := rfl
private theorem dec_tb2d (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x2d 101 (0x83 :: 0xf8 :: 0x01 :: rest) =
      some (⟨0x2d, 0x30, .cmp32Imm .rax 1#32⟩, rest) := rfl
private theorem dec_tb30 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x30 101 (0x75 :: 0x2b :: rest) =
      some (⟨0x30, 0x32, .jcc .ne 0x5d⟩, rest) := rfl
private theorem dec_tb32 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x32 101 (0x42 :: 0xc6 :: 0x04 :: 0x16 :: 0x00 :: rest) =
      some (⟨0x32, 0x37, .store8Imm { base := some .rsi, index := some (.r10, 0), disp := none } 0#8⟩, rest) := rfl
private theorem dec_tb37 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x37 101 (0x41 :: 0xff :: 0xc0 :: rest) =
      some (⟨0x37, 0x3a, .inc32R .r8⟩, rest) := rfl
private theorem dec_tb3a (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x3a 101 (0x41 :: 0x81 :: 0xe0 :: 0xff :: 0xff :: 0x00 :: 0x00 :: rest) =
      some (⟨0x3a, 0x41, .and32Imm .r8 0xffff#32⟩, rest) := rfl
private theorem dec_tb41 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x41 101 (0x4c :: 0x89 :: 0x02 :: rest) =
      some (⟨0x41, 0x44, .store64 { base := some .rdx, index := none, disp := none } .r8⟩, rest) := rfl
private theorem dec_tb44 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x44 101 (0x46 :: 0x8b :: 0x54 :: 0xcf :: 0x04 :: rest) =
      some (⟨0x44, 0x49, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩, rest) := rfl
private theorem dec_tb49 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x49 101 (0x4c :: 0x89 :: 0x11 :: rest) =
      some (⟨0x49, 0x4c, .store64 { base := some .rcx, index := none, disp := none } .r10⟩, rest) := rfl
private theorem dec_tb4c (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x4c 101 (0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: rest) =
      some (⟨0x4c, 0x51, .mov32Imm .rax 1#32⟩, rest) := rfl
private theorem dec_tb51 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x51 101 (0xc3 :: rest) = some (⟨0x51, 0x52, .ret⟩, rest) := rfl
private theorem dec_tb52 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x52 101 (0x31 :: 0xc0 :: rest) =
      some (⟨0x52, 0x54, .xor32RR .rax .rax⟩, rest) := rfl
private theorem dec_tb54 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x54 101 (0xc3 :: rest) = some (⟨0x54, 0x55, .ret⟩, rest) := rfl
private theorem dec_tb55 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x55 101 (0x48 :: 0xc7 :: 0xc0 :: 0xff :: 0xff :: 0xff :: 0xff :: rest) =
      some (⟨0x55, 0x5c, .mov64Imm .rax (signExt32To64 0xffffffff)⟩, rest) := rfl
private theorem dec_tb5c (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x5c 101 (0xc3 :: rest) = some (⟨0x5c, 0x5d, .ret⟩, rest) := rfl
private theorem dec_tb5d (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x5d 101 (0x48 :: 0xc7 :: 0xc0 :: 0xfe :: 0xff :: 0xff :: 0xff :: rest) =
      some (⟨0x5d, 0x64, .mov64Imm .rax (signExt32To64 0xfffffffe)⟩, rest) := rfl
private theorem dec_tb64 (rest : List UInt8) :
    decodeVirtioDmaInstrAt 0x64 101 (0xc3 :: rest) = some (⟨0x64, 0x65, .ret⟩, rest) := rfl

theorem decodeVirtioDmaProgram_tx_reclaim_buggy :
    decodeVirtioDmaProgram virtioTxReclaimDoubleFetchBuggyBytes = some txReclaimBuggyDecoded := by
  unfold decodeVirtioDmaProgram virtioTxReclaimDoubleFetchBuggyBytes txReclaimBuggyDecoded
  change decodeVirtioDmaLoop 101 0 101 _ = some _
  apply decodeVirtioDmaLoop_step (dec_tb00 _)
  apply decodeVirtioDmaLoop_step (dec_tb04 _)
  apply decodeVirtioDmaLoop_step (dec_tb08 _)
  apply decodeVirtioDmaLoop_step (dec_tb0b _)
  apply decodeVirtioDmaLoop_step (dec_tb0d _)
  apply decodeVirtioDmaLoop_step (dec_tb10 _)
  apply decodeVirtioDmaLoop_step (dec_tb13 _)
  apply decodeVirtioDmaLoop_step (dec_tb1a _)
  apply decodeVirtioDmaLoop_step (dec_tb1f _)
  apply decodeVirtioDmaLoop_step (dec_tb26 _)
  apply decodeVirtioDmaLoop_step (dec_tb28 _)
  apply decodeVirtioDmaLoop_step (dec_tb2d _)
  apply decodeVirtioDmaLoop_step (dec_tb30 _)
  apply decodeVirtioDmaLoop_step (dec_tb32 _)
  apply decodeVirtioDmaLoop_step (dec_tb37 _)
  apply decodeVirtioDmaLoop_step (dec_tb3a _)
  apply decodeVirtioDmaLoop_step (dec_tb41 _)
  apply decodeVirtioDmaLoop_step (dec_tb44 _)
  apply decodeVirtioDmaLoop_step (dec_tb49 _)
  apply decodeVirtioDmaLoop_step (dec_tb4c _)
  apply decodeVirtioDmaLoop_step (dec_tb51 _)
  apply decodeVirtioDmaLoop_step (dec_tb52 _)
  apply decodeVirtioDmaLoop_step (dec_tb54 _)
  apply decodeVirtioDmaLoop_step (dec_tb55 _)
  apply decodeVirtioDmaLoop_step (dec_tb5c _)
  apply decodeVirtioDmaLoop_step (dec_tb5d _)
  apply decodeVirtioDmaLoop_step (dec_tb64 _)
  rfl

/-- Concrete adversarial DMA oracle that exploits the TX double-fetch TOCTOU bug:
- Read #0 (`tx_used.idx`): returns `1`
- Read #1 (`tx_used.ring[0].id` — fetch #1, validated!): returns `7` (`< 256`, `owner[7] = 1` PASS!)
- Read #2 (`tx_used.ring[0].id` — buggy fetch #2!): returns `999` (`>= 256` OUT-OF-BOUNDS ID!) -/
def adversarialTxToctouOracle : Nat → BitVec 64 → UInt8
  | 0 => writeU16 emptyMem (0x10000#64 + 2#64) 1#16
  | 1 => writeU32 emptyMem (0x10000#64 + 4#64) 7#32
  | _ => writeU32 emptyMem (0x10000#64 + 4#64) 999#32

/-- Concrete initial CPU state for the adversarial TX double-fetch refutation witness:
`used = 0x10000`, `owner = 0x20000` (`owner[7] = 1`), `last_used = 0x30000` (`0`),
`out_desc_id = 0x40000`. -/
def txBuggyInitState : MemAbiInitState :=
  defaultMemAbiInit 0x10000#64 0x20000#64 0x30000#64 0x40000#64
    (writeU8 emptyMem (0x20000#64 + 7#64) 1)
    [(0x10000#64, USED_RING_BYTES)]

private theorem txBuggyInit_precond : virtioTxReclaimPrecond txBuggyInitState pollModeIF0 := by
  refine ⟨⟨rfl, rfl, rfl⟩, rfl, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- **Flagship Negative Control 1 (`tx_double_fetch_buggy_refuted`)**:
1. Constructively witnesses that `virtioTxReclaimDoubleFetchBuggyBytes` returns `post.abi.rax = 1`
   under `adversarialTxToctouOracle` YET commits `out_desc_id = 999 >= 256` and performs `2` reads
   of `tx_used.ring[0].id`!
2. Mathematically refutes `virtioTxReclaimUsedSafe virtioTxReclaimDoubleFetchBuggyBytes`! -/
theorem tx_double_fetch_buggy_refuted :
    (∃ post : DmaPostState,
      execVirtioDmaAbi
        { usedRingBase := some 0x10000#64, availRingBase := none,
          mmioNotifyAddr := none, devOracle := adversarialTxToctouOracle }
        virtioTxReclaimDoubleFetchBuggyBytes
        [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, TX_LAST_USED_BYTES),
         (0x40000#64, TX_OUT_DESC_ID_BYTES)]
        32 txBuggyInitState = some post ∧
      post.abi.rax = 1#64 ∧
      readU64 post.abi.mem 0x40000#64 = 999#64 ∧
      256 ≤ (readU64 post.abi.mem 0x40000#64).toNat ∧
      countReadUsedId post.trace = 2) ∧
    ¬ virtioTxReclaimUsedSafe virtioTxReclaimDoubleFetchBuggyBytes := by
  let cfg : DmaConfig :=
    { usedRingBase := some 0x10000#64, availRingBase := none,
      mmioNotifyAddr := none, devOracle := adversarialTxToctouOracle }
  let wr : List MemRange :=
    [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, TX_LAST_USED_BYTES),
     (0x40000#64, TX_OUT_DESC_ID_BYTES)]
  let m0 : Mem := writeU8 emptyMem (0x20000#64 + 7#64) 1
  let m1 : Mem := writeU8Bv m0 (0x20000#64 + 7#64) 0#8
  let m2 : Mem := writeU64 m1 0x30000#64 1#64
  let m3 : Mem := writeU64 m2 0x40000#64 999#64
  let tr1 : List DmaEvent := [.readUsedIdx (0x10000#64 + 2#64) 1#16]
  let tr2 : List DmaEvent := .dmaAcquire :: tr1
  let tr3 : List DmaEvent := .readUsedElem 0 .id (0x10000#64 + 4#64) 7#32 :: tr2
  let tr4 : List DmaEvent := .readUsedElem 0 .id (0x10000#64 + 4#64) 999#32 :: tr3
  let stBase : MemState := initMemStateFromAbi wr txBuggyInitState
  have hExecPost : execVirtioDmaAbi cfg virtioTxReclaimDoubleFetchBuggyBytes wr 32 txBuggyInitState =
      some {
        abi := { rax := 1#64, rbx := 0#64, rbp := 0#64,
                 r12 := 0#64, r13 := 0#64, r14 := 0#64, r15 := 0#64,
                 rsp := 0x00007FFFFFFFE000#64 + 8#64, retPc := 0x0000000000401000#64,
                 flags := logicFlags ((0#32 + 1#32) &&& 0xffff#32), mem := m3 },
        trace := tr4.reverse,
        dmaReadSeq := 3 } := by
    unfold execVirtioDmaAbi; rw [decodeVirtioDmaProgram_tx_reclaim_buggy]; dsimp only
    change execVirtioDmaLoop cfg (31 + 1) txReclaimBuggyDecoded 0 txBuggyInitState.retAddr
      { memSt := stBase, dmaReadSeq := 0, traceRev := [], redZoneClean := true } = _
    rw [step_loadZx16 (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x00 =
          some ⟨0x00, 0x04, .loadZx16 .rax { base := some .rdi, index := none, disp := some 2#64 }⟩)]
    have hr0 : readMem16Dma cfg { memSt := stBase, dmaReadSeq := 0, traceRev := [], redZoneClean := true }
        { base := some .rdi, index := none, disp := some 2#64 } =
        (1#16, { memSt := stBase, dmaReadSeq := 1, traceRev := tr1, redZoneClean := true }) := by
      unfold readMem16Dma
      simp only [cfg, stBase, wr, txBuggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        adversarialTxToctouOracle, evalMemAddr, getReg64, isRedZoneAccess, canReadCaller, tr1]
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
    rw [step_loadZx16 (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x04 =
          some ⟨0x04, 0x08, .loadZx16 .r8 { base := some .rdx, index := none, disp := none }⟩)]
    have hr1 : readMem16Dma cfg
        { memSt := { stBase with rax := 1#64 }, dmaReadSeq := 1, traceRev := tr1, redZoneClean := true }
        { base := some .rdx, index := none, disp := none } =
        (0#16, { memSt := { stBase with rax := 1#64 }, dmaReadSeq := 1, traceRev := tr1, redZoneClean := true }) := by
      unfold readMem16Dma
      simp only [cfg, stBase, wr, txBuggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, isRedZoneAccess, canReadCaller]
      have h16 : readU16 (writeU8 emptyMem (0x20000#64 + 7#64) 1) 0x30000#64 = 0#16 := by decide
      have hsp : inRangeSpanB 0x30000#64 2 (0x10000#64, USED_RING_BYTES) = false := by decide
      have hcan : inAnyRangeSpanB 0x30000#64 2 [(0x10000#64, USED_RING_BYTES)] = false := by decide
      have hcanW : inAnyRangeSpanB 0x30000#64 2
          [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, TX_LAST_USED_BYTES),
           (0x40000#64, TX_OUT_DESC_ID_BYTES)] = true := by decide
      have hrz : inRangeSpanB 0x30000#64 2 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [h16, hsp, hcan, hcanW, hrz, Bool.false_eq_true, ↓reduceIte,
        Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false, Bool.and_true]
    dsimp only [setReg64]; rw [show BitVec.zeroExtend 64 1#16 = 1#64 from rfl, hr1]
    dsimp only [setReg64]; rw [show BitVec.zeroExtend 64 0#16 = 0#64 from rfl]
    change execVirtioDmaLoop cfg (29 + 1) _ _ _ _ = _
    rw [step_cmp32RR (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x08 = some ⟨0x08, 0x0b, .cmp32RR .rax .r8⟩)]
    dsimp only [getReg32, getReg64]
    change execVirtioDmaLoop cfg (28 + 1) _ _ _ _ = _
    rw [step_jcc (taken := false)
          (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x0b = some ⟨0x0b, 0x0d, .jcc .e 0x52⟩)
          (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change execVirtioDmaLoop cfg (27 + 1) _ _ _ _ = _
    rw [step_lfence (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x0d = some ⟨0x0d, 0x10, .lfence⟩)]
    change execVirtioDmaLoop cfg (26 + 1) _ _ _ _ = _
    rw [step_mov32RR (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x10 = some ⟨0x10, 0x13, .mov32RR .r9 .r8⟩)]
    change execVirtioDmaLoop cfg (25 + 1) _ _ _ _ = _
    rw [step_and32Imm (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x13 = some ⟨0x13, 0x1a, .and32Imm .r9 0xff#32⟩)]
    dsimp only [setReg32, setReg64, getReg32, getReg64]
    rw [show BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 0#64)) &&& 255#32) = 0#64 from rfl]
    change execVirtioDmaLoop cfg (24 + 1) _ _ _ _ = _
    rw [step_load32 (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x1a =
          some ⟨0x1a, 0x1f, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩)]
    have hr2 : ∀ fls, readMem32Dma cfg
        { memSt := { stBase with rax := 1#64, r8 := 0#64, r9 := 0#64, flags := fls },
          dmaReadSeq := 1, traceRev := tr2, redZoneClean := true }
        { base := some .rdi, index := some (.r9, 3), disp := some 4#64 } =
        (7#32,
         { memSt := { stBase with rax := 1#64, r8 := 0#64, r9 := 0#64, flags := fls },
           dmaReadSeq := 2, traceRev := tr3, redZoneClean := true }) := by
      intro fls; unfold readMem32Dma
      simp only [cfg, stBase, wr, txBuggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        adversarialTxToctouOracle, evalMemAddr, getReg64, isRedZoneAccess, canReadCaller, tr3, tr2]
      have haddr : 0x10000#64 + (0#64 <<< 3#64) + 4#64 = 0x10000#64 + 4#64 := by decide
      have h32 : readU32 (writeU32 emptyMem (0x10000#64 + 4#64) 7#32) (0x10000#64 + 4#64) = 7#32 :=
        readU32_writeU32_self _ _ _
      have hsp : inRangeSpanB (0x10000#64 + 4#64) 4 (0x10000#64, USED_RING_BYTES) = true := by decide
      have hcan : inAnyRangeSpanB (0x10000#64 + 4#64) 4 [(0x10000#64, USED_RING_BYTES)] = true := by decide
      have hrz : inRangeSpanB (0x10000#64 + 4#64) 4 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      have hoff : (0x10000#64 + 4#64 - 0x10000#64).toNat = 4 := by decide
      simp only [haddr, h32, hsp, hcan, hrz, hoff, Bool.or_false, Bool.true_or,
        Bool.not_true, Bool.not_false, Bool.and_true, ↓reduceIte]
      rfl
    dsimp only; rw [hr2]
    dsimp only [setReg32, setReg64]; rw [show BitVec.zeroExtend 64 7#32 = 7#64 from rfl]
    change execVirtioDmaLoop cfg (23 + 1) _ _ _ _ = _
    rw [step_cmp32Imm (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x1f = some ⟨0x1f, 0x26, .cmp32Imm .r10 0x100#32⟩)]
    dsimp only [getReg32, getReg64]
    change execVirtioDmaLoop cfg (22 + 1) _ _ _ _ = _
    rw [step_jcc (taken := false)
          (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x26 = some ⟨0x26, 0x28, .jcc .ae 0x55⟩)
          (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change execVirtioDmaLoop cfg (21 + 1) _ _ _ _ = _
    rw [step_loadZx8 (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x28 =
          some ⟨0x28, 0x2d, .loadZx8 .rax { base := some .rsi, index := some (.r10, 0), disp := none }⟩)]
    have hr3 : ∀ fls, readMem8Dma cfg
        { memSt := { stBase with rax := 1#64, r8 := 0#64, r9 := 0#64, r10 := 7#64, flags := fls },
          dmaReadSeq := 2, traceRev := tr3, redZoneClean := true }
        { base := some .rsi, index := some (.r10, 0), disp := none } =
        (1#8,
         { memSt := { stBase with rax := 1#64, r8 := 0#64, r9 := 0#64, r10 := 7#64, flags := fls },
           dmaReadSeq := 2, traceRev := tr3, redZoneClean := true }) := by
      intro fls; unfold readMem8Dma
      simp only [cfg, stBase, wr, txBuggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, targetsUsedRing, isRedZoneAccess, canReadCaller, readU8Bv]
      have hb : writeU8 emptyMem (0x20000#64 + 7#64) 1 (0x20000#64 + 7#64) = 1 := writeU8_eq _ _ _
      have hsp : inRangeSpanB (0x20000#64 + 7#64) 1 (0x10000#64, USED_RING_BYTES) = false := by decide
      have hcanR : inAnyRangeSpanB (0x20000#64 + 7#64) 1 [(0x10000#64, USED_RING_BYTES)] = false := by decide
      have hcanW : inAnyRangeSpanB (0x20000#64 + 7#64) 1
          [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, TX_LAST_USED_BYTES),
           (0x40000#64, TX_OUT_DESC_ID_BYTES)] = true := by decide
      have hrz : inRangeSpanB (0x20000#64 + 7#64) 1 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [hb, hsp, hcanR, hcanW, hrz, Bool.false_eq_true, ↓reduceIte,
        Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false, Bool.and_true]
      rfl
    dsimp only; rw [hr3]
    dsimp only [setReg64]; rw [show BitVec.zeroExtend 64 1#8 = 1#64 from rfl]
    change execVirtioDmaLoop cfg (20 + 1) _ _ _ _ = _
    rw [step_cmp32Imm (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x2d = some ⟨0x2d, 0x30, .cmp32Imm .rax 1#32⟩)]
    dsimp only [getReg32, getReg64]
    change execVirtioDmaLoop cfg (19 + 1) _ _ _ _ = _
    rw [step_jcc (taken := false)
          (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x30 = some ⟨0x30, 0x32, .jcc .ne 0x5d⟩)
          (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change execVirtioDmaLoop cfg (18 + 1) _ _ _ _ = _
    rw [step_store8Imm (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x32 =
          some ⟨0x32, 0x37, .store8Imm { base := some .rsi, index := some (.r10, 0), disp := none } 0#8⟩)]
    have hw1 : ∀ fls, writeMem8Dma
        { memSt := { stBase with rax := 1#64, r8 := 0#64, r9 := 0#64, r10 := 7#64, flags := fls },
          dmaReadSeq := 2, traceRev := tr3, redZoneClean := true }
        { base := some .rsi, index := some (.r10, 0), disp := none } 0#8 =
        { memSt := { stBase with rax := 1#64, r8 := 0#64, r9 := 0#64, r10 := 7#64, flags := fls, mem := m1 },
          dmaReadSeq := 2, traceRev := tr3, redZoneClean := true } := by
      intro fls; unfold writeMem8Dma
      simp only [stBase, wr, txBuggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, isRedZoneAccess]
      have hcan : inAnyRangeSpanB (0x20000#64 + 7#64) 1
          [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, TX_LAST_USED_BYTES),
           (0x40000#64, TX_OUT_DESC_ID_BYTES)] = true := by decide
      have hrz : inRangeSpanB (0x20000#64 + 7#64) 1 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [hcan, hrz, Bool.or_false, Bool.not_true, Bool.not_false, Bool.and_true,
        writeU8BvCond, writeU8Cond_true, m1, m0, writeU8Bv]
    rw [hw1]
    change execVirtioDmaLoop cfg (17 + 1) _ _ _ _ = _
    rw [step_inc32R (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x37 = some ⟨0x37, 0x3a, .inc32R .r8⟩)]
    change execVirtioDmaLoop cfg (16 + 1) _ _ _ _ = _
    rw [step_and32Imm (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x3a = some ⟨0x3a, 0x41, .and32Imm .r8 0xffff#32⟩)]
    dsimp only [setReg32, setReg64, getReg32, getReg64]
    rw [show BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 0#64 + 1#32)) &&& 0xffff#32) = 1#64 from rfl]
    change execVirtioDmaLoop cfg (15 + 1) _ _ _ _ = _
    rw [step_store64 (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x41 =
          some ⟨0x41, 0x44, .store64 { base := some .rdx, index := none, disp := none } .r8⟩)]
    have hw2 : ∀ fls, writeMem64Dma
        { memSt := { stBase with rax := 1#64, r8 := 1#64, r9 := 0#64, r10 := 7#64, flags := fls, mem := m1 },
          dmaReadSeq := 2, traceRev := tr3, redZoneClean := true }
        { base := some .rdx, index := none, disp := none } 1#64 =
        { memSt := { stBase with rax := 1#64, r8 := 1#64, r9 := 0#64, r10 := 7#64, flags := fls, mem := m2 },
          dmaReadSeq := 2, traceRev := tr3, redZoneClean := true } := by
      intro fls; unfold writeMem64Dma
      simp only [stBase, wr, txBuggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, isRedZoneAccess]
      have hcan : inAnyRangeSpanB 0x30000#64 8
          [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, TX_LAST_USED_BYTES),
           (0x40000#64, TX_OUT_DESC_ID_BYTES)] = true := by decide
      have hrz : inRangeSpanB 0x30000#64 8 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [hcan, hrz, Bool.or_false, Bool.not_true, Bool.not_false, Bool.and_true,
        writeU64Cond, writeU8BvCond, writeU8Cond_true, m2, writeU64, writeU8Bv]
    dsimp only [getReg64]; rw [hw2]
    change execVirtioDmaLoop cfg (14 + 1) _ _ _ _ = _
    -- BUGGY SECOND FETCH OF `tx_used->ring[0].id`: adversarial oracle returns `999`!
    rw [step_load32 (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x44 =
          some ⟨0x44, 0x49, .load32 .r10 { base := some .rdi, index := some (.r9, 3), disp := some 4#64 }⟩)]
    have hr4 : ∀ fls, readMem32Dma cfg
        { memSt := { stBase with rax := 1#64, r8 := 1#64, r9 := 0#64, r10 := 7#64, flags := fls, mem := m2 },
          dmaReadSeq := 2, traceRev := tr3, redZoneClean := true }
        { base := some .rdi, index := some (.r9, 3), disp := some 4#64 } =
        (999#32,
         { memSt := { stBase with rax := 1#64, r8 := 1#64, r9 := 0#64, r10 := 7#64, flags := fls, mem := m2 },
           dmaReadSeq := 3, traceRev := tr4, redZoneClean := true }) := by
      intro fls; unfold readMem32Dma
      simp only [cfg, stBase, wr, txBuggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        adversarialTxToctouOracle, evalMemAddr, getReg64, isRedZoneAccess, canReadCaller, tr4, tr3]
      have haddr : 0x10000#64 + (0#64 <<< 3#64) + 4#64 = 0x10000#64 + 4#64 := by decide
      have h32 : readU32 (writeU32 emptyMem (0x10000#64 + 4#64) 999#32) (0x10000#64 + 4#64) = 999#32 :=
        readU32_writeU32_self _ _ _
      have hsp : inRangeSpanB (0x10000#64 + 4#64) 4 (0x10000#64, USED_RING_BYTES) = true := by decide
      have hcan : inAnyRangeSpanB (0x10000#64 + 4#64) 4 [(0x10000#64, USED_RING_BYTES)] = true := by decide
      have hrz : inRangeSpanB (0x10000#64 + 4#64) 4 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      have hoff : (0x10000#64 + 4#64 - 0x10000#64).toNat = 4 := by decide
      simp only [haddr, h32, hsp, hcan, hrz, hoff, Bool.or_false, Bool.true_or,
        Bool.not_true, Bool.not_false, Bool.and_true, ↓reduceIte]
      rfl
    dsimp only; rw [hr4]
    dsimp only [setReg32, setReg64]; rw [show BitVec.zeroExtend 64 999#32 = 999#64 from rfl]
    change execVirtioDmaLoop cfg (13 + 1) _ _ _ _ = _
    rw [step_store64 (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x49 =
          some ⟨0x49, 0x4c, .store64 { base := some .rcx, index := none, disp := none } .r10⟩)]
    have hw3 : ∀ fls, writeMem64Dma
        { memSt := { stBase with rax := 1#64, r8 := 1#64, r9 := 0#64, r10 := 999#64, flags := fls, mem := m2 },
          dmaReadSeq := 3, traceRev := tr4, redZoneClean := true }
        { base := some .rcx, index := none, disp := none } 999#64 =
        { memSt := { stBase with rax := 1#64, r8 := 1#64, r9 := 0#64, r10 := 999#64, flags := fls, mem := m3 },
          dmaReadSeq := 3, traceRev := tr4, redZoneClean := true } := by
      intro fls; unfold writeMem64Dma
      simp only [stBase, wr, txBuggyInitState, defaultMemAbiInit, initMemStateFromAbi,
        evalMemAddr, getReg64, isRedZoneAccess]
      have hcan : inAnyRangeSpanB 0x40000#64 8
          [(0x20000#64, OWNER_TABLE_BYTES), (0x30000#64, TX_LAST_USED_BYTES),
           (0x40000#64, TX_OUT_DESC_ID_BYTES)] = true := by decide
      have hrz : inRangeSpanB 0x40000#64 8 (0x00007FFFFFFFE000#64 - 128#64, 128#64) = false := by decide
      simp only [hcan, hrz, Bool.or_false, Bool.not_true, Bool.not_false, Bool.and_true,
        writeU64Cond, writeU8BvCond, writeU8Cond_true, m3, writeU64, writeU8Bv]
    dsimp only [getReg64]; rw [hw3]
    change execVirtioDmaLoop cfg (12 + 1) _ _ _ _ = _
    rw [step_mov32Imm (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x4c = some ⟨0x4c, 0x51, .mov32Imm .rax 1#32⟩)]
    change execVirtioDmaLoop cfg (11 + 1) _ _ _ _ = _
    rw [step_ret_ok (by rfl : findVirtioInstr txReclaimBuggyDecoded 0x51 = some ⟨0x51, 0x52, .ret⟩)
          rfl rfl rfl rfl rfl]
    rfl
  have hRead999 : readU64 m3 0x40000#64 = 999#64 := readU64_writeU64_self _ _ _
  have hCount2 : countReadUsedId tr4.reverse = 2 := by
    simp [tr4, tr3, tr2, tr1, countReadUsedId]
  constructor
  · refine ⟨_, hExecPost, rfl, hRead999, ?_, hCount2⟩
    rw [hRead999]; decide
  · intro hSafe
    rcases hSafe txBuggyInitState adversarialTxToctouOracle pollModeIF0 txBuggyInit_precond with
      ⟨post, hEx, hZdf, _, _⟩
    have heq : post = _ := Option.some.inj (hEx.symm.trans hExecPost)
    rw [heq] at hZdf
    have hIdLe1 : countReadUsedId tr4.reverse ≤ 1 := hZdf.2.1
    rw [hCount2] at hIdLe1
    omega

/-! ### 7.2 `tx_submit_missing_sfence_refuted` -/

/-- **Flagship Negative Control 2 (`tx_submit_missing_sfence_refuted`)**:
Replacing `sfence` (`0F AE F8`) with `nop; nop; nop` (`90 90 90`) still returns `1`,
yet emits `[writeAvailRing, writeAvailIdx]` with ZERO `dmaReleaseBarrier` — mathematically
refuting `virtioTxSubmitAvailSafe virtioTxSubmitNoSfenceBuggyBytes`! -/
theorem tx_submit_missing_sfence_refuted :
    ¬ virtioTxSubmitAvailSafe virtioTxSubmitNoSfenceBuggyBytes := by
  unfold virtioTxSubmitAvailSafe
  rw [virtioTxSubmitNoSfenceBuggyBytes_eq_recycle]
  exact recycle_missing_sfence_refuted

/-! ### 7.3 Explicit 16-Bit Wraparound (`65535 → 0`) Corollaries -/

/-- Explicit 16-bit wraparound witness (`last_used_idx = 65535 → 0`) for `virtio_tx_reclaim_used`. -/
theorem tx_reclaim_wraparound_65535_to_0
    (init : MemAbiInitState) (devOracle : Nat → BitVec 64 → UInt8) (pollHyp : SingleCorePollModeHyp)
    (hpre : virtioTxReclaimPrecond init pollHyp)
    (hLast : readU16 init.mem0 init.rdx = 65535#16)
    (hUsed : readU16 (devOracle 0) (init.rdi + 2#64) = 0#16)
    (hIdLt : (readU32 (devOracle 1) (init.rdi + BitVec.ofNat 64 (4 + 8 * 255))).toNat < 256)
    (hOwn : init.mem0 (init.rsi + BitVec.zeroExtend 64 (readU32 (devOracle 1) (init.rdi + BitVec.ofNat 64 (4 + 8 * 255)))) = 1) :
    ∃ post : DmaPostState,
      execVirtioDmaAbi
        { usedRingBase := some init.rdi, availRingBase := none, mmioNotifyAddr := none, devOracle := devOracle }
        virtioTxReclaimUsedBytes
        [(init.rsi, OWNER_TABLE_BYTES), (init.rdx, TX_LAST_USED_BYTES), (init.rcx, TX_OUT_DESC_ID_BYTES)]
        32 init = some post ∧
      post.abi.rax = 1#64 ∧
      readU64 post.abi.mem init.rdx = 0#64 := by
  rcases virtio_tx_reclaim_used_sound init devOracle pollHyp hpre with
    ⟨post, hexec, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hC4⟩
  have hMod : (readU16 init.mem0 init.rdx).toNat % 256 = 255 := by rw [hLast]; rfl
  have hNe : readU16 (devOracle 0) (init.rdi + 2#64) ≠ readU16 init.mem0 init.rdx := by
    rw [hUsed, hLast]; decide
  rw [← hMod] at hIdLt hOwn
  rcases hC4 hNe hIdLt hOwn with ⟨hRax, _, _, _, _, _, hWrap, _, _⟩
  rw [hLast] at hWrap
  exact ⟨post, hexec, hRax, hWrap⟩

/-- Explicit 16-bit wraparound witness (`shadow_avail_idx = 65535 → 0`) for `virtio_tx_submit_avail`. -/
theorem tx_submit_wraparound_65535_to_0
    (init : MemAbiInitState) (devOracle : Nat → BitVec 64 → UInt8) (pollHyp : SingleCorePollModeHyp)
    (hpre : virtioTxSubmitPrecond init pollHyp)
    (hSh : readU16 init.mem0 init.rdx = 65535#16)
    (hIdLt : init.rcx.toNat < 256)
    (hOwn : init.mem0 (init.rsi + init.rcx) = 0) :
    ∃ post : DmaPostState,
      execVirtioDmaAbi
        { usedRingBase := none, availRingBase := some init.rdi, mmioNotifyAddr := none, devOracle := devOracle }
        virtioTxSubmitAvailBytes
        [(init.rdi, AVAIL_RING_BYTES), (init.rsi, OWNER_TABLE_BYTES), (init.rdx, SHADOW_IDX_BYTES)]
        24 init = some post ∧
      post.abi.rax = 1#64 ∧
      readU16 post.abi.mem (init.rdi + 2#64) = 0#16 ∧
      readU64 post.abi.mem init.rdx = 0#64 := by
  rw [virtioTxSubmitAvailBytes_eq_recycle]
  exact recycle_wraparound_65535_to_0 init devOracle pollHyp hpre hSh hIdLt hOwn

end X86_64VirtioTxSem
