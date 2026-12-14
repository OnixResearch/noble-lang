/-
  EbpfXdpSem.lean — Verified `T2_PORTABLE_BYTECODE` Linux XDP eBPF Target Semantics

  Self-contained pure Lean 4.35 formalization of the 64-bit little-endian eBPF ISA (`bpfel`,
  RFC 9669) for Linux XDP packet filters, paired with a first-order Noble SSA XDP Packet Filter
  IR (`XdpProg`), an exact 8-byte decoder/encoder, memory-safe execution semantics with explicit
  packet-bounds and `<= 512 B` stack-bound fault states, a generic reflective validator
  (`validateEbpfXdp`) with universal soundness (`validateEbpfXdp_sound`), 2 concrete verified
  XDP filters (`xdp_ipv4_udp_port_filter` and `xdp_resp_syn_guard`), and 3 fail-closed negative
  controls.

  Honest Tier Disclosure (`T2_PORTABLE_BYTECODE`):
  - Refinement and packet/stack memory safety are proved down to exact 8-byte `bpfel` bytecode
    in pure Lean 4.35 + `nanoda_bin` (8 MiB stack) + `leanchecker-paranoid --fresh`.
  - Residual assumption: `linux_ebpf_verifier_and_jit_outside_lean_tcb`.
  - Axioms: subset of `["propext", "Classical.choice", "Quot.sound"]` ONLY.
-/

namespace EbpfXdpSem

/-! ## 1. XDP Verdicts & Architecture Constants -/

/-- Standard Linux `enum xdp_action` verdicts returned in `r0`. -/
inductive XdpVerdict where
  | aborted -- XDP_ABORTED = 0
  | drop    -- XDP_DROP    = 1
  | pass    -- XDP_PASS    = 2
  | tx      -- XDP_TX      = 3
deriving DecidableEq, Repr

def XdpVerdict.toUInt64 : XdpVerdict → UInt64
  | .aborted => 0
  | .drop    => 1
  | .pass    => 2
  | .tx      => 3

def XdpVerdict.toNat : XdpVerdict → Nat
  | .aborted => 0
  | .drop    => 1
  | .pass    => 2
  | .tx      => 3

/-- Maximum eBPF per-frame stack size in bytes (Linux kernel limit). -/
def maxStackBytes : Nat := 512

/-- Number of eBPF registers (`r0`..`r10`, with `r10` read-only frame pointer). -/
def numRegs : Nat := 11

/-! ## 2. 64-bit eBPF (`bpfel`) Instruction Set & Exact 8-Byte Codec -/

inductive BpfLoadWidth where
  | u8  -- BPF_B  (1 byte)
  | u16 -- BPF_H  (2 bytes)
  | u32 -- BPF_W  (4 bytes)
  | u64 -- BPF_DW (8 bytes)
deriving DecidableEq, Repr

def BpfLoadWidth.bytes : BpfLoadWidth → Nat
  | .u8  => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8

inductive SwapWidth where
  | be16
  | be32
  | be64
deriving DecidableEq, Repr

def SwapWidth.bits : SwapWidth → Nat
  | .be16 => 16
  | .be32 => 32
  | .be64 => 64

inductive BpfAluOp where
  | mov
  | add
  | sub
  | and
  | or
  | xor
  | lsh
  | rsh
deriving DecidableEq, Repr

inductive JmpCmp where
  | eq
  | ne
  | gt
  | ge
  | lt
  | le
  | jset
deriving DecidableEq, Repr

/-- Standard 64-bit eBPF (`bpfel`) instruction subset for XDP packet filters. -/
inductive EbpfInstr where
  | ldxMem (w : BpfLoadWidth) (dst src : Nat) (off : Int)
  | stxMem (w : BpfLoadWidth) (dst src : Nat) (off : Int)
  | alu64Imm (op : BpfAluOp) (dst : Nat) (imm : Int)
  | alu64Reg (op : BpfAluOp) (dst src : Nat)
  | beSwap (w : SwapWidth) (dst : Nat)
  | jmpImm (cmp : JmpCmp) (dst : Nat) (off : Int) (imm : Int)
  | jmpReg (cmp : JmpCmp) (dst src : Nat) (off : Int)
  | ja (off : Int)
  | exit
deriving DecidableEq, Repr

/-- Decode signed 16-bit little-endian integer from two bytes. -/
def decodeI16LE (b0 b1 : UInt8) : Int :=
  let u : Nat := b0.toNat + b1.toNat * 256
  if u < 32768 then Int.ofNat u else Int.ofNat u - 65536

/-- Encode signed 16-bit integer to two little-endian bytes (kernel-fast pure `Nat`). -/
def encodeI16LE (v : Int) : UInt8 × UInt8 :=
  let u : Nat := if v ≥ 0 then v.toNat % 65536 else (65536 - ((-v).toNat % 65536)) % 65536
  (UInt8.ofNat (u % 256), UInt8.ofNat ((u / 256) % 256))

/-- Decode signed 32-bit little-endian integer from four bytes. -/
def decodeI32LE (b0 b1 b2 b3 : UInt8) : Int :=
  let u : Nat :=
    b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216
  if u < 2147483648 then Int.ofNat u else Int.ofNat u - 4294967296

/-- Encode signed 32-bit integer to four little-endian bytes (kernel-fast pure `Nat`). -/
def encodeI32LE (v : Int) : UInt8 × UInt8 × UInt8 × UInt8 :=
  let u : Nat := if v ≥ 0 then v.toNat % 4294967296 else (4294967296 - ((-v).toNat % 4294967296)) % 4294967296
  ( UInt8.ofNat (u % 256),
    UInt8.ofNat ((u / 256) % 256),
    UInt8.ofNat ((u / 65536) % 256),
    UInt8.ofNat ((u / 16777216) % 256) )

/-- Exact 8-byte `bpfel` instruction decoder (RFC 9669).
    Rejects unknown opcodes, invalid registers (`>= 11`), or invalid operands. -/
def decodeEbpfInstr (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : Option EbpfInstr :=
  let op := b0.toNat
  let dst := b1.toNat % 16
  let src := b1.toNat / 16
  let off := decodeI16LE b2 b3
  let imm := decodeI32LE b4 b5 b6 b7
  if dst ≥ numRegs || src ≥ numRegs then none
  else match op with
    -- LDX_MEM
    | 0x71 => if imm == 0 then some (.ldxMem .u8  dst src off) else none
    | 0x69 => if imm == 0 then some (.ldxMem .u16 dst src off) else none
    | 0x61 => if imm == 0 then some (.ldxMem .u32 dst src off) else none
    | 0x79 => if imm == 0 then some (.ldxMem .u64 dst src off) else none
    -- STX_MEM
    | 0x73 => if imm == 0 then some (.stxMem .u8  dst src off) else none
    | 0x6b => if imm == 0 then some (.stxMem .u16 dst src off) else none
    | 0x63 => if imm == 0 then some (.stxMem .u32 dst src off) else none
    | 0x7b => if imm == 0 then some (.stxMem .u64 dst src off) else none
    -- ALU64_IMM
    | 0xb7 => if src == 0 && off == 0 then some (.alu64Imm .mov dst imm) else none
    | 0x07 => if src == 0 && off == 0 then some (.alu64Imm .add dst imm) else none
    | 0x17 => if src == 0 && off == 0 then some (.alu64Imm .sub dst imm) else none
    | 0x57 => if src == 0 && off == 0 then some (.alu64Imm .and dst imm) else none
    | 0x47 => if src == 0 && off == 0 then some (.alu64Imm .or  dst imm) else none
    | 0xa7 => if src == 0 && off == 0 then some (.alu64Imm .xor dst imm) else none
    | 0x67 => if src == 0 && off == 0 then some (.alu64Imm .lsh dst imm) else none
    | 0x77 => if src == 0 && off == 0 then some (.alu64Imm .rsh dst imm) else none
    -- ALU64_REG
    | 0xbf => if off == 0 && imm == 0 then some (.alu64Reg .mov dst src) else none
    | 0x0f => if off == 0 && imm == 0 then some (.alu64Reg .add dst src) else none
    | 0x1f => if off == 0 && imm == 0 then some (.alu64Reg .sub dst src) else none
    | 0x5f => if off == 0 && imm == 0 then some (.alu64Reg .and dst src) else none
    | 0x4f => if off == 0 && imm == 0 then some (.alu64Reg .or  dst src) else none
    | 0xaf => if off == 0 && imm == 0 then some (.alu64Reg .xor dst src) else none
    | 0x6f => if off == 0 && imm == 0 then some (.alu64Reg .lsh dst src) else none
    | 0x7f => if off == 0 && imm == 0 then some (.alu64Reg .rsh dst src) else none
    -- BPF_ALU | BPF_END | BPF_TO_BE (0xdc)
    | 0xdc =>
      if src == 0 && off == 0 then
        if imm == 16 then some (.beSwap .be16 dst)
        else if imm == 32 then some (.beSwap .be32 dst)
        else if imm == 64 then some (.beSwap .be64 dst)
        else none
      else none
    -- JMP_IMM
    | 0x15 => if src == 0 then some (.jmpImm .eq   dst off imm) else none
    | 0x25 => if src == 0 then some (.jmpImm .gt   dst off imm) else none
    | 0x35 => if src == 0 then some (.jmpImm .ge   dst off imm) else none
    | 0x45 => if src == 0 then some (.jmpImm .jset dst off imm) else none
    | 0x55 => if src == 0 then some (.jmpImm .ne   dst off imm) else none
    | 0xa5 => if src == 0 then some (.jmpImm .lt   dst off imm) else none
    | 0xb5 => if src == 0 then some (.jmpImm .le   dst off imm) else none
    -- JMP_REG
    | 0x1d => if imm == 0 then some (.jmpReg .eq   dst src off) else none
    | 0x2d => if imm == 0 then some (.jmpReg .gt   dst src off) else none
    | 0x3d => if imm == 0 then some (.jmpReg .ge   dst src off) else none
    | 0x4d => if imm == 0 then some (.jmpReg .jset dst src off) else none
    | 0x5d => if imm == 0 then some (.jmpReg .ne   dst src off) else none
    | 0xad => if imm == 0 then some (.jmpReg .lt   dst src off) else none
    | 0xbd => if imm == 0 then some (.jmpReg .le   dst src off) else none
    -- JA & EXIT
    | 0x05 => if dst == 0 && src == 0 && imm == 0 then some (.ja off) else none
    | 0x95 => if dst == 0 && src == 0 && off == 0 && imm == 0 then some .exit else none
    | _    => none

/-- Exact 8-byte `bpfel` instruction encoder. -/
def encodeEbpfInstr (ins : EbpfInstr) : List UInt8 :=
  let pack (op : UInt8) (dst src : Nat) (off : Int) (imm : Int) : List UInt8 :=
    let regs := UInt8.ofNat ((src % 16) * 16 + (dst % 16))
    let (o0, o1) := encodeI16LE off
    let (i0, i1, i2, i3) := encodeI32LE imm
    [op, regs, o0, o1, i0, i1, i2, i3]
  match ins with
  | .ldxMem .u8  d s o => pack 0x71 d s o 0
  | .ldxMem .u16 d s o => pack 0x69 d s o 0
  | .ldxMem .u32 d s o => pack 0x61 d s o 0
  | .ldxMem .u64 d s o => pack 0x79 d s o 0
  | .stxMem .u8  d s o => pack 0x73 d s o 0
  | .stxMem .u16 d s o => pack 0x6b d s o 0
  | .stxMem .u32 d s o => pack 0x63 d s o 0
  | .stxMem .u64 d s o => pack 0x7b d s o 0
  | .alu64Imm .mov d imm => pack 0xb7 d 0 0 imm
  | .alu64Imm .add d imm => pack 0x07 d 0 0 imm
  | .alu64Imm .sub d imm => pack 0x17 d 0 0 imm
  | .alu64Imm .and d imm => pack 0x57 d 0 0 imm
  | .alu64Imm .or  d imm => pack 0x47 d 0 0 imm
  | .alu64Imm .xor d imm => pack 0xa7 d 0 0 imm
  | .alu64Imm .lsh d imm => pack 0x67 d 0 0 imm
  | .alu64Imm .rsh d imm => pack 0x77 d 0 0 imm
  | .alu64Reg .mov d s => pack 0xbf d s 0 0
  | .alu64Reg .add d s => pack 0x0f d s 0 0
  | .alu64Reg .sub d s => pack 0x1f d s 0 0
  | .alu64Reg .and d s => pack 0x5f d s 0 0
  | .alu64Reg .or  d s => pack 0x4f d s 0 0
  | .alu64Reg .xor d s => pack 0xaf d s 0 0
  | .alu64Reg .lsh d s => pack 0x6f d s 0 0
  | .alu64Reg .rsh d s => pack 0x7f d s 0 0
  | .beSwap w d => pack 0xdc d 0 0 (Int.ofNat w.bits)
  | .jmpImm .eq   d o imm => pack 0x15 d 0 o imm
  | .jmpImm .gt   d o imm => pack 0x25 d 0 o imm
  | .jmpImm .ge   d o imm => pack 0x35 d 0 o imm
  | .jmpImm .jset d o imm => pack 0x45 d 0 o imm
  | .jmpImm .ne   d o imm => pack 0x55 d 0 o imm
  | .jmpImm .lt   d o imm => pack 0xa5 d 0 o imm
  | .jmpImm .le   d o imm => pack 0xb5 d 0 o imm
  | .jmpReg .eq   d s o => pack 0x1d d s o 0
  | .jmpReg .gt   d s o => pack 0x2d d s o 0
  | .jmpReg .ge   d s o => pack 0x3d d s o 0
  | .jmpReg .jset d s o => pack 0x4d d s o 0
  | .jmpReg .ne   d s o => pack 0x5d d s o 0
  | .jmpReg .lt   d s o => pack 0xad d s o 0
  | .jmpReg .le   d s o => pack 0xbd d s o 0
  | .ja o => pack 0x05 0 0 o 0
  | .exit => pack 0x95 0 0 0 0

/-- Decode a byte stream into a list of eBPF instructions (tail-recursive for 8 MiB stack safety).
    Fails closed (`none`) on trailing non-8-byte chunks or any invalid instruction. -/
def decodeEbpfProgramAux (acc : List EbpfInstr) : List UInt8 → Option (List EbpfInstr)
  | [] => some acc.reverse
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    match decodeEbpfInstr b0 b1 b2 b3 b4 b5 b6 b7 with
    | some ins => decodeEbpfProgramAux (ins :: acc) rest
    | none => none
  | _ => none

def decodeEbpfProgram (bytes : List UInt8) : Option (List EbpfInstr) :=
  decodeEbpfProgramAux [] bytes

def encodeEbpfProgram (insns : List EbpfInstr) : List UInt8 :=
  insns.foldr (fun ins acc => encodeEbpfInstr ins ++ acc) []

/-- Encodability predicate for 8-byte `bpfel` instructions (registers `< 11`, signed 16-bit `off`, signed 32-bit `imm`). -/
def wfEbpfInstr : EbpfInstr → Bool
  | .ldxMem _ dst src off =>
    dst < numRegs && src < numRegs && decide (-32768 ≤ off) && decide (off < 32768)
  | .stxMem _ dst src off =>
    dst < numRegs && src < numRegs && decide (-32768 ≤ off) && decide (off < 32768)
  | .alu64Imm _ dst imm =>
    dst < numRegs && decide (-2147483648 ≤ imm) && decide (imm < 2147483648)
  | .alu64Reg _ dst src =>
    dst < numRegs && src < numRegs
  | .beSwap _ dst =>
    dst < numRegs
  | .jmpImm _ dst off imm =>
    dst < numRegs && decide (-32768 ≤ off) && decide (off < 32768) &&
    decide (-2147483648 ≤ imm) && decide (imm < 2147483648)
  | .jmpReg _ dst src off =>
    dst < numRegs && src < numRegs && decide (-32768 ≤ off) && decide (off < 32768)
  | .ja off =>
    decide (-32768 ≤ off) && decide (off < 32768)
  | .exit => true

private theorem decodeI16LE_encodeI16LE (v : Int) (h1 : -32768 ≤ v) (h2 : v < 32768) :
    decodeI16LE (encodeI16LE v).1 (encodeI16LE v).2 = v := by
  unfold decodeI16LE encodeI16LE
  by_cases hv : 0 ≤ v
  · have hge : v ≥ 0 := hv
    have hlt : v.toNat < 32768 := by omega
    have hmod : v.toNat % 65536 = v.toNat := Nat.mod_eq_of_lt (by omega)
    simp only [hge, ↓reduceIte, hmod]
    have hb0 : (UInt8.ofNat (v.toNat % 256)).toNat = v.toNat % 256 := by
      change (v.toNat % 256) % 256 = v.toNat % 256; omega
    have hb1 : (UInt8.ofNat ((v.toNat / 256) % 256)).toNat = v.toNat / 256 := by
      change ((v.toNat / 256) % 256) % 256 = v.toNat / 256; omega
    rw [hb0, hb1]
    have hsum : v.toNat % 256 + v.toNat / 256 * 256 = v.toNat := by omega
    rw [hsum]
    simp only [hlt, ↓reduceIte, Int.ofNat_eq_natCast]
    omega
  · have hnotge : ¬ (v ≥ 0) := hv
    simp only [hnotge, ↓reduceIte]
    have hneg : 1 ≤ (-v).toNat ∧ (-v).toNat ≤ 32768 := by omega
    have hmod1 : (-v).toNat % 65536 = (-v).toNat := Nat.mod_eq_of_lt (by omega)
    have hmod2 : (65536 - (-v).toNat) % 65536 = 65536 - (-v).toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod1, hmod2]
    let u := 65536 - (-v).toNat
    have hu1 : 32768 ≤ u ∧ u < 65536 := by omega
    have hb0 : (UInt8.ofNat (u % 256)).toNat = u % 256 := by
      change (u % 256) % 256 = u % 256; omega
    have hb1 : (UInt8.ofNat ((u / 256) % 256)).toNat = u / 256 := by
      change ((u / 256) % 256) % 256 = u / 256; omega
    rw [hb0, hb1]
    have hsum : u % 256 + u / 256 * 256 = u := by omega
    rw [hsum]
    have hnotlt : ¬ (u < 32768) := by omega
    simp only [hnotlt, ↓reduceIte, Int.ofNat_eq_natCast]
    omega

private theorem decodeI32LE_encodeI32LE (v : Int) (h1 : -2147483648 ≤ v) (h2 : v < 2147483648) :
    let e := encodeI32LE v
    decodeI32LE e.1 e.2.1 e.2.2.1 e.2.2.2 = v := by
  dsimp only
  unfold decodeI32LE encodeI32LE
  by_cases hv : 0 ≤ v
  · have hge : v ≥ 0 := hv
    have hlt : v.toNat < 2147483648 := by omega
    have hmod : v.toNat % 4294967296 = v.toNat := Nat.mod_eq_of_lt (by omega)
    simp only [hge, ↓reduceIte, hmod]
    have hb0 : (UInt8.ofNat (v.toNat % 256)).toNat = v.toNat % 256 := by
      change (v.toNat % 256) % 256 = v.toNat % 256; omega
    have hb1 : (UInt8.ofNat ((v.toNat / 256) % 256)).toNat = (v.toNat / 256) % 256 := by
      change ((v.toNat / 256) % 256) % 256 = (v.toNat / 256) % 256; omega
    have hb2 : (UInt8.ofNat ((v.toNat / 65536) % 256)).toNat = (v.toNat / 65536) % 256 := by
      change ((v.toNat / 65536) % 256) % 256 = (v.toNat / 65536) % 256; omega
    have hb3 : (UInt8.ofNat ((v.toNat / 16777216) % 256)).toNat = v.toNat / 16777216 := by
      change ((v.toNat / 16777216) % 256) % 256 = v.toNat / 16777216; omega
    rw [hb0, hb1, hb2, hb3]
    have hsum :
      v.toNat % 256 + (v.toNat / 256) % 256 * 256 + (v.toNat / 65536) % 256 * 65536 +
        v.toNat / 16777216 * 16777216 = v.toNat := by omega
    rw [hsum]
    simp only [hlt, ↓reduceIte, Int.ofNat_eq_natCast]
    omega
  · have hnotge : ¬ (v ≥ 0) := hv
    simp only [hnotge, ↓reduceIte]
    have hneg : 1 ≤ (-v).toNat ∧ (-v).toNat ≤ 2147483648 := by omega
    have hmod1 : (-v).toNat % 4294967296 = (-v).toNat := Nat.mod_eq_of_lt (by omega)
    have hmod2 : (4294967296 - (-v).toNat) % 4294967296 = 4294967296 - (-v).toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod1, hmod2]
    let u := 4294967296 - (-v).toNat
    have hu1 : 2147483648 ≤ u ∧ u < 4294967296 := by omega
    have hb0 : (UInt8.ofNat (u % 256)).toNat = u % 256 := by
      change (u % 256) % 256 = u % 256; omega
    have hb1 : (UInt8.ofNat ((u / 256) % 256)).toNat = (u / 256) % 256 := by
      change ((u / 256) % 256) % 256 = (u / 256) % 256; omega
    have hb2 : (UInt8.ofNat ((u / 65536) % 256)).toNat = (u / 65536) % 256 := by
      change ((u / 65536) % 256) % 256 = (u / 65536) % 256; omega
    have hb3 : (UInt8.ofNat ((u / 16777216) % 256)).toNat = u / 16777216 := by
      change ((u / 16777216) % 256) % 256 = u / 16777216; omega
    rw [hb0, hb1, hb2, hb3]
    have hsum :
      u % 256 + (u / 256) % 256 * 256 + (u / 65536) % 256 * 65536 +
        u / 16777216 * 16777216 = u := by omega
    rw [hsum]
    have hnotlt : ¬ (u < 2147483648) := by omega
    simp only [hnotlt, ↓reduceIte, Int.ofNat_eq_natCast]
    omega

private theorem regs_mod16 (d : Nat) (hd : d < numRegs) : d % 16 = d := by
  simp only [numRegs] at hd; omega

private theorem regs_pack_src_nat (d s : Nat) (hd : d < numRegs) (hs : s < numRegs) :
    (s % 16 * 16 + d) % 256 / 16 = s := by
  simp only [numRegs] at hd hs; omega

private theorem regs_pack_src_zero (d : Nat) (hd : d < numRegs) :
    d % 256 / 16 = 0 := by
  simp only [numRegs] at hd; omega

private theorem decodeEbpfProgramAux_cons_encode (acc : List EbpfInstr) (ins : EbpfInstr)
    (rest : List UInt8) (hWf : wfEbpfInstr ins = true) :
    decodeEbpfProgramAux acc (encodeEbpfInstr ins ++ rest) =
      decodeEbpfProgramAux (ins :: acc) rest := by
  have h0i16 : decodeI16LE (encodeI16LE 0).1 (encodeI16LE 0).2 = 0 := by decide
  have h0i32 : decodeI32LE (encodeI32LE 0).1 (encodeI32LE 0).2.1 (encodeI32LE 0).2.2.1 (encodeI32LE 0).2.2.2 = 0 := by decide
  cases ins with
  | ldxMem w d s o =>
    simp only [wfEbpfInstr, Bool.and_eq_true, decide_eq_true_eq] at hWf
    rcases hWf with ⟨⟨⟨hd, hs⟩, ho1⟩, ho2⟩
    have ho := decodeI16LE_encodeI16LE o ho1 ho2
    have hdst := regs_mod16 d hd
    have hsrc := regs_pack_src_nat d s hd hs
    have hnd : ¬ (numRegs ≤ d) := by omega
    have hns : ¬ (numRegs ≤ s) := by omega
    cases w <;> simp [encodeEbpfInstr, decodeEbpfProgramAux, decodeEbpfInstr, hsrc, hdst, ho, h0i32, hnd, hns]
  | stxMem w d s o =>
    simp only [wfEbpfInstr, Bool.and_eq_true, decide_eq_true_eq] at hWf
    rcases hWf with ⟨⟨⟨hd, hs⟩, ho1⟩, ho2⟩
    have ho := decodeI16LE_encodeI16LE o ho1 ho2
    have hdst := regs_mod16 d hd
    have hsrc := regs_pack_src_nat d s hd hs
    have hnd : ¬ (numRegs ≤ d) := by omega
    have hns : ¬ (numRegs ≤ s) := by omega
    cases w <;> simp [encodeEbpfInstr, decodeEbpfProgramAux, decodeEbpfInstr, hsrc, hdst, ho, h0i32, hnd, hns]
  | alu64Imm op d imm =>
    simp only [wfEbpfInstr, Bool.and_eq_true, decide_eq_true_eq] at hWf
    rcases hWf with ⟨⟨hd, hi1⟩, hi2⟩
    have hi := decodeI32LE_encodeI32LE imm hi1 hi2
    have hdst := regs_mod16 d hd
    have hsrc := regs_pack_src_zero d hd
    have hnd : ¬ (numRegs ≤ d) := by omega
    have hn0 : ¬ (numRegs = 0) := by decide
    cases op <;> simp [encodeEbpfInstr, decodeEbpfProgramAux, decodeEbpfInstr, hdst, hsrc, h0i16, hi, hnd, hn0]
  | alu64Reg op d s =>
    simp only [wfEbpfInstr, Bool.and_eq_true, decide_eq_true_eq] at hWf
    rcases hWf with ⟨hd, hs⟩
    have hdst := regs_mod16 d hd
    have hsrc := regs_pack_src_nat d s hd hs
    have hnd : ¬ (numRegs ≤ d) := by omega
    have hns : ¬ (numRegs ≤ s) := by omega
    cases op <;> simp [encodeEbpfInstr, decodeEbpfProgramAux, decodeEbpfInstr, hsrc, hdst, h0i16, h0i32, hnd, hns]
  | beSwap w d =>
    simp only [wfEbpfInstr, decide_eq_true_eq] at hWf
    have hdst := regs_mod16 d hWf
    have hsrc := regs_pack_src_zero d hWf
    have hnd : ¬ (numRegs ≤ d) := by omega
    have hn0 : ¬ (numRegs = 0) := by decide
    have h16 : decodeI32LE (encodeI32LE 16).1 (encodeI32LE 16).2.1 (encodeI32LE 16).2.2.1 (encodeI32LE 16).2.2.2 = 16 := by decide
    have h32 : decodeI32LE (encodeI32LE 32).1 (encodeI32LE 32).2.1 (encodeI32LE 32).2.2.1 (encodeI32LE 32).2.2.2 = 32 := by decide
    have h64 : decodeI32LE (encodeI32LE 64).1 (encodeI32LE 64).2.1 (encodeI32LE 64).2.2.1 (encodeI32LE 64).2.2.2 = 64 := by decide
    cases w <;> simp [encodeEbpfInstr, SwapWidth.bits, decodeEbpfProgramAux, decodeEbpfInstr, hdst, hsrc, h0i16, hnd, hn0, h16, h32, h64]
  | jmpImm cmp d o imm =>
    simp only [wfEbpfInstr, Bool.and_eq_true, decide_eq_true_eq] at hWf
    rcases hWf with ⟨⟨⟨⟨hd, ho1⟩, ho2⟩, hi1⟩, hi2⟩
    have ho := decodeI16LE_encodeI16LE o ho1 ho2
    have hi := decodeI32LE_encodeI32LE imm hi1 hi2
    have hdst := regs_mod16 d hd
    have hsrc := regs_pack_src_zero d hd
    have hnd : ¬ (numRegs ≤ d) := by omega
    have hn0 : ¬ (numRegs = 0) := by decide
    cases cmp <;> simp [encodeEbpfInstr, decodeEbpfProgramAux, decodeEbpfInstr, hdst, hsrc, ho, hi, hnd, hn0]
  | jmpReg cmp d s o =>
    simp only [wfEbpfInstr, Bool.and_eq_true, decide_eq_true_eq] at hWf
    rcases hWf with ⟨⟨⟨hd, hs⟩, ho1⟩, ho2⟩
    have ho := decodeI16LE_encodeI16LE o ho1 ho2
    have hdst := regs_mod16 d hd
    have hsrc := regs_pack_src_nat d s hd hs
    have hnd : ¬ (numRegs ≤ d) := by omega
    have hns : ¬ (numRegs ≤ s) := by omega
    cases cmp <;> simp [encodeEbpfInstr, decodeEbpfProgramAux, decodeEbpfInstr, hsrc, hdst, ho, h0i32, hnd, hns]
  | ja o =>
    simp only [wfEbpfInstr, Bool.and_eq_true, decide_eq_true_eq] at hWf
    have ho := decodeI16LE_encodeI16LE o hWf.1 hWf.2
    have hn0 : ¬ (numRegs = 0) := by decide
    simp [encodeEbpfInstr, decodeEbpfProgramAux, decodeEbpfInstr, ho, h0i32, hn0]
  | exit =>
    have hn0 : ¬ (numRegs = 0) := by decide
    simp [encodeEbpfInstr, decodeEbpfProgramAux, decodeEbpfInstr, h0i16, h0i32, hn0]

private theorem decodeEbpfProgramAux_encodeEbpfProgram (acc insns : List EbpfInstr)
    (hWf : insns.all wfEbpfInstr = true) :
    decodeEbpfProgramAux acc (encodeEbpfProgram insns) = some (acc.reverse ++ insns) := by
  induction insns generalizing acc with
  | nil => simp [encodeEbpfProgram, decodeEbpfProgramAux]
  | cons ins tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hWf
    have hCons : encodeEbpfProgram (ins :: tail) = encodeEbpfInstr ins ++ encodeEbpfProgram tail := rfl
    rw [hCons]
    rw [decodeEbpfProgramAux_cons_encode acc ins (encodeEbpfProgram tail) hWf.1]
    rw [ih (ins :: acc) hWf.2]
    simp

/-- **Exact 8-byte `bpfel` codec roundtrip theorem** for all well-formed eBPF programs. -/
theorem decodeEbpfProgram_encodeEbpfProgram (insns : List EbpfInstr)
    (hWf : insns.all wfEbpfInstr = true) :
    decodeEbpfProgram (encodeEbpfProgram insns) = some insns := by
  simpa [decodeEbpfProgram] using decodeEbpfProgramAux_encodeEbpfProgram [] insns hWf

/-! ## 3. Machine State, Memory-Safe Execution & Big-Endian Swap Equivalence -/

/-- 11-register file (`r0`..`r10`) with definitional O(1) lookup/update. -/
structure Regs where
  r0  : UInt64 := 0
  r1  : UInt64 := 0
  r2  : UInt64 := 0
  r3  : UInt64 := 0
  r4  : UInt64 := 0
  r5  : UInt64 := 0
  r6  : UInt64 := 0
  r7  : UInt64 := 0
  r8  : UInt64 := 0
  r9  : UInt64 := 0
  r10 : UInt64 := 0

def Regs.get (rs : Regs) : Nat → UInt64
  | 0  => rs.r0
  | 1  => rs.r1
  | 2  => rs.r2
  | 3  => rs.r3
  | 4  => rs.r4
  | 5  => rs.r5
  | 6  => rs.r6
  | 7  => rs.r7
  | 8  => rs.r8
  | 9  => rs.r9
  | _  => rs.r10

def Regs.set (rs : Regs) (r : Nat) (v : UInt64) : Regs :=
  match r with
  | 0  => { rs with r0 := v }
  | 1  => { rs with r1 := v }
  | 2  => { rs with r2 := v }
  | 3  => { rs with r3 := v }
  | 4  => { rs with r4 := v }
  | 5  => { rs with r5 := v }
  | 6  => { rs with r6 := v }
  | 7  => { rs with r7 := v }
  | 8  => { rs with r8 := v }
  | 9  => { rs with r9 := v }
  | _  => rs -- r10 is read-only frame pointer

/-- Static eBPF stack bound check (`<= 512 B`, negative offsets from `r10`, no writes to `r10`). -/
def instrStackSafe (ins : EbpfInstr) : Bool :=
  match ins with
  | .ldxMem w dst src off =>
    if dst == 10 then false
    else if src == 10 then
      (off < 0) && ((-off).toNat ≤ maxStackBytes) && (w.bytes ≤ (-off).toNat)
    else true
  | .stxMem w dst _src off =>
    if dst == 10 then
      (off < 0) && ((-off).toNat ≤ maxStackBytes) && (w.bytes ≤ (-off).toNat)
    else false
  | .alu64Imm _ dst _ => dst != 10
  | .alu64Reg _ dst _ => dst != 10
  | .beSwap _ dst     => dst != 10
  | .jmpImm _ _ _ _   => true
  | .jmpReg _ _ _ _   => true
  | .ja _             => true
  | .exit             => true

def checkStackBound512 (insns : List EbpfInstr) : Bool :=
  insns.all instrStackSafe

/-- Read a byte from a packet list, returning 0 if out of range (only called after bounds check). -/
def pktByte (pkt : List UInt8) (idx : Nat) : UInt64 :=
  (pkt.getD idx 0).toUInt64

/-- Little-endian wire load from packet buffer (after explicit bounds check). -/
def loadLePkt (w : BpfLoadWidth) (pkt : List UInt8) (off : Nat) : UInt64 :=
  match w with
  | .u8 => pktByte pkt off
  | .u16 =>
    pktByte pkt off ||| (pktByte pkt (off + 1) <<< 8)
  | .u32 =>
    pktByte pkt off |||
    (pktByte pkt (off + 1) <<< 8) |||
    (pktByte pkt (off + 2) <<< 16) |||
    (pktByte pkt (off + 3) <<< 24)
  | .u64 =>
    pktByte pkt off |||
    (pktByte pkt (off + 1) <<< 8) |||
    (pktByte pkt (off + 2) <<< 16) |||
    (pktByte pkt (off + 3) <<< 24) |||
    (pktByte pkt (off + 4) <<< 32) |||
    (pktByte pkt (off + 5) <<< 40) |||
    (pktByte pkt (off + 6) <<< 48) |||
    (pktByte pkt (off + 7) <<< 56)

/-- Big-endian wire load from packet buffer (canonical network byte order). -/
def loadBePkt (w : BpfLoadWidth) (pkt : List UInt8) (off : Nat) : UInt64 :=
  match w with
  | .u8 => pktByte pkt off
  | .u16 =>
    (pktByte pkt off <<< 8) ||| pktByte pkt (off + 1)
  | .u32 =>
    (pktByte pkt off <<< 24) |||
    (pktByte pkt (off + 1) <<< 16) |||
    (pktByte pkt (off + 2) <<< 8) |||
    pktByte pkt (off + 3)
  | .u64 =>
    (pktByte pkt off <<< 56) |||
    (pktByte pkt (off + 1) <<< 48) |||
    (pktByte pkt (off + 2) <<< 40) |||
    (pktByte pkt (off + 3) <<< 32) |||
    (pktByte pkt (off + 4) <<< 24) |||
    (pktByte pkt (off + 5) <<< 16) |||
    (pktByte pkt (off + 6) <<< 8) |||
    pktByte pkt (off + 7)

/-- Exact eBPF `BPF_TO_BE` byte-swap semantics (`0xdc`, `imm = 16 / 32 / 64`). -/
def evalBeSwap (w : SwapWidth) (v : UInt64) : UInt64 :=
  match w with
  | .be16 =>
    ((v &&& 0x00ff) <<< 8) ||| ((v >>> 8) &&& 0x00ff)
  | .be32 =>
    ((v &&& 0x000000ff) <<< 24) |||
    (((v >>> 8) &&& 0x000000ff) <<< 16) |||
    (((v >>> 16) &&& 0x000000ff) <<< 8) |||
    ((v >>> 24) &&& 0x000000ff)
  | .be64 =>
    ((v &&& 0xff) <<< 56) |||
    (((v >>> 8) &&& 0xff) <<< 48) |||
    (((v >>> 16) &&& 0xff) <<< 40) |||
    (((v >>> 24) &&& 0xff) <<< 32) |||
    (((v >>> 32) &&& 0xff) <<< 24) |||
    (((v >>> 40) &&& 0xff) <<< 16) |||
    (((v >>> 48) &&& 0xff) <<< 8) |||
    ((v >>> 56) &&& 0xff)

private theorem mask255_getLsbD (i : Nat) :
    (BitVec.ofNat 64 255).getLsbD i = decide (i < 8) := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hi : i < 8
  · have h64 : i < 64 := by omega
    simp only [hi, h64, decide_true, Bool.true_and]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
  · by_cases h64 : i < 64
    · simp only [hi, h64, decide_false, decide_true, Bool.true_and]
      have h28 : (2 ^ 8 : Nat) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow : 255 < 2 ^ i := by omega
      exact Nat.testBit_lt_two_pow hpow
    · simp [hi, h64]

private theorem uint8_bv_getLsbD_ge (b : UInt8) (i : Nat) (hi : 8 ≤ i) :
    b.toBitVec.getLsbD i = false := by
  rw [BitVec.getLsbD]
  have h28 : (2 ^ 8 : Nat) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hlt : b.toBitVec.toNat < 2 ^ i := by
    have := b.toBitVec.isLt
    omega
  exact Nat.testBit_lt_two_pow hlt

private theorem uint8_toUInt64_toNat (b : UInt8) : b.toUInt64.toNat = b.toNat := by
  rfl

private theorem u64_testBit_255 (i : Nat) : (255 : Nat).testBit i = decide (i < 8) := by
  by_cases hi : i < 8
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
  · simp only [hi, decide_false]
    have h28 : (2 ^ 8 : Nat) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.testBit_lt_two_pow (by omega)

private theorem uint8_testBit_ge (b : UInt8) (i : Nat) (hi : 8 ≤ i) :
    b.toNat.testBit i = false := by
  have h28 : (2 ^ 8 : Nat) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hlt : b.toNat < 2 ^ i := by
    have := b.toBitVec.isLt
    exact Nat.lt_of_lt_of_le this h28
  exact Nat.testBit_lt_two_pow hlt

private theorem u64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.eq_of_toNat_eq h

private theorem testBit_mod_u64 (n i : Nat) (hi : i < 64) :
    (n % 18446744073709551616).testBit i = n.testBit i := by
  change (n % 2 ^ 64).testBit i = n.testBit i
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

private theorem u64_toNat_testBit_ge64 (x : UInt64) (i : Nat) (hi : ¬ i < 64) :
    x.toNat.testBit i = false := by
  have hlt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hpow : (2 ^ 64 : Nat) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hpow)

private theorem u64_toNat_shl_k (x : UInt64) (k : Nat) (hk : k < 64) :
    (x <<< UInt64.ofNat k).toNat = (x.toNat <<< k) % 18446744073709551616 := by
  have h1 : (UInt64.ofNat k).toNat = k := by
    change k % 18446744073709551616 = k
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : k % 64 = k := Nat.mod_eq_of_lt hk
  rw [UInt64.toNat_shiftLeft, h1, h2]

private theorem u64_toNat_shr_k (x : UInt64) (k : Nat) (hk : k < 64) :
    (x >>> UInt64.ofNat k).toNat = x.toNat >>> k := by
  have h1 : (UInt64.ofNat k).toNat = k := by
    change k % 18446744073709551616 = k
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : k % 64 = k := Nat.mod_eq_of_lt hk
  rw [UInt64.toNat_shiftRight, h1, h2]

private theorem u64_toNat_shl8 (x : UInt64) : (x <<< 8).toNat = (x.toNat <<< 8) % 18446744073709551616 :=
  u64_toNat_shl_k x 8 (by omega)
private theorem u64_toNat_shl16 (x : UInt64) : (x <<< 16).toNat = (x.toNat <<< 16) % 18446744073709551616 :=
  u64_toNat_shl_k x 16 (by omega)
private theorem u64_toNat_shl24 (x : UInt64) : (x <<< 24).toNat = (x.toNat <<< 24) % 18446744073709551616 :=
  u64_toNat_shl_k x 24 (by omega)
private theorem u64_toNat_shl32 (x : UInt64) : (x <<< 32).toNat = (x.toNat <<< 32) % 18446744073709551616 :=
  u64_toNat_shl_k x 32 (by omega)
private theorem u64_toNat_shl40 (x : UInt64) : (x <<< 40).toNat = (x.toNat <<< 40) % 18446744073709551616 :=
  u64_toNat_shl_k x 40 (by omega)
private theorem u64_toNat_shl48 (x : UInt64) : (x <<< 48).toNat = (x.toNat <<< 48) % 18446744073709551616 :=
  u64_toNat_shl_k x 48 (by omega)
private theorem u64_toNat_shl56 (x : UInt64) : (x <<< 56).toNat = (x.toNat <<< 56) % 18446744073709551616 :=
  u64_toNat_shl_k x 56 (by omega)

private theorem u64_toNat_shr8 (x : UInt64) : (x >>> 8).toNat = x.toNat >>> 8 :=
  u64_toNat_shr_k x 8 (by omega)
private theorem u64_toNat_shr16 (x : UInt64) : (x >>> 16).toNat = x.toNat >>> 16 :=
  u64_toNat_shr_k x 16 (by omega)
private theorem u64_toNat_shr24 (x : UInt64) : (x >>> 24).toNat = x.toNat >>> 24 :=
  u64_toNat_shr_k x 24 (by omega)
private theorem u64_toNat_shr32 (x : UInt64) : (x >>> 32).toNat = x.toNat >>> 32 :=
  u64_toNat_shr_k x 32 (by omega)
private theorem u64_toNat_shr40 (x : UInt64) : (x >>> 40).toNat = x.toNat >>> 40 :=
  u64_toNat_shr_k x 40 (by omega)
private theorem u64_toNat_shr48 (x : UInt64) : (x >>> 48).toNat = x.toNat >>> 48 :=
  u64_toNat_shr_k x 48 (by omega)
private theorem u64_toNat_shr56 (x : UInt64) : (x >>> 56).toNat = x.toNat >>> 56 :=
  u64_toNat_shr_k x 56 (by omega)

private theorem byte_lane_bit (b : UInt8) (k i : Nat) (hi : i < 64) :
    ((b.toNat <<< k) % 18446744073709551616).testBit i =
      (decide (k ≤ i) && decide (i < k + 8) && b.toNat.testBit (i - k)) := by
  rw [testBit_mod_u64 _ i hi, Nat.testBit_shiftLeft]
  by_cases h1 : k ≤ i
  · by_cases h2 : i < k + 8
    · simp [h1, h2]
    · simp [h1, h2, uint8_testBit_ge b (i - k) (by omega)]
  · simp [h1]

private theorem beSwap_be16_of_bytes (b0 b1 : UInt8) :
    evalBeSwap .be16 (b0.toUInt64 ||| (b1.toUInt64 <<< 8)) =
      (b0.toUInt64 <<< 8) ||| b1.toUInt64 := by
  apply u64_eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · simp only [evalBeSwap, UInt64.toNat_or, UInt64.toNat_and,
               u64_toNat_shl8, u64_toNat_shr8, uint8_toUInt64_toNat,
               show (0x00ff : UInt64).toNat = 255 from rfl,
               Nat.testBit_or, Nat.testBit_and, testBit_mod_u64 _ i hi,
               Nat.testBit_shiftLeft, Nat.testBit_shiftRight, u64_testBit_255]
    by_cases h8 : i < 8
    · simp [h8, show ¬(8 ≤ i) by omega, show 8 ≤ 8 + i by omega,
            show 8 + i - 8 = i by omega, uint8_testBit_ge b0 (8 + i) (by omega),
            testBit_mod_u64 _ (8 + i) (by omega)]
    · by_cases h16 : i < 16
      · simp [h8, show 8 ≤ i by omega, show i - 8 < 8 by omega,
              show ¬(8 ≤ i - 8) by omega, uint8_testBit_ge b1 i (by omega),
              testBit_mod_u64 _ (i - 8) (by omega)]
      · simp [h8, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
              uint8_testBit_ge b0 (i - 8) (by omega), uint8_testBit_ge b1 i (by omega)]
  · rw [u64_toNat_testBit_ge64 _ i hi, u64_toNat_testBit_ge64 _ i hi]

private theorem beSwap_be32_of_bytes (b0 b1 b2 b3 : UInt8) :
    evalBeSwap .be32
      (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)) =
      (b0.toUInt64 <<< 24) ||| (b1.toUInt64 <<< 16) ||| (b2.toUInt64 <<< 8) ||| b3.toUInt64 := by
  apply u64_eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · simp only [evalBeSwap, UInt64.toNat_or, UInt64.toNat_and,
               u64_toNat_shl8, u64_toNat_shl16, u64_toNat_shl24,
               u64_toNat_shr8, u64_toNat_shr16, u64_toNat_shr24,
               uint8_toUInt64_toNat,
               show (0x000000ff : UInt64).toNat = 255 from rfl,
               Nat.testBit_or, Nat.testBit_and, testBit_mod_u64 _ i hi,
               Nat.testBit_shiftLeft, Nat.testBit_shiftRight, u64_testBit_255]
    by_cases h8 : i < 8
    · simp [h8, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
            testBit_mod_u64 _ (24 + i) (by omega),
            show 8 ≤ 24 + i by omega, show 16 ≤ 24 + i by omega, show 24 ≤ 24 + i by omega,
            show 24 + i - 24 = i by omega,
            uint8_testBit_ge b0 (24 + i) (by omega),
            uint8_testBit_ge b1 (24 + i - 8) (by omega),
            uint8_testBit_ge b2 (24 + i - 16) (by omega)]
    · by_cases h16 : i < 16
      · simp [h8, show 8 ≤ i by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
              show i - 8 < 8 by omega,
              testBit_mod_u64 _ (16 + (i - 8)) (by omega),
              show 8 ≤ 16 + (i - 8) by omega, show 16 ≤ 16 + (i - 8) by omega,
              show ¬(24 ≤ 16 + (i - 8)) by omega, show 16 + (i - 8) - 16 = i - 8 by omega,
              uint8_testBit_ge b0 (16 + (i - 8)) (by omega),
              uint8_testBit_ge b1 (16 + (i - 8) - 8) (by omega),
              uint8_testBit_ge b3 i (by omega)]
      · by_cases h24 : i < 24
        · simp [h8, show 8 ≤ i by omega, show 16 ≤ i by omega, show ¬(24 ≤ i) by omega,
                show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
                testBit_mod_u64 _ (8 + (i - 16)) (by omega),
                show 8 ≤ 8 + (i - 16) by omega, show ¬(16 ≤ 8 + (i - 16)) by omega,
                show ¬(24 ≤ 8 + (i - 16)) by omega, show 8 + (i - 16) - 8 = i - 16 by omega,
                uint8_testBit_ge b0 (8 + (i - 16)) (by omega),
                uint8_testBit_ge b2 (i - 8) (by omega),
                uint8_testBit_ge b3 i (by omega)]
        · by_cases h32 : i < 32
          · simp [h8, show 8 ≤ i by omega, show 16 ≤ i by omega, show 24 ≤ i by omega,
                  show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega, show i - 24 < 8 by omega,
                  testBit_mod_u64 _ (i - 24) (by omega),
                  show ¬(8 ≤ i - 24) by omega, show ¬(16 ≤ i - 24) by omega, show ¬(24 ≤ i - 24) by omega,
                  uint8_testBit_ge b1 (i - 16) (by omega),
                  uint8_testBit_ge b2 (i - 8) (by omega),
                  uint8_testBit_ge b3 i (by omega)]
          · simp [h8, show 8 ≤ i by omega, show 16 ≤ i by omega, show 24 ≤ i by omega,
                  show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega, show ¬(i - 24 < 8) by omega,
                  uint8_testBit_ge b0 (i - 24) (by omega),
                  uint8_testBit_ge b1 (i - 16) (by omega),
                  uint8_testBit_ge b2 (i - 8) (by omega),
                  uint8_testBit_ge b3 i (by omega)]
  · rw [u64_toNat_testBit_ge64 _ i hi, u64_toNat_testBit_ge64 _ i hi]

private theorem u64_le8_testBit (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (i : Nat) (hi : i < 64) :
    (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
     (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)).toNat.testBit i =
    if i < 8 then b0.toNat.testBit i
    else if i < 16 then b1.toNat.testBit (i - 8)
    else if i < 24 then b2.toNat.testBit (i - 16)
    else if i < 32 then b3.toNat.testBit (i - 24)
    else if i < 40 then b4.toNat.testBit (i - 32)
    else if i < 48 then b5.toNat.testBit (i - 40)
    else if i < 56 then b6.toNat.testBit (i - 48)
    else b7.toNat.testBit (i - 56) := by
  simp only [UInt64.toNat_or, u64_toNat_shl8, u64_toNat_shl16, u64_toNat_shl24,
             u64_toNat_shl32, u64_toNat_shl40, u64_toNat_shl48, u64_toNat_shl56,
             uint8_toUInt64_toNat, Nat.testBit_or, byte_lane_bit _ _ i hi]
  by_cases h8 : i < 8
  · simp [h8, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
          show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, uint8_testBit_ge b0 i (by omega), show 8 ≤ i by omega,
            show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
            show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, uint8_testBit_ge b0 i (by omega), show 16 ≤ i by omega,
              show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
              show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
      · by_cases h32 : i < 32
        · simp [h8, h16, h24, h32, uint8_testBit_ge b0 i (by omega), show 24 ≤ i by omega,
                show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
        · by_cases h40 : i < 40
          · simp [h8, h16, h24, h32, h40, uint8_testBit_ge b0 i (by omega), show 32 ≤ i by omega,
                  show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
          · by_cases h48 : i < 48
            · simp [h8, h16, h24, h32, h40, h48, uint8_testBit_ge b0 i (by omega), show 40 ≤ i by omega,
                    show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
            · by_cases h56 : i < 56
              · simp [h8, h16, h24, h32, h40, h48, h56, uint8_testBit_ge b0 i (by omega),
                      show 48 ≤ i by omega, show ¬(56 ≤ i) by omega]
              · simp [h8, h16, h24, h32, h40, h48, h56, uint8_testBit_ge b0 i (by omega),
                      show 56 ≤ i by omega, hi]

private theorem u64_be8_testBit (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (i : Nat) (hi : i < 64) :
    ((b0.toUInt64 <<< 56) ||| (b1.toUInt64 <<< 48) ||| (b2.toUInt64 <<< 40) ||| (b3.toUInt64 <<< 32) |||
     (b4.toUInt64 <<< 24) ||| (b5.toUInt64 <<< 16) ||| (b6.toUInt64 <<< 8) ||| b7.toUInt64).toNat.testBit i =
    if i < 8 then b7.toNat.testBit i
    else if i < 16 then b6.toNat.testBit (i - 8)
    else if i < 24 then b5.toNat.testBit (i - 16)
    else if i < 32 then b4.toNat.testBit (i - 24)
    else if i < 40 then b3.toNat.testBit (i - 32)
    else if i < 48 then b2.toNat.testBit (i - 40)
    else if i < 56 then b1.toNat.testBit (i - 48)
    else b0.toNat.testBit (i - 56) := by
  simp only [UInt64.toNat_or, u64_toNat_shl8, u64_toNat_shl16, u64_toNat_shl24,
             u64_toNat_shl32, u64_toNat_shl40, u64_toNat_shl48, u64_toNat_shl56,
             uint8_toUInt64_toNat, Nat.testBit_or, byte_lane_bit _ _ i hi]
  by_cases h8 : i < 8
  · simp [h8, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
          show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, uint8_testBit_ge b7 i (by omega), show 8 ≤ i by omega,
            show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
            show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, uint8_testBit_ge b7 i (by omega), show 16 ≤ i by omega,
              show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
              show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
      · by_cases h32 : i < 32
        · simp [h8, h16, h24, h32, uint8_testBit_ge b7 i (by omega), show 24 ≤ i by omega,
                show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
        · by_cases h40 : i < 40
          · simp [h8, h16, h24, h32, h40, uint8_testBit_ge b7 i (by omega), show 32 ≤ i by omega,
                  show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
          · by_cases h48 : i < 48
            · simp [h8, h16, h24, h32, h40, h48, uint8_testBit_ge b7 i (by omega), show 40 ≤ i by omega,
                    show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
            · by_cases h56 : i < 56
              · simp [h8, h16, h24, h32, h40, h48, h56, uint8_testBit_ge b7 i (by omega),
                      show 48 ≤ i by omega, show ¬(56 ≤ i) by omega]
              · simp [h8, h16, h24, h32, h40, h48, h56, uint8_testBit_ge b7 i (by omega),
                      show 56 ≤ i by omega, hi]

private theorem evalBeSwap_be64_testBit (v : UInt64) (i : Nat) (hi : i < 64) :
    (evalBeSwap .be64 v).toNat.testBit i =
    if i < 8 then v.toNat.testBit (56 + i)
    else if i < 16 then v.toNat.testBit (48 + (i - 8))
    else if i < 24 then v.toNat.testBit (40 + (i - 16))
    else if i < 32 then v.toNat.testBit (32 + (i - 24))
    else if i < 40 then v.toNat.testBit (24 + (i - 32))
    else if i < 48 then v.toNat.testBit (16 + (i - 40))
    else if i < 56 then v.toNat.testBit (8 + (i - 48))
    else v.toNat.testBit (i - 56) := by
  simp only [evalBeSwap, UInt64.toNat_or, UInt64.toNat_and,
             u64_toNat_shl8, u64_toNat_shl16, u64_toNat_shl24,
             u64_toNat_shl32, u64_toNat_shl40, u64_toNat_shl48, u64_toNat_shl56,
             u64_toNat_shr8, u64_toNat_shr16, u64_toNat_shr24,
             u64_toNat_shr32, u64_toNat_shr40, u64_toNat_shr48, u64_toNat_shr56,
             show (0xff : UInt64).toNat = 255 from rfl,
             Nat.testBit_or, Nat.testBit_and, testBit_mod_u64 _ i hi,
             Nat.testBit_shiftLeft, Nat.testBit_shiftRight, u64_testBit_255]
  by_cases h8 : i < 8
  · simp [h8, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
          show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show 8 ≤ i by omega, show i - 8 < 8 by omega,
            show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
            show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show 16 ≤ i by omega, show i - 16 < 8 by omega,
              show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
              show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
      · by_cases h32 : i < 32
        · simp [h8, h16, h24, h32, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                show 24 ≤ i by omega, show i - 24 < 8 by omega,
                show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
        · by_cases h40 : i < 40
          · simp [h8, h16, h24, h32, h40, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                  show ¬(i - 24 < 8) by omega, show 32 ≤ i by omega, show i - 32 < 8 by omega,
                  show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
          · by_cases h48 : i < 48
            · simp [h8, h16, h24, h32, h40, h48, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                    show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega,
                    show 40 ≤ i by omega, show i - 40 < 8 by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
            · by_cases h56 : i < 56
              · simp [h8, h16, h24, h32, h40, h48, h56, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                      show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
                      show 48 ≤ i by omega, show i - 48 < 8 by omega, show ¬(56 ≤ i) by omega]
              · simp [h8, h16, h24, h32, h40, h48, h56, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                      show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
                      show ¬(i - 48 < 8) by omega, show 56 ≤ i by omega, show i - 56 < 8 by omega]

private theorem beSwap_be64_of_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    evalBeSwap .be64
      (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
       (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)) =
      (b0.toUInt64 <<< 56) ||| (b1.toUInt64 <<< 48) ||| (b2.toUInt64 <<< 40) ||| (b3.toUInt64 <<< 32) |||
      (b4.toUInt64 <<< 24) ||| (b5.toUInt64 <<< 16) ||| (b6.toUInt64 <<< 8) ||| b7.toUInt64 := by
  apply u64_eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · rw [evalBeSwap_be64_testBit _ i hi, u64_be8_testBit b0 b1 b2 b3 b4 b5 b6 b7 i hi]
    by_cases h8 : i < 8
    · simp only [h8, ↓reduceIte]; rw [u64_le8_testBit _ _ _ _ _ _ _ _ _ (by omega)]
      simp [show ¬(56 + i < 8) by omega, show ¬(56 + i < 16) by omega, show ¬(56 + i < 24) by omega,
            show ¬(56 + i < 32) by omega, show ¬(56 + i < 40) by omega, show ¬(56 + i < 48) by omega,
            show ¬(56 + i < 56) by omega]
    · by_cases h16 : i < 16
      · simp only [h8, h16, ↓reduceIte]; rw [u64_le8_testBit _ _ _ _ _ _ _ _ _ (by omega)]
        simp [show ¬(48 + (i - 8) < 8) by omega, show ¬(48 + (i - 8) < 16) by omega,
              show ¬(48 + (i - 8) < 24) by omega, show ¬(48 + (i - 8) < 32) by omega,
              show ¬(48 + (i - 8) < 40) by omega, show ¬(48 + (i - 8) < 48) by omega,
              show 48 + (i - 8) < 56 by omega]
      · by_cases h24 : i < 24
        · simp only [h8, h16, h24, ↓reduceIte]; rw [u64_le8_testBit _ _ _ _ _ _ _ _ _ (by omega)]
          simp [show ¬(40 + (i - 16) < 8) by omega, show ¬(40 + (i - 16) < 16) by omega,
                show ¬(40 + (i - 16) < 24) by omega, show ¬(40 + (i - 16) < 32) by omega,
                show ¬(40 + (i - 16) < 40) by omega, show 40 + (i - 16) < 48 by omega]
        · by_cases h32 : i < 32
          · simp only [h8, h16, h24, h32, ↓reduceIte]; rw [u64_le8_testBit _ _ _ _ _ _ _ _ _ (by omega)]
            simp [show ¬(32 + (i - 24) < 8) by omega, show ¬(32 + (i - 24) < 16) by omega,
                  show ¬(32 + (i - 24) < 24) by omega, show ¬(32 + (i - 24) < 32) by omega,
                  show 32 + (i - 24) < 40 by omega]
          · by_cases h40 : i < 40
            · simp only [h8, h16, h24, h32, h40, ↓reduceIte]; rw [u64_le8_testBit _ _ _ _ _ _ _ _ _ (by omega)]
              simp [show ¬(24 + (i - 32) < 8) by omega, show ¬(24 + (i - 32) < 16) by omega,
                    show ¬(24 + (i - 32) < 24) by omega, show 24 + (i - 32) < 32 by omega]
            · by_cases h48 : i < 48
              · simp only [h8, h16, h24, h32, h40, h48, ↓reduceIte]; rw [u64_le8_testBit _ _ _ _ _ _ _ _ _ (by omega)]
                simp [show ¬(16 + (i - 40) < 8) by omega, show ¬(16 + (i - 40) < 16) by omega,
                      show 16 + (i - 40) < 24 by omega]
              · by_cases h56 : i < 56
                · simp only [h8, h16, h24, h32, h40, h48, h56, ↓reduceIte]; rw [u64_le8_testBit _ _ _ _ _ _ _ _ _ (by omega)]
                  simp [show ¬(8 + (i - 48) < 8) by omega, show 8 + (i - 48) < 16 by omega]
                · simp only [h8, h16, h24, h32, h40, h48, h56, ↓reduceIte]; rw [u64_le8_testBit _ _ _ _ _ _ _ _ _ (by omega)]
                  simp [show i - 56 < 8 by omega]
  · rw [u64_toNat_testBit_ge64 _ i hi, u64_toNat_testBit_ge64 _ i hi]

theorem loadBePkt_eq_swap_loadLePkt_u16 (pkt : List UInt8) (off : Nat) :
    evalBeSwap .be16 (loadLePkt .u16 pkt off) = loadBePkt .u16 pkt off :=
  beSwap_be16_of_bytes (pkt.getD off 0) (pkt.getD (off + 1) 0)

theorem loadBePkt_eq_swap_loadLePkt_u32 (pkt : List UInt8) (off : Nat) :
    evalBeSwap .be32 (loadLePkt .u32 pkt off) = loadBePkt .u32 pkt off :=
  beSwap_be32_of_bytes (pkt.getD off 0) (pkt.getD (off + 1) 0)
    (pkt.getD (off + 2) 0) (pkt.getD (off + 3) 0)

theorem loadBePkt_eq_swap_loadLePkt_u64 (pkt : List UInt8) (off : Nat) :
    evalBeSwap .be64 (loadLePkt .u64 pkt off) = loadBePkt .u64 pkt off :=
  beSwap_be64_of_bytes (pkt.getD off 0) (pkt.getD (off + 1) 0)
    (pkt.getD (off + 2) 0) (pkt.getD (off + 3) 0)
    (pkt.getD (off + 4) 0) (pkt.getD (off + 5) 0)
    (pkt.getD (off + 6) 0) (pkt.getD (off + 7) 0)

/-- Sign-extend signed 32-bit immediate to 64-bit unsigned word (RFC 9669). -/
def sext32ToU64 (imm : Int) : UInt64 :=
  if imm ≥ 0 then UInt64.ofNat imm.toNat
  else UInt64.ofNat (18446744073709551616 - (-imm).toNat)

def evalAlu64 (op : BpfAluOp) (lhs rhs : UInt64) : UInt64 :=
  match op with
  | .mov => rhs
  | .add => lhs + rhs
  | .sub => lhs - rhs
  | .and => lhs &&& rhs
  | .or  => lhs ||| rhs
  | .xor => lhs ^^^ rhs
  | .lsh => lhs <<< (rhs &&& 63)
  | .rsh => lhs >>> (rhs &&& 63)

def evalJmpCmp (cmp : JmpCmp) (lhs rhs : UInt64) : Bool :=
  match cmp with
  | .eq   => lhs == rhs
  | .ne   => lhs != rhs
  | .gt   => lhs > rhs
  | .ge   => lhs >= rhs
  | .lt   => lhs < rhs
  | .le   => lhs <= rhs
  | .jset => (lhs &&& rhs) != 0

/-- Read-only Linux `xdp_md` context (`data`, `data_end`) + packet bytes. -/
structure XdpCtx where
  pktBase : UInt64
  pkt     : List UInt8

def XdpCtx.dataEnd (ctx : XdpCtx) : UInt64 :=
  ctx.pktBase + UInt64.ofNat ctx.pkt.length

/-- No 64-bit address-space wraparound for the Linux XDP linear packet buffer. -/
def XdpCtx.noWrap (ctx : XdpCtx) : Prop :=
  ctx.pktBase.toNat + ctx.pkt.length < 18446744073709551616 ∧
  ctx.pktBase.toNat + 65536 < 18446744073709551616

/-- Runtime machine state for eBPF execution. -/
structure EbpfState where
  regs  : Regs
  stack : Nat → UInt8
  pc    : Nat

/-- Explicit execution outcome distinguishing normal `exit`, memory-safety faults, and fuel exhaustion. -/
inductive ExecOutcome where
  | halted (verdict : UInt64)
  | fault (reason : String)
  | outOfFuel
deriving DecidableEq, Repr

/-- Single-step execution of a decoded eBPF instruction.
    Any out-of-bounds packet read, out-of-bounds stack access (`> 512 B`), write to `r10`,
    or out-of-range PC immediately traps with `ExecOutcome.fault`. -/
def stepEbpf (ctx : XdpCtx) (prog : List EbpfInstr) (st : EbpfState) :
    Sum EbpfState ExecOutcome :=
  match prog[st.pc]? with
  | none => Sum.inr (.fault "pc_oob")
  | some ins =>
    match ins with
    | .ldxMem w dst src off =>
      if dst == 10 then Sum.inr (.fault "write_r10")
      else if src == 1 then
        match w, off with
        | .u32, 0 =>
          Sum.inl { st with regs := st.regs.set dst ctx.pktBase, pc := st.pc + 1 }
        | .u32, 4 =>
          Sum.inl { st with regs := st.regs.set dst ctx.dataEnd, pc := st.pc + 1 }
        | _, _ => Sum.inr (.fault "ctx_oob")
      else if src == 2 then
        if off < 0 then Sum.inr (.fault "pkt_oob_neg")
        else
          let offNat := off.toNat
          if offNat + w.bytes ≤ ctx.pkt.length then
            let v := loadLePkt w ctx.pkt offNat
            Sum.inl { st with regs := st.regs.set dst v, pc := st.pc + 1 }
          else
            Sum.inr (.fault "pkt_oob")
      else if src == 10 then
        if off < 0 && (-off).toNat ≤ maxStackBytes && w.bytes ≤ (-off).toNat then
          let base := maxStackBytes - (-off).toNat
          let v : UInt64 :=
            match w with
            | .u8  => (st.stack base).toUInt64
            | .u16 => (st.stack base).toUInt64 ||| ((st.stack (base + 1)).toUInt64 <<< 8)
            | .u32 => (st.stack base).toUInt64 ||| ((st.stack (base + 1)).toUInt64 <<< 8) |||
                      ((st.stack (base + 2)).toUInt64 <<< 16) ||| ((st.stack (base + 3)).toUInt64 <<< 24)
            | .u64 => (st.stack base).toUInt64 ||| ((st.stack (base + 1)).toUInt64 <<< 8) |||
                      ((st.stack (base + 2)).toUInt64 <<< 16) ||| ((st.stack (base + 3)).toUInt64 <<< 24) |||
                      ((st.stack (base + 4)).toUInt64 <<< 32) ||| ((st.stack (base + 5)).toUInt64 <<< 40) |||
                      ((st.stack (base + 6)).toUInt64 <<< 48) ||| ((st.stack (base + 7)).toUInt64 <<< 56)
          Sum.inl { st with regs := st.regs.set dst v, pc := st.pc + 1 }
        else Sum.inr (.fault "stack_oob")
      else Sum.inr (.fault "invalid_ptr_load")
    | .stxMem w dst src off =>
      if dst == 10 && off < 0 && (-off).toNat ≤ maxStackBytes && w.bytes ≤ (-off).toNat then
        let base := maxStackBytes - (-off).toNat
        let v := st.regs.get src
        let newStack : Nat → UInt8 := fun i =>
          if base ≤ i && i < base + w.bytes then
            UInt8.ofNat ((v >>> UInt64.ofNat ((i - base) * 8)).toNat % 256)
          else st.stack i
        Sum.inl { st with stack := newStack, pc := st.pc + 1 }
      else Sum.inr (.fault "stack_oob")
    | .alu64Imm op dst imm =>
      if dst == 10 then Sum.inr (.fault "write_r10")
      else
        let v := evalAlu64 op (st.regs.get dst) (sext32ToU64 imm)
        Sum.inl { st with regs := st.regs.set dst v, pc := st.pc + 1 }
    | .alu64Reg op dst src =>
      if dst == 10 then Sum.inr (.fault "write_r10")
      else
        let v := evalAlu64 op (st.regs.get dst) (st.regs.get src)
        Sum.inl { st with regs := st.regs.set dst v, pc := st.pc + 1 }
    | .beSwap w dst =>
      if dst == 10 then Sum.inr (.fault "write_r10")
      else
        let v := evalBeSwap w (st.regs.get dst)
        Sum.inl { st with regs := st.regs.set dst v, pc := st.pc + 1 }
    | .jmpImm cmp dst off imm =>
      let cond := evalJmpCmp cmp (st.regs.get dst) (sext32ToU64 imm)
      let nextPcInt : Int := if cond then Int.ofNat st.pc + 1 + off else Int.ofNat st.pc + 1
      if nextPcInt < 0 then Sum.inr (.fault "pc_neg")
      else Sum.inl { st with pc := nextPcInt.toNat }
    | .jmpReg cmp dst src off =>
      let cond := evalJmpCmp cmp (st.regs.get dst) (st.regs.get src)
      let nextPcInt : Int := if cond then Int.ofNat st.pc + 1 + off else Int.ofNat st.pc + 1
      if nextPcInt < 0 then Sum.inr (.fault "pc_neg")
      else Sum.inl { st with pc := nextPcInt.toNat }
    | .ja off =>
      let nextPcInt : Int := Int.ofNat st.pc + 1 + off
      if nextPcInt < 0 then Sum.inr (.fault "pc_neg")
      else Sum.inl { st with pc := nextPcInt.toNat }
    | .exit =>
      Sum.inr (.halted st.regs.r0)

/-- Bounded-fuel eBPF execution loop. -/
def runEbpf (ctx : XdpCtx) (prog : List EbpfInstr) : Nat → EbpfState → ExecOutcome
  | 0, _ => .outOfFuel
  | fuel + 1, st =>
    match stepEbpf ctx prog st with
    | Sum.inl st' => runEbpf ctx prog fuel st'
    | Sum.inr out => out

def initEbpfState : EbpfState :=
  { regs := {}, stack := fun _ => 0, pc := 0 }

/-- Top-level execution from raw 8-byte `bpfel` bytecode on an arbitrary packet. -/
def execEbpfBytes (bytes : List UInt8) (ctx : XdpCtx) (fuel : Nat) : ExecOutcome :=
  match decodeEbpfProgram bytes with
  | none => .fault "decode_error"
  | some prog =>
    if checkStackBound512 prog then
      runEbpf ctx prog fuel initEbpfState
    else
      .fault "stack_bound_exceeded"

/-! ## 4. Noble SSA XDP Packet Filter IR (`XdpProg`) -/

/-- Pure packet-inspection expressions (packed big-endian loads + bitmask/shift). -/
inductive XdpExpr where
  | loadBe (w : BpfLoadWidth) (off : Nat)
  | andImm (e : XdpExpr) (mask : Nat)
  | rshImm (e : XdpExpr) (shift : Nat)
deriving DecidableEq, Repr

/-- Structured first-order Noble SSA XDP Packet Filter IR.
    Every `guardLen minLen onShort next` explicitly checks `minLen <= pkt.length`
    before allowing `next` to read offsets `< minLen`. -/
inductive XdpProg where
  | ret (v : XdpVerdict)
  | guardLen (minLen : Nat) (onShort : XdpVerdict) (next : XdpProg)
  | branchCmp (expr : XdpExpr) (cmp : JmpCmp) (imm : Nat) (onTrue : XdpProg) (onFalse : XdpProg)
deriving DecidableEq, Repr

/-- Reference big-endian semantics of `XdpExpr`. -/
def evalXdpExpr (pkt : List UInt8) : XdpExpr → UInt64
  | .loadBe w off   => loadBePkt w pkt off
  | .andImm e mask  => evalXdpExpr pkt e &&& UInt64.ofNat mask
  | .rshImm e shift => evalXdpExpr pkt e >>> UInt64.ofNat (shift % 64)

/-- Reference semantics of `XdpProg` on an arbitrary packet byte list. -/
def evalXdpProg (prog : XdpProg) (pkt : List UInt8) : XdpVerdict :=
  match prog with
  | .ret v => v
  | .guardLen minLen onShort next =>
    if pkt.length < minLen then onShort else evalXdpProg next pkt
  | .branchCmp expr cmp imm onTrue onFalse =>
    if evalJmpCmp cmp (evalXdpExpr pkt expr) (UInt64.ofNat imm) then
      evalXdpProg onTrue pkt
    else
      evalXdpProg onFalse pkt

/-- Static well-formedness & packet-bounds discipline for `XdpExpr`:
    every `loadBe w off` (for `u8`, `u16`, `u32`, or `u64`) must satisfy `off + w.bytes <= provenLen`. -/
def wfXdpExpr (provenLen : Nat) : XdpExpr → Bool
  | .loadBe w off =>
    (off + w.bytes ≤ provenLen) && (off < 32768)
  | .andImm e mask => wfXdpExpr provenLen e && (mask < 2147483648)
  | .rshImm e shift => wfXdpExpr provenLen e && (shift < 64)

/-- Static well-formedness & packet-bounds discipline for `XdpProg`:
    every packet load is dominated by a `guardLen` establishing `off + width <= pkt.length`. -/
def wfXdpProg (provenLen : Nat) : XdpProg → Bool
  | .ret _ => true
  | .guardLen minLen _ next =>
    (minLen ≤ 65535) && wfXdpProg (Nat.max provenLen minLen) next
  | .branchCmp expr _ imm onTrue onFalse =>
    wfXdpExpr provenLen expr && (imm < 2147483648) &&
    wfXdpProg provenLen onTrue && wfXdpProg provenLen onFalse

/-! ## 5. Canonical Lowering & Generic Reflective Validator (`validateEbpfXdp`) -/

def compileXdpExpr : XdpExpr → List EbpfInstr
  | .loadBe .u8  off => [.ldxMem .u8  5 2 (Int.ofNat off)]
  | .loadBe .u16 off => [.ldxMem .u16 5 2 (Int.ofNat off), .beSwap .be16 5]
  | .loadBe .u32 off => [.ldxMem .u32 5 2 (Int.ofNat off), .beSwap .be32 5]
  | .loadBe .u64 off => [.ldxMem .u64 5 2 (Int.ofNat off), .beSwap .be64 5]
  | .andImm e mask   => compileXdpExpr e ++ [.alu64Imm .and 5 (Int.ofNat mask)]
  | .rshImm e shift  => compileXdpExpr e ++ [.alu64Imm .rsh 5 (Int.ofNat shift)]

def compileXdpBody : XdpProg → List EbpfInstr
  | .ret v =>
    [.alu64Imm .mov 0 (Int.ofNat v.toNat), .exit]
  | .guardLen minLen onShort next =>
    let nextInsns := compileXdpBody next
    [ .alu64Reg .mov 4 2,
      .alu64Imm .add 4 (Int.ofNat minLen),
      .jmpReg .gt 4 3 (Int.ofNat nextInsns.length) ] ++
    nextInsns ++
    [ .alu64Imm .mov 0 (Int.ofNat onShort.toNat), .exit ]
  | .branchCmp expr cmp imm onTrue onFalse =>
    let eInsns := compileXdpExpr expr
    let fInsns := compileXdpBody onFalse
    let tInsns := compileXdpBody onTrue
    eInsns ++
    [ .jmpImm cmp 5 (Int.ofNat fInsns.length) (Int.ofNat imm) ] ++
    fInsns ++
    tInsns

/-- Canonical Linux XDP prologue + body:
    `r2 = *(u32 *)(r1 + 0)` (`xdp_md.data`), `r3 = *(u32 *)(r1 + 4)` (`xdp_md.data_end`). -/
def compileXdpProg (prog : XdpProg) : List EbpfInstr :=
  [ .ldxMem .u32 2 1 0,
    .ldxMem .u32 3 1 4 ] ++
  compileXdpBody prog

/-- Exact fuel upper bound for executing any `XdpProg`. -/
def exprFuel : XdpExpr → Nat
  | .loadBe .u8  _ => 1
  | .loadBe _    _ => 2
  | .andImm e _    => exprFuel e + 1
  | .rshImm e _    => exprFuel e + 1

def bodyFuel : XdpProg → Nat
  | .ret _ => 2
  | .guardLen _ _ next => 3 + Nat.max (bodyFuel next) 2
  | .branchCmp expr _ _ onTrue onFalse =>
    exprFuel expr + 1 + Nat.max (bodyFuel onTrue) (bodyFuel onFalse)

def fuelFor (prog : XdpProg) : Nat :=
  2 + bodyFuel prog

/-- Generic reflective PCC validator for 8-byte `bpfel` XDP bytecode.
    Checks:
    1. `wfXdpProg 0 prog = true` (every packet load is dominated by a bounds guard),
    2. `decodeEbpfProgram bytes = some insns` (valid 8-byte `bpfel` instructions),
    3. `checkStackBound512 insns = true` (`<= 512 B` stack bound, read-only `r10`),
    4. `insns == compileXdpProg prog` (exact structural match against verified lowering). -/
def validateEbpfXdp (prog : XdpProg) (bytes : List UInt8) : Bool :=
  if !wfXdpProg 0 prog then false
  else match decodeEbpfProgram bytes with
    | none => false
    | some insns =>
      checkStackBound512 insns && (insns == compileXdpProg prog)

/-! ## 6. Universal Soundness & Memory-Safety Proofs (`validateEbpfXdp_sound`) -/

/-- `code` contains `slice` verbatim starting at index `base`. -/
private def SubSliceAt (code slice : List EbpfInstr) (base : Nat) : Prop :=
  ∀ i, i < slice.length → code[base + i]? = slice[i]?

private theorem subSliceAt_self (code : List EbpfInstr) : SubSliceAt code code 0 := by
  intro i _
  simp

private theorem subSliceAt_append_left {code a b : List EbpfInstr} {base : Nat}
    (h : SubSliceAt code (a ++ b) base) : SubSliceAt code a base := by
  intro i hi
  have h1 := h i (by simp; omega)
  simpa [List.getElem?_append_left hi] using h1

private theorem subSliceAt_append_right {code a b : List EbpfInstr} {base : Nat}
    (h : SubSliceAt code (a ++ b) base) : SubSliceAt code b (base + a.length) := by
  intro i hi
  have h1 := h (a.length + i) (by simp; omega)
  have hidx : base + (a.length + i) = base + a.length + i := by omega
  rw [hidx] at h1
  have h2 : (a ++ b)[a.length + i]? = b[i]? := by
    rw [List.getElem?_append_right (Nat.le_add_right a.length i)]
    simp
  rw [h1, h2]

private theorem subSliceAt_elem {code slice : List EbpfInstr} {base i : Nat}
    (h : SubSliceAt code slice base) (hi : i < slice.length) :
    code[base + i]? = slice[i]? :=
  h i hi

private theorem runEbpf_fuel_mono (ctx : XdpCtx) (code : List EbpfInstr)
    {fuel1 fuel2 : Nat} {st : EbpfState} {v : UInt64}
    (h : runEbpf ctx code fuel1 st = .halted v) (hle : fuel1 ≤ fuel2) :
    runEbpf ctx code fuel2 st = .halted v := by
  induction fuel1 generalizing fuel2 st with
  | zero =>
    simp [runEbpf] at h
  | succ f1 ih =>
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      simp only [runEbpf] at h ⊢
      cases hstep : stepEbpf ctx code st with
      | inl st' =>
        rw [hstep] at h
        exact ih h (by omega)
      | inr out =>
        rw [hstep] at h
        exact h

private theorem sext32ToU64_ofNat (n : Nat) :
    sext32ToU64 (Int.ofNat n) = UInt64.ofNat n := by
  simp [sext32ToU64]

private theorem sext32ToU64_coe (n : Nat) :
    sext32ToU64 (n : Int) = UInt64.ofNat n :=
  sext32ToU64_ofNat n

private theorem u64_and_63_of_lt (n : Nat) (hn : n < 64) :
    (UInt64.ofNat n &&& 63) = UInt64.ofNat (n % 64) := by
  have hmod : n % 64 = n := Nat.mod_eq_of_lt hn
  rw [hmod]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
  have h63 : ((63 : UInt64).toBitVec).getLsbD i = decide (i < 6) := by
    have : (63 : UInt64).toBitVec = BitVec.ofNat 64 63 := rfl
    rw [this, BitVec.getLsbD_ofNat]
    by_cases h6 : i < 6
    · simp [h6, hi]
      match i, h6 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
    · simp [h6, hi]
      have hpow : 63 < 2 ^ i := by
        have h26 : (2 ^ 6 : Nat) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [Nat.testBit_lt_two_pow hpow]
  rw [h63]
  by_cases h6 : i < 6
  · simp [h6]
  · simp only [h6, decide_false, Bool.and_false]
    have hpow : n < 2 ^ i := by
      have h26 : (2 ^ 6 : Nat) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hbv : (UInt64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl
    rw [hbv, BitVec.getLsbD_ofNat]
    simp [hi, Nat.testBit_lt_two_pow hpow]

/-- Exact soundness of `compileXdpExpr`: evaluates `expr` into `r5` with zero faults,
    preserving `r2` (`data`) and `r3` (`data_end`), advancing `pc` by `(compileXdpExpr expr).length`. -/
private theorem runEbpf_compileXdpExpr
    (ctx : XdpCtx) (code : List EbpfInstr) (e : XdpExpr) (provenLen base : Nat)
    (hWf : wfXdpExpr provenLen e = true)
    (hLen : provenLen ≤ ctx.pkt.length)
    (hSlice : SubSliceAt code (compileXdpExpr e) base)
    (st : EbpfState) (hPc : st.pc = base) :
    ∃ st',
      st'.pc = base + (compileXdpExpr e).length ∧
      st'.regs.r2 = st.regs.r2 ∧
      st'.regs.r3 = st.regs.r3 ∧
      st'.regs.r5 = evalXdpExpr ctx.pkt e ∧
      ∀ fuel, exprFuel e ≤ fuel →
        runEbpf ctx code fuel st = runEbpf ctx code (fuel - exprFuel e) st' := by
  induction e generalizing base st with
  | loadBe w off =>
    simp only [wfXdpExpr, Bool.and_eq_true, decide_eq_true_eq] at hWf
    rcases hWf with ⟨hOffBound, _⟩
    have hPktBound : off + w.bytes ≤ ctx.pkt.length := Nat.le_trans hOffBound hLen
    cases w with
    | u8 =>
      have hCode0 : code[base]? = some (.ldxMem .u8 5 2 (Int.ofNat off)) := by
        simpa [compileXdpExpr] using subSliceAt_elem hSlice (i := 0) (by simp [compileXdpExpr])
      refine ⟨{ st with regs := st.regs.set 5 (loadBePkt .u8 ctx.pkt off), pc := base + 1 }, ?_, ?_, ?_, ?_, ?_⟩
      · simp [compileXdpExpr]
      · rfl
      · rfl
      · rfl
      · intro fuel hFuel
        cases fuel with
        | zero => simp [exprFuel] at hFuel
        | succ f =>
          simp only [exprFuel, Nat.add_sub_cancel]
          simp only [runEbpf, stepEbpf, hPc, hCode0]
          have hNotNeg : ¬ ((off : Int) < 0) := by omega
          simp [hNotNeg, hPktBound, loadLePkt, loadBePkt]
    | u16 =>
      have hCode0 : code[base]? = some (.ldxMem .u16 5 2 (Int.ofNat off)) := by
        simpa [compileXdpExpr] using subSliceAt_elem hSlice (i := 0) (by simp [compileXdpExpr])
      have hCode1 : code[base + 1]? = some (.beSwap .be16 5) := by
        simpa [compileXdpExpr] using subSliceAt_elem hSlice (i := 1) (by simp [compileXdpExpr])
      refine ⟨{ st with regs := (st.regs.set 5 (loadLePkt .u16 ctx.pkt off)).set 5 (loadBePkt .u16 ctx.pkt off), pc := base + 2 }, ?_, ?_, ?_, ?_, ?_⟩
      · simp [compileXdpExpr]
      · rfl
      · rfl
      · rfl
      · intro fuel hFuel
        match fuel, hFuel with
        | f + 2, _ =>
          simp only [exprFuel, Nat.add_sub_cancel]
          simp only [runEbpf, stepEbpf, hPc, hCode0]
          have hNotNeg : ¬ ((off : Int) < 0) := by omega
          simp [hNotNeg, hPktBound, hCode1, Regs.get, Regs.set,
                loadBePkt_eq_swap_loadLePkt_u16]
    | u32 =>
      have hCode0 : code[base]? = some (.ldxMem .u32 5 2 (Int.ofNat off)) := by
        simpa [compileXdpExpr] using subSliceAt_elem hSlice (i := 0) (by simp [compileXdpExpr])
      have hCode1 : code[base + 1]? = some (.beSwap .be32 5) := by
        simpa [compileXdpExpr] using subSliceAt_elem hSlice (i := 1) (by simp [compileXdpExpr])
      refine ⟨{ st with regs := (st.regs.set 5 (loadLePkt .u32 ctx.pkt off)).set 5 (loadBePkt .u32 ctx.pkt off), pc := base + 2 }, ?_, ?_, ?_, ?_, ?_⟩
      · simp [compileXdpExpr]
      · rfl
      · rfl
      · rfl
      · intro fuel hFuel
        match fuel, hFuel with
        | f + 2, _ =>
          simp only [exprFuel, Nat.add_sub_cancel]
          simp only [runEbpf, stepEbpf, hPc, hCode0]
          have hNotNeg : ¬ ((off : Int) < 0) := by omega
          simp [hNotNeg, hPktBound, hCode1, Regs.get, Regs.set,
                loadBePkt_eq_swap_loadLePkt_u32]
    | u64 =>
      have hCode0 : code[base]? = some (.ldxMem .u64 5 2 (Int.ofNat off)) := by
        simpa [compileXdpExpr] using subSliceAt_elem hSlice (i := 0) (by simp [compileXdpExpr])
      have hCode1 : code[base + 1]? = some (.beSwap .be64 5) := by
        simpa [compileXdpExpr] using subSliceAt_elem hSlice (i := 1) (by simp [compileXdpExpr])
      refine ⟨{ st with regs := (st.regs.set 5 (loadLePkt .u64 ctx.pkt off)).set 5 (loadBePkt .u64 ctx.pkt off), pc := base + 2 }, ?_, ?_, ?_, ?_, ?_⟩
      · simp [compileXdpExpr]
      · rfl
      · rfl
      · rfl
      · intro fuel hFuel
        match fuel, hFuel with
        | f + 2, _ =>
          simp only [exprFuel, Nat.add_sub_cancel]
          simp only [runEbpf, stepEbpf, hPc, hCode0]
          have hNotNeg : ¬ ((off : Int) < 0) := by omega
          simp [hNotNeg, hPktBound, hCode1, Regs.get, Regs.set,
                loadBePkt_eq_swap_loadLePkt_u64]
  | andImm e mask ih =>
    simp only [wfXdpExpr, Bool.and_eq_true, decide_eq_true_eq] at hWf
    have hLeft : SubSliceAt code (compileXdpExpr e) base := subSliceAt_append_left hSlice
    have hRight : SubSliceAt code [.alu64Imm .and 5 (Int.ofNat mask)] (base + (compileXdpExpr e).length) :=
      subSliceAt_append_right hSlice
    rcases ih base hWf.1 hLeft st hPc with ⟨st1, hPc1, hR2, hR3, hR5, hRun1⟩
    have hCodeAnd : code[base + (compileXdpExpr e).length]? = some (.alu64Imm .and 5 (Int.ofNat mask)) := by
      simpa using subSliceAt_elem hRight (i := 0) (by simp)
    refine ⟨{ st1 with regs := st1.regs.set 5 (evalXdpExpr ctx.pkt e &&& UInt64.ofNat mask),
                       pc := base + (compileXdpExpr e).length + 1 }, ?_, ?_, ?_, ?_, ?_⟩
    · simp [compileXdpExpr, Nat.add_assoc]
    · exact hR2
    · exact hR3
    · rfl
    · intro fuel hFuel
      have hGe1 : exprFuel e ≤ fuel := by simp [exprFuel] at hFuel; omega
      rw [hRun1 fuel hGe1]
      have hRem : fuel - exprFuel e = (fuel - (exprFuel e + 1)) + 1 := by simp [exprFuel] at hFuel; omega
      rw [hRem]
      simp [runEbpf, stepEbpf, hPc1, hCodeAnd, Regs.get, hR5, evalAlu64, sext32ToU64_coe, exprFuel]
  | rshImm e shift ih =>
    simp only [wfXdpExpr, Bool.and_eq_true, decide_eq_true_eq] at hWf
    have hLeft : SubSliceAt code (compileXdpExpr e) base := subSliceAt_append_left hSlice
    have hRight : SubSliceAt code [.alu64Imm .rsh 5 (Int.ofNat shift)] (base + (compileXdpExpr e).length) :=
      subSliceAt_append_right hSlice
    rcases ih base hWf.1 hLeft st hPc with ⟨st1, hPc1, hR2, hR3, hR5, hRun1⟩
    have hCodeRsh : code[base + (compileXdpExpr e).length]? = some (.alu64Imm .rsh 5 (Int.ofNat shift)) := by
      simpa using subSliceAt_elem hRight (i := 0) (by simp)
    refine ⟨{ st1 with regs := st1.regs.set 5 (evalXdpExpr ctx.pkt e >>> UInt64.ofNat (shift % 64)),
                       pc := base + (compileXdpExpr e).length + 1 }, ?_, ?_, ?_, ?_, ?_⟩
    · simp [compileXdpExpr, Nat.add_assoc]
    · exact hR2
    · exact hR3
    · rfl
    · intro fuel hFuel
      have hGe1 : exprFuel e ≤ fuel := by simp [exprFuel] at hFuel; omega
      rw [hRun1 fuel hGe1]
      have hRem : fuel - exprFuel e = (fuel - (exprFuel e + 1)) + 1 := by simp [exprFuel] at hFuel; omega
      rw [hRem]
      simp [runEbpf, stepEbpf, hPc1, hCodeRsh, Regs.get, hR5, evalAlu64, sext32ToU64_coe,
            u64_and_63_of_lt shift hWf.2, exprFuel]

/-- Helper: 64-bit unsigned packet-end comparison matches mathematical length check when no wrap. -/
private theorem pkt_bounds_cmp_iff (ctx : XdpCtx) (minLen : Nat)
    (hNoWrap : ctx.noWrap) (hMin : minLen ≤ 65535) :
    (ctx.dataEnd < ctx.pktBase + UInt64.ofNat minLen) ↔ (ctx.pkt.length < minLen) := by
  rcases hNoWrap with ⟨h1, h2⟩
  have hMinNat : (UInt64.ofNat minLen).toNat = minLen := by
    change minLen % 18446744073709551616 = minLen
    exact Nat.mod_eq_of_lt (by omega)
  have hLenNat : (UInt64.ofNat ctx.pkt.length).toNat = ctx.pkt.length := by
    change ctx.pkt.length % 18446744073709551616 = ctx.pkt.length
    exact Nat.mod_eq_of_lt (by omega)
  have hLhs : (ctx.pktBase + UInt64.ofNat minLen).toNat = ctx.pktBase.toNat + minLen := by
    rw [UInt64.toNat_add, hMinNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hRhs : ctx.dataEnd.toNat = ctx.pktBase.toNat + ctx.pkt.length := by
    simp only [XdpCtx.dataEnd, UInt64.toNat_add, hLenNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.lt_iff_toNat_lt, hLhs, hRhs]
  omega

private theorem int_ofNat_add_not_neg (a b : Nat) : ¬ (Int.ofNat a + 1 + Int.ofNat b < 0) := by
  change ¬ ((a : Int) + 1 + (b : Int) < 0); omega

private theorem int_ofNat_add_toNat (a b : Nat) :
    (Int.ofNat a + 1 + Int.ofNat b).toNat = a + 1 + b := by
  change ((a : Int) + 1 + (b : Int)).toNat = a + 1 + b; omega

private theorem int_ofNat_succ_not_neg (a : Nat) : ¬ (Int.ofNat a + 1 < 0) := by
  change ¬ ((a : Int) + 1 < 0); omega

private theorem int_ofNat_succ_toNat (a : Nat) : (Int.ofNat a + 1).toNat = a + 1 := by
  change ((a : Int) + 1).toNat = a + 1; omega

/-- Exact soundness of `compileXdpBody` by structural induction on `prog : XdpProg`. -/
private theorem runEbpf_compileXdpBody
    (ctx : XdpCtx) (code : List EbpfInstr) (prog : XdpProg) (provenLen base : Nat)
    (hNoWrap : ctx.noWrap)
    (hWf : wfXdpProg provenLen prog = true)
    (hLen : provenLen ≤ ctx.pkt.length)
    (hSlice : SubSliceAt code (compileXdpBody prog) base)
    (st : EbpfState) (hPc : st.pc = base)
    (hR2 : st.regs.r2 = ctx.pktBase) (hR3 : st.regs.r3 = ctx.dataEnd) :
    runEbpf ctx code (bodyFuel prog) st = .halted (evalXdpProg prog ctx.pkt).toUInt64 := by
  induction prog generalizing provenLen base st with
  | ret v =>
    have hCode0 : code[base]? = some (.alu64Imm .mov 0 (Int.ofNat v.toNat)) := by
      simpa [compileXdpBody] using subSliceAt_elem hSlice (i := 0) (by simp [compileXdpBody])
    have hCode1 : code[base + 1]? = some .exit := by
      simpa [compileXdpBody] using subSliceAt_elem hSlice (i := 1) (by simp [compileXdpBody])
    simp [bodyFuel, runEbpf, stepEbpf, hPc, hCode0, evalAlu64, sext32ToU64_coe,
          hCode1, Regs.set, evalXdpProg]
    cases v <;> rfl
  | guardLen minLen onShort next ih =>
    simp only [wfXdpProg, Bool.and_eq_true, decide_eq_true_eq] at hWf
    rcases hWf with ⟨hMin, hWfNext⟩
    let nextInsns := compileXdpBody next
    have hCode0 : code[base]? = some (.alu64Reg .mov 4 2) := by
      simpa [compileXdpBody] using subSliceAt_elem hSlice (i := 0) (by simp [compileXdpBody])
    have hCode1 : code[base + 1]? = some (.alu64Imm .add 4 (Int.ofNat minLen)) := by
      simpa [compileXdpBody] using subSliceAt_elem hSlice (i := 1) (by simp [compileXdpBody])
    have hCode2 : code[base + 2]? = some (.jmpReg .gt 4 3 (Int.ofNat nextInsns.length)) := by
      simpa [compileXdpBody, nextInsns] using subSliceAt_elem hSlice (i := 2) (by simp [compileXdpBody])
    have hFuelGe : bodyFuel (.guardLen minLen onShort next) =
        (Nat.max (bodyFuel next) 2) + 3 := by simp [bodyFuel]; omega
    rw [hFuelGe]
    simp [runEbpf, stepEbpf, hPc, hCode0, hCode1, hCode2,
          Regs.get, Regs.set, evalAlu64, sext32ToU64_coe, hR2, hR3, evalJmpCmp]
    have hGt := pkt_bounds_cmp_iff ctx minLen hNoWrap hMin
    simp only [hGt]
    by_cases hShort : ctx.pkt.length < minLen
    · simp only [hShort, ↓reduceIte, evalXdpProg]
      have hNN : ¬ ((base : Int) + 1 + 1 + 1 + nextInsns.length < 0) := by omega
      have hTN : ((base : Int) + 1 + 1 + 1 + nextInsns.length).toNat = base + 3 + nextInsns.length := by omega
      simp only [hNN, ↓reduceIte, hTN]
      have hTailSlice : SubSliceAt code
          [.alu64Imm .mov 0 (Int.ofNat onShort.toNat), .exit] (base + 3 + nextInsns.length) := by
        have h1 : SubSliceAt code (nextInsns ++ [.alu64Imm .mov 0 (Int.ofNat onShort.toNat), .exit]) (base + 3) := by
          have hRaw : compileXdpBody (.guardLen minLen onShort next) =
              [.alu64Reg .mov 4 2, .alu64Imm .add 4 (Int.ofNat minLen),
               .jmpReg .gt 4 3 (Int.ofNat nextInsns.length)] ++
              (nextInsns ++ [.alu64Imm .mov 0 (Int.ofNat onShort.toNat), .exit]) := by
            simp [compileXdpBody, nextInsns]
          rw [hRaw] at hSlice
          exact subSliceAt_append_right hSlice
        exact subSliceAt_append_right h1
      have hShort0 : code[base + 3 + nextInsns.length]? = some (.alu64Imm .mov 0 (Int.ofNat onShort.toNat)) := by
        simpa using subSliceAt_elem hTailSlice (i := 0) (by simp)
      have hShort1 : code[base + 3 + nextInsns.length + 1]? = some .exit := by
        simpa using subSliceAt_elem hTailSlice (i := 1) (by simp)
      have hTwo : runEbpf ctx code 2
          { regs := { st.regs with r2 := ctx.pktBase, r3 := ctx.dataEnd,
                                   r4 := ctx.pktBase + UInt64.ofNat minLen },
            stack := st.stack, pc := base + 3 + nextInsns.length } = .halted onShort.toUInt64 := by
        simp [runEbpf, stepEbpf, hShort0, hShort1, evalAlu64, sext32ToU64_coe, Regs.set]
        cases onShort <;> rfl
      exact runEbpf_fuel_mono ctx code hTwo (Nat.le_max_right _ _)
    · simp only [hShort, ↓reduceIte, evalXdpProg]
      have hNN : ¬ ((base : Int) + 1 + 1 + 1 < 0) := by omega
      have hTN : ((base : Int) + 1 + 1 + 1).toNat = base + 3 := by omega
      simp only [hNN, ↓reduceIte, hTN]
      have hNextSlice : SubSliceAt code nextInsns (base + 3) := by
        have hRaw : compileXdpBody (.guardLen minLen onShort next) =
            [.alu64Reg .mov 4 2, .alu64Imm .add 4 (Int.ofNat minLen),
             .jmpReg .gt 4 3 (Int.ofNat nextInsns.length)] ++
            (nextInsns ++ [.alu64Imm .mov 0 (Int.ofNat onShort.toNat), .exit]) := by
          simp [compileXdpBody, nextInsns]
        rw [hRaw] at hSlice
        exact subSliceAt_append_left (subSliceAt_append_right hSlice)
      have hLen' : Nat.max provenLen minLen ≤ ctx.pkt.length := Nat.max_le.mpr ⟨hLen, by omega⟩
      have hNextRun := ih (Nat.max provenLen minLen) (base + 3) hWfNext hLen' hNextSlice
        { regs := { st.regs with r2 := ctx.pktBase, r3 := ctx.dataEnd,
                                 r4 := ctx.pktBase + UInt64.ofNat minLen },
          stack := st.stack, pc := base + 3 } rfl rfl rfl
      exact runEbpf_fuel_mono ctx code hNextRun (Nat.le_max_left _ _)
  | branchCmp expr cmp imm onTrue onFalse ihTrue ihFalse =>
    simp only [wfXdpProg, Bool.and_eq_true, decide_eq_true_eq] at hWf
    rcases hWf with ⟨⟨⟨hWfExpr, _⟩, hWfTrue⟩, hWfFalse⟩
    let eInsns := compileXdpExpr expr
    let fInsns := compileXdpBody onFalse
    let tInsns := compileXdpBody onTrue
    have hRaw : compileXdpBody (.branchCmp expr cmp imm onTrue onFalse) =
        eInsns ++ ([.jmpImm cmp 5 (Int.ofNat fInsns.length) (Int.ofNat imm)] ++ (fInsns ++ tInsns)) := by
      simp [compileXdpBody, eInsns, fInsns, tInsns, List.append_assoc]
    rw [hRaw] at hSlice
    have hESlice : SubSliceAt code eInsns base := subSliceAt_append_left hSlice
    have hRest1 : SubSliceAt code ([.jmpImm cmp 5 (Int.ofNat fInsns.length) (Int.ofNat imm)] ++ (fInsns ++ tInsns))
        (base + eInsns.length) := subSliceAt_append_right hSlice
    have hJmpCode : code[base + eInsns.length]? =
        some (.jmpImm cmp 5 (Int.ofNat fInsns.length) (Int.ofNat imm)) := by
      simpa using subSliceAt_elem hRest1 (i := 0) (by simp)
    have hRest2 : SubSliceAt code (fInsns ++ tInsns) (base + eInsns.length + 1) :=
      subSliceAt_append_right hRest1
    have hFSlice : SubSliceAt code fInsns (base + eInsns.length + 1) :=
      subSliceAt_append_left hRest2
    have hTSlice : SubSliceAt code tInsns (base + eInsns.length + 1 + fInsns.length) :=
      subSliceAt_append_right hRest2
    rcases runEbpf_compileXdpExpr ctx code expr provenLen base hWfExpr hLen hESlice st hPc with
      ⟨st1, hPc1, hR2', hR3', hR5', hRunExpr⟩
    have hFuelGe : exprFuel expr ≤ bodyFuel (.branchCmp expr cmp imm onTrue onFalse) := by
      simp [bodyFuel]; omega
    rw [hRunExpr _ hFuelGe]
    have hRem : bodyFuel (.branchCmp expr cmp imm onTrue onFalse) - exprFuel expr =
        Nat.max (bodyFuel onTrue) (bodyFuel onFalse) + 1 := by
      simp [bodyFuel]; omega
    rw [hRem]
    have hJmpCode' : code[base + (compileXdpExpr expr).length]? =
        some (.jmpImm cmp 5 (Int.ofNat fInsns.length) (Int.ofNat imm)) := hJmpCode
    simp [runEbpf, stepEbpf, hPc1, hJmpCode', Regs.get, hR5', sext32ToU64_coe, evalXdpProg]
    cases hCmp : evalJmpCmp cmp (evalXdpExpr ctx.pkt expr) (UInt64.ofNat imm)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hNN : ¬ ((base : Int) + (compileXdpExpr expr).length + 1 < 0) := by omega
      have hTN : ((base : Int) + (compileXdpExpr expr).length + 1).toNat = base + eInsns.length + 1 := by
        dsimp [eInsns]; omega
      simp only [hNN, ↓reduceIte, hTN]
      have hFRun := ihFalse provenLen (base + eInsns.length + 1) hWfFalse hLen hFSlice
        { st1 with pc := base + eInsns.length + 1 } rfl (hR2'.trans hR2) (hR3'.trans hR3)
      exact runEbpf_fuel_mono ctx code hFRun (Nat.le_max_right _ _)
    · simp only [↓reduceIte]
      have hNN : ¬ ((base : Int) + (compileXdpExpr expr).length + 1 + fInsns.length < 0) := by omega
      have hTN : ((base : Int) + (compileXdpExpr expr).length + 1 + fInsns.length).toNat =
          base + eInsns.length + 1 + fInsns.length := by
        dsimp [eInsns]; omega
      simp only [hNN, ↓reduceIte, hTN]
      have hTRun := ihTrue provenLen (base + eInsns.length + 1 + fInsns.length) hWfTrue hLen hTSlice
        { st1 with pc := base + eInsns.length + 1 + fInsns.length } rfl (hR2'.trans hR2) (hR3'.trans hR3)
      exact runEbpf_fuel_mono ctx code hTRun (Nat.le_max_left _ _)

/-- **Universal Reflective Validator Soundness (`validateEbpfXdp_sound`)**:
    ANY 8-byte `bpfel` bytecode sequence accepted by `validateEbpfXdp prog bytes = true`
    decodes cleanly, obeys the `<= 512 B` static stack bound, performs ZERO out-of-bounds
    packet reads, and halts with the exact `evalXdpProg prog ctx.pkt` verdict for EVERY
    arbitrary packet `ctx.pkt : List UInt8` (and any non-wrapping `xdp_md` base pointer). -/
theorem validateEbpfXdp_sound (prog : XdpProg) (bytes : List UInt8)
    (hVal : validateEbpfXdp prog bytes = true) :
    ∀ (ctx : XdpCtx), ctx.noWrap →
      execEbpfBytes bytes ctx (fuelFor prog) = .halted (evalXdpProg prog ctx.pkt).toUInt64 := by
  intro ctx hNoWrap
  unfold validateEbpfXdp at hVal
  split at hVal
  · contradiction
  · rename_i hNotWf
    have hWf : wfXdpProg 0 prog = true := by
      cases h : wfXdpProg 0 prog
      · simp [h] at hNotWf
      · rfl
    cases hDec : decodeEbpfProgram bytes with
    | none => simp [hDec] at hVal
    | some insns =>
      simp only [hDec, Bool.and_eq_true, beq_iff_eq] at hVal
      rcases hVal with ⟨hStack, rfl⟩
      unfold execEbpfBytes
      rw [hDec]
      dsimp only
      rw [hStack]
      simp only [↓reduceIte]
      have hFuel : fuelFor prog = bodyFuel prog + 2 := by simp [fuelFor]; omega
      rw [hFuel]
      have hSliceAll : SubSliceAt (compileXdpProg prog) (compileXdpProg prog) 0 :=
        subSliceAt_self _
      have hP0 : (compileXdpProg prog)[0]? = some (.ldxMem .u32 2 1 0) := by
        simp [compileXdpProg]
      have hP1 : (compileXdpProg prog)[1]? = some (.ldxMem .u32 3 1 4) := by
        simp [compileXdpProg]
      have hBodySlice : SubSliceAt (compileXdpProg prog) (compileXdpBody prog) 2 := by
        simpa [compileXdpProg] using subSliceAt_append_right (a := [.ldxMem .u32 2 1 0, .ldxMem .u32 3 1 4]) hSliceAll
      simp [runEbpf, stepEbpf, initEbpfState, hP0, hP1]
      exact runEbpf_compileXdpBody ctx (compileXdpProg prog) prog 0 2 hNoWrap hWf
        (Nat.zero_le _) hBodySlice
        { regs := (({} : Regs).set 2 ctx.pktBase).set 3 ctx.dataEnd,
          stack := fun _ => 0, pc := 2 } rfl rfl rfl

/-- Corollary: Every validated eBPF program is 100% free of packet OOB and stack OOB faults. -/
theorem validateEbpfXdp_no_faults (prog : XdpProg) (bytes : List UInt8)
    (hVal : validateEbpfXdp prog bytes = true) (ctx : XdpCtx) (hNoWrap : ctx.noWrap)
    (reason : String) :
    execEbpfBytes bytes ctx (fuelFor prog) ≠ .fault reason := by
  rw [validateEbpfXdp_sound prog bytes hVal ctx hNoWrap]
  intro h
  cases h

/-- Corollary: Every validated eBPF program satisfies the static `<= 512 B` stack bound. -/
theorem validateEbpfXdp_stack_bound_512 (prog : XdpProg) (bytes : List UInt8)
    (hVal : validateEbpfXdp prog bytes = true) :
    ∃ insns, decodeEbpfProgram bytes = some insns ∧ checkStackBound512 insns = true := by
  unfold validateEbpfXdp at hVal
  split at hVal
  · contradiction
  · cases hDec : decodeEbpfProgram bytes with
    | none => simp [hDec] at hVal
    | some insns =>
      simp only [hDec, Bool.and_eq_true] at hVal
      exact ⟨insns, rfl, hVal.1⟩

/-! ## 7. Concrete Verified XDP Programs -/

/-- **Program 1: `xdp_ipv4_udp_port_filter`**
    Ethernet (`0x0800`) → IPv4 (`version=4, ihl=5, proto=17 UDP`) → drop UDP dst_port `6379`,
    else `XDP_PASS`. Handles truncated packets (`< 14`, `< 34`, `< 42` B) cleanly without OOB reads. -/
def xdpIpv4UdpFilterProg : XdpProg :=
  .guardLen 14 .pass
    (.branchCmp (.loadBe .u16 12) .ne 0x0800 (.ret .pass)
      (.guardLen 34 .pass
        (.branchCmp (.rshImm (.loadBe .u8 14) 4) .ne 4 (.ret .pass)
          (.branchCmp (.andImm (.loadBe .u8 14) 0x0f) .ne 5 (.ret .pass)
            (.branchCmp (.loadBe .u8 23) .ne 17 (.ret .pass)
              (.guardLen 42 .pass
                (.branchCmp (.loadBe .u16 36) .eq 6379 (.ret .drop) (.ret .pass))))))))

/-- **Program 2: `xdp_resp_syn_guard`**
    Ethernet (`0x0800`) → IPv4 (`version=4, ihl=5, proto=6 TCP`) → TCP dst_port `6379` (RESP) →
    drop malformed `SYN+FIN` (`flags & 0x03 == 0x03`), malformed `SYN+RST` (`flags & 0x06 == 0x06`),
    or pure `SYN` (`flags == 0x02`), else `XDP_PASS`. -/
def xdpRespSynGuardProg : XdpProg :=
  .guardLen 14 .pass
    (.branchCmp (.loadBe .u16 12) .ne 0x0800 (.ret .pass)
      (.guardLen 34 .pass
        (.branchCmp (.rshImm (.loadBe .u8 14) 4) .ne 4 (.ret .pass)
          (.branchCmp (.andImm (.loadBe .u8 14) 0x0f) .ne 5 (.ret .pass)
            (.branchCmp (.loadBe .u8 23) .ne 6 (.ret .pass)
              (.guardLen 54 .pass
                (.branchCmp (.loadBe .u16 36) .ne 6379 (.ret .pass)
                  (.branchCmp (.andImm (.loadBe .u8 47) 0x03) .eq 0x03 (.ret .drop)
                    (.branchCmp (.andImm (.loadBe .u8 47) 0x06) .eq 0x06 (.ret .drop)
                      (.branchCmp (.loadBe .u8 47) .eq 0x02 (.ret .drop) (.ret .pass)))))))))))

/-- Exact 8-byte `bpfel` bytecode for `xdp_ipv4_udp_port_filter`. -/
def xdpIpv4UdpFilterBytes : List UInt8 :=
  encodeEbpfProgram (compileXdpProg xdpIpv4UdpFilterProg)

/-- Exact 8-byte `bpfel` bytecode for `xdp_resp_syn_guard`. -/
def xdpRespSynGuardBytes : List UInt8 :=
  encodeEbpfProgram (compileXdpProg xdpRespSynGuardProg)

/-- O(1)-stack validation lemma for compiled XDP bytecode (prevents deep recursion in `nanoda_bin` 8 MiB). -/
theorem validateEbpfXdp_of_compile (prog : XdpProg)
    (hWf : wfXdpProg 0 prog = true)
    (hStack : checkStackBound512 (compileXdpProg prog) = true)
    (hEnc : (compileXdpProg prog).all wfEbpfInstr = true) :
    validateEbpfXdp prog (encodeEbpfProgram (compileXdpProg prog)) = true := by
  unfold validateEbpfXdp
  simp only [hWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [decodeEbpfProgram_encodeEbpfProgram (compileXdpProg prog) hEnc]
  simp [hStack]

theorem xdp_ipv4_udp_port_filter_valid :
    validateEbpfXdp xdpIpv4UdpFilterProg xdpIpv4UdpFilterBytes = true :=
  validateEbpfXdp_of_compile xdpIpv4UdpFilterProg (by decide) (by decide) (by decide)

theorem xdp_resp_syn_guard_valid :
    validateEbpfXdp xdpRespSynGuardProg xdpRespSynGuardBytes = true :=
  validateEbpfXdp_of_compile xdpRespSynGuardProg (by decide) (by decide) (by decide)

/-- **Verified Program 1 (`xdp_ipv4_udp_port_filter`)**:
    Refines `evalXdpProg xdpIpv4UdpFilterProg` with zero OOB faults on EVERY arbitrary packet. -/
theorem xdp_ipv4_udp_port_filter_verified :
    ∀ (ctx : XdpCtx), ctx.noWrap →
      execEbpfBytes xdpIpv4UdpFilterBytes ctx (fuelFor xdpIpv4UdpFilterProg) =
        .halted (evalXdpProg xdpIpv4UdpFilterProg ctx.pkt).toUInt64 :=
  validateEbpfXdp_sound xdpIpv4UdpFilterProg xdpIpv4UdpFilterBytes xdp_ipv4_udp_port_filter_valid

/-- **Verified Program 2 (`xdp_resp_syn_guard`)**:
    Refines `evalXdpProg xdpRespSynGuardProg` with zero OOB faults on EVERY arbitrary packet. -/
theorem xdp_resp_syn_guard_verified :
    ∀ (ctx : XdpCtx), ctx.noWrap →
      execEbpfBytes xdpRespSynGuardBytes ctx (fuelFor xdpRespSynGuardProg) =
        .halted (evalXdpProg xdpRespSynGuardProg ctx.pkt).toUInt64 :=
  validateEbpfXdp_sound xdpRespSynGuardProg xdpRespSynGuardBytes xdp_resp_syn_guard_valid

/-! ## 8. Fail-Closed Negative Controls (3 Proved in Lean) -/

/-- Negative Control 1: Tampering an opcode byte to invalid `0xff` is rejected fail-closed. -/
def tamperedOpcodeBytes : List UInt8 :=
  match xdpIpv4UdpFilterBytes with
  | _ :: rest => 0xff :: rest
  | [] => [0xff]

theorem neg_tampered_opcode_rejected :
    validateEbpfXdp xdpIpv4UdpFilterProg tamperedOpcodeBytes = false := by
  decide

/-- Negative Control 2: Reading packet offset 12 (`u16`) without a dominating `guardLen 14`
    is rejected fail-closed by `wfXdpProg` and `validateEbpfXdp`. -/
def unguardedPktReadProg : XdpProg :=
  .branchCmp (.loadBe .u16 12) .eq 0x0800 (.ret .drop) (.ret .pass)

theorem neg_missing_pkt_bounds_guard_rejected :
    wfXdpProg 0 unguardedPktReadProg = false ∧
    validateEbpfXdp unguardedPktReadProg (encodeEbpfProgram (compileXdpProg unguardedPktReadProg)) = false := by
  decide

/-- Negative Control 3: Accessing eBPF stack beyond the 512-byte limit (`*(u64*)(r10 - 520) = r0`)
    is rejected fail-closed by `checkStackBound512` and `validateEbpfXdp`. -/
def oversizedStackInsns : List EbpfInstr :=
  [ .stxMem .u64 10 0 (-520),
    .alu64Imm .mov 0 2,
    .exit ]

theorem neg_stack_exceeds_512_rejected :
    checkStackBound512 oversizedStackInsns = false ∧
    validateEbpfXdp (.ret .pass) (encodeEbpfProgram oversizedStackInsns) = false := by
  decide

/-! ## 9. Master Certificate Theorem -/

/-- Master certificate bundling universal validator soundness, both concrete XDP programs,
    and all 3 fail-closed negative controls for `leanexport` + `nanoda_bin` (8 MiB) +
    `leanchecker-paranoid --fresh`. -/
theorem ebpf_xdp_t2_master_certificate :
    (∀ (ctx : XdpCtx), ctx.noWrap →
      execEbpfBytes xdpIpv4UdpFilterBytes ctx (fuelFor xdpIpv4UdpFilterProg) =
        .halted (evalXdpProg xdpIpv4UdpFilterProg ctx.pkt).toUInt64) ∧
    (∀ (ctx : XdpCtx), ctx.noWrap →
      execEbpfBytes xdpRespSynGuardBytes ctx (fuelFor xdpRespSynGuardProg) =
        .halted (evalXdpProg xdpRespSynGuardProg ctx.pkt).toUInt64) ∧
    (validateEbpfXdp xdpIpv4UdpFilterProg tamperedOpcodeBytes = false) ∧
    (wfXdpProg 0 unguardedPktReadProg = false ∧
      validateEbpfXdp unguardedPktReadProg (encodeEbpfProgram (compileXdpProg unguardedPktReadProg)) = false) ∧
    (checkStackBound512 oversizedStackInsns = false ∧
      validateEbpfXdp (.ret .pass) (encodeEbpfProgram oversizedStackInsns) = false) :=
  ⟨xdp_ipv4_udp_port_filter_verified,
   xdp_resp_syn_guard_verified,
   neg_tampered_opcode_rejected,
   neg_missing_pkt_bounds_guard_rejected,
   neg_stack_exceeds_512_rejected⟩

end EbpfXdpSem
