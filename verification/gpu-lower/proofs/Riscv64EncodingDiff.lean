import Riscv64InOrderSem

/-!
# Pure Lean 4.35 RV64IM Bit-Exact Encoder/Decoder Roundtrip & `llvm-mc` Oracle Differential (`Riscv64EncodingDiff`)

Standalone pure Lean 4.35 formalization (`0 sorry`, `0 admit`, `0 native_decide`, `0 bv_decide`;
`#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`) proving bit-exact
bidirectional encoding/decoding across all **34** strictly typed `Rv64Inst` constructors emitted by
`crates/noble-lower/src/shared_ra/kits/riscv64.rs`:

1. **Complete 34-Constructor RV64IM AST (`Rv64FullInstr`)**:
   - Strict superset of all 23 `Riscv64InOrderSem.RvInstr` constructors (`addi`, `sltiu`, `xori`,
     `ori`, `andi`, `slli`, `srli`, `add`, `sub`, `xor`, `srl`, `or`, `and`, `mul`, `lbu`, `beq`,
     `bne`, `bltu`, `bgeu`, `jal`, `jalr`, `lui`, `auipc`) plus the 11 extended lowering
     constructors (`sll`, `slt`, `sltu`, `lhu`, `lwu`, `ld`, `sb`, `sh`, `sw`, `sd`, `ebreak`).
2. **Universal Symbolic Bit-Exact Roundtrip Theorems**:
   - `decodeRv64Full_encodeRv64Full`: for ALL 34 constructors, ALL registers `x0..x31`, ALL
     immediates/shifts/offsets (with 2-byte alignment `imm.getLsbD 0 = false` on B/J forms),
     `decodeRv64Full (encodeRv64Full i) = some i`.
   - `decodeRv64im_encode_base`: encoding any of the 23 `Riscv64InOrderSem.RvInstr` instructions
     and decoding with canonical `Riscv64InOrderSem.decodeRv64im` recovers `some i`.
   - `fetchWord32Le_word32ToLeBytes` & `fetchDecodeRv64Full_encode_roundtrip`: universal 4-byte
     little-endian byte-stream framing roundtrip for all `2^32` words.
3. **`llvm-mc 21.1.8 --triple=riscv64 -mattr=+m` Oracle Differential Spot Proofs & Negative Controls**:
   - Kernel-checked bit-exact agreement on all 34 constructor encodings against `llvm-mc 21.1.8`
     disassembly oracle words plus fail-closed `none` rejection of illegal/reserved opcodes.
-/

namespace Riscv64EncodingDiff

open Riscv64InOrderSem (RvReg RvInstr bv5ToReg decodeRv64im word32ToLeBytes fetchWord32Le)

/-! ## 1. Complete 34-Constructor RV64IM Typed Instruction AST -/

/-- Closed 34-constructor RV64IM instruction AST matching Rust
    `noble_lower::shared_ra::kits::riscv64::Rv64Inst` 1-to-1 (ZERO `Raw` constructor). -/
inductive Rv64FullInstr where
  | add    (rd rs1 rs2 : RvReg)
  | sub    (rd rs1 rs2 : RvReg)
  | mul    (rd rs1 rs2 : RvReg)
  | and    (rd rs1 rs2 : RvReg)
  | or     (rd rs1 rs2 : RvReg)
  | xor    (rd rs1 rs2 : RvReg)
  | sll    (rd rs1 rs2 : RvReg)
  | srl    (rd rs1 rs2 : RvReg)
  | slt    (rd rs1 rs2 : RvReg)
  | sltu   (rd rs1 rs2 : RvReg)
  | addi   (rd rs1 : RvReg) (imm : BitVec 12)
  | xori   (rd rs1 : RvReg) (imm : BitVec 12)
  | ori    (rd rs1 : RvReg) (imm : BitVec 12)
  | andi   (rd rs1 : RvReg) (imm : BitVec 12)
  | sltiu  (rd rs1 : RvReg) (imm : BitVec 12)
  | slli   (rd rs1 : RvReg) (shamt : BitVec 6)
  | srli   (rd rs1 : RvReg) (shamt : BitVec 6)
  | lui    (rd : RvReg) (imm : BitVec 20)
  | auipc  (rd : RvReg) (imm : BitVec 20)
  | lbu    (rd rs1 : RvReg) (imm : BitVec 12)
  | lhu    (rd rs1 : RvReg) (imm : BitVec 12)
  | lwu    (rd rs1 : RvReg) (imm : BitVec 12)
  | ld     (rd rs1 : RvReg) (imm : BitVec 12)
  | sb     (rs1 rs2 : RvReg) (imm : BitVec 12)
  | sh     (rs1 rs2 : RvReg) (imm : BitVec 12)
  | sw     (rs1 rs2 : RvReg) (imm : BitVec 12)
  | sd     (rs1 rs2 : RvReg) (imm : BitVec 12)
  | beq    (rs1 rs2 : RvReg) (imm : BitVec 13)
  | bne    (rs1 rs2 : RvReg) (imm : BitVec 13)
  | bltu   (rs1 rs2 : RvReg) (imm : BitVec 13)
  | bgeu   (rs1 rs2 : RvReg) (imm : BitVec 13)
  | jal    (rd : RvReg) (imm : BitVec 21)
  | jalr   (rd rs1 : RvReg) (imm : BitVec 12)
  | ebreak
  deriving DecidableEq, Repr

/-- All 34 covered RV64IM instruction tags matching Rust `Rv64Inst::mnemonic`. -/
def coveredRv64Tags : List String :=
  [ "add", "sub", "mul", "and", "or", "xor", "sll", "srl", "slt", "sltu",
    "addi", "xori", "ori", "andi", "sltiu", "slli", "srli",
    "lui", "auipc",
    "lbu", "lhu", "lwu", "ld",
    "sb", "sh", "sw", "sd",
    "beq", "bne", "bltu", "bgeu",
    "jal", "jalr", "ebreak" ]

theorem coveredRv64Tags_length : coveredRv64Tags.length = 34 := rfl

/-- Canonical embedding of all 23 `Riscv64InOrderSem.RvInstr` forms into `Rv64FullInstr`. -/
def embedBaseRvInstr : RvInstr → Rv64FullInstr
  | .addi rd rs1 imm    => .addi rd rs1 imm
  | .sltiu rd rs1 imm   => .sltiu rd rs1 imm
  | .xori rd rs1 imm    => .xori rd rs1 imm
  | .ori rd rs1 imm     => .ori rd rs1 imm
  | .andi rd rs1 imm    => .andi rd rs1 imm
  | .slli rd rs1 shamt  => .slli rd rs1 shamt
  | .srli rd rs1 shamt  => .srli rd rs1 shamt
  | .add rd rs1 rs2     => .add rd rs1 rs2
  | .sub rd rs1 rs2     => .sub rd rs1 rs2
  | .xor rd rs1 rs2     => .xor rd rs1 rs2
  | .srl rd rs1 rs2     => .srl rd rs1 rs2
  | .or rd rs1 rs2      => .or rd rs1 rs2
  | .and rd rs1 rs2     => .and rd rs1 rs2
  | .mul rd rs1 rs2     => .mul rd rs1 rs2
  | .lbu rd rs1 imm     => .lbu rd rs1 imm
  | .beq rs1 rs2 imm    => .beq rs1 rs2 imm
  | .bne rs1 rs2 imm    => .bne rs1 rs2 imm
  | .bltu rs1 rs2 imm   => .bltu rs1 rs2 imm
  | .bgeu rs1 rs2 imm   => .bgeu rs1 rs2 imm
  | .jal rd imm         => .jal rd imm
  | .jalr rd rs1 imm    => .jalr rd rs1 imm
  | .lui rd imm         => .lui rd imm
  | .auipc rd imm       => .auipc rd imm

/-- Architectural encoding validity predicate (B-type and J-type offsets are 2-byte aligned). -/
def Rv64FullInstrValid : Rv64FullInstr → Prop
  | .beq _ _ imm  => imm.getLsbD 0 = false
  | .bne _ _ imm  => imm.getLsbD 0 = false
  | .bltu _ _ imm => imm.getLsbD 0 = false
  | .bgeu _ _ imm => imm.getLsbD 0 = false
  | .jal _ imm    => imm.getLsbD 0 = false
  | _             => True

/-- Encoding validity for `Riscv64InOrderSem.RvInstr`. -/
def BaseRvInstrValid (i : RvInstr) : Prop :=
  Rv64FullInstrValid (embedBaseRvInstr i)

/-! ## 2. Bit-Exact RV64IM Encoder & Fail-Closed Decoder -/

/-- Convert a 5-bit register index `RvReg` to `BitVec 5`. -/
@[inline] def regToBv5 (r : RvReg) : BitVec 5 := BitVec.ofNat 5 r.val

private theorem bv5ToReg_regToBv5 (r : RvReg) : bv5ToReg (regToBv5 r) = r := by
  apply Fin.ext
  simp [bv5ToReg, regToBv5]

/-- R-type 32-bit word assembly (`funct7[31:25] | rs2[24:20] | rs1[19:15] | funct3[14:12] | rd[11:7] | opcode[6:0]`). -/
def encR (opcode : BitVec 7) (rd : RvReg) (funct3 : BitVec 3)
    (rs1 rs2 : RvReg) (funct7 : BitVec 7) : BitVec 32 :=
  funct7 ++ regToBv5 rs2 ++ regToBv5 rs1 ++ funct3 ++ regToBv5 rd ++ opcode

/-- I-type 32-bit word assembly (`imm12[31:20] | rs1[19:15] | funct3[14:12] | rd[11:7] | opcode[6:0]`). -/
def encI (opcode : BitVec 7) (rd : RvReg) (funct3 : BitVec 3)
    (rs1 : RvReg) (imm12 : BitVec 12) : BitVec 32 :=
  imm12 ++ regToBv5 rs1 ++ funct3 ++ regToBv5 rd ++ opcode

/-- Shift-I 32-bit word assembly (`0#6[31:26] | shamt[25:20] | rs1[19:15] | funct3[14:12] | rd[11:7] | opcode[6:0]`). -/
def encShiftI (opcode : BitVec 7) (rd : RvReg) (funct3 : BitVec 3)
    (rs1 : RvReg) (shamt : BitVec 6) : BitVec 32 :=
  (0#6 : BitVec 6) ++ shamt ++ regToBv5 rs1 ++ funct3 ++ regToBv5 rd ++ opcode

/-- S-type 32-bit word assembly (`imm[11:5] | rs2 | rs1 | funct3 | imm[4:0] | opcode`). -/
def encS (opcode : BitVec 7) (funct3 : BitVec 3)
    (rs1 rs2 : RvReg) (imm12 : BitVec 12) : BitVec 32 :=
  imm12.extractLsb' 5 7 ++ regToBv5 rs2 ++ regToBv5 rs1 ++ funct3 ++ imm12.extractLsb' 0 5 ++ opcode

/-- U-type 32-bit word assembly (`imm20[31:12] | rd[11:7] | opcode[6:0]`). -/
def encU (opcode : BitVec 7) (rd : RvReg) (imm20 : BitVec 20) : BitVec 32 :=
  imm20 ++ regToBv5 rd ++ opcode

/-- B-type 32-bit word assembly (`imm[12] | imm[10:5] | rs2 | rs1 | funct3 | imm[4:1] | imm[11] | 0x63`). -/
def encB (funct3 : BitVec 3) (rs1 rs2 : RvReg) (imm13 : BitVec 13) : BitVec 32 :=
  imm13.extractLsb' 12 1 ++ imm13.extractLsb' 5 6 ++ regToBv5 rs2 ++ regToBv5 rs1 ++
    funct3 ++ imm13.extractLsb' 1 4 ++ imm13.extractLsb' 11 1 ++ (0x63#7 : BitVec 7)

/-- J-type 32-bit word assembly (`imm[20] | imm[10:1] | imm[11] | imm[19:12] | rd | 0x6f`). -/
def encJ (rd : RvReg) (imm21 : BitVec 21) : BitVec 32 :=
  imm21.extractLsb' 20 1 ++ imm21.extractLsb' 1 10 ++ imm21.extractLsb' 11 1 ++
    imm21.extractLsb' 12 8 ++ regToBv5 rd ++ (0x6f#7 : BitVec 7)

/-- Bit-exact RV64IM encoder matching Rust `encode_rv64_word` 1-to-1 across all 34 constructors. -/
def encodeRv64Full (i : Rv64FullInstr) : UInt32 :=
  UInt32.ofBitVec <| match i with
  | .add rd rs1 rs2    => encR 0x33#7 rd 0x0#3 rs1 rs2 0x00#7
  | .sub rd rs1 rs2    => encR 0x33#7 rd 0x0#3 rs1 rs2 0x20#7
  | .mul rd rs1 rs2    => encR 0x33#7 rd 0x0#3 rs1 rs2 0x01#7
  | .and rd rs1 rs2    => encR 0x33#7 rd 0x7#3 rs1 rs2 0x00#7
  | .or rd rs1 rs2     => encR 0x33#7 rd 0x6#3 rs1 rs2 0x00#7
  | .xor rd rs1 rs2    => encR 0x33#7 rd 0x4#3 rs1 rs2 0x00#7
  | .sll rd rs1 rs2    => encR 0x33#7 rd 0x1#3 rs1 rs2 0x00#7
  | .srl rd rs1 rs2    => encR 0x33#7 rd 0x5#3 rs1 rs2 0x00#7
  | .slt rd rs1 rs2    => encR 0x33#7 rd 0x2#3 rs1 rs2 0x00#7
  | .sltu rd rs1 rs2   => encR 0x33#7 rd 0x3#3 rs1 rs2 0x00#7
  | .addi rd rs1 imm   => encI 0x13#7 rd 0x0#3 rs1 imm
  | .xori rd rs1 imm   => encI 0x13#7 rd 0x4#3 rs1 imm
  | .ori rd rs1 imm    => encI 0x13#7 rd 0x6#3 rs1 imm
  | .andi rd rs1 imm   => encI 0x13#7 rd 0x7#3 rs1 imm
  | .sltiu rd rs1 imm  => encI 0x13#7 rd 0x3#3 rs1 imm
  | .slli rd rs1 shamt => encShiftI 0x13#7 rd 0x1#3 rs1 shamt
  | .srli rd rs1 shamt => encShiftI 0x13#7 rd 0x5#3 rs1 shamt
  | .lui rd imm        => encU 0x37#7 rd imm
  | .auipc rd imm      => encU 0x17#7 rd imm
  | .lbu rd rs1 imm    => encI 0x03#7 rd 0x4#3 rs1 imm
  | .lhu rd rs1 imm    => encI 0x03#7 rd 0x5#3 rs1 imm
  | .lwu rd rs1 imm    => encI 0x03#7 rd 0x6#3 rs1 imm
  | .ld rd rs1 imm     => encI 0x03#7 rd 0x3#3 rs1 imm
  | .sb rs1 rs2 imm    => encS 0x23#7 0x0#3 rs1 rs2 imm
  | .sh rs1 rs2 imm    => encS 0x23#7 0x1#3 rs1 rs2 imm
  | .sw rs1 rs2 imm    => encS 0x23#7 0x2#3 rs1 rs2 imm
  | .sd rs1 rs2 imm    => encS 0x23#7 0x3#3 rs1 rs2 imm
  | .beq rs1 rs2 imm   => encB 0x0#3 rs1 rs2 imm
  | .bne rs1 rs2 imm   => encB 0x1#3 rs1 rs2 imm
  | .bltu rs1 rs2 imm  => encB 0x6#3 rs1 rs2 imm
  | .bgeu rs1 rs2 imm  => encB 0x7#3 rs1 rs2 imm
  | .jal rd imm        => encJ rd imm
  | .jalr rd rs1 imm   => encI 0x67#7 rd 0x0#3 rs1 imm
  | .ebreak            => 0x00100073#32

/-- Fail-closed 32-bit RV64IM decoder inverting `encodeRv64Full` 1-to-1 across all 34 constructors. -/
def decodeRv64Full (w : UInt32) : Option Rv64FullInstr :=
  if w == 0x00100073 then some .ebreak
  else
    let bv : BitVec 32 := w.toBitVec
    let opcode := bv.extractLsb' 0 7
    let rd     := bv5ToReg (bv.extractLsb' 7 5)
    let funct3 := bv.extractLsb' 12 3
    let rs1    := bv5ToReg (bv.extractLsb' 15 5)
    let rs2    := bv5ToReg (bv.extractLsb' 20 5)
    let funct7 := bv.extractLsb' 25 7
    let immI   := bv.extractLsb' 20 12
    let shamt6 := bv.extractLsb' 20 6
    let top6   := bv.extractLsb' 26 6
    let immU   := bv.extractLsb' 12 20
    let immS   : BitVec 12 := bv.extractLsb' 25 7 ++ bv.extractLsb' 7 5
    let immB   : BitVec 13 :=
      bv.extractLsb' 31 1 ++ bv.extractLsb' 7 1 ++
      bv.extractLsb' 25 6 ++ bv.extractLsb' 8 4 ++ 0#1
    let immJ   : BitVec 21 :=
      bv.extractLsb' 31 1 ++ bv.extractLsb' 12 8 ++
      bv.extractLsb' 20 1 ++ bv.extractLsb' 21 10 ++ 0#1
    if opcode == 0x33#7 then
      if funct7 == 0x00#7 then
        if funct3 == 0x0#3 then some (.add rd rs1 rs2)
        else if funct3 == 0x1#3 then some (.sll rd rs1 rs2)
        else if funct3 == 0x2#3 then some (.slt rd rs1 rs2)
        else if funct3 == 0x3#3 then some (.sltu rd rs1 rs2)
        else if funct3 == 0x4#3 then some (.xor rd rs1 rs2)
        else if funct3 == 0x5#3 then some (.srl rd rs1 rs2)
        else if funct3 == 0x6#3 then some (.or rd rs1 rs2)
        else if funct3 == 0x7#3 then some (.and rd rs1 rs2)
        else none
      else if funct7 == 0x20#7 && funct3 == 0x0#3 then
        some (.sub rd rs1 rs2)
      else if funct7 == 0x01#7 && funct3 == 0x0#3 then
        some (.mul rd rs1 rs2)
      else none
    else if opcode == 0x13#7 then
      if funct3 == 0x0#3 then some (.addi rd rs1 immI)
      else if funct3 == 0x3#3 then some (.sltiu rd rs1 immI)
      else if funct3 == 0x4#3 then some (.xori rd rs1 immI)
      else if funct3 == 0x6#3 then some (.ori rd rs1 immI)
      else if funct3 == 0x7#3 then some (.andi rd rs1 immI)
      else if funct3 == 0x1#3 && top6 == 0x00#6 then some (.slli rd rs1 shamt6)
      else if funct3 == 0x5#3 && top6 == 0x00#6 then some (.srli rd rs1 shamt6)
      else none
    else if opcode == 0x37#7 then
      some (.lui rd immU)
    else if opcode == 0x17#7 then
      some (.auipc rd immU)
    else if opcode == 0x03#7 then
      if funct3 == 0x4#3 then some (.lbu rd rs1 immI)
      else if funct3 == 0x5#3 then some (.lhu rd rs1 immI)
      else if funct3 == 0x6#3 then some (.lwu rd rs1 immI)
      else if funct3 == 0x3#3 then some (.ld rd rs1 immI)
      else none
    else if opcode == 0x23#7 then
      if funct3 == 0x0#3 then some (.sb rs1 rs2 immS)
      else if funct3 == 0x1#3 then some (.sh rs1 rs2 immS)
      else if funct3 == 0x2#3 then some (.sw rs1 rs2 immS)
      else if funct3 == 0x3#3 then some (.sd rs1 rs2 immS)
      else none
    else if opcode == 0x63#7 then
      if funct3 == 0x0#3 then some (.beq rs1 rs2 immB)
      else if funct3 == 0x1#3 then some (.bne rs1 rs2 immB)
      else if funct3 == 0x6#3 then some (.bltu rs1 rs2 immB)
      else if funct3 == 0x7#3 then some (.bgeu rs1 rs2 immB)
      else none
    else if opcode == 0x6f#7 then
      some (.jal rd immJ)
    else if opcode == 0x67#7 then
      if funct3 == 0x0#3 then some (.jalr rd rs1 immI)
      else none
    else none

/-- Fetch a 32-bit LE word from raw bytes at `off` and decode via `decodeRv64Full`. -/
def fetchDecodeRv64Full (bytes : List UInt8) (off : Nat) : Option Rv64FullInstr :=
  match fetchWord32Le bytes off with
  | some w => decodeRv64Full w
  | none   => none

/-! ## 3. Factored Per-Format Bit-Field Extraction Lemmas (8 MiB `nanoda_bin`-Safe) -/

private theorem getLsbD_happend {n m : Nat} (a : BitVec n) (b : BitVec m) (k : Nat) :
    (a ++ b).getLsbD k = if k < m then b.getLsbD k else a.getLsbD (k - m) :=
  BitVec.getLsbD_append

private theorem bv32_ne_ebreak_of_opcode {bv : BitVec 32} (h : bv.extractLsb' 0 7 ≠ 0x73#7) :
    (UInt32.ofBitVec bv == 0x00100073) = false := by
  apply beq_false_of_ne
  intro heq
  apply h
  have hbv : bv = (0x00100073 : UInt32).toBitVec := congrArg UInt32.toBitVec heq
  rw [hbv]
  rfl

-- R-type field extraction lemmas
private theorem encR_opcode (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 rs2 : RvReg) (f7 : BitVec 7) :
    (encR op rd f3 rs1 rs2 f7).extractLsb' 0 7 = op := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encR, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 7
  · simp [hk]
  · simp [hk, BitVec.getLsbD_of_ge op k (by omega)]

private theorem encR_rd (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 rs2 : RvReg) (f7 : BitVec 7) :
    (encR op rd f3 rs1 rs2 f7).extractLsb' 7 5 = regToBv5 rd := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encR, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 5
  · simp [hk, show ¬ (7 + k < 7) by omega]
  · simp [hk, BitVec.getLsbD_of_ge (regToBv5 rd) k (by omega)]

private theorem encR_funct3 (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 rs2 : RvReg) (f7 : BitVec 7) :
    (encR op rd f3 rs1 rs2 f7).extractLsb' 12 3 = f3 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encR, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 3
  · simp [hk, show ¬ (12 + k < 7) by omega, show ¬ (12 + k - 7 < 5) by omega,
      show 12 + k - 7 - 5 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge f3 k (by omega)]

private theorem encR_rs1 (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 rs2 : RvReg) (f7 : BitVec 7) :
    (encR op rd f3 rs1 rs2 f7).extractLsb' 15 5 = regToBv5 rs1 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encR, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 5
  · simp [hk, show ¬ (15 + k < 7) by omega, show ¬ (15 + k - 7 < 5) by omega,
      show ¬ (15 + k - 7 - 5 < 3) by omega, show 15 + k - 7 - 5 - 3 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge (regToBv5 rs1) k (by omega)]

private theorem encR_rs2 (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 rs2 : RvReg) (f7 : BitVec 7) :
    (encR op rd f3 rs1 rs2 f7).extractLsb' 20 5 = regToBv5 rs2 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encR, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 5
  · simp [hk, show ¬ (20 + k < 7) by omega, show ¬ (20 + k - 7 < 5) by omega,
      show ¬ (20 + k - 7 - 5 < 3) by omega, show ¬ (20 + k - 7 - 5 - 3 < 5) by omega,
      show 20 + k - 7 - 5 - 3 - 5 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge (regToBv5 rs2) k (by omega)]

private theorem encR_funct7 (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 rs2 : RvReg) (f7 : BitVec 7) :
    (encR op rd f3 rs1 rs2 f7).extractLsb' 25 7 = f7 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encR, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 7
  · simp [hk, show ¬ (25 + k < 7) by omega, show ¬ (25 + k - 7 < 5) by omega,
      show ¬ (25 + k - 7 - 5 < 3) by omega, show ¬ (25 + k - 7 - 5 - 3 < 5) by omega,
      show ¬ (25 + k - 7 - 5 - 3 - 5 < 5) by omega, show 25 + k - 7 - 5 - 3 - 5 - 5 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge f7 k (by omega)]

-- I-type field extraction lemmas
private theorem encI_opcode (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 : RvReg) (imm : BitVec 12) :
    (encI op rd f3 rs1 imm).extractLsb' 0 7 = op := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encI, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 7
  · simp [hk]
  · simp [hk, BitVec.getLsbD_of_ge op k (by omega)]

private theorem encI_rd (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 : RvReg) (imm : BitVec 12) :
    (encI op rd f3 rs1 imm).extractLsb' 7 5 = regToBv5 rd := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encI, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 5
  · simp [hk, show ¬ (7 + k < 7) by omega]
  · simp [hk, BitVec.getLsbD_of_ge (regToBv5 rd) k (by omega)]

private theorem encI_funct3 (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 : RvReg) (imm : BitVec 12) :
    (encI op rd f3 rs1 imm).extractLsb' 12 3 = f3 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encI, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 3
  · simp [hk, show ¬ (12 + k < 7) by omega, show ¬ (12 + k - 7 < 5) by omega,
      show 12 + k - 7 - 5 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge f3 k (by omega)]

private theorem encI_rs1 (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 : RvReg) (imm : BitVec 12) :
    (encI op rd f3 rs1 imm).extractLsb' 15 5 = regToBv5 rs1 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encI, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 5
  · simp [hk, show ¬ (15 + k < 7) by omega, show ¬ (15 + k - 7 < 5) by omega,
      show ¬ (15 + k - 7 - 5 < 3) by omega, show 15 + k - 7 - 5 - 3 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge (regToBv5 rs1) k (by omega)]

private theorem encI_imm (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 : RvReg) (imm : BitVec 12) :
    (encI op rd f3 rs1 imm).extractLsb' 20 12 = imm := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encI, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 12
  · simp [hk, show ¬ (20 + k < 7) by omega, show ¬ (20 + k - 7 < 5) by omega,
      show ¬ (20 + k - 7 - 5 < 3) by omega, show ¬ (20 + k - 7 - 5 - 3 < 5) by omega,
      show 20 + k - 7 - 5 - 3 - 5 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge imm k (by omega)]

-- Shift-I field extraction lemmas
private theorem encShiftI_opcode (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 : RvReg) (sh : BitVec 6) :
    (encShiftI op rd f3 rs1 sh).extractLsb' 0 7 = op := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encShiftI, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 7
  · simp [hk]
  · simp [hk, BitVec.getLsbD_of_ge op k (by omega)]

private theorem encShiftI_rd (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 : RvReg) (sh : BitVec 6) :
    (encShiftI op rd f3 rs1 sh).extractLsb' 7 5 = regToBv5 rd := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encShiftI, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 5
  · simp [hk, show ¬ (7 + k < 7) by omega]
  · simp [hk, BitVec.getLsbD_of_ge (regToBv5 rd) k (by omega)]

private theorem encShiftI_funct3 (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 : RvReg) (sh : BitVec 6) :
    (encShiftI op rd f3 rs1 sh).extractLsb' 12 3 = f3 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encShiftI, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 3
  · simp [hk, show ¬ (12 + k < 7) by omega, show ¬ (12 + k - 7 < 5) by omega,
      show 12 + k - 7 - 5 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge f3 k (by omega)]

private theorem encShiftI_rs1 (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 : RvReg) (sh : BitVec 6) :
    (encShiftI op rd f3 rs1 sh).extractLsb' 15 5 = regToBv5 rs1 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encShiftI, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 5
  · simp [hk, show ¬ (15 + k < 7) by omega, show ¬ (15 + k - 7 < 5) by omega,
      show ¬ (15 + k - 7 - 5 < 3) by omega, show 15 + k - 7 - 5 - 3 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge (regToBv5 rs1) k (by omega)]

private theorem encShiftI_shamt (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 : RvReg) (sh : BitVec 6) :
    (encShiftI op rd f3 rs1 sh).extractLsb' 20 6 = sh := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encShiftI, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 6
  · simp [hk, show ¬ (20 + k < 7) by omega, show ¬ (20 + k - 7 < 5) by omega,
      show ¬ (20 + k - 7 - 5 < 3) by omega, show ¬ (20 + k - 7 - 5 - 3 < 5) by omega,
      show 20 + k - 7 - 5 - 3 - 5 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge sh k (by omega)]

private theorem encShiftI_top6 (op : BitVec 7) (rd : RvReg) (f3 : BitVec 3) (rs1 : RvReg) (sh : BitVec 6) :
    (encShiftI op rd f3 rs1 sh).extractLsb' 26 6 = 0x00#6 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encShiftI, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 6
  · simp [hk, show ¬ (26 + k < 7) by omega, show ¬ (26 + k - 7 < 5) by omega,
      show ¬ (26 + k - 7 - 5 < 3) by omega, show ¬ (26 + k - 7 - 5 - 3 < 5) by omega,
      show ¬ (26 + k - 7 - 5 - 3 - 5 < 6) by omega]
  · simp [hk, BitVec.getLsbD_of_ge (0x00#6 : BitVec 6) k (by omega)]

-- U-type field extraction lemmas
private theorem encU_opcode (op : BitVec 7) (rd : RvReg) (imm : BitVec 20) :
    (encU op rd imm).extractLsb' 0 7 = op := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encU, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 7
  · simp [hk]
  · simp [hk, BitVec.getLsbD_of_ge op k (by omega)]

private theorem encU_rd (op : BitVec 7) (rd : RvReg) (imm : BitVec 20) :
    (encU op rd imm).extractLsb' 7 5 = regToBv5 rd := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encU, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 5
  · simp [hk, show ¬ (7 + k < 7) by omega]
  · simp [hk, BitVec.getLsbD_of_ge (regToBv5 rd) k (by omega)]

private theorem encU_imm (op : BitVec 7) (rd : RvReg) (imm : BitVec 20) :
    (encU op rd imm).extractLsb' 12 20 = imm := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encU, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 20
  · simp [hk, show ¬ (12 + k < 7) by omega, show ¬ (12 + k - 7 < 5) by omega,
      show 12 + k - 7 - 5 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge imm k (by omega)]

-- S-type field extraction lemmas
private theorem encS_opcode (op : BitVec 7) (f3 : BitVec 3) (rs1 rs2 : RvReg) (imm : BitVec 12) :
    (encS op f3 rs1 rs2 imm).extractLsb' 0 7 = op := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encS, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 7
  · simp [hk]
  · simp [hk, BitVec.getLsbD_of_ge op k (by omega)]

private theorem encS_funct3 (op : BitVec 7) (f3 : BitVec 3) (rs1 rs2 : RvReg) (imm : BitVec 12) :
    (encS op f3 rs1 rs2 imm).extractLsb' 12 3 = f3 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encS, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 3
  · simp [hk, show ¬ (12 + k < 7) by omega, show ¬ (12 + k - 7 < 5) by omega,
      show 12 + k - 7 - 5 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge f3 k (by omega)]

private theorem encS_rs1 (op : BitVec 7) (f3 : BitVec 3) (rs1 rs2 : RvReg) (imm : BitVec 12) :
    (encS op f3 rs1 rs2 imm).extractLsb' 15 5 = regToBv5 rs1 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encS, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 5
  · simp [hk, show ¬ (15 + k < 7) by omega, show ¬ (15 + k - 7 < 5) by omega,
      show ¬ (15 + k - 7 - 5 < 3) by omega, show 15 + k - 7 - 5 - 3 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge (regToBv5 rs1) k (by omega)]

private theorem encS_rs2 (op : BitVec 7) (f3 : BitVec 3) (rs1 rs2 : RvReg) (imm : BitVec 12) :
    (encS op f3 rs1 rs2 imm).extractLsb' 20 5 = regToBv5 rs2 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encS, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 5
  · simp [hk, show ¬ (20 + k < 7) by omega, show ¬ (20 + k - 7 < 5) by omega,
      show ¬ (20 + k - 7 - 5 < 3) by omega, show ¬ (20 + k - 7 - 5 - 3 < 5) by omega,
      show 20 + k - 7 - 5 - 3 - 5 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge (regToBv5 rs2) k (by omega)]

private theorem encS_imm (op : BitVec 7) (f3 : BitVec 3) (rs1 rs2 : RvReg) (imm : BitVec 12) :
    (encS op f3 rs1 rs2 imm).extractLsb' 25 7 ++ (encS op f3 rs1 rs2 imm).extractLsb' 7 5 = imm := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encS, getLsbD_happend, BitVec.getLsbD_extractLsb']
  by_cases h5 : k < 5
  · simp [h5, show ¬ (7 + k < 7) by omega]
  · by_cases h12 : k < 12
    · simp [h5, show k - 5 < 7 by omega, show ¬ (25 + (k - 5) < 7) by omega,
        show ¬ (25 + (k - 5) - 7 < 5) by omega, show ¬ (25 + (k - 5) - 7 - 5 < 3) by omega,
        show ¬ (25 + (k - 5) - 7 - 5 - 3 < 5) by omega,
        show ¬ (25 + (k - 5) - 7 - 5 - 3 - 5 < 5) by omega,
        show 25 + (k - 5) - 7 - 5 - 3 - 5 - 5 < 7 by omega,
        show 5 + (25 + (k - 5) - 7 - 5 - 3 - 5 - 5) = k by omega]
    · simp [h5, show ¬ (k - 5 < 7) by omega, BitVec.getLsbD_of_ge imm k (by omega)]

-- B-type field extraction lemmas
private theorem encB_opcode (f3 : BitVec 3) (rs1 rs2 : RvReg) (imm : BitVec 13) :
    (encB f3 rs1 rs2 imm).extractLsb' 0 7 = 0x63#7 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encB, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 7
  · simp [hk]
  · simp [hk, BitVec.getLsbD_of_ge (0x63#7 : BitVec 7) k (by omega)]

private theorem encB_funct3 (f3 : BitVec 3) (rs1 rs2 : RvReg) (imm : BitVec 13) :
    (encB f3 rs1 rs2 imm).extractLsb' 12 3 = f3 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encB, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 3
  · simp [hk, show ¬ (12 + k < 7) by omega, show ¬ (12 + k - 7 < 1) by omega,
      show ¬ (12 + k - 7 - 1 < 4) by omega, show 12 + k - 7 - 1 - 4 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge f3 k (by omega)]

private theorem encB_rs1 (f3 : BitVec 3) (rs1 rs2 : RvReg) (imm : BitVec 13) :
    (encB f3 rs1 rs2 imm).extractLsb' 15 5 = regToBv5 rs1 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encB, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 5
  · simp [hk, show ¬ (15 + k < 7) by omega, show ¬ (15 + k - 7 < 1) by omega,
      show ¬ (15 + k - 7 - 1 < 4) by omega, show ¬ (15 + k - 7 - 1 - 4 < 3) by omega,
      show 15 + k - 7 - 1 - 4 - 3 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge (regToBv5 rs1) k (by omega)]

private theorem encB_rs2 (f3 : BitVec 3) (rs1 rs2 : RvReg) (imm : BitVec 13) :
    (encB f3 rs1 rs2 imm).extractLsb' 20 5 = regToBv5 rs2 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encB, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 5
  · simp [hk, show ¬ (20 + k < 7) by omega, show ¬ (20 + k - 7 < 1) by omega,
      show ¬ (20 + k - 7 - 1 < 4) by omega, show ¬ (20 + k - 7 - 1 - 4 < 3) by omega,
      show ¬ (20 + k - 7 - 1 - 4 - 3 < 5) by omega,
      show 20 + k - 7 - 1 - 4 - 3 - 5 = k by omega]
  · simp [hk, BitVec.getLsbD_of_ge (regToBv5 rs2) k (by omega)]

private theorem encB_imm (f3 : BitVec 3) (rs1 rs2 : RvReg) (imm : BitVec 13)
    (h0 : imm.getLsbD 0 = false) :
    (encB f3 rs1 rs2 imm).extractLsb' 31 1 ++ (encB f3 rs1 rs2 imm).extractLsb' 7 1 ++
      (encB f3 rs1 rs2 imm).extractLsb' 25 6 ++ (encB f3 rs1 rs2 imm).extractLsb' 8 4 ++ 0#1 = imm := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encB, getLsbD_happend, BitVec.getLsbD_extractLsb']
  by_cases hk0 : k = 0
  · subst hk0; intro _; simp only [show (0 < 1) = true by decide, ↓reduceIte]; exact h0.symm
  · by_cases hk5 : k < 5
    · simp [show ¬ (k < 1) by omega, show k - 1 < 4 by omega,
        show ¬ (8 + (k - 1) < 7) by omega, show ¬ (8 + (k - 1) - 7 < 1) by omega,
        show 8 + (k - 1) - 7 - 1 < 4 by omega, show 1 + (8 + (k - 1) - 7 - 1) = k by omega]
    · by_cases hk11 : k < 11
      · simp [show ¬ (k < 1) by omega, show ¬ (k - 1 < 4) by omega, show k - 1 - 4 < 6 by omega,
          show ¬ (25 + (k - 1 - 4) < 7) by omega, show ¬ (25 + (k - 1 - 4) - 7 < 1) by omega,
          show ¬ (25 + (k - 1 - 4) - 7 - 1 < 4) by omega,
          show ¬ (25 + (k - 1 - 4) - 7 - 1 - 4 < 3) by omega,
          show ¬ (25 + (k - 1 - 4) - 7 - 1 - 4 - 3 < 5) by omega,
          show ¬ (25 + (k - 1 - 4) - 7 - 1 - 4 - 3 - 5 < 5) by omega,
          show 25 + (k - 1 - 4) - 7 - 1 - 4 - 3 - 5 - 5 < 6 by omega,
          show 5 + (25 + (k - 1 - 4) - 7 - 1 - 4 - 3 - 5 - 5) = k by omega]
      · by_cases hk12 : k = 11
        · subst hk12; simp
        · by_cases hk13 : k = 12
          · subst hk13; simp
          · simp [show ¬ (k < 1) by omega, show ¬ (k - 1 < 4) by omega,
              show ¬ (k - 1 - 4 < 6) by omega, show ¬ (k - 1 - 4 - 6 < 1) by omega,
              show ¬ (k - 1 - 4 - 6 - 1 < 1) by omega,
              BitVec.getLsbD_of_ge imm k (by omega)]

-- J-type field extraction lemmas
private theorem encJ_opcode (rd : RvReg) (imm : BitVec 21) :
    (encJ rd imm).extractLsb' 0 7 = 0x6f#7 := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encJ, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 7
  · simp [hk]
  · simp [hk, BitVec.getLsbD_of_ge (0x6f#7 : BitVec 7) k (by omega)]

private theorem encJ_rd (rd : RvReg) (imm : BitVec 21) :
    (encJ rd imm).extractLsb' 7 5 = regToBv5 rd := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encJ, BitVec.getLsbD_extractLsb', getLsbD_happend]
  by_cases hk : k < 5
  · simp [hk, show ¬ (7 + k < 7) by omega]
  · simp [hk, BitVec.getLsbD_of_ge (regToBv5 rd) k (by omega)]

private theorem encJ_imm (rd : RvReg) (imm : BitVec 21) (h0 : imm.getLsbD 0 = false) :
    (encJ rd imm).extractLsb' 31 1 ++ (encJ rd imm).extractLsb' 12 8 ++
      (encJ rd imm).extractLsb' 20 1 ++ (encJ rd imm).extractLsb' 21 10 ++ 0#1 = imm := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  simp only [encJ, getLsbD_happend, BitVec.getLsbD_extractLsb']
  by_cases hk0 : k = 0
  · subst hk0; intro _; simp only [show (0 < 1) = true by decide, ↓reduceIte]; exact h0.symm
  · by_cases hk11 : k < 11
    · simp [show ¬ (k < 1) by omega, show k - 1 < 10 by omega,
        show ¬ (21 + (k - 1) < 7) by omega, show ¬ (21 + (k - 1) - 7 < 5) by omega,
        show ¬ (21 + (k - 1) - 7 - 5 < 8) by omega,
        show ¬ (21 + (k - 1) - 7 - 5 - 8 < 1) by omega,
        show 21 + (k - 1) - 7 - 5 - 8 - 1 < 10 by omega,
        show 1 + (21 + (k - 1) - 7 - 5 - 8 - 1) = k by omega]
    · by_cases hk12 : k = 11
      · subst hk12; simp
      · by_cases hk20 : k < 20
        · simp [show ¬ (k < 1) by omega, show ¬ (k - 1 < 10) by omega,
            show ¬ (k - 1 - 10 < 1) by omega, show k - 1 - 10 - 1 < 8 by omega,
            show ¬ (12 + (k - 1 - 10 - 1) < 7) by omega,
            show ¬ (12 + (k - 1 - 10 - 1) - 7 < 5) by omega,
            show 12 + (k - 1 - 10 - 1) - 7 - 5 < 8 by omega,
            show 12 + (12 + (k - 1 - 10 - 1) - 7 - 5) = k by omega]
        · by_cases hk21 : k = 20
          · subst hk21; simp
          · simp [show ¬ (k < 1) by omega, show ¬ (k - 1 < 10) by omega,
              show ¬ (k - 1 - 10 < 1) by omega, show ¬ (k - 1 - 10 - 1 < 8) by omega,
              show ¬ (k - 1 - 10 - 1 - 8 < 1) by omega,
              BitVec.getLsbD_of_ge imm k (by omega)]

/-! ## 4. Universal Symbolic Roundtrip Theorems (All 34 Constructors) -/

private theorem rt_r (rd rs1 rs2 : RvReg) (f3 : BitVec 3) (f7 : BitVec 7) :
    (UInt32.ofBitVec (encR 0x33#7 rd f3 rs1 rs2 f7) == 0x00100073) = false :=
  bv32_ne_ebreak_of_opcode (by rw [encR_opcode]; decide)

private theorem rt_i (op : BitVec 7) (hop : op ≠ 0x73#7) (rd rs1 : RvReg) (f3 : BitVec 3) (imm : BitVec 12) :
    (UInt32.ofBitVec (encI op rd f3 rs1 imm) == 0x00100073) = false :=
  bv32_ne_ebreak_of_opcode (by rw [encI_opcode]; exact hop)

private theorem rt_shiftI (rd rs1 : RvReg) (f3 : BitVec 3) (sh : BitVec 6) :
    (UInt32.ofBitVec (encShiftI 0x13#7 rd f3 rs1 sh) == 0x00100073) = false :=
  bv32_ne_ebreak_of_opcode (by rw [encShiftI_opcode]; decide)

private theorem rt_u (op : BitVec 7) (hop : op ≠ 0x73#7) (rd : RvReg) (imm : BitVec 20) :
    (UInt32.ofBitVec (encU op rd imm) == 0x00100073) = false :=
  bv32_ne_ebreak_of_opcode (by rw [encU_opcode]; exact hop)

private theorem rt_s (f3 : BitVec 3) (rs1 rs2 : RvReg) (imm : BitVec 12) :
    (UInt32.ofBitVec (encS 0x23#7 f3 rs1 rs2 imm) == 0x00100073) = false :=
  bv32_ne_ebreak_of_opcode (by rw [encS_opcode]; decide)

private theorem rt_b (f3 : BitVec 3) (rs1 rs2 : RvReg) (imm : BitVec 13) :
    (UInt32.ofBitVec (encB f3 rs1 rs2 imm) == 0x00100073) = false :=
  bv32_ne_ebreak_of_opcode (by rw [encB_opcode]; decide)

private theorem rt_j (rd : RvReg) (imm : BitVec 21) :
    (UInt32.ofBitVec (encJ rd imm) == 0x00100073) = false :=
  bv32_ne_ebreak_of_opcode (by rw [encJ_opcode]; decide)

/-- Universal symbolic roundtrip theorem across ALL 34 `Rv64FullInstr` constructors:
    for every valid instruction `i` (all 32 registers, all immediates, all shifts, all aligned
    branch/jump offsets), `decodeRv64Full (encodeRv64Full i) = some i`. -/
theorem decodeRv64Full_encodeRv64Full (i : Rv64FullInstr) (hvalid : Rv64FullInstrValid i) :
    decodeRv64Full (encodeRv64Full i) = some i := by
  cases i with
  | add rd rs1 rs2 =>
      simp only [encodeRv64Full, decodeRv64Full, rt_r, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2,
        encR_funct7, bv5ToReg_regToBv5]
      rfl
  | sub rd rs1 rs2 =>
      simp only [encodeRv64Full, decodeRv64Full, rt_r, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2,
        encR_funct7, bv5ToReg_regToBv5]
      rfl
  | mul rd rs1 rs2 =>
      simp only [encodeRv64Full, decodeRv64Full, rt_r, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2,
        encR_funct7, bv5ToReg_regToBv5]
      rfl
  | and rd rs1 rs2 =>
      simp only [encodeRv64Full, decodeRv64Full, rt_r, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2,
        encR_funct7, bv5ToReg_regToBv5]
      rfl
  | or rd rs1 rs2 =>
      simp only [encodeRv64Full, decodeRv64Full, rt_r, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2,
        encR_funct7, bv5ToReg_regToBv5]
      rfl
  | xor rd rs1 rs2 =>
      simp only [encodeRv64Full, decodeRv64Full, rt_r, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2,
        encR_funct7, bv5ToReg_regToBv5]
      rfl
  | sll rd rs1 rs2 =>
      simp only [encodeRv64Full, decodeRv64Full, rt_r, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2,
        encR_funct7, bv5ToReg_regToBv5]
      rfl
  | srl rd rs1 rs2 =>
      simp only [encodeRv64Full, decodeRv64Full, rt_r, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2,
        encR_funct7, bv5ToReg_regToBv5]
      rfl
  | slt rd rs1 rs2 =>
      simp only [encodeRv64Full, decodeRv64Full, rt_r, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2,
        encR_funct7, bv5ToReg_regToBv5]
      rfl
  | sltu rd rs1 rs2 =>
      simp only [encodeRv64Full, decodeRv64Full, rt_r, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2,
        encR_funct7, bv5ToReg_regToBv5]
      rfl
  | addi rd rs1 imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_i 0x13#7 (by decide), Bool.false_eq_true,
        ↓reduceIte, UInt32.toBitVec_ofBitVec, encI_opcode, encI_rd, encI_funct3, encI_rs1,
        encI_imm, bv5ToReg_regToBv5]
      rfl
  | xori rd rs1 imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_i 0x13#7 (by decide), Bool.false_eq_true,
        ↓reduceIte, UInt32.toBitVec_ofBitVec, encI_opcode, encI_rd, encI_funct3, encI_rs1,
        encI_imm, bv5ToReg_regToBv5]
      rfl
  | ori rd rs1 imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_i 0x13#7 (by decide), Bool.false_eq_true,
        ↓reduceIte, UInt32.toBitVec_ofBitVec, encI_opcode, encI_rd, encI_funct3, encI_rs1,
        encI_imm, bv5ToReg_regToBv5]
      rfl
  | andi rd rs1 imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_i 0x13#7 (by decide), Bool.false_eq_true,
        ↓reduceIte, UInt32.toBitVec_ofBitVec, encI_opcode, encI_rd, encI_funct3, encI_rs1,
        encI_imm, bv5ToReg_regToBv5]
      rfl
  | sltiu rd rs1 imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_i 0x13#7 (by decide), Bool.false_eq_true,
        ↓reduceIte, UInt32.toBitVec_ofBitVec, encI_opcode, encI_rd, encI_funct3, encI_rs1,
        encI_imm, bv5ToReg_regToBv5]
      rfl
  | slli rd rs1 shamt =>
      simp only [encodeRv64Full, decodeRv64Full, rt_shiftI, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encShiftI_opcode, encShiftI_rd, encShiftI_funct3, encShiftI_rs1,
        encShiftI_shamt, encShiftI_top6, bv5ToReg_regToBv5]
      rfl
  | srli rd rs1 shamt =>
      simp only [encodeRv64Full, decodeRv64Full, rt_shiftI, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encShiftI_opcode, encShiftI_rd, encShiftI_funct3, encShiftI_rs1,
        encShiftI_shamt, encShiftI_top6, bv5ToReg_regToBv5]
      rfl
  | lui rd imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_u 0x37#7 (by decide), Bool.false_eq_true,
        ↓reduceIte, UInt32.toBitVec_ofBitVec, encU_opcode, encU_rd, encU_imm, bv5ToReg_regToBv5]
      rfl
  | auipc rd imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_u 0x17#7 (by decide), Bool.false_eq_true,
        ↓reduceIte, UInt32.toBitVec_ofBitVec, encU_opcode, encU_rd, encU_imm, bv5ToReg_regToBv5]
      rfl
  | lbu rd rs1 imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_i 0x03#7 (by decide), Bool.false_eq_true,
        ↓reduceIte, UInt32.toBitVec_ofBitVec, encI_opcode, encI_rd, encI_funct3, encI_rs1,
        encI_imm, bv5ToReg_regToBv5]
      rfl
  | lhu rd rs1 imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_i 0x03#7 (by decide), Bool.false_eq_true,
        ↓reduceIte, UInt32.toBitVec_ofBitVec, encI_opcode, encI_rd, encI_funct3, encI_rs1,
        encI_imm, bv5ToReg_regToBv5]
      rfl
  | lwu rd rs1 imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_i 0x03#7 (by decide), Bool.false_eq_true,
        ↓reduceIte, UInt32.toBitVec_ofBitVec, encI_opcode, encI_rd, encI_funct3, encI_rs1,
        encI_imm, bv5ToReg_regToBv5]
      rfl
  | ld rd rs1 imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_i 0x03#7 (by decide), Bool.false_eq_true,
        ↓reduceIte, UInt32.toBitVec_ofBitVec, encI_opcode, encI_rd, encI_funct3, encI_rs1,
        encI_imm, bv5ToReg_regToBv5]
      rfl
  | sb rs1 rs2 imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_s, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encS_opcode, encS_funct3, encS_rs1, encS_rs2, encS_imm,
        bv5ToReg_regToBv5]
      rfl
  | sh rs1 rs2 imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_s, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encS_opcode, encS_funct3, encS_rs1, encS_rs2, encS_imm,
        bv5ToReg_regToBv5]
      rfl
  | sw rs1 rs2 imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_s, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encS_opcode, encS_funct3, encS_rs1, encS_rs2, encS_imm,
        bv5ToReg_regToBv5]
      rfl
  | sd rs1 rs2 imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_s, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encS_opcode, encS_funct3, encS_rs1, encS_rs2, encS_imm,
        bv5ToReg_regToBv5]
      rfl
  | beq rs1 rs2 imm =>
      simp only [Rv64FullInstrValid] at hvalid
      simp only [encodeRv64Full, decodeRv64Full, rt_b, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encB_opcode, encB_funct3, encB_rs1, encB_rs2,
        encB_imm _ _ _ _ hvalid, bv5ToReg_regToBv5]
      rfl
  | bne rs1 rs2 imm =>
      simp only [Rv64FullInstrValid] at hvalid
      simp only [encodeRv64Full, decodeRv64Full, rt_b, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encB_opcode, encB_funct3, encB_rs1, encB_rs2,
        encB_imm _ _ _ _ hvalid, bv5ToReg_regToBv5]
      rfl
  | bltu rs1 rs2 imm =>
      simp only [Rv64FullInstrValid] at hvalid
      simp only [encodeRv64Full, decodeRv64Full, rt_b, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encB_opcode, encB_funct3, encB_rs1, encB_rs2,
        encB_imm _ _ _ _ hvalid, bv5ToReg_regToBv5]
      rfl
  | bgeu rs1 rs2 imm =>
      simp only [Rv64FullInstrValid] at hvalid
      simp only [encodeRv64Full, decodeRv64Full, rt_b, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encB_opcode, encB_funct3, encB_rs1, encB_rs2,
        encB_imm _ _ _ _ hvalid, bv5ToReg_regToBv5]
      rfl
  | jal rd imm =>
      simp only [Rv64FullInstrValid] at hvalid
      simp only [encodeRv64Full, decodeRv64Full, rt_j, Bool.false_eq_true, ↓reduceIte,
        UInt32.toBitVec_ofBitVec, encJ_opcode, encJ_rd, encJ_imm _ _ hvalid, bv5ToReg_regToBv5]
      rfl
  | jalr rd rs1 imm =>
      simp only [encodeRv64Full, decodeRv64Full, rt_i 0x67#7 (by decide), Bool.false_eq_true,
        ↓reduceIte, UInt32.toBitVec_ofBitVec, encI_opcode, encI_rd, encI_funct3, encI_rs1,
        encI_imm, bv5ToReg_regToBv5]
      rfl
  | ebreak => rfl

/-- Universal symbolic roundtrip directly into canonical `Riscv64InOrderSem.decodeRv64im`
    across ALL 23 base `Riscv64InOrderSem.RvInstr` constructors. -/
theorem decodeRv64im_encode_base (i : RvInstr) (hvalid : BaseRvInstrValid i) :
    decodeRv64im (encodeRv64Full (embedBaseRvInstr i)) = some i := by
  cases i with
  | addi rd rs1 imm =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encI_opcode, encI_rd, encI_funct3, encI_rs1, encI_imm, bv5ToReg_regToBv5]; rfl
  | sltiu rd rs1 imm =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encI_opcode, encI_rd, encI_funct3, encI_rs1, encI_imm, bv5ToReg_regToBv5]; rfl
  | xori rd rs1 imm =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encI_opcode, encI_rd, encI_funct3, encI_rs1, encI_imm, bv5ToReg_regToBv5]; rfl
  | ori rd rs1 imm =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encI_opcode, encI_rd, encI_funct3, encI_rs1, encI_imm, bv5ToReg_regToBv5]; rfl
  | andi rd rs1 imm =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encI_opcode, encI_rd, encI_funct3, encI_rs1, encI_imm, bv5ToReg_regToBv5]; rfl
  | slli rd rs1 shamt =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encShiftI_opcode, encShiftI_rd, encShiftI_funct3, encShiftI_rs1, encShiftI_shamt,
        encShiftI_top6, bv5ToReg_regToBv5]; rfl
  | srli rd rs1 shamt =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encShiftI_opcode, encShiftI_rd, encShiftI_funct3, encShiftI_rs1, encShiftI_shamt,
        encShiftI_top6, bv5ToReg_regToBv5]; rfl
  | add rd rs1 rs2 =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2, encR_funct7,
        bv5ToReg_regToBv5]; rfl
  | sub rd rs1 rs2 =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2, encR_funct7,
        bv5ToReg_regToBv5]; rfl
  | xor rd rs1 rs2 =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2, encR_funct7,
        bv5ToReg_regToBv5]; rfl
  | srl rd rs1 rs2 =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2, encR_funct7,
        bv5ToReg_regToBv5]; rfl
  | or rd rs1 rs2 =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2, encR_funct7,
        bv5ToReg_regToBv5]; rfl
  | and rd rs1 rs2 =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2, encR_funct7,
        bv5ToReg_regToBv5]; rfl
  | mul rd rs1 rs2 =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encR_opcode, encR_rd, encR_funct3, encR_rs1, encR_rs2, encR_funct7,
        bv5ToReg_regToBv5]; rfl
  | lbu rd rs1 imm =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encI_opcode, encI_rd, encI_funct3, encI_rs1, encI_imm, bv5ToReg_regToBv5]; rfl
  | beq rs1 rs2 imm =>
      simp only [BaseRvInstrValid, embedBaseRvInstr, Rv64FullInstrValid] at hvalid
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encB_opcode, encB_funct3, encB_rs1, encB_rs2, encB_imm _ _ _ _ hvalid,
        bv5ToReg_regToBv5]; rfl
  | bne rs1 rs2 imm =>
      simp only [BaseRvInstrValid, embedBaseRvInstr, Rv64FullInstrValid] at hvalid
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encB_opcode, encB_funct3, encB_rs1, encB_rs2, encB_imm _ _ _ _ hvalid,
        bv5ToReg_regToBv5]; rfl
  | bltu rs1 rs2 imm =>
      simp only [BaseRvInstrValid, embedBaseRvInstr, Rv64FullInstrValid] at hvalid
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encB_opcode, encB_funct3, encB_rs1, encB_rs2, encB_imm _ _ _ _ hvalid,
        bv5ToReg_regToBv5]; rfl
  | bgeu rs1 rs2 imm =>
      simp only [BaseRvInstrValid, embedBaseRvInstr, Rv64FullInstrValid] at hvalid
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encB_opcode, encB_funct3, encB_rs1, encB_rs2, encB_imm _ _ _ _ hvalid,
        bv5ToReg_regToBv5]; rfl
  | jal rd imm =>
      simp only [BaseRvInstrValid, embedBaseRvInstr, Rv64FullInstrValid] at hvalid
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encJ_opcode, encJ_rd, encJ_imm _ _ hvalid, bv5ToReg_regToBv5]; rfl
  | jalr rd rs1 imm =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encI_opcode, encI_rd, encI_funct3, encI_rs1, encI_imm, bv5ToReg_regToBv5]; rfl
  | lui rd imm =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encU_opcode, encU_rd, encU_imm, bv5ToReg_regToBv5]; rfl
  | auipc rd imm =>
      simp only [embedBaseRvInstr, encodeRv64Full, decodeRv64im, UInt32.toBitVec_ofBitVec,
        encU_opcode, encU_rd, encU_imm, bv5ToReg_regToBv5]; rfl

private theorem nat_testBit_mod256_of_ge (x j : Nat) (h : ¬ j < 8) :
    (x % 256).testBit j = false := by
  have h1 : (x % 2 ^ 8).testBit j = (decide (j < 8) && x.testBit j) :=
    Nat.testBit_mod_two_pow x 8 j
  rw [show (256 : Nat) = 2 ^ 8 by rfl, h1]
  simp [h]

private theorem nat_testBit_byte_slice (x k j : Nat) (hlo : k ≤ j) (hhi : j - k < 8) :
    ((x / 2 ^ k) % 256).testBit (j - k) = x.testBit j := by
  rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hhi, show j - k + k = j by omega]

/-- Universal 4-byte little-endian framing roundtrip for ALL `2^32` machine words. -/
theorem fetchWord32Le_word32ToLeBytes (w : UInt32) :
    fetchWord32Le (word32ToLeBytes w) 0 = some w := by
  simp only [fetchWord32Le, word32ToLeBytes]
  change some (UInt32.ofNat
    ((UInt8.ofNat (w.toNat &&& 0xff)).toNat |||
     ((UInt8.ofNat ((w.toNat >>> 8) &&& 0xff)).toNat <<< 8) |||
     ((UInt8.ofNat ((w.toNat >>> 16) &&& 0xff)).toNat <<< 16) |||
     ((UInt8.ofNat ((w.toNat >>> 24) &&& 0xff)).toNat <<< 24))) = some w
  congr 1
  apply UInt32.eq_of_toBitVec_eq
  have hlt : w.toNat < 2 ^ 32 := w.toBitVec.isLt
  have hbyte0 : (UInt8.ofNat (w.toNat &&& 0xff)).toNat = w.toNat % 256 := by
    have : w.toNat &&& 0xff = w.toNat % 256 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod w.toNat 8
    rw [this, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hbyte1 : (UInt8.ofNat ((w.toNat >>> 8) &&& 0xff)).toNat = (w.toNat / 2 ^ 8) % 256 := by
    have h1 : (w.toNat >>> 8) &&& 0xff = (w.toNat >>> 8) % 256 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod (w.toNat >>> 8) 8
    rw [h1, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat',
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hbyte2 : (UInt8.ofNat ((w.toNat >>> 16) &&& 0xff)).toNat = (w.toNat / 2 ^ 16) % 256 := by
    have h1 : (w.toNat >>> 16) &&& 0xff = (w.toNat >>> 16) % 256 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod (w.toNat >>> 16) 8
    rw [h1, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat',
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hbyte3 : (UInt8.ofNat ((w.toNat >>> 24) &&& 0xff)).toNat = (w.toNat / 2 ^ 24) % 256 := by
    have h1 : (w.toNat >>> 24) &&& 0xff = (w.toNat >>> 24) % 256 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod (w.toNat >>> 24) 8
    rw [h1, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat',
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  rw [hbyte0, hbyte1, hbyte2, hbyte3]
  have hsum :
      (w.toNat % 256) |||
      (((w.toNat / 2 ^ 8) % 256) <<< 8) |||
      (((w.toNat / 2 ^ 16) % 256) <<< 16) |||
      (((w.toNat / 2 ^ 24) % 256) <<< 24) = w.toNat := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hj8 : j < 8
    · have h0 : (w.toNat % 256).testBit j = w.toNat.testBit j := by
        rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_mod_two_pow]; simp [hj8]
      simp [show ¬ (8 ≤ j) by omega, show ¬ (16 ≤ j) by omega, show ¬ (24 ≤ j) by omega, h0]
    · by_cases hj16 : j < 16
      · simp [show 8 ≤ j by omega, show ¬ (16 ≤ j) by omega, show ¬ (24 ≤ j) by omega,
          nat_testBit_mod256_of_ge w.toNat j hj8,
          nat_testBit_byte_slice w.toNat 8 j (by omega) (by omega)]
      · by_cases hj24 : j < 24
        · simp [show 8 ≤ j by omega, show 16 ≤ j by omega, show ¬ (24 ≤ j) by omega,
            nat_testBit_mod256_of_ge w.toNat j hj8,
            nat_testBit_mod256_of_ge (w.toNat / 2 ^ 8) (j - 8) (by omega),
            nat_testBit_byte_slice w.toNat 16 j (by omega) (by omega)]
        · by_cases hj32 : j < 32
          · simp [show 8 ≤ j by omega, show 16 ≤ j by omega, show 24 ≤ j by omega,
              nat_testBit_mod256_of_ge w.toNat j hj8,
              nat_testBit_mod256_of_ge (w.toNat / 2 ^ 8) (j - 8) (by omega),
              nat_testBit_mod256_of_ge (w.toNat / 2 ^ 16) (j - 16) (by omega),
              nat_testBit_byte_slice w.toNat 24 j (by omega) (by omega)]
          · have htbw : w.toNat.testBit j = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt
                (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [show 8 ≤ j by omega, show 16 ≤ j by omega, show 24 ≤ j by omega,
              nat_testBit_mod256_of_ge w.toNat j hj8,
              nat_testBit_mod256_of_ge (w.toNat / 2 ^ 8) (j - 8) (by omega),
              nat_testBit_mod256_of_ge (w.toNat / 2 ^ 16) (j - 16) (by omega),
              nat_testBit_mod256_of_ge (w.toNat / 2 ^ 24) (j - 24) (by omega), htbw]
  rw [hsum]
  simp

/-- End-to-end byte-stream fetch+decode roundtrip across all 34 `Rv64FullInstr` constructors. -/
theorem fetchDecodeRv64Full_encode_roundtrip (i : Rv64FullInstr) (hvalid : Rv64FullInstrValid i) :
    fetchDecodeRv64Full (word32ToLeBytes (encodeRv64Full i)) 0 = some i := by
  simp only [fetchDecodeRv64Full, fetchWord32Le_word32ToLeBytes,
    decodeRv64Full_encodeRv64Full i hvalid]

/-! ## 5. `llvm-mc 21.1.8 --triple=riscv64 -mattr=+m` Oracle Differential Spot Proofs (34/34) -/

private def reg (n : Nat) (h : n < 32 := by decide) : RvReg := ⟨n, h⟩

/-- All 10 R-type RV64IM constructors verified bit-for-bit against `llvm-mc 21.1.8` oracle words. -/
theorem rv64_llvm_mc_oracle_r_type :
    encodeRv64Full (.add  (reg 10) (reg 10) (reg 12)) = 0x00c50533 ∧
    encodeRv64Full (.sub  (reg 10) (reg 10) (reg 12)) = 0x40c50533 ∧
    encodeRv64Full (.mul  (reg 10) (reg 10) (reg 12)) = 0x02c50533 ∧
    encodeRv64Full (.and  (reg 10) (reg 10) (reg 12)) = 0x00c57533 ∧
    encodeRv64Full (.or   (reg 10) (reg 10) (reg 12)) = 0x00c56533 ∧
    encodeRv64Full (.xor  (reg 10) (reg 10) (reg 12)) = 0x00c54533 ∧
    encodeRv64Full (.sll  (reg 10) (reg 10) (reg 12)) = 0x00c51533 ∧
    encodeRv64Full (.srl  (reg 10) (reg 10) (reg 12)) = 0x00c55533 ∧
    encodeRv64Full (.slt  (reg 10) (reg 10) (reg 12)) = 0x00c52533 ∧
    encodeRv64Full (.sltu (reg 10) (reg 10) (reg 12)) = 0x00c53533 := by
  decide

/-- All 9 I-type ALU / Shift / Upper-Imm constructors verified against `llvm-mc 21.1.8` oracle words. -/
theorem rv64_llvm_mc_oracle_i_u_type :
    encodeRv64Full (.addi  (reg 10) (reg 10) 42#12)     = 0x02a50513 ∧
    encodeRv64Full (.xori  (reg 10) (reg 10) 15#12)     = 0x00f54513 ∧
    encodeRv64Full (.ori   (reg 10) (reg 10) 5#12)      = 0x00556513 ∧
    encodeRv64Full (.andi  (reg 10) (reg 10) 255#12)    = 0x0ff57513 ∧
    encodeRv64Full (.sltiu (reg 10) (reg 10) 1#12)      = 0x00153513 ∧
    encodeRv64Full (.slli  (reg 10) (reg 10) 11#6)      = 0x00b51513 ∧
    encodeRv64Full (.srli  (reg 10) (reg 10) 8#6)       = 0x00855513 ∧
    encodeRv64Full (.lui   (reg 10) 0x12340#20)         = 0x12340537 ∧
    encodeRv64Full (.auipc (reg 10) 0x12340#20)         = 0x12340517 := by
  decide

/-- All 8 Load/Store constructors verified against `llvm-mc 21.1.8` oracle words. -/
theorem rv64_llvm_mc_oracle_load_store :
    encodeRv64Full (.lbu (reg 10) (reg 10) 0#12) = 0x00054503 ∧
    encodeRv64Full (.lhu (reg 10) (reg 10) 2#12) = 0x00255503 ∧
    encodeRv64Full (.lwu (reg 10) (reg 10) 4#12) = 0x00456503 ∧
    encodeRv64Full (.ld  (reg 10) (reg 10) 8#12) = 0x00853503 ∧
    encodeRv64Full (.sb  (reg 10) (reg 11) 0#12) = 0x00b50023 ∧
    encodeRv64Full (.sh  (reg 10) (reg 11) 2#12) = 0x00b51123 ∧
    encodeRv64Full (.sw  (reg 10) (reg 11) 4#12) = 0x00b52223 ∧
    encodeRv64Full (.sd  (reg 10) (reg 11) 8#12) = 0x00b53423 := by
  decide

/-- All 7 Branch/Jump/Trap constructors verified against `llvm-mc 21.1.8` oracle words. -/
theorem rv64_llvm_mc_oracle_ctrl_trap :
    encodeRv64Full (.beq  (reg 10) (reg 11) 8#13)   = 0x00b50463 ∧
    encodeRv64Full (.bne  (reg 10) (reg 11) 8#13)   = 0x00b51463 ∧
    encodeRv64Full (.bltu (reg 10) (reg 11) 8#13)   = 0x00b56463 ∧
    encodeRv64Full (.bgeu (reg 10) (reg 11) 8#13)   = 0x00b57463 ∧
    encodeRv64Full (.jal  (reg 0)  12#21)           = 0x00c0006f ∧
    encodeRv64Full (.jalr (reg 0)  (reg 1) 0#12)    = 0x00008067 ∧
    encodeRv64Full .ebreak                          = 0x00100073 := by
  decide

/-- Fail-closed negative controls: illegal/reserved/unsupported RV64 words decode to `none`. -/
theorem decodeRv64Full_negative_controls :
    decodeRv64Full 0x00000000 = none ∧  -- illegal all-zero word
    decodeRv64Full 0xffffffff = none ∧  -- illegal all-ones word
    decodeRv64Full 0x00000073 = none ∧  -- ecall forbidden in pure RV64IM subset
    decodeRv64Full 0xfe050533 = none ∧  -- invalid R-type funct7 = 0x7f
    decodeRv64Full 0x04151513 = none ∧  -- nonzero top6 bit in slli
    decodeRv64Full 0x40155513 = none ∧  -- srai (top6 = 0x10) outside unsigned srli
    decodeRv64Full 0x00057503 = none ∧  -- invalid load funct3 = 7
    decodeRv64Full 0x00b54023 = none ∧  -- invalid store funct3 = 4
    decodeRv64Full 0x00b52463 = none ∧  -- invalid branch funct3 = 2
    decodeRv64Full 0x00009067 = none    -- invalid jalr funct3 = 1
    := by
  decide

end Riscv64EncodingDiff
