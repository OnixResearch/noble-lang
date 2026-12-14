import X86_64RegAllocSem
import X86_64RegAllocLinkedSem
import X86_64RegAllocSuperoptSem

/-!
# Lean 4.35 ↔ Rust x86-64 Encoding Differential Driver (`X86_64EncodingDiff`)

Standalone executable differential driver invoking the canonical verified Lean 4.35
x86-64 encoders and independent raw-byte prefix decoders directly:
- `X86_64RegAllocSem.encodeInst` / `X86_64RegAllocSem.decodePrefix` (27 base `X86Inst` forms)
- `X86_64RegAllocLinkedSem.encodeLinkedInst` / `X86_64RegAllocLinkedSem.decodeLinkedPrefix` (10 `LinkedX86Inst` extensions)
- `X86_64RegAllocSuperoptSem.encodeSuperoptInst` / `X86_64RegAllocSuperoptSem.decodeSuperoptPrefix`
  (`shiftOne`, `loadMemDisp`, `storeMemDisp`)

Protocol (one query per stdin line):
  `<id> <opcode_tag> [args...]`
Output (one result per stdout line):
  `<id> <lowercase_hex_bytes> <decoder_roundtrip_0_or_1>`
-/

namespace X86_64EncodingDiff

open X86_64RegAllocSem (Gpr AluOp ShiftOp CondCode X86Inst encodeInst decodePrefix)
open X86_64RegAllocLinkedSem (SubWidth LinkedX86Inst encodeLinkedInst decodeLinkedPrefix)
open X86_64RegAllocSuperoptSem (MemWidth DispKind SuperoptInst encodeSuperoptInst decodeSuperoptPrefix)

private def hexDigit (n : Nat) : Char :=
  match n &&& 0x0f with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _  => 'f'

private def bytesToHex (bs : List UInt8) : String :=
  String.ofList <| bs.foldr (fun b acc =>
    hexDigit (b.toNat >>> 4) :: hexDigit (b.toNat &&& 0x0f) :: acc) []

private def parseNat? (s : String) : Option Nat :=
  s.toNat?

private def parseGpr? (s : String) : Option Gpr := do
  let n ← parseNat? s
  if n < 16 then Gpr.ofEnc? (UInt8.ofNat n) else none

private def parseU8? (s : String) : Option UInt8 := do
  let n ← parseNat? s
  if n < 256 then some (UInt8.ofNat n) else none

private def parseBv8? (s : String) : Option (BitVec 8) := do
  let u ← parseU8? s
  some u.toBitVec

private def parseBv32? (s : String) : Option (BitVec 32) := do
  let n ← parseNat? s
  if n < 2 ^ 32 then some (BitVec.ofNat 32 n) else none

private def parseBv64? (s : String) : Option (BitVec 64) := do
  let n ← parseNat? s
  if n < 2 ^ 64 then some (BitVec.ofNat 64 n) else none

private def parseAlu? : String → Option AluOp
  | "add"  => some .add
  | "sub"  => some .sub
  | "band" => some .band
  | "bor"  => some .bor
  | "bxor" => some .bxor
  | _      => none

private def parseShift? : String → Option ShiftOp
  | "shl" => some .shl
  | "shr" => some .shr
  | _     => none

private def parseCc? : String → Option CondCode
  | "eq"  => some .eq
  | "ne"  => some .ne
  | "ult" => some .ult
  | "uge" => some .uge
  | "ule" => some .ule
  | "ugt" => some .ugt
  | "slt" => some .slt
  | "sge" => some .sge
  | "sle" => some .sle
  | "sgt" => some .sgt
  | _     => none

private def parseSubWidth? : String → Option SubWidth
  | "u8"  => some .u8
  | "u16" => some .u16
  | "u32" => some .u32
  | _     => none

private def parseMemWidth? : String → Option MemWidth
  | "u8"  => some .u8
  | "u16" => some .u16
  | "u32" => some .u32
  | "u64" => some .u64
  | _     => none

private def parseDisp? : List String → Option DispKind
  | ["zero"]       => some .zero
  | ["disp8", d]   => do some (.disp8 (← parseBv8? d))
  | ["disp32", d]  => do some (.disp32 (← parseBv32? d))
  | _              => none

private def evalBase (inst : X86Inst) : List UInt8 × Bool :=
  let bs := encodeInst inst
  let rt := match decodePrefix bs with
    | some (dec, len) => decide (dec = inst ∧ len = bs.length)
    | none => false
  (bs, rt)

private def evalLinked (inst : LinkedX86Inst) : List UInt8 × Bool :=
  let bs := encodeLinkedInst inst
  let rt := match decodeLinkedPrefix bs with
    | some (dec, len) => decide (dec = inst ∧ len = bs.length)
    | none => false
  (bs, rt)

private def evalSuperopt (inst : SuperoptInst) : List UInt8 × Bool :=
  let bs := encodeSuperoptInst inst
  let rt := match decodeSuperoptPrefix bs with
    | some (dec, len) => decide (dec = inst ∧ len = bs.length)
    | none => false
  (bs, rt)

private def evalQuery (tokens : List String) : Except String (String × List UInt8 × Bool) :=
  match tokens with
  | id :: tag :: args =>
    let run : Option (List UInt8 × Bool) := match tag, args with
      | "push_reg", [r] => do
        pure <| evalBase (.pushReg (← parseGpr? r))
      | "pop_reg", [r] => do
        pure <| evalBase (.popReg (← parseGpr? r))
      | "mov_rr", [dst, src] => do
        pure <| evalBase (.movRR (← parseGpr? dst) (← parseGpr? src))
      | "mov_imm64", [dst, imm] => do
        pure <| evalBase (.movImm64 (← parseGpr? dst) (← parseBv64? imm))
      | "mov_imm32z", [dst, imm] => do
        pure <| evalBase (.movImm32Z (← parseGpr? dst) (← parseBv32? imm))
      | "mov_imm32s", [dst, imm] => do
        pure <| evalBase (.movImm32S (← parseGpr? dst) (← parseBv32? imm))
      | "xor_self32", [dst] => do
        pure <| evalBase (.xorSelf32 (← parseGpr? dst))
      | "alu_rr", [op, dst, src] => do
        pure <| evalBase (.aluRR (← parseAlu? op) (← parseGpr? dst) (← parseGpr? src))
      | "alu_ri8", [op, dst, imm] => do
        pure <| evalBase (.aluRI8 (← parseAlu? op) (← parseGpr? dst) (← parseBv8? imm))
      | "alu_ri32", [op, dst, imm] => do
        pure <| evalBase (.aluRI32 (← parseAlu? op) (← parseGpr? dst) (← parseBv32? imm))
      | "imul_rr", [dst, src] => do
        pure <| evalBase (.imulRR (← parseGpr? dst) (← parseGpr? src))
      | "shift_cl", [op, dst] => do
        pure <| evalBase (.shiftCl (← parseShift? op) (← parseGpr? dst))
      | "shift_imm8", [op, dst, sh] => do
        pure <| evalBase (.shiftImm8 (← parseShift? op) (← parseGpr? dst) (← parseU8? sh))
      | "cmp_rr", [lhs, rhs] => do
        pure <| evalBase (.cmpRR (← parseGpr? lhs) (← parseGpr? rhs))
      | "cmp_ri8", [lhs, imm] => do
        pure <| evalBase (.cmpRI8 (← parseGpr? lhs) (← parseBv8? imm))
      | "cmp_ri32", [lhs, imm] => do
        pure <| evalBase (.cmpRI32 (← parseGpr? lhs) (← parseBv32? imm))
      | "test_self", [r] => do
        pure <| evalBase (.testSelf (← parseGpr? r))
      | "inc_reg", [r] => do
        pure <| evalBase (.incReg (← parseGpr? r))
      | "setcc_al", [cc] => do
        pure <| evalBase (.setccAl (← parseCc? cc))
      | "movzx_al", [dst] => do
        pure <| evalBase (.movzxAl (← parseGpr? dst))
      | "load_spill", [dst, d8] => do
        pure <| evalBase (.loadSpill (← parseGpr? dst) (← parseU8? d8))
      | "store_spill", [d8, src] => do
        pure <| evalBase (.storeSpill (← parseU8? d8) (← parseGpr? src))
      | "load_mem_idx", [dst, base, idx] => do
        pure <| evalBase (.loadMemIdx (← parseGpr? dst) (← parseGpr? base) (← parseGpr? idx))
      | "store_mem_idx", [base, idx, src] => do
        pure <| evalBase (.storeMemIdx (← parseGpr? base) (← parseGpr? idx) (← parseGpr? src))
      | "jcc_rel32", [cc, rel] => do
        pure <| evalBase (.jccRel32 (← parseCc? cc) (← parseBv32? rel))
      | "jmp_rel32", [rel] => do
        pure <| evalBase (.jmpRel32 (← parseBv32? rel))
      | "ret", [] =>
        some (evalBase .ret)
      | "call_rel32", [rel] => do
        pure <| evalLinked (.callRel32 (← parseBv32? rel))
      | "load_mem_sub", [w, dst, base, idx] => do
        pure <| evalLinked (.loadMemSub (← parseSubWidth? w) (← parseGpr? dst) (← parseGpr? base) (← parseGpr? idx))
      | "store_mem_sub", [w, base, idx, src] => do
        pure <| evalLinked (.storeMemSub (← parseSubWidth? w) (← parseGpr? base) (← parseGpr? idx) (← parseGpr? src))
      | "bswap16", [r] => do
        pure <| evalLinked (.bswap16Reg (← parseGpr? r))
      | "bswap32", [r] => do
        pure <| evalLinked (.bswap32Reg (← parseGpr? r))
      | "bswap64", [r] => do
        pure <| evalLinked (.bswap64Reg (← parseGpr? r))
      | "load_spill_neg128", [dst] => do
        pure <| evalLinked (.loadSpillNeg128 (← parseGpr? dst))
      | "store_spill_neg128", [src] => do
        pure <| evalLinked (.storeSpillNeg128 (← parseGpr? src))
      | "load_spill32", [dst, d32] => do
        pure <| evalLinked (.loadSpill32 (← parseGpr? dst) (← parseNat? d32))
      | "store_spill32", [d32, src] => do
        pure <| evalLinked (.storeSpill32 (← parseNat? d32) (← parseGpr? src))
      | "shift_one", [op, dst] => do
        pure <| evalSuperopt (.shiftOne (← parseShift? op) (← parseGpr? dst))
      | "load_mem_disp", w :: dst :: base :: dispArgs => do
        pure <| evalSuperopt (.loadMemDisp (← parseMemWidth? w) (← parseGpr? dst) (← parseGpr? base) (← parseDisp? dispArgs))
      | "store_mem_disp", w :: base :: src :: dispArgs => do
        pure <| evalSuperopt (.storeMemDisp (← parseMemWidth? w) (← parseGpr? base) (← parseDisp? dispArgs) (← parseGpr? src))
      | _, _ => none
    match run with
    | some (bs, rt) => .ok (id, bs, rt)
    | none => .error s!"malformed query: {String.intercalate " " tokens}"
  | _ => .error "expected '<id> <tag> [args...]'"

private def processLines (lines : List String) : IO UInt32 := do
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  for raw in lines do
    let line := raw.trimAscii.toString
    if line.isEmpty then
      continue
    let toks := (line.splitOn " ").filter (fun s => !s.isEmpty)
    match evalQuery toks with
    | .ok (id, bs, rt) =>
      let rtFlag := if rt then "1" else "0"
      stdout.putStrLn s!"{id} {bytesToHex bs} {rtFlag}"
    | .error msg =>
      stderr.putStrLn s!"ERROR: {msg}"
      return 1
  return 0

end X86_64EncodingDiff

def main (args : List String) : IO UInt32 := do
  if args.contains "--self-test" then
    let sample := [
      "0 push_reg 15",
      "1 shift_one shl 15",
      "2 shift_imm8 shl 15 1",
      "3 load_spill_neg128 0",
      "4 load_spill32 12 136",
      "5 load_mem_disp u8 8 12 disp8 128",
      "6 store_mem_disp u8 13 6 disp8 0",
      "7 ret"
    ]
    X86_64EncodingDiff.processLines sample
  else
    let stdin ← IO.getStdin
    let content ← stdin.readToEnd
    X86_64EncodingDiff.processLines (content.splitOn "\n")
