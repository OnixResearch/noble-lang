import Aarch64PureSem

/-!
# Lean 4.35 ↔ Rust AArch64 Encoding Differential Driver (`Aarch64EncodingDiff`)

Standalone pure Lean 4.35 differential driver (`0 sorry`, `0 admit`, `0 native_decide`,
`0 bv_decide`, `0 axiom`, axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`)
verifying that every 32-bit machine word encoded by Rust `noble-lower::aarch64_typed::encode_word`
decodes via canonical `Aarch64PureSem.decodeA64` and `Aarch64PureSem.fetchDecodeA64` to the
exact expected `Aarch64PureSem.A64Instr` constructor and operands (all 25 `A64Instr`
constructors and all 15 `A64Cond` codes), plus fail-closed `none` negative controls.

Protocol (one query per stdin line):
  `<id> <word_u32_hex8> <tag> [args...]`
Output (one result per stdout line):
  `<id> <match_0_or_1> <le_bytes_hex>`
-/

namespace Aarch64EncodingDiff

open Aarch64PureSem (A64Reg5 A64Cond A64Instr decodeCond decodeA64 word32ToLeBytes fetchDecodeA64)

private def hexDigit (n : Nat) : Char :=
  match n &&& 0x0f with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _  => 'f'

private def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHexNat? (s : String) : Option Nat :=
  if s.isEmpty then none
  else
    s.toList.foldlM (fun acc c => do
      let d ← hexVal? c
      pure ((acc <<< 4) ||| d)) 0

private def parseHexU32? (s : String) : Option UInt32 := do
  if s.length != 8 then none
  let n ← parseHexNat? s
  if n < 2 ^ 32 then some (UInt32.ofNat n) else none

private def parseHexBv64? (s : String) : Option (BitVec 64) := do
  if s.length != 16 then none
  let n ← parseHexNat? s
  if n < 2 ^ 64 then some (BitVec.ofNat 64 n) else none

private def bytesToHex (bs : List UInt8) : String :=
  String.ofList <| bs.foldr (fun b acc =>
    hexDigit (b.toNat >>> 4) :: hexDigit (b.toNat &&& 0x0f) :: acc) []

private def parseReg5? (s : String) : Option A64Reg5 := do
  let n ← s.toNat?
  if h : n < 32 then some ⟨n, h⟩ else none

private def parseBv12? (s : String) : Option (BitVec 12) := do
  let n ← s.toNat?
  if n < 2 ^ 12 then some (BitVec.ofNat 12 n) else none

private def parseBv16? (s : String) : Option (BitVec 16) := do
  let n ← s.toNat?
  if n < 2 ^ 16 then some (BitVec.ofNat 16 n) else none

private def parseBv19? (s : String) : Option (BitVec 19) := do
  let n ← s.toNat?
  if n < 2 ^ 19 then some (BitVec.ofNat 19 n) else none

private def parseCond? : String → Option A64Cond
  | "eq" => some .eq
  | "ne" => some .ne
  | "hs" => some .hs
  | "lo" => some .lo
  | "mi" => some .mi
  | "pl" => some .pl
  | "vs" => some .vs
  | "vc" => some .vc
  | "hi" => some .hi
  | "ls" => some .ls
  | "ge" => some .ge
  | "lt" => some .lt
  | "gt" => some .gt
  | "le" => some .le
  | "al" => some .al
  | _    => none

private def parseExpectedInstr? (tag : String) (args : List String) : Option (Option A64Instr) :=
  match tag, args with
  | "none", [] => some none
  | "add_reg", [rd, rn, rm] => do
      pure <| some (.addReg (← parseReg5? rd) (← parseReg5? rn) (← parseReg5? rm))
  | "sub_reg", [rd, rn, rm] => do
      pure <| some (.subReg (← parseReg5? rd) (← parseReg5? rn) (← parseReg5? rm))
  | "subs_reg", [rd, rn, rm] => do
      pure <| some (.subsReg (← parseReg5? rd) (← parseReg5? rn) (← parseReg5? rm))
  | "add_imm", [rd, rn, imm12] => do
      pure <| some (.addImm (← parseReg5? rd) (← parseReg5? rn) (← parseBv12? imm12))
  | "sub_imm", [rd, rn, imm12] => do
      pure <| some (.subImm (← parseReg5? rd) (← parseReg5? rn) (← parseBv12? imm12))
  | "subs_imm", [rd, rn, imm12] => do
      pure <| some (.subsImm (← parseReg5? rd) (← parseReg5? rn) (← parseBv12? imm12))
  | "and_reg", [rd, rn, rm] => do
      pure <| some (.andReg (← parseReg5? rd) (← parseReg5? rn) (← parseReg5? rm))
  | "orr_reg", [rd, rn, rm] => do
      pure <| some (.orrReg (← parseReg5? rd) (← parseReg5? rn) (← parseReg5? rm))
  | "eor_reg", [rd, rn, rm] => do
      pure <| some (.eorReg (← parseReg5? rd) (← parseReg5? rn) (← parseReg5? rm))
  | "and_imm", [rd, rn, immHex] => do
      pure <| some (.andImm (← parseReg5? rd) (← parseReg5? rn) (← parseHexBv64? immHex))
  | "orr_imm", [rd, rn, immHex] => do
      pure <| some (.orrImm (← parseReg5? rd) (← parseReg5? rn) (← parseHexBv64? immHex))
  | "eor_imm", [rd, rn, immHex] => do
      pure <| some (.eorImm (← parseReg5? rd) (← parseReg5? rn) (← parseHexBv64? immHex))
  | "lsl_reg", [rd, rn, rm] => do
      pure <| some (.lslReg (← parseReg5? rd) (← parseReg5? rn) (← parseReg5? rm))
  | "lsr_reg", [rd, rn, rm] => do
      pure <| some (.lsrReg (← parseReg5? rd) (← parseReg5? rn) (← parseReg5? rm))
  | "lsl_imm", [rd, rn, sh] => do
      let shamt ← sh.toNat?
      if shamt > 0 && shamt < 64 then
        pure <| some (.lslImm (← parseReg5? rd) (← parseReg5? rn) shamt)
      else none
  | "lsr_imm", [rd, rn, sh] => do
      let shamt ← sh.toNat?
      if shamt < 64 then
        pure <| some (.lsrImm (← parseReg5? rd) (← parseReg5? rn) shamt)
      else none
  | "movz", [rd, imm16, hw] => do
      let hwNat ← hw.toNat?
      if hwNat < 4 then
        pure <| some (.movz (← parseReg5? rd) (← parseBv16? imm16) hwNat)
      else none
  | "movn", [rd, imm16, hw] => do
      let hwNat ← hw.toNat?
      if hwNat < 4 then
        pure <| some (.movn (← parseReg5? rd) (← parseBv16? imm16) hwNat)
      else none
  | "csinc", [rd, rn, rm, cond] => do
      pure <| some (.csinc (← parseReg5? rd) (← parseReg5? rn) (← parseReg5? rm) (← parseCond? cond))
  | "b_cond", [cond, imm19] => do
      pure <| some (.bCond (← parseCond? cond) (← parseBv19? imm19))
  | "cbz", [rt, imm19] => do
      pure <| some (.cbz (← parseReg5? rt) (← parseBv19? imm19))
  | "cbnz", [rt, imm19] => do
      pure <| some (.cbnz (← parseReg5? rt) (← parseBv19? imm19))
  | "ldr_u64", [rt, rn, uimm12] => do
      pure <| some (.ldrU64 (← parseReg5? rt) (← parseReg5? rn) (← parseBv12? uimm12))
  | "str_u64", [rt, rn, uimm12] => do
      pure <| some (.strU64 (← parseReg5? rt) (← parseReg5? rn) (← parseBv12? uimm12))
  | "ret", [rn] => do
      pure <| some (.ret (← parseReg5? rn))
  | _, _ => none

/-- Check that `decodeA64 w` AND `fetchDecodeA64 (word32ToLeBytes w) 0` both equal `expected`. -/
def checkWordMatches (w : UInt32) (expected : Option A64Instr) : Bool :=
  let direct := decide (decodeA64 w = expected)
  let viaBytes := decide (fetchDecodeA64 (word32ToLeBytes w) 0 = expected)
  direct && viaBytes

private def evalQuery (tokens : List String) : Except String (String × Bool × List UInt8) :=
  match tokens with
  | id :: wordHex :: tag :: args =>
    match parseHexU32? wordHex, parseExpectedInstr? tag args with
    | some w, some expected =>
      let ok := checkWordMatches w expected
      .ok (id, ok, word32ToLeBytes w)
    | _, _ =>
      .error s!"malformed query: {String.intercalate " " tokens}"
  | _ => .error "expected '<id> <word_hex8> <tag> [args...]'"

private def processLines (lines : List String) : IO UInt32 := do
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  for raw in lines do
    let line := raw.trimAscii.toString
    if line.isEmpty then
      continue
    let toks := (line.splitOn " ").filter (fun s => !s.isEmpty)
    match evalQuery toks with
    | .ok (id, ok, bs) =>
      let flag := if ok then "1" else "0"
      stdout.putStrLn s!"{id} {flag} {bytesToHex bs}"
    | .error msg =>
      stderr.putStrLn s!"ERROR: {msg}"
      return 1
  return 0

/-! ## Pure Kernel-Checked Spot Proofs Covering All 25 `A64Instr` & 15 `A64Cond` Forms -/

private def r5 (n : Nat) (h : n < 32 := by decide) : A64Reg5 := ⟨n, h⟩

theorem decodeCond_all_15_and_reject_nv :
    decodeCond 0x0#4 = some .eq ∧
    decodeCond 0x1#4 = some .ne ∧
    decodeCond 0x2#4 = some .hs ∧
    decodeCond 0x3#4 = some .lo ∧
    decodeCond 0x4#4 = some .mi ∧
    decodeCond 0x5#4 = some .pl ∧
    decodeCond 0x6#4 = some .vs ∧
    decodeCond 0x7#4 = some .vc ∧
    decodeCond 0x8#4 = some .hi ∧
    decodeCond 0x9#4 = some .ls ∧
    decodeCond 0xa#4 = some .ge ∧
    decodeCond 0xb#4 = some .lt ∧
    decodeCond 0xc#4 = some .gt ∧
    decodeCond 0xd#4 = some .le ∧
    decodeCond 0xe#4 = some .al ∧
    decodeCond 0xf#4 = none := by
  decide

theorem decodeA64_all_25_constructors_spot_check :
    decodeA64 0x8b020020 = some (.addReg (r5 0) (r5 1) (r5 2)) ∧
    decodeA64 0xcb020020 = some (.subReg (r5 0) (r5 1) (r5 2)) ∧
    decodeA64 0xeb02003f = some (.subsReg (r5 31) (r5 1) (r5 2)) ∧
    decodeA64 0x9100a820 = some (.addImm (r5 0) (r5 1) 42#12) ∧
    decodeA64 0xd10043ff = some (.subImm (r5 31) (r5 31) 16#12) ∧
    decodeA64 0xf100283f = some (.subsImm (r5 31) (r5 1) 10#12) ∧
    decodeA64 0x8a020020 = some (.andReg (r5 0) (r5 1) (r5 2)) ∧
    decodeA64 0xaa020020 = some (.orrReg (r5 0) (r5 1) (r5 2)) ∧
    decodeA64 0xca020020 = some (.eorReg (r5 0) (r5 1) (r5 2)) ∧
    decodeA64 0x92401020 = some (.andImm (r5 0) (r5 1) 0x1f#64) ∧
    decodeA64 0xb2401020 = some (.orrImm (r5 0) (r5 1) 0x1f#64) ∧
    decodeA64 0xd2401020 = some (.eorImm (r5 0) (r5 1) 0x1f#64) ∧
    decodeA64 0x9ac22020 = some (.lslReg (r5 0) (r5 1) (r5 2)) ∧
    decodeA64 0x9ac22420 = some (.lsrReg (r5 0) (r5 1) (r5 2)) ∧
    decodeA64 0xd37df020 = some (.lslImm (r5 0) (r5 1) 3) ∧
    decodeA64 0xd344fc20 = some (.lsrImm (r5 0) (r5 1) 4) ∧
    decodeA64 0xd2a24680 = some (.movz (r5 0) 0x1234#16 1) ∧
    decodeA64 0x928003a0 = some (.movn (r5 0) 29#16 0) ∧
    decodeA64 0x9a9f17e9 = some (.csinc (r5 9) (r5 31) (r5 31) .ne) ∧
    decodeA64 0x54000040 = some (.bCond .eq 2#19) ∧
    decodeA64 0xb4000049 = some (.cbz (r5 9) 2#19) ∧
    decodeA64 0xb5ffffe9 = some (.cbnz (r5 9) 0x7ffff#19) ∧
    decodeA64 0xf9400820 = some (.ldrU64 (r5 0) (r5 1) 2#12) ∧
    decodeA64 0xf9000820 = some (.strU64 (r5 0) (r5 1) 2#12) ∧
    decodeA64 0xd65f03c0 = some (.ret (r5 30)) := by
  decide

theorem decodeA64_negative_controls :
    decodeA64 0x00000000 = none ∧
    decodeA64 0xffffffff = none ∧
    decodeA64 0x5400000f = none ∧
    decodeA64 0xd65f03c1 = none := by
  decide

end Aarch64EncodingDiff

def main (args : List String) : IO UInt32 := do
  if args.contains "--self-test" then
    let sample := [
      "0 8b020020 add_reg 0 1 2",
      "1 92401020 and_imm 0 1 000000000000001f",
      "2 d37df020 lsl_imm 0 1 3",
      "3 d344fc20 lsr_imm 0 1 4",
      "4 9a9f17e9 csinc 9 31 31 ne",
      "5 54000040 b_cond eq 2",
      "6 f9400820 ldr_u64 0 1 2",
      "7 d65f03c0 ret 30",
      "8 5400000f none"
    ]
    Aarch64EncodingDiff.processLines sample
  else
    let stdin ← IO.getStdin
    let content ← stdin.readToEnd
    Aarch64EncodingDiff.processLines (content.splitOn "\n")
