/-
  NobleLiteralFindAvx2ByteProof.lean
  ==================================
  First rung of the refinement proof for the 412-byte AVX2 literal-search template
  (`crates/noble-lower/src/literal_find_avx2.rs`, `LITERAL_FIND_AVX2_TEXT`, BLAKE3
  `9b4f325f81efc1088b9c385e41b51e9e9bdf28584bf36d511d89e9fed41f8886`), which
  `noble-lower emit-literal-find-avx2` emits for `kernels/search/literal_find.nssa`.

  Imports `X86_64Avx2Sem` strictly read-only (zero edits to pinned base semantics).

  ## What this module proves (Lean 4.35 kernel, axioms ⊆ propext / Classical.choice / Quot.sound)

  1. `literalFindAvx2_decodes`: the exact 412 bytes decode, start to end, into 107 instructions
     of `X86_64Avx2Sem.decodeAvx2Program`. Every instruction of the template is in the modelled
     set, so the refinement theorem can be stated over the existing semantics.
  2. `literalFindSpec`: the function the template must compute, written independently of both
     the `.nssa` source and the machine code: the offset of the first occurrence of the needle
     held in `ctx` within `io[0, len)`, with the three refusal codes.
  3. Witness theorems (`witness_*`): on concrete inputs chosen to reach every block of the
     template (argument refusals, the 32-byte vector loop, false candidates, the scalar tail),
     `X86_64Avx2Sem.execX86Avx2Abi` runs the bytes to a clean `ret` with
     `rax = literalFindSpec`, under `readable = [ctx[0, 72), io[0, len)]` and `writable = []`.
     The model refuses any access outside those ranges, so each witness also shows that run
     read nothing else and wrote nothing.
  4. Fail-closed controls: with one byte less of the haystack readable the model refuses the
     run (`neg_read_past_readable_refused`), and a 1-byte tamper of the "no match" result no
     longer computes the specification (`neg_tampered_not_found_differs`).

  ## What it does NOT prove

  The universally quantified refinement — for EVERY memory, needle and haystack satisfying the
  entry precondition the bytes return `literalFindSpec` within linear fuel — is not proved
  here. The witnesses are evaluations of the model, not a proof over all inputs. Until that
  theorem exists the template's correctness on arbitrary inputs rests on the guarded silicon
  differential tests in `literal_find_avx2.rs`.
-/
import X86_64Avx2Sem

namespace NobleLiteralFindAvx2ByteProof

open NobleMemSem X86_64MemSem X86_64Avx2Sem

/-! ## 1. The template bytes -/

/-- Exact bytes of `noble_lower::literal_find_avx2::LITERAL_FIND_AVX2_TEXT`. -/
def literalFindAvx2Bytes : List UInt8 := [
    72, 184, 212, 255, 255, 255, 255, 255, 255, 255, 72, 131, 250, 1, 15, 133,
    135, 1, 0, 0, 72, 184, 255, 255, 255, 255, 255, 255, 255, 255, 186, 0,
    0, 1, 0, 72, 57, 209, 15, 135, 111, 1, 0, 0, 15, 182, 87, 1,
    72, 133, 210, 15, 133, 98, 1, 0, 0, 15, 182, 87, 2, 72, 133, 210,
    15, 133, 85, 1, 0, 0, 15, 182, 87, 3, 72, 133, 210, 15, 133, 72,
    1, 0, 0, 15, 182, 87, 4, 72, 133, 210, 15, 133, 59, 1, 0, 0,
    15, 182, 87, 5, 72, 133, 210, 15, 133, 46, 1, 0, 0, 15, 182, 87,
    6, 72, 133, 210, 15, 133, 33, 1, 0, 0, 15, 182, 87, 7, 72, 133,
    210, 15, 133, 20, 1, 0, 0, 68, 15, 182, 7, 73, 255, 200, 73, 131,
    248, 63, 15, 135, 3, 1, 0, 0, 15, 182, 87, 8, 197, 249, 110, 194,
    196, 226, 125, 120, 192, 66, 15, 182, 84, 7, 8, 197, 249, 110, 202, 196,
    226, 125, 120, 201, 49, 192, 73, 137, 194, 77, 1, 194, 73, 131, 194, 32,
    73, 57, 202, 15, 135, 143, 0, 0, 0, 197, 254, 111, 20, 6, 197, 237,
    116, 208, 73, 137, 195, 77, 1, 195, 196, 161, 126, 111, 28, 30, 197, 229,
    116, 217, 197, 237, 219, 211, 197, 125, 215, 202, 77, 133, 201, 116, 96, 77,
    137, 202, 73, 255, 202, 77, 137, 203, 65, 247, 211, 69, 33, 211, 243, 69,
    15, 184, 219, 73, 137, 194, 77, 1, 218, 65, 187, 1, 0, 0, 0, 73,
    255, 194, 15, 182, 23, 72, 255, 202, 73, 57, 211, 115, 42, 66, 15, 182,
    20, 22, 70, 15, 182, 68, 31, 8, 76, 57, 194, 117, 8, 73, 255, 194,
    73, 255, 195, 235, 221, 68, 15, 182, 7, 73, 255, 200, 77, 137, 202, 73,
    255, 202, 69, 33, 209, 235, 163, 77, 41, 218, 76, 137, 208, 235, 73, 72,
    131, 192, 32, 233, 94, 255, 255, 255, 15, 182, 23, 72, 1, 194, 72, 57,
    202, 119, 43, 73, 137, 194, 69, 49, 219, 15, 182, 23, 73, 57, 211, 115,
    39, 66, 15, 182, 20, 22, 70, 15, 182, 68, 31, 8, 76, 57, 194, 117,
    8, 73, 255, 194, 73, 255, 195, 235, 224, 72, 255, 192, 235, 202, 72, 184,
    254, 255, 255, 255, 255, 255, 255, 255, 197, 248, 119, 195]

theorem literalFindAvx2Bytes_length : literalFindAvx2Bytes.length = 412 := by decide +kernel

/-- Every byte of the template belongs to an instruction `X86_64Avx2Sem` models: the decoder
consumes all 412 bytes and yields 107 instructions. -/
theorem literalFindAvx2_decodes :
    (decodeAvx2Program literalFindAvx2Bytes).map (·.length) = some 107 := by decide +kernel

/-! ## 2. Specification -/

/-- Needle byte `j` (the needle starts 8 bytes into `ctx`, after its u64 length). -/
def needleByte (mem : Mem) (ctx : BitVec 64) (j : Nat) : UInt8 :=
  mem (ctx + BitVec.ofNat 64 (8 + j))

/-- The `L`-byte needle occurs in the haystack at offset `p`. -/
def matchAt (mem : Mem) (ctx io : BitVec 64) (L p : Nat) : Bool :=
  (List.range L).all fun j => mem (io + BitVec.ofNat 64 (p + j)) == needleByte mem ctx j

/-- Lowest offset `p` with `p + L ≤ len` at which the needle occurs, if any. -/
def firstMatch (mem : Mem) (ctx io : BitVec 64) (L len : Nat) : Option Nat :=
  (List.range (len + 1 - L)).find? (matchAt mem ctx io L)

/-- What `noble_literal_find` returns in `rax` (StoreWorld 4-arg ABI: `ctx`, `io`, `op`, `len`):
`-44` unless `op = 1`; else `-1` unless `len ≤ 65536` (unsigned) and the u64 needle length at
`ctx[0, 8)` is in `1..=64`; else the first match offset, or `-2` when there is none. -/
def literalFindSpec (mem : Mem) (ctx io op len : BitVec 64) : BitVec 64 :=
  if op ≠ 1#64 then BitVec.ofInt 64 (-44)
  else
    let L := (readU64 mem ctx).toNat
    if 65536 < len.toNat ∨ L = 0 ∨ 64 < L then BitVec.ofInt 64 (-1)
    else
      match firstMatch mem ctx io L len.toNat with
      | some p => BitVec.ofNat 64 p
      | none => BitVec.ofInt 64 (-2)

/-! ## 3. Concrete model runs -/

def witnessCtx : BitVec 64 := 0x1000#64
def witnessIo : BitVec 64 := 0x200000#64

/-- Memory holding `ctxBytes` at `witnessCtx` and `hay` at `witnessIo`, zero elsewhere. -/
def witnessMem (ctxBytes hay : List UInt8) : Mem := fun a =>
  let n := a.toNat
  if 0x1000 ≤ n ∧ n < 0x1000 + ctxBytes.length then ctxBytes.getD (n - 0x1000) 0
  else if 0x200000 ≤ n ∧ n < 0x200000 + hay.length then hay.getD (n - 0x200000) 0
  else 0

/-- A 72-byte `ctx`: the needle length as a u64, the needle, zero padding. -/
def ctxOf (needle : List UInt8) : List UInt8 :=
  [UInt8.ofNat needle.length, 0, 0, 0, 0, 0, 0, 0] ++ needle ++ List.replicate (64 - needle.length) 0

/-- Entry state for the witnesses. Scratch and callee-saved registers hold distinct junk; the
caller grants `ctx[0, 72)` and `io[0, readableLen)` for reading. -/
def witnessInit (ctxBytes hay : List UInt8) (op len readableLen : Nat) : Avx2AbiInitState :=
  { base :=
      { rdi := witnessCtx, rsi := witnessIo, rdx := BitVec.ofNat 64 op, rcx := BitVec.ofNat 64 len,
        rax0 := 0xa0#64, r8_0 := 0xa8#64, r9_0 := 0xa9#64, r10_0 := 0xaa#64, r11_0 := 0xab#64,
        rbx0 := 0xb0#64, rbp0 := 0xb1#64, r12_0 := 0xb2#64, r13_0 := 0xb3#64, r14_0 := 0xb4#64,
        r15_0 := 0xb5#64, rsp0 := 0x7000#64, retAddr := 0x9999#64,
        zf0 := none, sf0 := none, of0 := none, cf0 := none,
        mem0 := witnessMem ctxBytes hay,
        readable := [(witnessCtx, 72#64), (witnessIo, BitVec.ofNat 64 readableLen)] } }

/-- `rax` after running `code` on the witness state with NO writable memory, or `none` if the
model refuses the run (undecodable byte, access outside the granted ranges, fuel exhausted). -/
def runCode (code : List UInt8) (ctxBytes hay : List UInt8) (op len readableLen : Nat) :
    Option (BitVec 64) :=
  (execX86Avx2Abi code [] 20000 (witnessInit ctxBytes hay op len readableLen)).map (·.rax)

/-- The template on a haystack whose every byte, and no more, is readable. -/
def runTemplate (ctxBytes hay : List UInt8) (op : Nat) : Option (BitVec 64) :=
  runCode literalFindAvx2Bytes ctxBytes hay op hay.length hay.length

def specOn (ctxBytes hay : List UInt8) (op len : Nat) : BitVec 64 :=
  literalFindSpec (witnessMem ctxBytes hay) witnessCtx witnessIo (BitVec.ofNat 64 op) (BitVec.ofNat 64 len)

/-- ASCII helpers for readable witnesses. -/
def a : UInt8 := 97
def b : UInt8 := 98
def c : UInt8 := 99
def q : UInt8 := 113
def z : UInt8 := 122

/-- `op ≠ 1` is refused with `-44` before anything is read. -/
theorem witness_bad_op :
    runTemplate (ctxOf [a, b]) [a, b, c] 2 = some (specOn (ctxOf [a, b]) [a, b, c] 2 3) ∧
    specOn (ctxOf [a, b]) [a, b, c] 2 3 = BitVec.ofInt 64 (-44) := by decide +kernel

/-- `len > 65536` is refused with `-1` (no haystack byte is readable in this run). -/
theorem witness_len_too_large :
    runCode literalFindAvx2Bytes (ctxOf [a]) [] 1 65537 0 = some (specOn (ctxOf [a]) [] 1 65537) ∧
    specOn (ctxOf [a]) [] 1 65537 = BitVec.ofInt 64 (-1) := by decide +kernel

/-- An empty needle (`L = 0`) is refused with `-1`. -/
theorem witness_needle_len_zero :
    runTemplate (ctxOf []) [a] 1 = some (specOn (ctxOf []) [a] 1 1) ∧
    specOn (ctxOf []) [a] 1 1 = BitVec.ofInt 64 (-1) := by decide +kernel

/-- `L = 65` is refused with `-1`. -/
theorem witness_needle_len_65 :
    runTemplate ([65, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 64 a) [a, a] 1 =
      some (specOn ([65, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 64 a) [a, a] 1 2) ∧
    specOn ([65, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 64 a) [a, a] 1 2 = BitVec.ofInt 64 (-1) := by
  decide +kernel

/-- A needle length with a nonzero high byte (`L = 2 + 2^56`) is refused with `-1`. -/
theorem witness_needle_len_high_byte :
    runTemplate ([2, 0, 0, 0, 0, 0, 0, 1] ++ List.replicate 64 a) [a, a] 1 =
      some (specOn ([2, 0, 0, 0, 0, 0, 0, 1] ++ List.replicate 64 a) [a, a] 1 2) ∧
    specOn ([2, 0, 0, 0, 0, 0, 0, 1] ++ List.replicate 64 a) [a, a] 1 2 = BitVec.ofInt 64 (-1) := by
  decide +kernel

/-- Scalar tail, hit: `"bc"` in `"aabc a"` is at offset 2. -/
theorem witness_tail_found :
    runTemplate (ctxOf [b, c]) [a, a, b, c, 32, a] 1 = some (specOn (ctxOf [b, c]) [a, a, b, c, 32, a] 1 6) ∧
    specOn (ctxOf [b, c]) [a, a, b, c, 32, a] 1 6 = 2#64 := by decide +kernel

/-- Scalar tail, miss: `-2`. -/
theorem witness_tail_none :
    runTemplate (ctxOf [b, c]) [a, a, b, a] 1 = some (specOn (ctxOf [b, c]) [a, a, b, a] 1 4) ∧
    specOn (ctxOf [b, c]) [a, a, b, a] 1 4 = BitVec.ofInt 64 (-2) := by decide +kernel

/-- A haystack shorter than the needle: `-2`. -/
theorem witness_haystack_shorter_than_needle :
    runTemplate (ctxOf [a, b, c]) [a, b] 1 = some (specOn (ctxOf [a, b, c]) [a, b] 1 2) ∧
    specOn (ctxOf [a, b, c]) [a, b] 1 2 = BitVec.ofInt 64 (-2) := by decide +kernel

/-- Vector loop, hit in the second 32-byte step: `"z"` at offset 40 of 72 bytes. -/
theorem witness_vector_found :
    runTemplate (ctxOf [z]) (List.replicate 40 a ++ [z] ++ List.replicate 31 a) 1 =
      some (specOn (ctxOf [z]) (List.replicate 40 a ++ [z] ++ List.replicate 31 a) 1 72) ∧
    specOn (ctxOf [z]) (List.replicate 40 a ++ [z] ++ List.replicate 31 a) 1 72 = 40#64 := by
  decide +kernel

/-- Vector loop with a false candidate: `"aqb"` matches the first and last bytes of `"azb"` but
not the middle; the real match follows in the same 32-byte step. -/
theorem witness_vector_false_candidate_then_found :
    runTemplate (ctxOf [a, z, b]) ([a, q, b, a, z, b] ++ List.replicate 40 c) 1 =
      some (specOn (ctxOf [a, z, b]) ([a, q, b, a, z, b] ++ List.replicate 40 c) 1 46) ∧
    specOn (ctxOf [a, z, b]) ([a, q, b, a, z, b] ++ List.replicate 40 c) 1 46 = 3#64 := by
  decide +kernel

/-- Vector loop then scalar tail, hit in the tail: `"az"` at offset 69 of 72 bytes. -/
theorem witness_vector_then_tail_found :
    runTemplate (ctxOf [a, z]) (List.replicate 70 a ++ [z, a]) 1 =
      some (specOn (ctxOf [a, z]) (List.replicate 70 a ++ [z, a]) 1 72) ∧
    specOn (ctxOf [a, z]) (List.replicate 70 a ++ [z, a]) 1 72 = 69#64 := by decide +kernel

/-- Vector loop then scalar tail, no match anywhere: `-2`. -/
theorem witness_vector_none :
    runTemplate (ctxOf [z, z]) (List.replicate 70 a) 1 =
      some (specOn (ctxOf [z, z]) (List.replicate 70 a) 1 70) ∧
    specOn (ctxOf [z, z]) (List.replicate 70 a) 1 70 = BitVec.ofInt 64 (-2) := by decide +kernel

/-- The longest needle (`L = 64`) equal to the whole haystack: offset 0. -/
theorem witness_needle_len_64 :
    runTemplate (ctxOf (List.replicate 63 a ++ [z])) (List.replicate 63 a ++ [z]) 1 =
      some (specOn (ctxOf (List.replicate 63 a ++ [z])) (List.replicate 63 a ++ [z]) 1 64) ∧
    specOn (ctxOf (List.replicate 63 a ++ [z])) (List.replicate 63 a ++ [z]) 1 64 = 0#64 := by
  decide +kernel

/-! ## 4. Fail-closed controls -/

/-- The model checks every load: with the last haystack byte not readable, the run that needs
it is refused. (Same input as `witness_tail_none`, one readable byte fewer.) -/
theorem neg_read_past_readable_refused :
    runCode literalFindAvx2Bytes (ctxOf [b, c]) [a, a, b, a] 1 4 3 = none := by decide +kernel

/-- The template with byte `0x190` changed from `0xfe` to `0xfd`: the low byte of the
"no match" result, so the tampered code answers `-3` where the specification says `-2`. -/
def tamperedNotFoundBytes : List UInt8 :=
  literalFindAvx2Bytes.set 0x190 0xfd

/-- The tampered bytes still decode and still run to a clean `ret`, yet no longer compute the
specification on the input of `witness_tail_none`: witnesses of this form do distinguish
wrong code. -/
theorem neg_tampered_not_found_differs :
    (decodeAvx2Program tamperedNotFoundBytes).isSome = true ∧
    runCode tamperedNotFoundBytes (ctxOf [b, c]) [a, a, b, a] 1 4 4 = some (BitVec.ofInt 64 (-3)) ∧
    specOn (ctxOf [b, c]) [a, a, b, a] 1 4 = BitVec.ofInt 64 (-2) := by decide +kernel

end NobleLiteralFindAvx2ByteProof
