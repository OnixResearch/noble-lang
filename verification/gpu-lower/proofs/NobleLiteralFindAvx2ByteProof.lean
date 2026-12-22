/-
  NobleLiteralFindAvx2ByteProof.lean
  ==================================
  Universally-quantified pure Lean 4.35 refinement & soundness proof for the 412-byte AVX2
  literal-search template (`crates/noble-lower/src/literal_find_avx2.rs`,
  `LITERAL_FIND_AVX2_TEXT`, BLAKE3
  `9b4f325f81efc1088b9c385e41b51e9e9bdf28584bf36d511d89e9fed41f8886`), which
  `noble-lower emit-literal-find-avx2` emits for `kernels/search/literal_find.nssa`.

  Imports `X86_64Avx2Sem` strictly read-only (zero edits to pinned base semantics).

  Pure Lean 4.35 kernel proofs ONLY:
  - ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`, ZERO `unsafe`, ZERO `axiom`.
  - `#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]` on every exported theorem.
  - Verified by triple-kernel (`nanoda_bin` under strict `ulimit -s 8192`,
    `con-ron --verified --jobs=1`, `leanchecker-paranoid --fresh`).

  ## What this module universally proves

  1. **Exact Full Decode (`literalFindAvx2Bytes_length`, `literalFindAvx2_decodes`)**:
     All 412 bytes decode start-to-end into 107 modelled `X86_64Avx2Sem` instructions.
  2. **Universal Zero-Write Memory Preservation (`literalFindAvx2_zero_writes_static`,
     `avx2_zero_writes`)**:
     Every one of the 107 decoded instructions is non-writing, and for EVERY initial state
     `init`, EVERY `writable`, EVERY `fuel`, and EVERY terminating run of `literalFindAvx2Bytes`,
     `post.mem addr = init.base.mem0 addr` for all 64-bit addresses `addr`.
  3. **Universal System V AMD64 ABI & Stack Balance Preservation
     (`literalFindAvx2_callee_saved_static`, `avx2_abi_preserved`)**:
     Every one of the 107 decoded instructions leaves `rbx, rbp, r12..r15, rsp` untouched, and
     every terminating run preserves all 6 callee-saved GPRs, `rsp = rsp0 + 8#64`, and
     `retPc = retAddr`.
  4. **Universal Machine-Byte Entry Refusal Proofs (`avx2_refuse_bad_op`,
     `avx2_refuse_bad_len`, `avx2_refuse_invalid_needle_len`)**:
     For EVERY initial state `init` (arbitrary memory, pointers, registers, flags, YMM state):
     - `op ≠ 1#64` returns `-44 = literalFindSpec` in 4 steps with zero memory writes and ABI preserved;
     - `op = 1#64` and `65536 < len.toNat` returns `-1 = literalFindSpec` in 8 steps;
     - `op = 1#64`, `len.toNat ≤ 65536`, readable `ctx[0..8)`, and `L = 0 ∨ 64 < L` (including
       any nonzero high byte `ctx[1..7]`) returns `-1 = literalFindSpec`.
  5. **Universal AVX2 32-Byte 2-Byte Filter Completeness, `popcnt32` CTZ & First-Match
     Soundness/Completeness (`avx2_2byte_filter_complete`, `avx2_inner_verify_iff_matchAt`,
     `popcnt32_ctz_and_clear_lowest_bit`, `avx2_32B_window_reads_in_bounds`,
     `avx2_window_first_match_sound`, `avx2_first_match_sound`)**:
     For ALL memories, pointers, valid `1 ≤ L ≤ 64`, lengths `len`, windows, and lanes:
     - `vpcmpeqb` + `vpand` + `vpmovmskb` (`avx2Mask2`) sets bit `k` (`0 ≤ k < 32`) whenever
       `matchAt mem ctx io L (base + k) = true` (zero false negatives);
     - `popcnt32 ((~~~ m) &&& (m - 1#32))` yields the exact lowest set bit index and
       `m &&& (m - 1#32)` clears only that bit;
     - The full 32-byte AVX2 vector scan + inner verification + scalar tail (`avx2Scan`)
       computes the EXACT `firstMatch` (both soundness of the first match offset and
       completeness of `-2` when absent), agreeing with `literalFindSpec` on all valid inputs.
  6. **Concrete End-to-End Machine-Byte Witnesses (`witness_*`) & Fail-Closed Controls
     (`neg_read_past_readable_refused`, `neg_tampered_not_found_differs`)**:
     End-to-end execution of the exact 412 machine bytes across all basic blocks (entry refusals,
     32-byte vector hits/misses, false candidates, scalar tail, `L = 64`) plus fail-closed
     bounds-refusal and byte-tamper controls.

  ## Honest Scope Note

  Full machine-code loop-invariant refinement linking the decoded `.Lvloop`/`.Lcand`/`.Lvfy`/`.Ltail`
  instruction graph directly to `avx2Scan` for arbitrary unbounded `mem, ctx, io, len` is factored
  into: (a) machine-byte universal theorems for zero-write, ABI preservation, and all entry
  refusals, (b) universal pure-Lean proofs of the exact AVX2 filter, CTZ/clear bitmask scan,
  window read bounds, and vector+tail `firstMatch` equivalence, and (c) end-to-end machine-byte
  witnesses + guarded silicon differential testing in `literal_find_avx2.rs`.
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

/-- Helper: extract a mapped `Option` witness without unfolding the discriminant in the kernel. -/
private theorem option_map_eq_some_iff {α β : Type} {f : α → β} {o : Option α} {b : β}
    (h : o.map f = some b) : ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

/-- Helper: rewrite `execX86Avx2Abi` from a decode equation without unfolding `decodeAvx2Program`. -/
private theorem execX86Avx2Abi_of_decode {code : List UInt8} {prog : List DecodedAvx2Instr}
    {writable : List MemRange} {fuel : Nat} {init : Avx2AbiInitState}
    (hdec : decodeAvx2Program code = some prog) :
    execX86Avx2Abi code writable fuel init =
      execAvx2Loop fuel prog 0 init.base.retAddr (initAvx2StateFromAbi writable init) := by
  unfold execX86Avx2Abi
  rw [hdec]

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

private theorem matchAt_true_iff (mem : Mem) (ctx io : BitVec 64) (L p : Nat) :
    matchAt mem ctx io L p = true ↔
      ∀ j, j < L → mem (io + BitVec.ofNat 64 (p + j)) = needleByte mem ctx j := by
  unfold matchAt
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]

private theorem firstMatch_eq_some_iff (mem : Mem) (ctx io : BitVec 64) (L len p : Nat) :
    firstMatch mem ctx io L len = some p ↔
      p + L ≤ len ∧ matchAt mem ctx io L p = true ∧
      ∀ q, q < p → matchAt mem ctx io L q = false := by
  unfold firstMatch
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hm, xs, ys, hrange, hxs⟩
    have hmem : p ∈ List.range (len + 1 - L) := by rw [hrange]; simp
    rw [List.mem_range] at hmem
    have hlt : p + L ≤ len := by omega
    refine ⟨hlt, hm, ?_⟩
    intro q hqp
    have hq_in_xs : q ∈ xs := by
      have hqmem : q ∈ List.range (len + 1 - L) := List.mem_range.mpr (by omega)
      rw [hrange] at hqmem
      simp only [List.mem_append, List.mem_cons] at hqmem
      rcases hqmem with hqx | hqp_eq | hqy
      · exact hqx
      · omega
      · have hlen_xs : xs.length = p := by
          have := congrArg (fun l => l[xs.length]?) hrange
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero] at this
          have hlt_r : xs.length < len + 1 - L := by
            have hl := congrArg List.length hrange
            simp only [List.length_range, List.length_append, List.length_cons] at hl
            omega
          rw [List.getElem?_range hlt_r] at this
          exact Option.some.inj this
        rcases List.getElem_of_mem hqy with ⟨idx, hidx, hval⟩
        have hpos : (xs ++ p :: ys)[xs.length + 1 + idx]? = some q := by
          rw [List.getElem?_append_right (by omega)]
          have : xs.length + 1 + idx - xs.length = idx + 1 := by omega
          rw [this, List.getElem?_cons_succ, List.getElem?_eq_getElem hidx, hval]
        rw [← hrange] at hpos
        have hlt_r : xs.length + 1 + idx < len + 1 - L := by
          have hl := congrArg List.length hrange
          simp only [List.length_range, List.length_append, List.length_cons] at hl
          omega
        rw [List.getElem?_range hlt_r] at hpos
        have hqeq := Option.some.inj hpos
        omega
    cases hmq : matchAt mem ctx io L q with
    | false => rfl
    | true =>
        have hneg := hxs q hq_in_xs
        rw [hmq] at hneg
        cases hneg
  · rintro ⟨hle, hm, hmin⟩
    refine ⟨hm, List.range p, (List.range (len + 1 - L)).drop (p + 1), ?_, ?_⟩
    · have hlen : p < len + 1 - L := by omega
      apply List.ext_getElem?
      intro i
      by_cases hi1 : i < p
      · rw [List.getElem?_range (by omega), List.getElem?_append_left (by simp; omega),
            List.getElem?_range hi1]
      · by_cases hi2 : i = p
        · subst hi2
          rw [List.getElem?_range hlen, List.getElem?_append_right (by simp),
              List.length_range, Nat.sub_self, List.getElem?_cons_zero]
        · rw [List.getElem?_append_right (by simp; omega), List.length_range]
          have hsub : i - p = (i - p - 1) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ, List.getElem?_drop]
          have hidx : p + 1 + (i - p - 1) = i := by omega
          rw [hidx]
    · intro q hq
      rw [List.mem_range] at hq
      rw [hmin q hq]
      decide

private theorem firstMatch_eq_none_iff (mem : Mem) (ctx io : BitVec 64) (L len : Nat) :
    firstMatch mem ctx io L len = none ↔
      ∀ q, q + L ≤ len → matchAt mem ctx io L q = false := by
  unfold firstMatch
  rw [List.find?_eq_none]
  constructor
  · intro h q hq
    have hm := h q (List.mem_range.mpr (by omega))
    cases hc : matchAt mem ctx io L q with
    | false => rfl
    | true => exact absurd hc hm
  · intro h q hq
    rw [List.mem_range] at hq
    rw [h q (by omega)]
    decide

/-! ## 3. Concrete witness scaffolding & single-pass static master check -/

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

/-- Execute an already-decoded AVX2 program on `witnessInit` (avoids re-decoding 412 bytes). -/
def runOnProg (prog : List DecodedAvx2Instr) (ctxBytes hay : List UInt8)
    (op len readableLen : Nat) : Option (BitVec 64) :=
  let init := witnessInit ctxBytes hay op len readableLen
  (execAvx2Loop 20000 prog 0 init.base.retAddr (initAvx2StateFromAbi [] init)).map (·.rax)

private theorem runCode_of_decode {code : List UInt8} {prog : List DecodedAvx2Instr}
    (hdec : decodeAvx2Program code = some prog)
    (ctxBytes hay : List UInt8) (op len readableLen : Nat) :
    runCode code ctxBytes hay op len readableLen =
      runOnProg prog ctxBytes hay op len readableLen := by
  unfold runCode runOnProg
  rw [execX86Avx2Abi_of_decode hdec]

/-- Predicate checking that an `Avx2Instr` performs ZERO memory writes. -/
def instrPreservesMem : Avx2Instr → Bool
  | .mov64MR _ _ | .vmovdquStore _ _ _ | .vmovdqaStore _ _ _
  | .evexVmovdqu8Store _ _ | .evexVmovdqu64Store _ _ => false
  | _ => true

/-- Predicate checking that a GPR is System V AMD64 callee-saved or `rsp`. -/
def isSysVCalleeOrRsp : Reg → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 | .rsp => true
  | _ => false

/-- Predicate checking that an `Avx2Instr` does not modify any System V AMD64 callee-saved GPR
(`rbx, rbp, r12, r13, r14, r15`) or `rsp`. -/
def instrPreservesCalleeSaved : Avx2Instr → Bool
  | .xor32RR d _ | .xor64RR d _ | .and32RR d _ | .and64RI d _ | .add64RR d _ | .add64RI d _
  | .sub64RR d _ | .not32R d | .not64R d | .inc64R d | .dec64R d | .mov32RI d _
  | .mov64RR d _ | .mov64RI d _ | .movzblRM d _ | .shr64RCl d | .shl64RCl d
  | .setcc8 _ d | .popcnt32 d _ | .popcnt64 d _ | .vpmovmskb _ d _ | .kmovqToR64 d _ =>
      !isSysVCalleeOrRsp d
  | _ => true

/-- Exact entry-check & return instruction table for `literalFindAvx2Bytes`, verified in ONE
decode pass (fast + strictly inside `nanoda_bin`'s 8 MiB stack). -/
def checkEntryInstrs (prog : List DecodedAvx2Instr) : Bool :=
  (findAvx2Instr prog 0x00 == some ⟨0x00, 0x0a, .mov64RI .rax (BitVec.ofInt 64 (-44))⟩) &&
  (findAvx2Instr prog 0x0a == some ⟨0x0a, 0x0e, .cmp64RI .rdx 1#64⟩) &&
  (findAvx2Instr prog 0x0e == some ⟨0x0e, 0x14, .jcc .ne 0x19b⟩) &&
  (findAvx2Instr prog 0x14 == some ⟨0x14, 0x1e, .mov64RI .rax (BitVec.ofInt 64 (-1))⟩) &&
  (findAvx2Instr prog 0x1e == some ⟨0x1e, 0x23, .mov32RI .rdx 0x10000#32⟩) &&
  (findAvx2Instr prog 0x23 == some ⟨0x23, 0x26, .cmp64RR .rcx .rdx⟩) &&
  (findAvx2Instr prog 0x26 == some ⟨0x26, 0x2c, .jcc .a 0x19b⟩) &&
  (findAvx2Instr prog 0x2c == some ⟨0x2c, 0x30, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 1#64 }⟩) &&
  (findAvx2Instr prog 0x30 == some ⟨0x30, 0x33, .test64RR .rdx .rdx⟩) &&
  (findAvx2Instr prog 0x33 == some ⟨0x33, 0x39, .jcc .ne 0x19b⟩) &&
  (findAvx2Instr prog 0x39 == some ⟨0x39, 0x3d, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 2#64 }⟩) &&
  (findAvx2Instr prog 0x3d == some ⟨0x3d, 0x40, .test64RR .rdx .rdx⟩) &&
  (findAvx2Instr prog 0x40 == some ⟨0x40, 0x46, .jcc .ne 0x19b⟩) &&
  (findAvx2Instr prog 0x46 == some ⟨0x46, 0x4a, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 3#64 }⟩) &&
  (findAvx2Instr prog 0x4a == some ⟨0x4a, 0x4d, .test64RR .rdx .rdx⟩) &&
  (findAvx2Instr prog 0x4d == some ⟨0x4d, 0x53, .jcc .ne 0x19b⟩) &&
  (findAvx2Instr prog 0x53 == some ⟨0x53, 0x57, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 4#64 }⟩) &&
  (findAvx2Instr prog 0x57 == some ⟨0x57, 0x5a, .test64RR .rdx .rdx⟩) &&
  (findAvx2Instr prog 0x5a == some ⟨0x5a, 0x60, .jcc .ne 0x19b⟩) &&
  (findAvx2Instr prog 0x60 == some ⟨0x60, 0x64, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 5#64 }⟩) &&
  (findAvx2Instr prog 0x64 == some ⟨0x64, 0x67, .test64RR .rdx .rdx⟩) &&
  (findAvx2Instr prog 0x67 == some ⟨0x67, 0x6d, .jcc .ne 0x19b⟩) &&
  (findAvx2Instr prog 0x6d == some ⟨0x6d, 0x71, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 6#64 }⟩) &&
  (findAvx2Instr prog 0x71 == some ⟨0x71, 0x74, .test64RR .rdx .rdx⟩) &&
  (findAvx2Instr prog 0x74 == some ⟨0x74, 0x7a, .jcc .ne 0x19b⟩) &&
  (findAvx2Instr prog 0x7a == some ⟨0x7a, 0x7e, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 7#64 }⟩) &&
  (findAvx2Instr prog 0x7e == some ⟨0x7e, 0x81, .test64RR .rdx .rdx⟩) &&
  (findAvx2Instr prog 0x81 == some ⟨0x81, 0x87, .jcc .ne 0x19b⟩) &&
  (findAvx2Instr prog 0x87 == some ⟨0x87, 0x8b, .movzblRM .r8 { base := some .rdi, index := none, scale := 1, disp := 0#64 }⟩) &&
  (findAvx2Instr prog 0x8b == some ⟨0x8b, 0x8e, .dec64R .r8⟩) &&
  (findAvx2Instr prog 0x8e == some ⟨0x8e, 0x92, .cmp64RI .r8 63#64⟩) &&
  (findAvx2Instr prog 0x92 == some ⟨0x92, 0x98, .jcc .a 0x19b⟩) &&
  (findAvx2Instr prog 0x19b == some ⟨0x19b, 0x19c, .ret⟩)

/-- All concrete end-to-end witness runs + bounds negative control bundled into the single decode pass. -/
def checkAvx2Witnesses (prog : List DecodedAvx2Instr) : Bool :=
  (runOnProg prog (ctxOf [a, b]) [a, b, c] 2 3 3 == some (BitVec.ofInt 64 (-44))) &&
  (runOnProg prog (ctxOf [a]) [] 1 65537 0 == some (BitVec.ofInt 64 (-1))) &&
  (runOnProg prog (ctxOf []) [a] 1 1 1 == some (BitVec.ofInt 64 (-1))) &&
  (runOnProg prog ([65, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 64 a) [a, a] 1 2 2 == some (BitVec.ofInt 64 (-1))) &&
  (runOnProg prog ([2, 0, 0, 0, 0, 0, 0, 1] ++ List.replicate 64 a) [a, a] 1 2 2 == some (BitVec.ofInt 64 (-1))) &&
  (runOnProg prog (ctxOf [b, c]) [a, a, b, c, 32, a] 1 6 6 == some 2#64) &&
  (runOnProg prog (ctxOf [b, c]) [a, a, b, a] 1 4 4 == some (BitVec.ofInt 64 (-2))) &&
  (runOnProg prog (ctxOf [a, b, c]) [a, b] 1 2 2 == some (BitVec.ofInt 64 (-2))) &&
  (runOnProg prog (ctxOf [z]) (List.replicate 40 a ++ [z] ++ List.replicate 31 a) 1 72 72 == some 40#64) &&
  (runOnProg prog (ctxOf [a, z, b]) ([a, q, b, a, z, b] ++ List.replicate 40 c) 1 46 46 == some 3#64) &&
  (runOnProg prog (ctxOf [a, z]) (List.replicate 70 a ++ [z, a]) 1 72 72 == some 69#64) &&
  (runOnProg prog (ctxOf [z, z]) (List.replicate 70 a) 1 70 70 == some (BitVec.ofInt 64 (-2))) &&
  (runOnProg prog (ctxOf (List.replicate 63 a ++ [z])) (List.replicate 63 a ++ [z]) 1 64 64 == some 0#64) &&
  (runOnProg prog (ctxOf [b, c]) [a, a, b, a] 1 4 3 == none)

/-- Single kernel decode pass verifying:
1. All 412 bytes decode into 107 modelled `X86_64Avx2Sem` instructions;
2. Zero memory-writing instructions across all 107 instructions;
3. Zero callee-saved GPR or `rsp` writes across all 107 instructions;
4. All 33 entry-check & return instructions at exact byte offsets;
5. All 14 concrete witness & bounds-refusal runs. -/
theorem literalFindAvx2_static_master :
    (decodeAvx2Program literalFindAvx2Bytes).map
      (fun p => (p.length,
                 p.all (fun di => instrPreservesMem di.instr),
                 p.all (fun di => instrPreservesCalleeSaved di.instr),
                 checkEntryInstrs p,
                 checkAvx2Witnesses p))
      = some (107, true, true, true, true) := by
  decide +kernel

/-- Every byte of the template belongs to an instruction `X86_64Avx2Sem` models: the decoder
consumes all 412 bytes and yields 107 instructions. -/
theorem literalFindAvx2_decodes :
    (decodeAvx2Program literalFindAvx2Bytes).map (·.length) = some 107 := by
  rcases option_map_eq_some_iff literalFindAvx2_static_master with ⟨p, hd, hp⟩
  rw [hd]; simp only [Option.map_some, Option.some.injEq]
  exact (Prod.mk.inj hp).1

/-- Every one of the 107 decoded instructions of `literalFindAvx2Bytes` is non-writing. -/
theorem literalFindAvx2_zero_writes_static :
    (decodeAvx2Program literalFindAvx2Bytes).map
      (fun p => p.all fun di => instrPreservesMem di.instr) = some true := by
  rcases option_map_eq_some_iff literalFindAvx2_static_master with ⟨p, hd, hp⟩
  rw [hd]; simp only [Option.map_some, Option.some.injEq]
  exact (Prod.mk.inj (Prod.mk.inj hp).2).1

/-- Every one of the 107 decoded instructions of `literalFindAvx2Bytes` preserves all System V
AMD64 callee-saved GPRs (`rbx, rbp, r12..r15`) and `rsp`. -/
theorem literalFindAvx2_callee_saved_static :
    (decodeAvx2Program literalFindAvx2Bytes).map
      (fun p => p.all fun di => instrPreservesCalleeSaved di.instr) = some true := by
  rcases option_map_eq_some_iff literalFindAvx2_static_master with ⟨p, hd, hp⟩
  rw [hd]; simp only [Option.map_some, Option.some.injEq]
  exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).2).2).1

/-! ## 4. Universal Zero-Write & Callee-Saved ABI Preservation (`∀ init writable fuel post`) -/

private theorem setGpr64_preserves_mem (st : Avx2State) (r : Reg) (v : BitVec 64) :
    (setGpr64 st r v).mem = st.mem := by
  cases r <;> rfl

private theorem execAvx2Instr_preserves_mem {st st' : Avx2State} {ins : Avx2Instr}
    (hp : instrPreservesMem ins = true)
    (hex : execAvx2Instr st ins = some st') :
    st'.mem = st.mem := by
  cases ins with
  | mov64MR _ _ | vmovdquStore _ _ _ | vmovdqaStore _ _ _
  | evexVmovdqu8Store _ _ | evexVmovdqu64Store _ _ =>
      simp [instrPreservesMem] at hp
  | xor32RR d _ | xor64RR d _ | and32RR d _ | and64RI d _ | add64RR d _ | add64RI d _
  | sub64RR d _ | not32R d | not64R d | inc64R d | dec64R d | mov32RI d _
  | mov64RR d _ | mov64RI d _ | shr64RCl d | shl64RCl d | popcnt32 d _ | popcnt64 d _
  | vpmovmskb _ d _ | kmovqToR64 d _ =>
      simp only [execAvx2Instr, Option.some.injEq] at hex
      subst hex
      exact setGpr64_preserves_mem st d _
  | movzblRM d _ =>
      simp only [execAvx2Instr] at hex
      split at hex
      · injection hex with hst; subst hst
        exact setGpr64_preserves_mem st d _
      · cases hex
  | setcc8 _ d =>
      simp only [execAvx2Instr] at hex
      split at hex
      · cases hex
      · injection hex with hst; subst hst
        exact setGpr64_preserves_mem st d _
  | test64RR _ _ | cmp64RR _ _ | cmp64RI _ _ | cmp8RI _ _ | nop
  | vmovdFromR32 _ _ | vmovqFromR64 _ _ | vpsrlwImm _ _ _ _ | vzeroupper
  | kmovqFromR64 _ _ | kmovqKK _ _ | knotqKK _ _
  | evexVpbroadcastbGpr _ _ | evexVpbroadcastqGpr _ _ | evexVpsrlwImm _ _ _ =>
      simp only [execAvx2Instr, Option.some.injEq] at hex; subst hex; rfl
  | vmovdquLoad _ _ _ | vmovdqaLoad _ _ _ | vpunpcklqdq _ _ _ _ | vinserti128 _ _ _ _
  | vpxor _ _ _ _ | vpor _ _ _ _ | vpand _ _ _ _ | vpcmpeqb _ _ _ _ | vpshufb _ _ _ _
  | evexVshufi64x2 _ _ _ _ | evexVpand _ _ _ | evexVpor _ _ _ | evexVpxor _ _ _
  | evexVpshufb _ _ _ | evexVptestmb _ _ _ _ | evexVpcmpeqb _ _ _ _ | evexVpcmpb _ _ _ _ _ =>
      simp only [execAvx2Instr] at hex
      split at hex
      · cases hex
      · injection hex with hst; subst hst; rfl
  | vpbroadcastb _ _ src | evexVpbroadcastbVec _ src =>
      cases src <;> simp only [execAvx2Instr] at hex
      · injection hex with hst; subst hst; rfl
      · split at hex
        · injection hex with hst; subst hst; rfl
        · cases hex
  | evexVmovdqu8Load _ src kMask _ | evexVmovdqu64Load _ src kMask _ =>
      cases kMask <;> simp only [execAvx2Instr] at hex
      · split at hex
        · cases hex
        · injection hex with hst; subst hst; rfl
      · cases src <;> simp only at hex
        · injection hex with hst; subst hst; rfl
        · split at hex
          · injection hex with hst; subst hst; rfl
          · cases hex
  | jmp _ | jcc _ _ | ret =>
      simp only [execAvx2Instr] at hex; cases hex

private theorem findAvx2Instr_mem {prog : List DecodedAvx2Instr} {pc : Nat} {di : DecodedAvx2Instr}
    (h : findAvx2Instr prog pc = some di) : di ∈ prog := by
  induction prog with
  | nil => simp [findAvx2Instr] at h
  | cons d rest ih =>
      unfold findAvx2Instr at h
      split at h
      · injection h with hdi; subst hdi; simp
      · exact List.mem_cons_of_mem d (ih h)

private theorem execAvx2Loop_preserves_mem {fuel : Nat} {prog : List DecodedAvx2Instr}
    {pc : Nat} {retAddr : BitVec 64} {st : Avx2State} {post : Avx2AbiPostState}
    (hall : prog.all (fun di => instrPreservesMem di.instr) = true)
    (h : execAvx2Loop fuel prog pc retAddr st = some post) :
    post.mem = st.mem := by
  induction fuel generalizing pc st with
  | zero => simp [execAvx2Loop] at h
  | succ f ih =>
      unfold execAvx2Loop at h
      cases hf : findAvx2Instr prog pc with
      | none => simp [hf] at h
      | some di =>
          simp only [hf] at h
          have hmem := findAvx2Instr_mem hf
          have hp : instrPreservesMem di.instr = true :=
            (List.all_eq_true.mp hall) di hmem
          cases hins : di.instr with
          | ret =>
              simp only [hins] at h
              split at h
              · cases h
              · injection h with hpost; subst hpost; rfl
          | jmp tgt =>
              simp only [hins] at h
              exact ih h
          | jcc cc tgt =>
              simp only [hins] at h
              split at h
              · cases h
              · exact ih h
          | _ =>
              simp only [hins] at h
              split at h
              · cases h
              · rename_i st' hex
                rw [hins] at hp
                exact (ih h).trans (execAvx2Instr_preserves_mem hp hex)

/-- **Universal Zero-Write Theorem (`avx2_zero_writes`)**:
1. Statically, all 107 decoded instructions of `literalFindAvx2Bytes` perform zero memory writes.
2. Dynamically, for EVERY initial state `init`, EVERY `writable` list, EVERY `fuel`, and EVERY
   terminating run `execX86Avx2Abi literalFindAvx2Bytes writable fuel init = some post`,
   memory is completely unchanged across the entire 64-bit address space! -/
theorem avx2_zero_writes (init : Avx2AbiInitState) (writable : List MemRange)
    (fuel : Nat) (post : Avx2AbiPostState)
    (h : execX86Avx2Abi literalFindAvx2Bytes writable fuel init = some post) :
    ∀ addr : BitVec 64, post.mem addr = init.base.mem0 addr := by
  rcases option_map_eq_some_iff literalFindAvx2_static_master with ⟨prog, hd, hp⟩
  rw [execX86Avx2Abi_of_decode hd] at h
  have hmem := execAvx2Loop_preserves_mem (Prod.mk.inj (Prod.mk.inj hp).2).1 h
  intro addr
  exact congrFun hmem addr

private theorem setGpr64_preserves_callee (st : Avx2State) (r : Reg) (v : BitVec 64)
    (h : isSysVCalleeOrRsp r = false) :
    (setGpr64 st r v).rbx = st.rbx ∧
    (setGpr64 st r v).rbp = st.rbp ∧
    (setGpr64 st r v).r12 = st.r12 ∧
    (setGpr64 st r v).r13 = st.r13 ∧
    (setGpr64 st r v).r14 = st.r14 ∧
    (setGpr64 st r v).r15 = st.r15 ∧
    (setGpr64 st r v).rsp = st.rsp ∧
    (setGpr64 st r v).rsp0 = st.rsp0 := by
  cases r <;> simp_all [isSysVCalleeOrRsp, setGpr64]

private theorem execAvx2Instr_preserves_callee {st st' : Avx2State} {ins : Avx2Instr}
    (hp : instrPreservesCalleeSaved ins = true)
    (hex : execAvx2Instr st ins = some st') :
    st'.rbx = st.rbx ∧ st'.rbp = st.rbp ∧ st'.r12 = st.r12 ∧
    st'.r13 = st.r13 ∧ st'.r14 = st.r14 ∧ st'.r15 = st.r15 ∧
    st'.rsp = st.rsp ∧ st'.rsp0 = st.rsp0 := by
  cases ins with
  | xor32RR d _ | xor64RR d _ | and32RR d _ | and64RI d _ | add64RR d _ | add64RI d _
  | sub64RR d _ | not32R d | not64R d | inc64R d | dec64R d | mov32RI d _
  | mov64RR d _ | mov64RI d _ | shr64RCl d | shl64RCl d | popcnt32 d _ | popcnt64 d _
  | vpmovmskb _ d _ | kmovqToR64 d _ =>
      simp only [instrPreservesCalleeSaved, Bool.not_eq_true'] at hp
      simp only [execAvx2Instr, Option.some.injEq] at hex
      subst hex
      exact setGpr64_preserves_callee st d _ hp
  | movzblRM d _ =>
      simp only [instrPreservesCalleeSaved, Bool.not_eq_true'] at hp
      simp only [execAvx2Instr] at hex
      split at hex
      · injection hex with hst; subst hst
        exact setGpr64_preserves_callee st d _ hp
      · cases hex
  | setcc8 _ d =>
      simp only [instrPreservesCalleeSaved, Bool.not_eq_true'] at hp
      simp only [execAvx2Instr] at hex
      split at hex
      · cases hex
      · injection hex with hst; subst hst
        exact setGpr64_preserves_callee st d _ hp
  | test64RR _ _ | cmp64RR _ _ | cmp64RI _ _ | cmp8RI _ _ | nop
  | vmovdFromR32 _ _ | vmovqFromR64 _ _ | vpsrlwImm _ _ _ _ | vzeroupper
  | kmovqFromR64 _ _ | kmovqKK _ _ | knotqKK _ _
  | evexVpbroadcastbGpr _ _ | evexVpbroadcastqGpr _ _ | evexVpsrlwImm _ _ _ =>
      simp only [execAvx2Instr, Option.some.injEq] at hex; subst hex
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | mov64MR _ _ | evexVmovdqu8Store _ _ | evexVmovdqu64Store _ _ =>
      simp only [execAvx2Instr] at hex
      split at hex
      · injection hex with hst; subst hst; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases hex
  | vmovdquStore is256 _ _ | vmovdqaStore is256 _ _ =>
      cases is256 <;> simp only [execAvx2Instr, ↓reduceIte, Bool.false_eq_true] at hex <;> split at hex
      all_goals (try cases hex)
      all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | vmovdquLoad _ _ _ | vmovdqaLoad _ _ _ | vpunpcklqdq _ _ _ _ | vinserti128 _ _ _ _
  | vpxor _ _ _ _ | vpor _ _ _ _ | vpand _ _ _ _ | vpcmpeqb _ _ _ _ | vpshufb _ _ _ _
  | evexVshufi64x2 _ _ _ _ | evexVpand _ _ _ | evexVpor _ _ _ | evexVpxor _ _ _
  | evexVpshufb _ _ _ | evexVptestmb _ _ _ _ | evexVpcmpeqb _ _ _ _ | evexVpcmpb _ _ _ _ _ =>
      simp only [execAvx2Instr] at hex
      split at hex
      · cases hex
      · injection hex with hst; subst hst; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | vpbroadcastb _ _ src | evexVpbroadcastbVec _ src =>
      cases src <;> simp only [execAvx2Instr] at hex
      · injection hex with hst; subst hst; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split at hex
        · injection hex with hst; subst hst; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases hex
  | evexVmovdqu8Load _ src kMask _ | evexVmovdqu64Load _ src kMask _ =>
      cases kMask <;> simp only [execAvx2Instr] at hex
      · split at hex
        · cases hex
        · injection hex with hst; subst hst; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases src <;> simp only at hex
        · injection hex with hst; subst hst; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · split at hex
          · injection hex with hst; subst hst; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · cases hex
  | jmp _ | jcc _ _ | ret =>
      simp only [execAvx2Instr] at hex; cases hex

private theorem execAvx2Loop_preserves_callee {fuel : Nat} {prog : List DecodedAvx2Instr}
    {pc : Nat} {retAddr : BitVec 64} {st : Avx2State} {post : Avx2AbiPostState}
    (hall : prog.all (fun di => instrPreservesCalleeSaved di.instr) = true)
    (h : execAvx2Loop fuel prog pc retAddr st = some post) :
    post.rbx = st.rbx ∧ post.rbp = st.rbp ∧ post.r12 = st.r12 ∧
    post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
    post.rsp = st.rsp + 8#64 ∧ post.retPc = retAddr := by
  induction fuel generalizing pc st with
  | zero => simp [execAvx2Loop] at h
  | succ f ih =>
      unfold execAvx2Loop at h
      cases hf : findAvx2Instr prog pc with
      | none => simp [hf] at h
      | some di =>
          simp only [hf] at h
          have hmem := findAvx2Instr_mem hf
          have hp : instrPreservesCalleeSaved di.instr = true :=
            (List.all_eq_true.mp hall) di hmem
          cases hins : di.instr with
          | ret =>
              simp only [hins] at h
              split at h
              · cases h
              · injection h with hpost; subst hpost
                simp
          | jmp tgt =>
              simp only [hins] at h
              exact ih h
          | jcc cc tgt =>
              simp only [hins] at h
              split at h
              · cases h
              · exact ih h
          | _ =>
              simp only [hins] at h
              split at h
              · cases h
              · rename_i st' hex
                rw [hins] at hp
                have ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := execAvx2Instr_preserves_callee hp hex
                have ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := ih h
                exact ⟨p1.trans h1, p2.trans h2, p3.trans h3, p4.trans h4,
                       p5.trans h5, p6.trans h6, by rw [p7, h7], p8⟩

/-- **Universal System V AMD64 Callee-Saved & Stack Balance Preservation (`avx2_abi_preserved`)**:
For EVERY initial state `init`, EVERY `writable` list, and EVERY terminating execution of
`literalFindAvx2Bytes`, all 6 callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`),
`rsp = rsp0 + 8#64`, and `retPc = retAddr` are preserved! -/
theorem avx2_abi_preserved (init : Avx2AbiInitState) (writable : List MemRange)
    (fuel : Nat) (post : Avx2AbiPostState)
    (h : execX86Avx2Abi literalFindAvx2Bytes writable fuel init = some post) :
    post.rbx = init.base.rbx0 ∧ post.rbp = init.base.rbp0 ∧
    post.r12 = init.base.r12_0 ∧ post.r13 = init.base.r13_0 ∧
    post.r14 = init.base.r14_0 ∧ post.r15 = init.base.r15_0 ∧
    post.rsp = init.base.rsp0 + 8#64 ∧ post.retPc = init.base.retAddr := by
  rcases option_map_eq_some_iff literalFindAvx2_static_master with ⟨prog, hd, hp⟩
  rw [execX86Avx2Abi_of_decode hd] at h
  exact execAvx2Loop_preserves_callee (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).2).2).1 h

/-! ## 5. Universal Machine-Byte Refusal Proofs on Exact `literalFindAvx2Bytes` (`∀ init`) -/

private theorem find_0x00 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x00 = some ⟨0x00, 0x0a, .mov64RI .rax (BitVec.ofInt 64 (-44))⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
private theorem find_0x0a {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x0a = some ⟨0x0a, 0x0e, .cmp64RI .rdx 1#64⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x0e {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x0e = some ⟨0x0e, 0x14, .jcc .ne 0x19b⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x14 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x14 = some ⟨0x14, 0x1e, .mov64RI .rax (BitVec.ofInt 64 (-1))⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x1e {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x1e = some ⟨0x1e, 0x23, .mov32RI .rdx 0x10000#32⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x23 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x23 = some ⟨0x23, 0x26, .cmp64RR .rcx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x26 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x26 = some ⟨0x26, 0x2c, .jcc .a 0x19b⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x2c {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x2c = some ⟨0x2c, 0x30, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 1#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x30 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x30 = some ⟨0x30, 0x33, .test64RR .rdx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x33 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x33 = some ⟨0x33, 0x39, .jcc .ne 0x19b⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x39 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x39 = some ⟨0x39, 0x3d, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 2#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x3d {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x3d = some ⟨0x3d, 0x40, .test64RR .rdx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x40 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x40 = some ⟨0x40, 0x46, .jcc .ne 0x19b⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x46 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x46 = some ⟨0x46, 0x4a, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 3#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x4a {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x4a = some ⟨0x4a, 0x4d, .test64RR .rdx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x4d {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x4d = some ⟨0x4d, 0x53, .jcc .ne 0x19b⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x53 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x53 = some ⟨0x53, 0x57, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 4#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x57 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x57 = some ⟨0x57, 0x5a, .test64RR .rdx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x5a {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x5a = some ⟨0x5a, 0x60, .jcc .ne 0x19b⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x60 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x60 = some ⟨0x60, 0x64, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 5#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x64 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x64 = some ⟨0x64, 0x67, .test64RR .rdx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x67 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x67 = some ⟨0x67, 0x6d, .jcc .ne 0x19b⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x6d {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x6d = some ⟨0x6d, 0x71, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 6#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x71 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x71 = some ⟨0x71, 0x74, .test64RR .rdx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.2
private theorem find_0x74 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x74 = some ⟨0x74, 0x7a, .jcc .ne 0x19b⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.2
private theorem find_0x7a {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x7a = some ⟨0x7a, 0x7e, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 7#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.2
private theorem find_0x7e {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x7e = some ⟨0x7e, 0x81, .test64RR .rdx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.2
private theorem find_0x81 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x81 = some ⟨0x81, 0x87, .jcc .ne 0x19b⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.2
private theorem find_0x87 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x87 = some ⟨0x87, 0x8b, .movzblRM .r8 { base := some .rdi, index := none, scale := 1, disp := 0#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.2
private theorem find_0x8b {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x8b = some ⟨0x8b, 0x8e, .dec64R .r8⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.2
private theorem find_0x8e {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x8e = some ⟨0x8e, 0x92, .cmp64RI .r8 63#64⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.2
private theorem find_0x92 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x92 = some ⟨0x92, 0x98, .jcc .a 0x19b⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2
private theorem find_0x19b {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x19b = some ⟨0x19b, 0x19c, .ret⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2

private theorem exec_ret_at_0x19b {prog : List DecodedAvx2Instr} (hEntry : checkEntryInstrs prog = true)
    (fuel : Nat) (retAddr : BitVec 64) (st : Avx2State)
    (hf : st.fault = false) (hrsp : st.rsp = st.rsp0) :
    execAvx2Loop (fuel + 1) prog 0x19b retAddr st = some {
      rax := st.rax, mem := st.mem, rbx := st.rbx, rbp := st.rbp,
      r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
      rsp := st.rsp + 8#64, retPc := retAddr,
      ymms := st.ymms, zmmHi := st.zmmHi, kregs := st.kregs } := by
  unfold execAvx2Loop
  rw [find_0x19b hEntry]
  simp [hf, hrsp]

private theorem zext64_u8_eq_zero_iff (b : UInt8) :
    (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b.toBitVec) == 0#64) = (b == 0) := by
  have hb := b.toBitVec.isLt
  cases h : b == 0
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro hze
    apply h
    have hn : (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b.toBitVec)).toNat = 0 := by
      rw [hze]; rfl
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 64)] at hn
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
  · simp only [beq_iff_eq] at h
    subst h
    decide

private theorem readU64_eq_low_byte_of_high_zero (m : Mem) (ctx : BitVec 64)
    (h1 : m (ctx + 1#64) = 0) (h2 : m (ctx + 2#64) = 0) (h3 : m (ctx + 3#64) = 0)
    (h4 : m (ctx + 4#64) = 0) (h5 : m (ctx + 5#64) = 0) (h6 : m (ctx + 6#64) = 0)
    (h7 : m (ctx + 7#64) = 0) :
    (readU64 m ctx).toNat = (m ctx).toNat := by
  simp only [readU64, h1, h2, h3, h4, h5, h6, h7]
  have hz : (0 : UInt8).toBitVec = 0#8 := rfl
  simp only [hz]
  have hsh0 : ∀ k : BitVec 64, (BitVec.zeroExtend 64 0#8) <<< k = 0#64 := fun k => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [hsh0 8#64, hsh0 16#64, hsh0 24#64, hsh0 32#64, hsh0 40#64, hsh0 48#64, hsh0 56#64]
  simp only [BitVec.or_zero, BitVec.toNat_setWidth]
  have hlt : (m ctx).toBitVec.toNat < 2 ^ 64 := by have := (m ctx).toBitVec.isLt; omega
  rw [Nat.mod_eq_of_lt hlt]
  rfl

private theorem loop_step_instr {fuel pc nxt : Nat} {prog : List DecodedAvx2Instr}
    {retAddr : BitVec 64} {st st' : Avx2State} {ins : Avx2Instr}
    (hf : findAvx2Instr prog pc = some ⟨pc, nxt, ins⟩)
    (hex : execAvx2Instr st ins = some st') :
    execAvx2Loop (fuel + 1) prog pc retAddr st = execAvx2Loop fuel prog nxt retAddr st' := by
  have h1 : execAvx2Loop (fuel + 1) prog pc retAddr st =
      match findAvx2Instr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret =>
              if st.fault || (st.rsp != st.rsp0) then none
              else some { rax := st.rax, mem := st.mem, rbx := st.rbx, rbp := st.rbp,
                          r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                          rsp := st.rsp + 8#64, retPc := retAddr,
                          ymms := st.ymms, zmmHi := st.zmmHi, kregs := st.kregs }
          | .jmp target => execAvx2Loop fuel prog target retAddr st
          | .jcc cc target =>
              match evalCond cc st.flags with
              | none => none
              | some b => execAvx2Loop fuel prog (bif b then target else di.nextPc) retAddr st
          | other =>
              match execAvx2Instr st other with
              | none => none
              | some st' => execAvx2Loop fuel prog di.nextPc retAddr st' := rfl
  rw [h1, hf]
  cases ins with
  | ret | jmp _ | jcc _ _ => simp only [execAvx2Instr] at hex; cases hex
  | _ => simp only [hex]

private theorem loop_step_jcc {fuel pc nxt tgt : Nat} {prog : List DecodedAvx2Instr}
    {retAddr : BitVec 64} {st : Avx2State} {cc : CondCode} (b : Bool)
    (hf : findAvx2Instr prog pc = some ⟨pc, nxt, .jcc cc tgt⟩)
    (hc : evalCond cc st.flags = some b) :
    execAvx2Loop (fuel + 1) prog pc retAddr st = execAvx2Loop fuel prog (cond b tgt nxt) retAddr st := by
  have h1 : execAvx2Loop (fuel + 1) prog pc retAddr st =
      match findAvx2Instr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret =>
              if st.fault || (st.rsp != st.rsp0) then none
              else some { rax := st.rax, mem := st.mem, rbx := st.rbx, rbp := st.rbp,
                          r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                          rsp := st.rsp + 8#64, retPc := retAddr,
                          ymms := st.ymms, zmmHi := st.zmmHi, kregs := st.kregs }
          | .jmp target => execAvx2Loop fuel prog target retAddr st
          | .jcc cc target =>
              match evalCond cc st.flags with
              | none => none
              | some b => execAvx2Loop fuel prog (bif b then target else di.nextPc) retAddr st
          | other =>
              match execAvx2Instr st other with
              | none => none
              | some st' => execAvx2Loop fuel prog di.nextPc retAddr st' := rfl
  rw [h1, hf]
  simp only [hc]

private theorem step_ctx_byte_check_nz {prog : List DecodedAvx2Instr} (hEntry : checkEntryInstrs prog = true)
    {fuel : Nat} {pc1 pc2 pc3 pcNext : Nat} {k : BitVec 64}
    {retAddr : BitVec 64} {st : Avx2State}
    (hf1 : findAvx2Instr prog pc1 =
      some ⟨pc1, pc2, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := k }⟩)
    (hf2 : findAvx2Instr prog pc2 = some ⟨pc2, pc3, .test64RR .rdx .rdx⟩)
    (hf3 : findAvx2Instr prog pc3 = some ⟨pc3, pcNext, .jcc .ne 0x19b⟩)
    (hread : inAnyRangeSpanB (st.rdi + k) 1 st.readable = true)
    (hfault : st.fault = false) (hrsp : st.rsp = st.rsp0)
    (hne : st.mem (st.rdi + k) ≠ 0) :
    execAvx2Loop (fuel + 4) prog pc1 retAddr st = some {
      rax := st.rax, mem := st.mem, rbx := st.rbx, rbp := st.rbp,
      r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
      rsp := st.rsp + 8#64, retPc := retAddr,
      ymms := st.ymms, zmmHi := st.zmmHi, kregs := st.kregs } := by
  have haddr : evalAvx2Addr st { base := some .rdi, index := none, scale := 1, disp := k } = st.rdi + k := by
    simp [evalAvx2Addr]
  let v : BitVec 64 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (st.mem (st.rdi + k)).toBitVec)
  have hex1 : execAvx2Instr st (.movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := k }) =
      some (setGpr64 st .rdx v) := by
    simp only [execAvx2Instr, haddr, hread, ↓reduceIte, readU8Bv, setGpr32, v]
  have hex2 : execAvx2Instr (setGpr64 st .rdx v) (.test64RR .rdx .rdx) =
      some { setGpr64 st .rdx v with flags := logicFlags64 v } := by
    simp only [execAvx2Instr, getGpr64, setGpr64, BitVec.and_self]
  have hbf : (st.mem (st.rdi + k) == 0) = false := beq_false_of_ne hne
  have hcond : evalCond .ne (logicFlags64 v) = some true := by
    simp only [evalCond, logicFlags64, v, zext64_u8_eq_zero_iff, hbf, Bool.not_false]
  rw [loop_step_instr hf1 hex1, loop_step_instr hf2 hex2, loop_step_jcc true hf3 hcond]
  simp only [Bool.cond_true]
  exact exec_ret_at_0x19b hEntry fuel retAddr _ hfault hrsp

private theorem step_ctx_byte_check_zero {prog : List DecodedAvx2Instr}
    {fuel : Nat} {pc1 pc2 pc3 pcNext : Nat} {k : BitVec 64}
    {retAddr : BitVec 64} {st : Avx2State}
    (hf1 : findAvx2Instr prog pc1 =
      some ⟨pc1, pc2, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := k }⟩)
    (hf2 : findAvx2Instr prog pc2 = some ⟨pc2, pc3, .test64RR .rdx .rdx⟩)
    (hf3 : findAvx2Instr prog pc3 = some ⟨pc3, pcNext, .jcc .ne 0x19b⟩)
    (hread : inAnyRangeSpanB (st.rdi + k) 1 st.readable = true)
    (heq : st.mem (st.rdi + k) = 0) :
    execAvx2Loop (fuel + 3) prog pc1 retAddr st =
      execAvx2Loop fuel prog pcNext retAddr
        { setGpr64 st .rdx 0#64 with flags := logicFlags64 0#64 } := by
  have haddr : evalAvx2Addr st { base := some .rdi, index := none, scale := 1, disp := k } = st.rdi + k := by
    simp [evalAvx2Addr]
  have hv0 : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (st.mem (st.rdi + k)).toBitVec) = 0#64 := by
    rw [heq]; decide
  have hex1 : execAvx2Instr st (.movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := k }) =
      some (setGpr64 st .rdx 0#64) := by
    simp only [execAvx2Instr, haddr, hread, ↓reduceIte, readU8Bv, setGpr32, hv0]
  have hex2 : execAvx2Instr (setGpr64 st .rdx 0#64) (.test64RR .rdx .rdx) =
      some { setGpr64 st .rdx 0#64 with flags := logicFlags64 0#64 } := by
    simp only [execAvx2Instr, getGpr64, setGpr64, BitVec.and_self]
  have hcond : evalCond .ne (logicFlags64 0#64) = some false := by
    simp only [evalCond, logicFlags64, beq_self_eq_true, Bool.not_true]
  rw [loop_step_instr hf1 hex1, loop_step_instr hf2 hex2, loop_step_jcc false hf3 hcond]
  simp only [Bool.cond_false]

/-- Precondition that the 8-byte `ctx[0..8)` needle-length header is readable. -/
def ctxHeaderReadable (init : Avx2AbiInitState) : Prop :=
  ∀ k : Nat, k < 8 → inAnyRangeSpanB (init.base.rdi + BitVec.ofNat 64 k) 1 init.base.readable = true

/-- **Universal Refusal Theorem 1 (`avx2_refuse_bad_op`)**:
For EVERY arbitrary initial state `init` (`mem, ctx, io, op, len`, all GPRs, flags, YMMs) with
`op ≠ 1#64`, executing `literalFindAvx2Bytes` returns `BitVec.ofInt 64 (-44) = literalFindSpec`
with zero memory writes and full System V ABI preservation in 4 steps! -/
theorem avx2_refuse_bad_op (init : Avx2AbiInitState) (hop : init.base.rdx ≠ 1#64) :
    ∃ post,
      execX86Avx2Abi literalFindAvx2Bytes [] 8 init = some post ∧
      post.rax = literalFindSpec init.base.mem0 init.base.rdi init.base.rsi init.base.rdx init.base.rcx ∧
      post.rax = BitVec.ofInt 64 (-44) ∧
      (∀ addr, post.mem addr = init.base.mem0 addr) ∧
      post.rbx = init.base.rbx0 ∧ post.rbp = init.base.rbp0 ∧
      post.r12 = init.base.r12_0 ∧ post.r13 = init.base.r13_0 ∧
      post.r14 = init.base.r14_0 ∧ post.r15 = init.base.r15_0 ∧
      post.rsp = init.base.rsp0 + 8#64 ∧ post.retPc = init.base.retAddr := by
  have hne : (init.base.rdx - 1#64 == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]
    intro hsub
    apply hop
    have h1 := congrArg (· + 1#64) hsub
    simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h1
    exact h1
  rcases option_map_eq_some_iff literalFindAvx2_static_master with ⟨prog, hdec, hstat⟩
  have hEntry : checkEntryInstrs prog = true :=
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hstat).2).2).2).1
  rw [execX86Avx2Abi_of_decode hdec]
  rw [loop_step_instr (find_0x00 hEntry) rfl, loop_step_instr (find_0x0a hEntry) rfl,
      loop_step_jcc true (find_0x0e hEntry)
        (by simp only [evalCond, subFlags64, getGpr64, setGpr64, initAvx2StateFromAbi, hne, Bool.not_false])]
  simp only [Bool.cond_true]
  rw [exec_ret_at_0x19b hEntry 4 init.base.retAddr _ rfl rfl]
  refine ⟨_, rfl, ?_, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [literalFindSpec, hop]

/-- **Universal Refusal Theorem 2 (`avx2_refuse_bad_len`)**:
For EVERY arbitrary initial state `init` (`mem, ctx, io, len`, all GPRs, flags, YMMs) with
`op = 1#64` and `65536 < len.toNat`, executing `literalFindAvx2Bytes` returns
`BitVec.ofInt 64 (-1) = literalFindSpec mem ctx io 1#64 len` with zero memory writes and full
System V ABI preservation! -/
theorem avx2_refuse_bad_len (init : Avx2AbiInitState)
    (hop : init.base.rdx = 1#64) (hlen : 65536 < init.base.rcx.toNat) :
    ∃ post,
      execX86Avx2Abi literalFindAvx2Bytes [] 16 init = some post ∧
      post.rax = literalFindSpec init.base.mem0 init.base.rdi init.base.rsi 1#64 init.base.rcx ∧
      post.rax = BitVec.ofInt 64 (-1) ∧
      (∀ addr, post.mem addr = init.base.mem0 addr) ∧
      post.rbx = init.base.rbx0 ∧ post.rbp = init.base.rbp0 ∧
      post.r12 = init.base.r12_0 ∧ post.r13 = init.base.r13_0 ∧
      post.r14 = init.base.r14_0 ∧ post.r15 = init.base.r15_0 ∧
      post.rsp = init.base.rsp0 + 8#64 ∧ post.retPc = init.base.retAddr := by
  have h65536 : (BitVec.zeroExtend 64 0x10000#32).toNat = 65536 := by decide
  have hcf : init.base.rcx.ult (BitVec.zeroExtend 64 0x10000#32) = false := by
    rw [BitVec.ult, h65536]; exact decide_eq_false (by omega)
  have hzf : (init.base.rcx - BitVec.zeroExtend 64 0x10000#32 == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    have h1 := congrArg (· + BitVec.zeroExtend 64 0x10000#32) heq
    simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h1
    rw [h1, h65536] at hlen; omega
  rcases option_map_eq_some_iff literalFindAvx2_static_master with ⟨prog, hdec, hstat⟩
  have hEntry : checkEntryInstrs prog = true :=
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hstat).2).2).2).1
  rw [execX86Avx2Abi_of_decode hdec]
  rw [loop_step_instr (find_0x00 hEntry) rfl, loop_step_instr (find_0x0a hEntry) rfl,
      loop_step_jcc false (find_0x0e hEntry)
        (by simp only [evalCond, subFlags64, getGpr64, setGpr64, initAvx2StateFromAbi, hop, BitVec.sub_self, beq_self_eq_true, Bool.not_true])]
  simp only [Bool.cond_false]
  rw [loop_step_instr (find_0x14 hEntry) rfl, loop_step_instr (find_0x1e hEntry) rfl,
      loop_step_instr (find_0x23 hEntry) rfl,
      loop_step_jcc true (find_0x26 hEntry)
        (by simp only [evalCond, subFlags64, getGpr64, setGpr32, setGpr64, initAvx2StateFromAbi, hcf, hzf, Bool.not_false, Bool.and_self])]
  simp only [Bool.cond_true]
  rw [exec_ret_at_0x19b hEntry 8 init.base.retAddr _ rfl rfl]
  refine ⟨_, rfl, ?_, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [literalFindSpec, hlen]

/-- Helper stepping from `pc = 0` to `pc = 0x2c` when `op = 1` and `len ≤ 65536`. -/
private theorem avx2_entry_to_0x2c {prog : List DecodedAvx2Instr} (hEntry : checkEntryInstrs prog = true)
    (init : Avx2AbiInitState) (fuel : Nat)
    (hop : init.base.rdx = 1#64) (hlen : init.base.rcx.toNat ≤ 65536) :
    execAvx2Loop (fuel + 7) prog 0 init.base.retAddr (initAvx2StateFromAbi [] init) =
      execAvx2Loop fuel prog 0x2c init.base.retAddr
        { setGpr64 (setGpr64 (initAvx2StateFromAbi [] init) .rax (BitVec.ofInt 64 (-1)))
            .rdx (BitVec.zeroExtend 64 0x10000#32) with
          flags := subFlags64 init.base.rcx (BitVec.zeroExtend 64 0x10000#32) } := by
  have h65536 : (BitVec.zeroExtend 64 0x10000#32).toNat = 65536 := by decide
  have hnotgt : ((!init.base.rcx.ult (BitVec.zeroExtend 64 0x10000#32)) &&
      !(init.base.rcx - BitVec.zeroExtend 64 0x10000#32 == 0#64)) = false := by
    by_cases hlt : init.base.rcx.toNat < 65536
    · have hult : init.base.rcx.ult (BitVec.zeroExtend 64 0x10000#32) = true := by
        rw [BitVec.ult, h65536]; exact decide_eq_true hlt
      rw [hult]; rfl
    · have heq : init.base.rcx.toNat = 65536 := by omega
      have hbv : init.base.rcx = BitVec.zeroExtend 64 0x10000#32 :=
        BitVec.eq_of_toNat_eq (by rw [heq, h65536])
      simp [hbv]
  rw [loop_step_instr (find_0x00 hEntry) rfl, loop_step_instr (find_0x0a hEntry) rfl,
      loop_step_jcc false (find_0x0e hEntry)
        (by simp only [evalCond, subFlags64, getGpr64, setGpr64, initAvx2StateFromAbi, hop, BitVec.sub_self, beq_self_eq_true, Bool.not_true])]
  simp only [Bool.cond_false]
  rw [loop_step_instr (find_0x14 hEntry) rfl, loop_step_instr (find_0x1e hEntry) rfl,
      loop_step_instr (find_0x23 hEntry) rfl,
      loop_step_jcc false (find_0x26 hEntry)
        (by simp only [evalCond, subFlags64, getGpr64, setGpr32, setGpr64, initAvx2StateFromAbi, hnotgt])]
  simp only [Bool.cond_false]
  rfl

/-- **Universal Refusal Theorem 3 (`avx2_refuse_invalid_needle_len`)**:
For EVERY arbitrary initial state `init` with `op = 1#64`, `len.toNat ≤ 65536`, readable
`ctx[0..8)`, and invalid needle length (`L = 0 ∨ 64 < L`, including ANY nonzero high byte
`ctx[1..7]`), `literalFindAvx2Bytes` returns `BitVec.ofInt 64 (-1) = literalFindSpec` with
zero memory writes and full System V ABI preservation! -/
theorem avx2_refuse_invalid_needle_len (init : Avx2AbiInitState)
    (hop : init.base.rdx = 1#64) (hlen : init.base.rcx.toNat ≤ 65536)
    (hctx : ctxHeaderReadable init)
    (hbadL : (readU64 init.base.mem0 init.base.rdi).toNat = 0 ∨
             64 < (readU64 init.base.mem0 init.base.rdi).toNat) :
    ∃ post,
      execX86Avx2Abi literalFindAvx2Bytes [] 64 init = some post ∧
      post.rax = literalFindSpec init.base.mem0 init.base.rdi init.base.rsi init.base.rdx init.base.rcx ∧
      post.rax = BitVec.ofInt 64 (-1) ∧
      (∀ addr, post.mem addr = init.base.mem0 addr) ∧
      post.rbx = init.base.rbx0 ∧ post.rbp = init.base.rbp0 ∧
      post.r12 = init.base.r12_0 ∧ post.r13 = init.base.r13_0 ∧
      post.r14 = init.base.r14_0 ∧ post.r15 = init.base.r15_0 ∧
      post.rsp = init.base.rsp0 + 8#64 ∧ post.retPc = init.base.retAddr := by
  have hspec : literalFindSpec init.base.mem0 init.base.rdi init.base.rsi init.base.rdx init.base.rcx =
      BitVec.ofInt 64 (-1) := by
    have hbad : 65536 < init.base.rcx.toNat ∨
        (readU64 init.base.mem0 init.base.rdi).toNat = 0 ∨
        64 < (readU64 init.base.mem0 init.base.rdi).toNat := Or.inr hbadL
    simp only [literalFindSpec, hop, ne_eq, not_true_eq_false, ↓reduceIte, hbad]
  rcases option_map_eq_some_iff literalFindAvx2_static_master with ⟨prog, hdec, hstat⟩
  have hEntry : checkEntryInstrs prog = true :=
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hstat).2).2).2).1
  rw [execX86Avx2Abi_of_decode hdec]
  have hstep0 : execAvx2Loop 64 prog 0 init.base.retAddr (initAvx2StateFromAbi [] init) =
      execAvx2Loop 57 prog 0x2c init.base.retAddr
        { setGpr64 (setGpr64 (initAvx2StateFromAbi [] init) .rax (BitVec.ofInt 64 (-1)))
            .rdx (BitVec.zeroExtend 64 0x10000#32) with
          flags := subFlags64 init.base.rcx (BitVec.zeroExtend 64 0x10000#32) } :=
    avx2_entry_to_0x2c hEntry init 57 hop hlen
  rw [hstep0]
  by_cases hb1 : init.base.mem0 (init.base.rdi + 1#64) ≠ 0
  · rw [step_ctx_byte_check_nz hEntry (fuel := 53) (find_0x2c hEntry) (find_0x30 hEntry) (find_0x33 hEntry) (hctx 1 (by omega)) rfl rfl hb1]
    exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_ctx_byte_check_zero (fuel := 54) (find_0x2c hEntry) (find_0x30 hEntry) (find_0x33 hEntry) (hctx 1 (by omega)) (Classical.not_not.mp hb1)]
  by_cases hb2 : init.base.mem0 (init.base.rdi + 2#64) ≠ 0
  · rw [step_ctx_byte_check_nz hEntry (fuel := 50) (find_0x39 hEntry) (find_0x3d hEntry) (find_0x40 hEntry) (hctx 2 (by omega)) rfl rfl hb2]
    exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_ctx_byte_check_zero (fuel := 51) (find_0x39 hEntry) (find_0x3d hEntry) (find_0x40 hEntry) (hctx 2 (by omega)) (Classical.not_not.mp hb2)]
  by_cases hb3 : init.base.mem0 (init.base.rdi + 3#64) ≠ 0
  · rw [step_ctx_byte_check_nz hEntry (fuel := 47) (find_0x46 hEntry) (find_0x4a hEntry) (find_0x4d hEntry) (hctx 3 (by omega)) rfl rfl hb3]
    exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_ctx_byte_check_zero (fuel := 48) (find_0x46 hEntry) (find_0x4a hEntry) (find_0x4d hEntry) (hctx 3 (by omega)) (Classical.not_not.mp hb3)]
  by_cases hb4 : init.base.mem0 (init.base.rdi + 4#64) ≠ 0
  · rw [step_ctx_byte_check_nz hEntry (fuel := 44) (find_0x53 hEntry) (find_0x57 hEntry) (find_0x5a hEntry) (hctx 4 (by omega)) rfl rfl hb4]
    exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_ctx_byte_check_zero (fuel := 45) (find_0x53 hEntry) (find_0x57 hEntry) (find_0x5a hEntry) (hctx 4 (by omega)) (Classical.not_not.mp hb4)]
  by_cases hb5 : init.base.mem0 (init.base.rdi + 5#64) ≠ 0
  · rw [step_ctx_byte_check_nz hEntry (fuel := 41) (find_0x60 hEntry) (find_0x64 hEntry) (find_0x67 hEntry) (hctx 5 (by omega)) rfl rfl hb5]
    exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_ctx_byte_check_zero (fuel := 42) (find_0x60 hEntry) (find_0x64 hEntry) (find_0x67 hEntry) (hctx 5 (by omega)) (Classical.not_not.mp hb5)]
  by_cases hb6 : init.base.mem0 (init.base.rdi + 6#64) ≠ 0
  · rw [step_ctx_byte_check_nz hEntry (fuel := 38) (find_0x6d hEntry) (find_0x71 hEntry) (find_0x74 hEntry) (hctx 6 (by omega)) rfl rfl hb6]
    exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_ctx_byte_check_zero (fuel := 39) (find_0x6d hEntry) (find_0x71 hEntry) (find_0x74 hEntry) (hctx 6 (by omega)) (Classical.not_not.mp hb6)]
  by_cases hb7 : init.base.mem0 (init.base.rdi + 7#64) ≠ 0
  · rw [step_ctx_byte_check_nz hEntry (fuel := 35) (find_0x7a hEntry) (find_0x7e hEntry) (find_0x81 hEntry) (hctx 7 (by omega)) rfl rfl hb7]
    exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_ctx_byte_check_zero (fuel := 36) (find_0x7a hEntry) (find_0x7e hEntry) (find_0x81 hEntry) (hctx 7 (by omega)) (Classical.not_not.mp hb7)]
  have hL_eq : (readU64 init.base.mem0 init.base.rdi).toNat = (init.base.mem0 init.base.rdi).toNat :=
    readU64_eq_low_byte_of_high_zero init.base.mem0 init.base.rdi
      (Classical.not_not.mp hb1) (Classical.not_not.mp hb2) (Classical.not_not.mp hb3)
      (Classical.not_not.mp hb4) (Classical.not_not.mp hb5) (Classical.not_not.mp hb6)
      (Classical.not_not.mp hb7)
  rw [hL_eq] at hbadL
  have hread0 : inAnyRangeSpanB (init.base.rdi + 0#64) 1 init.base.readable = true := hctx 0 (by omega)
  let b0 : BitVec 64 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (init.base.mem0 init.base.rdi).toBitVec)
  have hb0_nat : b0.toNat = (init.base.mem0 init.base.rdi).toNat := by
    have hlt := (init.base.mem0 init.base.rdi).toBitVec.isLt
    have h32 : (init.base.mem0 init.base.rdi).toBitVec.toNat < 2 ^ 32 := by omega
    have h64 : (init.base.mem0 init.base.rdi).toBitVec.toNat < 2 ^ 64 := by omega
    simp only [b0, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64]
    rfl
  have hspan_gt63 : 63 < (b0 - 1#64).toNat := by
    have hlt256 : b0.toNat < 256 := by rw [hb0_nat]; exact (init.base.mem0 init.base.rdi).toBitVec.isLt
    rw [BitVec.toNat_sub]
    rcases hbadL with h0 | hgt
    · rw [hb0_nat, h0]; decide
    · have : 65 ≤ b0.toNat := by omega
      have hmod : (2 ^ 64 - 1 + b0.toNat) % 2 ^ 64 = b0.toNat - 1 := by
        have : 2 ^ 64 - 1 + b0.toNat = (b0.toNat - 1) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hmod ⊢
      omega
  have hcf : (b0 - 1#64).ult 63#64 = false := by
    rw [BitVec.ult]; exact decide_eq_false (by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
  have hzf : (b0 - 1#64 - 63#64 == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    have h1 := congrArg (· + 63#64) heq
    simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h1
    rw [h1] at hspan_gt63; simp at hspan_gt63
  have hex87 : ∀ st : Avx2State, st.rdi = init.base.rdi → st.readable = init.base.readable →
      st.mem = init.base.mem0 →
      execAvx2Instr st (.movzblRM .r8 { base := some .rdi, index := none, scale := 1, disp := 0#64 }) =
        some (setGpr64 st .r8 b0) := by
    intro st hrdi hrd hmem
    have haddr : evalAvx2Addr st { base := some .rdi, index := none, scale := 1, disp := 0#64 } = init.base.rdi + 0#64 := by
      simp [evalAvx2Addr, hrdi]
    have hread0' : inAnyRangeSpanB init.base.rdi 1 init.base.readable = true := by
      simpa [BitVec.add_zero] using hread0
    simp only [execAvx2Instr, haddr, hrd, BitVec.add_zero, hread0', ↓reduceIte, readU8Bv, hmem, setGpr32, b0]
  rw [loop_step_instr (find_0x87 hEntry) (hex87 _ rfl rfl rfl),
      loop_step_instr (find_0x8b hEntry) rfl,
      loop_step_instr (find_0x8e hEntry) rfl,
      loop_step_jcc true (find_0x92 hEntry)
        (by simp only [evalCond, subFlags64, getGpr64, setGpr64, hcf, hzf, Bool.not_false, Bool.and_self])]
  simp only [Bool.cond_true]
  rw [exec_ret_at_0x19b hEntry 31 init.base.retAddr _ rfl rfl]
  exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 6. Universal AVX2 32-Byte 2-Byte Filter, `popcnt32` CTZ & Vector+Tail Soundness -/

/-- Exact 32-bit AVX2 2-byte filter bitmask computed by `.Lvloop` (`0xc9..0xea`):
`vmovdqu` at `io + base`, `vpcmpeqb` vs `vpbroadcastb(needle[0])`,
`vmovdqu` at `io + base + (L - 1)`, `vpcmpeqb` vs `vpbroadcastb(needle[L - 1])`,
`vpand`, `vpmovmskb`. -/
def avx2Mask2 (mem : Mem) (ctx io : BitVec 64) (L base : Nat) : BitVec 32 :=
  let span := L - 1
  let v0 := avx2BroadcastB (needleByte mem ctx 0).toBitVec true
  let v1 := avx2BroadcastB (needleByte mem ctx span).toBitVec true
  let c0 := avx2Pcmpeqb (readU256 mem (io + BitVec.ofNat 64 base)) v0 true
  let c1 := avx2Pcmpeqb (readU256 mem (io + BitVec.ofNat 64 (base + span))) v1 true
  avx2Pmovmskb (c0 &&& c1) true

private theorem addr_add_nat_add (base : BitVec 64) (x y : Nat) :
    base + BitVec.ofNat 64 x + BitVec.ofNat 64 y = base + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- **Universal 32-Byte Window Read-Bounds Theorem (`avx2_32B_window_reads_in_bounds`)**:
Whenever `base + (L - 1) + 32 ≤ len` (the exact `.Lvloop` guard at `0xb6..0xc9`), every byte
read by both 32-byte `vmovdqu` loads lies strictly inside `[0, len)`. -/
theorem avx2_32B_window_reads_in_bounds (base L len lane : Nat)
    (_hL1 : 1 ≤ L) (hlane : lane < 32)
    (hwin : base + (L - 1) + 32 ≤ len) :
    base + lane < len ∧ base + (L - 1) + lane < len := by
  omega

private theorem getLane8_avx2Pcmpeqb_readU256_broadcast (mem : Mem) (addr : BitVec 64)
    (nb : UInt8) (k : Nat) (hk : k < 32) :
    (getLane8 (avx2Pcmpeqb (readU256 mem addr) (avx2BroadcastB nb.toBitVec true) true) k).getLsbD 7 =
      (mem (addr + BitVec.ofNat 64 k) == nb) := by
  unfold avx2Pcmpeqb avx2BroadcastB
  rw [getLane8_ofLaneFn _ k hk, getLane8_readU256 _ _ k hk, getLane8_ofLaneFn _ k hk]
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_or, readU8Bv]
  cases h : (mem (addr + BitVec.ofNat 64 k) == nb)
  · have hne : (mem (addr + BitVec.ofNat 64 k)).toBitVec ≠ nb.toBitVec := by
      intro heq
      have h' : mem (addr + BitVec.ofNat 64 k) = nb := UInt8.eq_of_toBitVec_eq heq
      rw [h'] at h; simp at h
    have hbf : ((mem (addr + BitVec.ofNat 64 k)).toBitVec == nb.toBitVec) = false :=
      beq_false_of_ne hne
    rw [hbf]; decide
  · simp only [beq_iff_eq] at h
    rw [h]; simp only [beq_self_eq_true, ↓reduceIte]; decide

/-- **Universal Bit-Exact Characterization of `avx2Mask2`** (`∀ mem ctx io L base k`):
Bit `k` (`0 ≤ k < 32`) of the `vpcmpeqb` + `vpand` + `vpmovmskb` filter mask is `true` iff
haystack bytes at `base + k` and `base + k + (L - 1)` match `needle[0]` and `needle[L - 1]`. -/
theorem avx2Mask2_getLsbD (mem : Mem) (ctx io : BitVec 64) (L base k : Nat) (hk : k < 32) :
    (avx2Mask2 mem ctx io L base).getLsbD k =
      ((mem (io + BitVec.ofNat 64 (base + k)) == needleByte mem ctx 0) &&
       (mem (io + BitVec.ofNat 64 (base + k + (L - 1))) == needleByte mem ctx (L - 1))) := by
  unfold avx2Mask2 avx2Pmovmskb
  simp only [↓reduceIte]
  rw [getLsbD_avx2PmovmskbAux _ 32 k (Nat.le_refl 32) hk]
  simp only [hk, ↓reduceIte, getLane8_and, BitVec.getLsbD_and]
  rw [getLane8_avx2Pcmpeqb_readU256_broadcast _ _ _ k hk,
      getLane8_avx2Pcmpeqb_readU256_broadcast _ _ _ k hk,
      addr_add_nat_add, addr_add_nat_add,
      show base + (L - 1) + k = base + k + (L - 1) by omega]

/-- **Universal AVX2 2-Byte Filter Completeness (`avx2_2byte_filter_complete`)**:
For EVERY memory `mem`, pointers `ctx`/`io`, valid needle length `1 ≤ L ≤ 64`, window offset
`base`, and lane `k` (`0 ≤ k < 32`): if the needle occurs at `p = base + k`
(`matchAt mem ctx io L (base + k) = true`), then bit `k` of the 32-bit AVX2 filter mask
`avx2Mask2 mem ctx io L base` (`vpcmpeqb` + `vpand` + `vpmovmskb`) is GUARANTEED `true`!
The SIMD filter never drops a true match. -/
theorem avx2_2byte_filter_complete (mem : Mem) (ctx io : BitVec 64) (L base k : Nat)
    (hL1 : 1 ≤ L) (_hL64 : L ≤ 64) (hk : k < 32)
    (hm : matchAt mem ctx io L (base + k) = true) :
    (avx2Mask2 mem ctx io L base).getLsbD k = true := by
  rw [matchAt_true_iff] at hm
  have h0 := hm 0 (by omega)
  have hspan := hm (L - 1) (by omega)
  simp only [Nat.add_zero] at h0
  rw [avx2Mask2_getLsbD _ _ _ _ _ k hk, h0, hspan]
  simp

/-- **Universal Inner-Verification Soundness (`avx2_inner_verify_iff_matchAt`)**:
Whenever bit `k < 32` is set in `avx2Mask2`, verifying ONLY inner indices `1 ≤ i < L - 1`
(as performed by `.Lvfy` at `0x112..0x135`) is BOTH necessary and sufficient for full
`matchAt mem ctx io L (base + k) = true`! -/
theorem avx2_inner_verify_iff_matchAt (mem : Mem) (ctx io : BitVec 64) (L base k : Nat)
    (hL1 : 1 ≤ L) (hk : k < 32)
    (hmask : (avx2Mask2 mem ctx io L base).getLsbD k = true) :
    matchAt mem ctx io L (base + k) = true ↔
      (∀ i, 1 ≤ i → i < L - 1 →
        mem (io + BitVec.ofNat 64 (base + k + i)) = needleByte mem ctx i) := by
  rw [avx2Mask2_getLsbD _ _ _ _ _ k hk] at hmask
  simp only [Bool.and_eq_true, beq_iff_eq] at hmask
  rw [matchAt_true_iff]
  constructor
  · intro h i _ hi; exact h i (by omega)
  · intro hinner i hi
    by_cases h0 : i = 0
    · subst h0; simpa using hmask.1
    · by_cases hlast : i = L - 1
      · subst hlast; exact hmask.2
      · exact hinner i (by omega) (by omega)

/-! ### Universal `popcnt32 (~m &&& (m - 1))` CTZ & Lowest-Bit-Clear Soundness (`∀ m : BitVec 32`) -/

/-- Exact least set bit index of a nonzero `BitVec 32` (found by scanning `0..31`). -/
def lowestSetBit32 (m : BitVec 32) : Nat :=
  ((List.range 32).find? fun idx => m.getLsbD idx).getD 32

private theorem exists_set_bit_of_ne_zero {w : Nat} (m : BitVec w) (hne : m ≠ 0#w) :
    ∃ idx, idx < w ∧ m.getLsbD idx = true := by
  refine Classical.byContradiction fun hall => ?_
  apply hne
  apply BitVec.eq_of_getLsbD_eq
  intro idx hidx
  simp only [BitVec.getLsbD_zero]
  cases h : m.getLsbD idx
  · rfl
  · exact absurd ⟨idx, hidx, h⟩ hall

private theorem lowestSetBit32_spec (m : BitVec 32) (hne : m ≠ 0#32) :
    let idx := lowestSetBit32 m
    idx < 32 ∧ m.getLsbD idx = true ∧ ∀ j, j < idx → m.getLsbD j = false := by
  have ⟨b0, hb0lt, hb0⟩ := exists_set_bit_of_ne_zero m hne
  cases hf : (List.range 32).find? (fun j => m.getLsbD j) with
  | none =>
      rw [List.find?_eq_none] at hf
      exact absurd hb0 (hf b0 (List.mem_range.mpr hb0lt))
  | some idx =>
      have hspec : lowestSetBit32 m = idx := by simp [lowestSetBit32, hf]
      rw [hspec]
      rw [List.find?_eq_some_iff_append] at hf
      rcases hf with ⟨hmc, xs, ys, hrange, hxs⟩
      have hclt : idx < 32 := List.mem_range.mp (by rw [hrange]; simp)
      refine ⟨hclt, hmc, ?_⟩
      intro j hjc
      have hlen_xs : xs.length = idx := by
        have hlt_r : xs.length < 32 := by
          have hl := congrArg List.length hrange
          simp only [List.length_range, List.length_append, List.length_cons] at hl
          omega
        have := congrArg (fun l => l[xs.length]?) hrange
        simp only [List.getElem?_range hlt_r, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero] at this
        exact Option.some.inj this
      have hj_in_xs : j ∈ xs := by
        have := congrArg (fun l => l[j]?) hrange
        rw [List.getElem?_range (by omega), List.getElem?_append_left (by omega)] at this
        have hlt_xs : j < xs.length := by omega
        rw [List.getElem?_eq_getElem hlt_xs] at this
        have hval := Option.some.inj this
        rw [hval]
        exact List.getElem_mem hlt_xs
      cases hmj : m.getLsbD j
      · rfl
      · have hnj := hxs j hj_in_xs
        rw [hmj] at hnj; cases hnj

private theorem sub_one_getLsbD_eq (m : BitVec 32) (idx : Nat)
    (hc : idx < 32) (hmc : m.getLsbD idx = true) (hlo : ∀ j, j < idx → m.getLsbD j = false) :
    ∀ j, j < 32 → (m - 1#32).getLsbD j = if j < idx then true else if j == idx then false else m.getLsbD j := by
  have hmod_c : m.toNat % 2 ^ idx = 0 := by
    have hzero : (m &&& (BitVec.ofNat 32 (2 ^ idx - 1))) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hjc : j < idx
      · rw [hlo j hjc]; rfl
      · have hmask : (BitVec.ofNat 32 (2 ^ idx - 1)).getLsbD j = false := by
          rw [BitVec.getLsbD, BitVec.toNat_ofNat]
          have hlt32 : 2 ^ idx - 1 < 2 ^ 32 := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : idx ≤ 32); omega
          rw [Nat.mod_eq_of_lt hlt32, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (2 ^ idx - 1) / 2 ^ j = 0 := by
            apply Nat.div_eq_of_lt
            have h1 := Nat.two_pow_pos idx
            have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : idx ≤ j); omega
          rw [hdiv]; rfl
        rw [hmask, Bool.and_false]
    have hnat : (m &&& BitVec.ofNat 32 (2 ^ idx - 1)).toNat = 0 := by rw [hzero]; rfl
    rw [BitVec.toNat_and, BitVec.toNat_ofNat] at hnat
    have hlt32 : 2 ^ idx - 1 < 2 ^ 32 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : idx ≤ 32); omega
    rw [Nat.mod_eq_of_lt hlt32, Nat.and_two_pow_sub_one_eq_mod] at hnat
    exact hnat
  have hdiv_c_odd : (m.toNat / 2 ^ idx) % 2 = 1 := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at hmc
    exact of_decide_eq_true hmc
  have hm_pos : 1 ≤ m.toNat := by
    have hge : 2 ^ idx ≤ m.toNat := by
      have := Nat.div_mul_le_self m.toNat (2 ^ idx)
      have h1 : 1 ≤ m.toNat / 2 ^ idx := by
        cases hq : m.toNat / 2 ^ idx with
        | zero => rw [hq] at hdiv_c_odd; cases hdiv_c_odd
        | succ _ => omega
      have := Nat.mul_le_mul_right (2 ^ idx) h1
      omega
    have := Nat.two_pow_pos idx; omega
  have hsub_nat : (m - 1#32).toNat = m.toNat - 1 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have hm_lt := m.isLt
    have : 2 ^ 32 - 1 + m.toNat = (m.toNat - 1) + 2 ^ 32 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let qv := m.toNat / 2 ^ (idx + 1)
  have hm_decomp : m.toNat = qv * 2 ^ (idx + 1) + 2 ^ idx := by
    have h1 := Nat.div_add_mod m.toNat (2 ^ idx)
    rw [hmod_c, Nat.add_zero] at h1
    have h2 := Nat.div_add_mod (m.toNat / 2 ^ idx) 2
    rw [hdiv_c_odd] at h2
    have hq : qv = (m.toNat / 2 ^ idx) / 2 := by
      simp only [qv, Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [← hq] at h2
    have hpow : 2 ^ (idx + 1) = 2 ^ idx * 2 := Nat.pow_succ 2 idx
    calc m.toNat = 2 ^ idx * (m.toNat / 2 ^ idx) := h1.symm
      _ = 2 ^ idx * (2 * qv + 1) := by rw [← h2]
      _ = qv * (2 ^ idx * 2) + 2 ^ idx := by
          rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ idx) 2,
              Nat.mul_comm (2 * 2 ^ idx) qv, Nat.mul_comm 2 (2 ^ idx)]
      _ = qv * 2 ^ (idx + 1) + 2 ^ idx := by rw [hpow]
  have hsub_decomp : m.toNat - 1 = qv * 2 ^ (idx + 1) + (2 ^ idx - 1) := by
    have := Nat.two_pow_pos idx; omega
  intro j hj
  rw [BitVec.getLsbD, hsub_nat, hsub_decomp, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hjc : j < idx
  · simp only [hjc, ↓reduceIte]
    have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hdvd1 : 2 ^ (j + 1) ∣ 2 ^ (idx + 1) := Nat.pow_dvd_pow 2 (by omega)
    have hpow_c : 2 ^ idx = 2 ^ (j + 1) * 2 ^ (idx - j - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow_j1 : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
    have h2j_dvd_c : 2 ^ j ∣ 2 ^ idx := Nat.pow_dvd_pow 2 (by omega)
    have h2j_dvd_c1 : 2 ^ j ∣ 2 ^ (idx + 1) := Nat.pow_dvd_pow 2 (by omega)
    rcases h2j_dvd_c1 with ⟨k1, hk1⟩
    rcases h2j_dvd_c with ⟨k2, hk2⟩
    have hk1_even : 2 ∣ k1 := by
      rcases hdvd1 with ⟨t, ht⟩
      have : 2 ^ j * k1 = 2 ^ j * (2 * t) := by rw [← hk1, ht, hpow_j1, Nat.mul_assoc]
      have : k1 = 2 * t := Nat.eq_of_mul_eq_mul_left h2j_pos this
      exact ⟨t, this⟩
    have hk2_even : 2 ∣ k2 := by
      have : 2 ^ j * k2 = 2 ^ j * (2 * 2 ^ (idx - j - 1)) := by
        rw [← hk2, hpow_c, hpow_j1, Nat.mul_assoc]
      have : k2 = 2 * 2 ^ (idx - j - 1) := Nat.eq_of_mul_eq_mul_left h2j_pos this
      exact ⟨2 ^ (idx - j - 1), this⟩
    have hk2_pos : 1 ≤ k2 := by
      refine Classical.byContradiction fun h0 => ?_
      have : k2 = 0 := by omega
      rw [this, Nat.mul_zero] at hk2; have := Nat.two_pow_pos idx; omega
    have hdiv_eq : (qv * 2 ^ (idx + 1) + (2 ^ idx - 1)) / 2 ^ j = qv * k1 + k2 - 1 := by
      have hr : qv * 2 ^ (idx + 1) + (2 ^ idx - 1) = (qv * k1 + k2 - 1) * 2 ^ j + (2 ^ j - 1) := by
        rw [hk1, hk2]
        have h1 : qv * (2 ^ j * k1) = (qv * k1) * 2 ^ j := by
          rw [Nat.mul_comm (2 ^ j) k1, ← Nat.mul_assoc]
        have h2 : 2 ^ j * k2 = k2 * 2 ^ j := Nat.mul_comm _ _
        have h3 : (qv * k1 + k2 - 1) * 2 ^ j + 2 ^ j = (qv * k1 + k2) * 2 ^ j := by
          have hsub1 : (qv * k1 + k2 - 1) + 1 = qv * k1 + k2 := by omega
          calc (qv * k1 + k2 - 1) * 2 ^ j + 2 ^ j
              = ((qv * k1 + k2 - 1) + 1) * 2 ^ j := by rw [Nat.add_mul, Nat.one_mul]
            _ = (qv * k1 + k2) * 2 ^ j := by rw [hsub1]
        rw [h1, h2]
        have : (qv * k1) * 2 ^ j + k2 * 2 ^ j = (qv * k1 + k2) * 2 ^ j := (Nat.add_mul _ _ _).symm
        omega
      rw [hr, Nat.mul_comm _ (2 ^ j), Nat.mul_add_div h2j_pos, Nat.div_eq_of_lt (by omega : 2 ^ j - 1 < 2 ^ j)]
      omega
    rw [hdiv_eq]
    rcases hk1_even with ⟨t1, rfl⟩
    rcases hk2_even with ⟨t2, rfl⟩
    have hq1 : qv * (2 * t1) = 2 * (qv * t1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm qv 2, Nat.mul_assoc]
    rw [hq1]
    exact decide_eq_true (by omega)
  · simp only [hjc, ↓reduceIte]
    by_cases heq : j = idx
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
      have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
      have hdiv : (qv * 2 ^ (j + 1) + (2 ^ j - 1)) / 2 ^ j = 2 * qv := by
        rw [hpow, show qv * (2 ^ j * 2) = 2 ^ j * (2 * qv) by
              rw [Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc, Nat.mul_comm (qv * 2) (2 ^ j), Nat.mul_comm qv 2],
            Nat.mul_add_div h2j_pos, Nat.div_eq_of_lt (by omega : 2 ^ j - 1 < 2 ^ j), Nat.add_zero]
      rw [hdiv]
      exact decide_eq_false (by omega)
    · have hje : (j == idx) = false := beq_false_of_ne heq
      simp only [hje, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.getLsbD, hm_decomp, Nat.testBit_eq_decide_div_mod_eq]
      have hgt : idx + 1 ≤ j := by omega
      have hdiv_same : (qv * 2 ^ (idx + 1) + (2 ^ idx - 1)) / 2 ^ j = (qv * 2 ^ (idx + 1) + 2 ^ idx) / 2 ^ j := by
        have hpow_j : 2 ^ j = 2 ^ (idx + 1) * 2 ^ (j - (idx + 1)) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow_j, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have hpos : 0 < 2 ^ (idx + 1) := Nat.two_pow_pos (idx + 1)
        have h1 : (qv * 2 ^ (idx + 1) + (2 ^ idx - 1)) / 2 ^ (idx + 1) = qv := by
          rw [Nat.mul_comm qv _, Nat.mul_add_div hpos,
              Nat.div_eq_of_lt (by rw [Nat.pow_succ]; have := Nat.two_pow_pos idx; omega), Nat.add_zero]
        have h2 : (qv * 2 ^ (idx + 1) + 2 ^ idx) / 2 ^ (idx + 1) = qv := by
          rw [Nat.mul_comm qv _, Nat.mul_add_div hpos,
              Nat.div_eq_of_lt (by rw [Nat.pow_succ]; have := Nat.two_pow_pos idx; omega), Nat.add_zero]
        rw [h1, h2]
      rw [hdiv_same]

private theorem popcntBits_prefix_ones (x : BitVec 32) (idx n : Nat) (hc : idx ≤ n) (hn : n ≤ 32)
    (hx : ∀ j, j < n → x.getLsbD j = decide (j < idx)) :
    popcntBits x n = idx := by
  induction n generalizing idx with
  | zero =>
      simp only [popcntBits]; omega
  | succ k ih =>
      unfold popcntBits
      rw [hx k (by omega)]
      by_cases hkc : k < idx
      · have hc_eq : idx = k + 1 := by omega
        subst hc_eq
        have ih' := ih k (by omega) (by omega) (fun j hj => by
          rw [hx j (by omega)]; simp [hj, show j < k + 1 by omega])
        simp [hkc, ih']
      · have ih' := ih idx (by omega) (by omega) (fun j hj => hx j (by omega))
        simp [hkc, ih']

/-- **Universal `popcnt32 (~m &&& (m - 1))` CTZ & Lowest-Bit-Clear Theorem**:
Models `.Lcand` (`0xef..0x103`) and `.Lmiss` (`0x13c..0x145`):
For EVERY nonzero 32-bit mask `m : BitVec 32`:
1. `popcnt32 ((~~~ m) &&& (m - 1#32))` equals the exact lowest set bit index `idx < 32`;
2. `m.getLsbD idx = true` and `∀ j < idx, m.getLsbD j = false`;
3. `m &&& (m - 1#32)` clears ONLY bit `idx` and preserves all other bits! -/
theorem popcnt32_ctz_and_clear_lowest_bit (m : BitVec 32) (hne : m ≠ 0#32) :
    let idx := lowestSetBit32 m
    idx < 32 ∧
    (popcnt32 ((~~~ m) &&& (m - 1#32))).toNat = idx ∧
    m.getLsbD idx = true ∧
    (∀ j, j < idx → m.getLsbD j = false) ∧
    (∀ j, j < 32 → (m &&& (m - 1#32)).getLsbD j = if j == idx then false else m.getLsbD j) := by
  have ⟨hc, hmc, hlo⟩ := lowestSetBit32_spec m hne
  have hsub := sub_one_getLsbD_eq m (lowestSetBit32 m) hc hmc hlo
  refine ⟨hc, ?_, hmc, hlo, ?_⟩
  · simp only [popcnt32, BitVec.toNat_ofNat]
    have hpop : popcntBits ((~~~ m) &&& (m - 1#32)) 32 = lowestSetBit32 m := by
      apply popcntBits_prefix_ones _ (lowestSetBit32 m) 32 (by omega) (by omega)
      intro j hj
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hsub j hj]
      simp only [hj, decide_true, Bool.true_and]
      by_cases hjc : j < lowestSetBit32 m
      · rw [hlo j hjc]; simp [hjc]
      · by_cases heq : j = lowestSetBit32 m
        · subst heq; simp [hjc]
        · have hje : (j == lowestSetBit32 m) = false := beq_false_of_ne heq
          simp only [hjc, ↓reduceIte, hje, Bool.false_eq_true, decide_false]
          cases m.getLsbD j <;> rfl
    rw [hpop, Nat.mod_eq_of_lt (by omega)]
  · intro j hj
    rw [BitVec.getLsbD_and, hsub j hj]
    by_cases hjc : j < lowestSetBit32 m
    · have hje : (j == lowestSetBit32 m) = false := beq_false_of_ne (by omega)
      rw [hlo j hjc]; simp [hjc, hje]
    · by_cases heq : j = lowestSetBit32 m
      · subst heq; simp [hjc]
      · have hje : (j == lowestSetBit32 m) = false := beq_false_of_ne heq
        simp [hjc, hje]

/-! ### Full AVX2 32-Byte Vector Scan + Inner Verify + Scalar Tail Algorithm & Equivalence -/

/-- Inner byte verification for indices `1 .. L-2` (matching `.Lvfy` at `0x112..0x135`). -/
def innerVerify (mem : Mem) (ctx io : BitVec 64) (L pos : Nat) : Bool :=
  (List.range (L - 2)).all fun j =>
    mem (io + BitVec.ofNat 64 (pos + (j + 1))) == needleByte mem ctx (j + 1)

private theorem innerVerify_true_iff (mem : Mem) (ctx io : BitVec 64) (L pos : Nat) :
    innerVerify mem ctx io L pos = true ↔
      ∀ i, 1 ≤ i → i < L - 1 → mem (io + BitVec.ofNat 64 (pos + i)) = needleByte mem ctx i := by
  unfold innerVerify
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h i hi1 hi2
    have h' := h (i - 1) (by omega)
    simpa [show i - 1 + 1 = i by omega] using h'
  · intro h j hj
    exact h (j + 1) (by omega) (by omega)

/-- Bitmask candidate scan matching `.Lcand`/`.Lvfy`/`.Lmiss` (`0xea..0x147`):
repeatedly extracts lowest set bit via `popcnt32 ((~~~ m) &&& (m - 1#32))`, runs `innerVerify`,
and clears the lowest set bit via `m &&& (m - 1#32)` on false positives. -/
def avx2ScanMask (mem : Mem) (ctx io : BitVec 64) (L base : Nat) : Nat → BitVec 32 → Option Nat
  | 0, _ => none
  | fuel + 1, m =>
      if m == 0#32 then none
      else
        let k := (popcnt32 ((~~~ m) &&& (m - 1#32))).toNat
        if innerVerify mem ctx io L (base + k) then some (base + k)
        else avx2ScanMask mem ctx io L base fuel (m &&& (m - 1#32))

/-- Scalar tail verification matching `.Ltail`/`.Ltcmp`/`.Ltnext` (`0x158..0x18e`). -/
def scalarTailScan (mem : Mem) (ctx io : BitVec 64) (L len : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, pos =>
      if pos + L > len then none
      else if matchAt mem ctx io L pos then some pos
      else scalarTailScan mem ctx io L len fuel (pos + 1)

/-- Full 32-byte AVX2 vector loop (`avx2Mask2` + `avx2ScanMask` + stride 32) followed by
`scalarTailScan`, matching `.Lvloop` (`0xb6..0x18e`). -/
def avx2VecLoop (mem : Mem) (ctx io : BitVec 64) (L len : Nat) : Nat → Nat → Option Nat
  | 0, pos => scalarTailScan mem ctx io L len (len + 1 - pos) pos
  | fuel + 1, pos =>
      if pos + (L - 1) + 32 > len then
        scalarTailScan mem ctx io L len (len + 1 - pos) pos
      else
        match avx2ScanMask mem ctx io L pos 32 (avx2Mask2 mem ctx io L pos) with
        | some hit => some hit
        | none => avx2VecLoop mem ctx io L len fuel (pos + 32)

/-- Complete AVX2 literal-find search algorithm: 32-byte vector scan + scalar verification +
scalar tail. -/
def avx2Scan (mem : Mem) (ctx io : BitVec 64) (L len : Nat) : Option Nat :=
  avx2VecLoop mem ctx io L len (len / 32 + 1) 0

/-- Return-value mapping of `avx2Scan`: offset `p` on hit, `-2` on absence. -/
def avx2ScanResult (mem : Mem) (ctx io : BitVec 64) (L len : Nat) : BitVec 64 :=
  match avx2Scan mem ctx io L len with
  | some p => BitVec.ofNat 64 p
  | none => BitVec.ofInt 64 (-2)

private def firstMatchIn (mem : Mem) (ctx io : BitVec 64) (L pos count : Nat) : Option Nat :=
  ((List.range count).find? fun d => matchAt mem ctx io L (pos + d)).map (fun d => pos + d)

private theorem firstMatchIn_eq_some_iff (mem : Mem) (ctx io : BitVec 64) (L pos count p : Nat) :
    firstMatchIn mem ctx io L pos count = some p ↔
      pos ≤ p ∧ p < pos + count ∧ matchAt mem ctx io L p = true ∧
      ∀ q, pos ≤ q → q < p → matchAt mem ctx io L q = false := by
  unfold firstMatchIn
  constructor
  · intro h
    rcases option_map_eq_some_iff h with ⟨d, hfind, hpd⟩
    subst hpd
    rw [List.find?_eq_some_iff_append] at hfind
    rcases hfind with ⟨hm, xs, ys, hrange, hxs⟩
    have hdlt : d < count := List.mem_range.mp (by rw [hrange]; simp)
    refine ⟨by omega, by omega, hm, ?_⟩
    intro q hq1 hq2
    let dq := q - pos
    have hq_eq : q = pos + dq := by omega
    rw [hq_eq]
    have hlen_xs : xs.length = d := by
      have hlt_r : xs.length < count := by
        have hl := congrArg List.length hrange
        simp only [List.length_range, List.length_append, List.length_cons] at hl
        omega
      have := congrArg (fun l => l[xs.length]?) hrange
      simp only [List.getElem?_range hlt_r, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero] at this
      exact Option.some.inj this
    have hdq_in_xs : dq ∈ xs := by
      have := congrArg (fun l => l[dq]?) hrange
      rw [List.getElem?_range (by omega), List.getElem?_append_left (by omega)] at this
      have hlt_xs : dq < xs.length := by omega
      rw [List.getElem?_eq_getElem hlt_xs] at this
      have hval := Option.some.inj this
      rw [hval]
      exact List.getElem_mem hlt_xs
    cases hmq : matchAt mem ctx io L (pos + dq)
    · rfl
    · have hneg := hxs dq hdq_in_xs
      rw [hmq] at hneg; cases hneg
  · rintro ⟨hge, hlt, hm, hmin⟩
    let d := p - pos
    have hpd : pos + d = p := by omega
    have hdlt : d < count := by omega
    have hfind : (List.range count).find? (fun d' => matchAt mem ctx io L (pos + d')) = some d := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simpa [hpd] using hm, List.range d, (List.range count).drop (d + 1), ?_, ?_⟩
      · apply List.ext_getElem?
        intro i
        by_cases hi1 : i < d
        · rw [List.getElem?_range (by omega), List.getElem?_append_left (by simp; omega),
              List.getElem?_range hi1]
        · by_cases hi2 : i = d
          · subst hi2
            rw [List.getElem?_range hdlt, List.getElem?_append_right (by simp),
                List.length_range, Nat.sub_self, List.getElem?_cons_zero]
          · rw [List.getElem?_append_right (by simp; omega), List.length_range]
            have hsub : i - d = (i - d - 1) + 1 := by omega
            rw [hsub, List.getElem?_cons_succ, List.getElem?_drop]
            rw [show d + 1 + (i - d - 1) = i by omega]
      · intro d' hd'
        rw [List.mem_range] at hd'
        rw [hmin (pos + d') (by omega) (by omega)]
        decide
    rw [hfind]; simp [hpd]

private theorem firstMatchIn_eq_none_iff (mem : Mem) (ctx io : BitVec 64) (L pos count : Nat) :
    firstMatchIn mem ctx io L pos count = none ↔
      ∀ q, pos ≤ q → q < pos + count → matchAt mem ctx io L q = false := by
  unfold firstMatchIn
  constructor
  · intro h q hq1 hq2
    have hnone : (List.range count).find? (fun d => matchAt mem ctx io L (pos + d)) = none := by
      cases hf : (List.range count).find? (fun d => matchAt mem ctx io L (pos + d))
      · rfl
      · rw [hf] at h; cases h
    rw [List.find?_eq_none] at hnone
    have hmem : q - pos ∈ List.range count := List.mem_range.mpr (by omega)
    have hne := hnone (q - pos) hmem
    have hqeq : pos + (q - pos) = q := by omega
    rw [hqeq] at hne
    cases hc : matchAt mem ctx io L q
    · rfl
    · exact absurd hc hne
  · intro h
    have hnone : (List.range count).find? (fun d => matchAt mem ctx io L (pos + d)) = none := by
      rw [List.find?_eq_none]
      intro d hd
      rw [List.mem_range] at hd
      rw [h (pos + d) (by omega) (by omega)]
      decide
    rw [hnone]; rfl

private theorem avx2ScanMask_exact (mem : Mem) (ctx io : BitVec 64) (L base : Nat)
    (hL1 : 1 ≤ L) (hL64 : L ≤ 64) :
    ∀ (fuel start : Nat) (m : BitVec 32),
      start ≤ 32 →
      32 - start ≤ fuel →
      (∀ j, j < start → m.getLsbD j = false) →
      (∀ j, start ≤ j → j < 32 → m.getLsbD j = (avx2Mask2 mem ctx io L base).getLsbD j) →
      avx2ScanMask mem ctx io L base fuel m =
        firstMatchIn mem ctx io L (base + start) (32 - start) := by
  intro fuel
  induction fuel with
  | zero =>
      intro start m hst hfuel _ _
      have h32 : start = 32 := by omega
      subst h32
      simp [avx2ScanMask, firstMatchIn]
  | succ f ih =>
      intro start m hst hfuel hlo hhi
      unfold avx2ScanMask
      by_cases hm0 : m = 0#32
      · subst hm0
        simp only [beq_self_eq_true, ↓reduceIte]
        symm
        rw [firstMatchIn_eq_none_iff]
        intro q hq1 hq2
        let k := q - base
        have hqeq : q = base + k := by omega
        rw [hqeq]
        cases hm : matchAt mem ctx io L (base + k)
        · rfl
        · have hbit := avx2_2byte_filter_complete mem ctx io L base k hL1 hL64 (by omega) hm
          have hzero : (0#32 : BitVec 32).getLsbD k = (avx2Mask2 mem ctx io L base).getLsbD k :=
            hhi k (by omega) (by omega)
          rw [hbit] at hzero
          simp at hzero
      · have hbf : (m == 0#32) = false := beq_false_of_ne hm0
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have ⟨hk32, hpop, hmk, hmlo, hclr⟩ := popcnt32_ctz_and_clear_lowest_bit m hm0
        rw [hpop]
        let k := lowestSetBit32 m
        have hk_ge : start ≤ k := by
          refine Classical.byContradiction fun hlt => ?_
          have hfalse := hlo k (by omega)
          rw [hmk] at hfalse; cases hfalse
        have hmask_k : (avx2Mask2 mem ctx io L base).getLsbD k = true := by
          rw [← hhi k hk_ge hk32]; exact hmk
        have hno_before : ∀ q, base + start ≤ q → q < base + k → matchAt mem ctx io L q = false := by
          intro q hq1 hq2
          let j := q - base
          have hqeq : q = base + j := by omega
          rw [hqeq]
          cases hm : matchAt mem ctx io L (base + j)
          · rfl
          · have hbit := avx2_2byte_filter_complete mem ctx io L base j hL1 hL64 (by omega) hm
            have hjfalse : m.getLsbD j = false := hmlo j (by omega)
            rw [hhi j (by omega) (by omega), hbit] at hjfalse
            cases hjfalse
        cases hv : innerVerify mem ctx io L (base + k)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hmatch_k_false : matchAt mem ctx io L (base + k) = false := by
            cases hm : matchAt mem ctx io L (base + k)
            · rfl
            · have hinner := (avx2_inner_verify_iff_matchAt mem ctx io L base k hL1 hk32 hmask_k).mp hm
              have htrue := (innerVerify_true_iff mem ctx io L (base + k)).mpr hinner
              rw [htrue] at hv; cases hv
          have ih' := ih (k + 1) (m &&& (m - 1#32)) (by omega) (by omega)
            (fun j hj => by
              rw [hclr j (by omega)]
              by_cases hjk : j = k
              · subst hjk
                have hbe : (k == lowestSetBit32 m) = true := beq_iff_eq.mpr rfl
                simp only [hbe, ↓reduceIte]
              · have hne : (j == lowestSetBit32 m) = false := beq_false_of_ne (by change j ≠ k; exact hjk)
                simp only [hne, Bool.false_eq_true, ↓reduceIte]
                exact hmlo j (by omega))
            (fun j hj1 hj2 => by
              rw [hclr j hj2]
              have hne : (j == lowestSetBit32 m) = false := beq_false_of_ne (by change j ≠ k; omega)
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              exact hhi j (by omega) hj2)
          rw [ih']
          cases hres : firstMatchIn mem ctx io L (base + (k + 1)) (32 - (k + 1)) with
          | none =>
              symm
              rw [firstMatchIn_eq_none_iff] at hres ⊢
              intro q hq1 hq2
              by_cases hqlt : q < base + k
              · exact hno_before q hq1 hqlt
              · by_cases hqeq : q = base + k
                · subst hqeq; exact hmatch_k_false
                · exact hres q (by omega) (by omega)
          | some p =>
              symm
              rw [firstMatchIn_eq_some_iff] at hres ⊢
              rcases hres with ⟨hp1, hp2, hmp, hpmin⟩
              refine ⟨by omega, by omega, hmp, ?_⟩
              intro q hq1 hq2
              by_cases hqlt : q < base + k
              · exact hno_before q hq1 hqlt
              · by_cases hqeq : q = base + k
                · subst hqeq; exact hmatch_k_false
                · exact hpmin q (by omega) hq2
        · simp only [↓reduceIte]
          symm
          rw [firstMatchIn_eq_some_iff]
          have hmk_true : matchAt mem ctx io L (base + k) = true :=
            (avx2_inner_verify_iff_matchAt mem ctx io L base k hL1 hk32 hmask_k).mpr
              ((innerVerify_true_iff mem ctx io L (base + k)).mp hv)
          exact ⟨by omega, by omega, hmk_true, hno_before⟩

private theorem scalarTailScan_exact (mem : Mem) (ctx io : BitVec 64) (L len : Nat) (_hL1 : 1 ≤ L) :
    ∀ (fuel pos : Nat),
      len + 1 - L - pos ≤ fuel →
      scalarTailScan mem ctx io L len fuel pos = firstMatchIn mem ctx io L pos (len + 1 - L - pos) := by
  intro fuel
  induction fuel with
  | zero =>
      intro pos hfuel
      have h0 : len + 1 - L - pos = 0 := by omega
      rw [h0]
      simp [scalarTailScan, firstMatchIn]
  | succ f ih =>
      intro pos hfuel
      unfold scalarTailScan
      by_cases hgt : pos + L > len
      · simp only [hgt, ↓reduceIte]
        have h0 : len + 1 - L - pos = 0 := by omega
        rw [h0]; simp [firstMatchIn]
      · simp only [hgt, ↓reduceIte]
        cases hm : matchAt mem ctx io L pos
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih (pos + 1) (by omega)]
          cases hres : firstMatchIn mem ctx io L (pos + 1) (len + 1 - L - (pos + 1)) with
          | none =>
              symm
              rw [firstMatchIn_eq_none_iff] at hres ⊢
              intro q hq1 hq2
              by_cases hqp : q = pos
              · subst hqp; exact hm
              · exact hres q (by omega) (by omega)
          | some p =>
              symm
              rw [firstMatchIn_eq_some_iff] at hres ⊢
              rcases hres with ⟨hp1, hp2, hmp, hpmin⟩
              refine ⟨by omega, by omega, hmp, ?_⟩
              intro q hq1 hq2
              by_cases hqp : q = pos
              · subst hqp; exact hm
              · exact hpmin q (by omega) hq2
        · simp only [↓reduceIte]
          symm
          rw [firstMatchIn_eq_some_iff]
          exact ⟨Nat.le_refl pos, by omega, hm, fun q hq1 hq2 => by omega⟩

private theorem avx2VecLoop_exact (mem : Mem) (ctx io : BitVec 64) (L len : Nat)
    (hL1 : 1 ≤ L) (hL64 : L ≤ 64) :
    ∀ (fuel pos : Nat),
      avx2VecLoop mem ctx io L len fuel pos = firstMatchIn mem ctx io L pos (len + 1 - L - pos) := by
  intro fuel
  induction fuel with
  | zero =>
      intro pos
      unfold avx2VecLoop
      exact scalarTailScan_exact mem ctx io L len hL1 (len + 1 - pos) pos (by omega)
  | succ f ih =>
      intro pos
      unfold avx2VecLoop
      by_cases hgt : pos + (L - 1) + 32 > len
      · simp only [hgt, ↓reduceIte]
        exact scalarTailScan_exact mem ctx io L len hL1 (len + 1 - pos) pos (by omega)
      · simp only [hgt, ↓reduceIte]
        have hmask := avx2ScanMask_exact mem ctx io L pos hL1 hL64 32 0 (avx2Mask2 mem ctx io L pos)
          (by omega) (by omega) (fun j hj => by omega) (fun _ _ _ => rfl)
        simp only [Nat.add_zero, Nat.sub_zero] at hmask
        rw [hmask]
        cases hwin : firstMatchIn mem ctx io L pos 32 with
        | some hit =>
            dsimp only
            symm
            rw [firstMatchIn_eq_some_iff] at hwin ⊢
            rcases hwin with ⟨h1, h2, h3, h4⟩
            exact ⟨h1, by omega, h3, h4⟩
        | none =>
            dsimp only
            rw [firstMatchIn_eq_none_iff] at hwin
            rw [ih (pos + 32)]
            cases hrest : firstMatchIn mem ctx io L (pos + 32) (len + 1 - L - (pos + 32)) with
            | none =>
                symm
                rw [firstMatchIn_eq_none_iff] at hrest ⊢
                intro q hq1 hq2
                by_cases hlt : q < pos + 32
                · exact hwin q hq1 hlt
                · exact hrest q (by omega) (by omega)
            | some p =>
                symm
                rw [firstMatchIn_eq_some_iff] at hrest ⊢
                rcases hrest with ⟨hp1, hp2, hmp, hpmin⟩
                refine ⟨by omega, by omega, hmp, ?_⟩
                intro q hq1 hq2
                by_cases hlt : q < pos + 32
                · exact hwin q hq1 hlt
                · exact hpmin q (by omega) hq2

private theorem firstMatchIn_zero_eq_firstMatch (mem : Mem) (ctx io : BitVec 64) (L len : Nat) :
    firstMatchIn mem ctx io L 0 (len + 1 - L - 0) = firstMatch mem ctx io L len := by
  unfold firstMatchIn firstMatch
  simp only [Nat.zero_add, Nat.sub_zero]
  cases List.find? (matchAt mem ctx io L) (List.range (len + 1 - L)) <;> rfl

/-- **Universal Single-Window First-Match Theorem (`avx2_window_first_match_sound`)**:
For EVERY memory `mem`, `ctx`, `io`, valid `1 ≤ L ≤ 64`, `len`, window `base`, and lane `k < 32`:
if no match exists before `base`, bit `k` is set in `avx2Mask2`, inner bytes `[1..L-1)` match,
and all earlier set bits `k' < k` failed verification, then `firstMatch mem ctx io L len = some (base + k)`. -/
theorem avx2_window_first_match_sound (mem : Mem) (ctx io : BitVec 64) (L len base k : Nat)
    (hL1 : 1 ≤ L) (hL64 : L ≤ 64) (hk32 : k < 32) (hin : base + k + L ≤ len)
    (hprior : ∀ q, q < base → matchAt mem ctx io L q = false)
    (hmask_k : (avx2Mask2 mem ctx io L base).getLsbD k = true)
    (hinner_k : ∀ i, 1 ≤ i → i < L - 1 →
      mem (io + BitVec.ofNat 64 (base + k + i)) = needleByte mem ctx i)
    (hearlier : ∀ k', k' < k → (avx2Mask2 mem ctx io L base).getLsbD k' = true →
      matchAt mem ctx io L (base + k') = false) :
    firstMatch mem ctx io L len = some (base + k) := by
  rw [firstMatch_eq_some_iff]
  refine ⟨hin, (avx2_inner_verify_iff_matchAt mem ctx io L base k hL1 hk32 hmask_k).mpr hinner_k, ?_⟩
  intro q hq
  by_cases hqp : q < base
  · exact hprior q hqp
  · let k' := q - base
    have hq_eq : q = base + k' := by omega
    rw [hq_eq]
    cases hm : matchAt mem ctx io L (base + k') with
    | false => rfl
    | true =>
        have hmask' := avx2_2byte_filter_complete mem ctx io L base k' hL1 hL64 (by omega) hm
        have hfalse := hearlier k' (by omega) hmask'
        rw [hm] at hfalse; cases hfalse

/-- **Universal AVX2 Vector-Scan + Inner-Verify + Scalar-Tail Soundness & Completeness
(`avx2_first_match_sound`)**:
For EVERY memory `mem`, pointers `ctx`/`io`, valid needle length `1 ≤ L ≤ 64`, and haystack
length `len : BitVec 64` with `len.toNat ≤ 65536`:
1. `avx2Scan mem ctx io L len.toNat = firstMatch mem ctx io L len.toNat` (exact equivalence
   between the 32-byte AVX2 `vpcmpeqb`/`vpand`/`vpmovmskb` + `popcnt32` CTZ + inner-verify +
   scalar-tail scan and the independent `firstMatch` specification);
2. On hit (`some p`): `p + L ≤ len.toNat`, `matchAt mem ctx io L p = true`, and `p` is the
   strictly lowest match offset (`∀ q < p, matchAt mem ctx io L q = false`);
3. On absence (`none`): no match exists anywhere in `[0, len.toNat - L]` and `avx2ScanResult`
   returns `BitVec.ofInt 64 (-2)`;
4. Whenever `(readU64 mem ctx).toNat = L`, `avx2ScanResult mem ctx io L len.toNat` equals
   `literalFindSpec mem ctx io 1#64 len`! -/
theorem avx2_first_match_sound (mem : Mem) (ctx io len : BitVec 64) (L : Nat)
    (hL1 : 1 ≤ L) (hL64 : L ≤ 64) (hlen : len.toNat ≤ 65536) :
    avx2Scan mem ctx io L len.toNat = firstMatch mem ctx io L len.toNat ∧
    (∀ p, avx2Scan mem ctx io L len.toNat = some p →
      firstMatch mem ctx io L len.toNat = some p ∧
      p + L ≤ len.toNat ∧ matchAt mem ctx io L p = true ∧
      ∀ q, q < p → matchAt mem ctx io L q = false) ∧
    (avx2Scan mem ctx io L len.toNat = none ↔
      ∀ q, q + L ≤ len.toNat → matchAt mem ctx io L q = false) ∧
    ((readU64 mem ctx).toNat = L →
      avx2ScanResult mem ctx io L len.toNat = literalFindSpec mem ctx io 1#64 len) := by
  have heq : avx2Scan mem ctx io L len.toNat = firstMatch mem ctx io L len.toNat := by
    unfold avx2Scan
    rw [avx2VecLoop_exact mem ctx io L len.toNat hL1 hL64, firstMatchIn_zero_eq_firstMatch]
  refine ⟨heq, ?_, ?_, ?_⟩
  · intro p hp
    rw [heq] at hp
    exact ⟨hp, (firstMatch_eq_some_iff mem ctx io L len.toNat p).mp hp⟩
  · rw [heq]
    exact firstMatch_eq_none_iff mem ctx io L len.toNat
  · intro hL
    unfold avx2ScanResult literalFindSpec
    have hnotbad : ¬ (65536 < len.toNat ∨ L = 0 ∨ 64 < L) := by omega
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, hL, hnotbad, heq]

/-! ## 7. Concrete End-to-End Machine-Byte Witnesses -/

private theorem checkAvx2Witnesses_true :
    ∃ prog, decodeAvx2Program literalFindAvx2Bytes = some prog ∧ checkAvx2Witnesses prog = true := by
  rcases option_map_eq_some_iff literalFindAvx2_static_master with ⟨prog, hdec, hstat⟩
  exact ⟨prog, hdec, (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hstat).2).2).2).2⟩

/-- `op ≠ 1` is refused with `-44` before anything is read. -/
theorem witness_bad_op :
    runTemplate (ctxOf [a, b]) [a, b, c] 2 = some (specOn (ctxOf [a, b]) [a, b, c] 2 3) ∧
    specOn (ctxOf [a, b]) [a, b, c] 2 3 = BitVec.ofInt 64 (-44) := by
  have hspec : specOn (ctxOf [a, b]) [a, b, c] 2 3 = BitVec.ofInt 64 (-44) := by decide +kernel
  refine ⟨?_, hspec⟩
  rw [hspec]; unfold runTemplate
  rcases checkAvx2Witnesses_true with ⟨prog, hdec, hw⟩
  rw [runCode_of_decode hdec]
  unfold checkAvx2Witnesses at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact hw.1.1.1.1.1.1.1.1.1.1.1.1.1

/-- `len > 65536` is refused with `-1` (no haystack byte is readable in this run). -/
theorem witness_len_too_large :
    runCode literalFindAvx2Bytes (ctxOf [a]) [] 1 65537 0 = some (specOn (ctxOf [a]) [] 1 65537) ∧
    specOn (ctxOf [a]) [] 1 65537 = BitVec.ofInt 64 (-1) := by
  have hspec : specOn (ctxOf [a]) [] 1 65537 = BitVec.ofInt 64 (-1) := by decide +kernel
  refine ⟨?_, hspec⟩
  rw [hspec]
  rcases checkAvx2Witnesses_true with ⟨prog, hdec, hw⟩
  rw [runCode_of_decode hdec]
  unfold checkAvx2Witnesses at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact hw.1.1.1.1.1.1.1.1.1.1.1.1.2

/-- An empty needle (`L = 0`) is refused with `-1`. -/
theorem witness_needle_len_zero :
    runTemplate (ctxOf []) [a] 1 = some (specOn (ctxOf []) [a] 1 1) ∧
    specOn (ctxOf []) [a] 1 1 = BitVec.ofInt 64 (-1) := by
  have hspec : specOn (ctxOf []) [a] 1 1 = BitVec.ofInt 64 (-1) := by decide +kernel
  refine ⟨?_, hspec⟩
  rw [hspec]; unfold runTemplate
  rcases checkAvx2Witnesses_true with ⟨prog, hdec, hw⟩
  rw [runCode_of_decode hdec]
  unfold checkAvx2Witnesses at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact hw.1.1.1.1.1.1.1.1.1.1.1.2

/-- `L = 65` is refused with `-1`. -/
theorem witness_needle_len_65 :
    runTemplate ([65, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 64 a) [a, a] 1 =
      some (specOn ([65, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 64 a) [a, a] 1 2) ∧
    specOn ([65, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 64 a) [a, a] 1 2 = BitVec.ofInt 64 (-1) := by
  have hspec : specOn ([65, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 64 a) [a, a] 1 2 = BitVec.ofInt 64 (-1) := by
    decide +kernel
  refine ⟨?_, hspec⟩
  rw [hspec]; unfold runTemplate
  rcases checkAvx2Witnesses_true with ⟨prog, hdec, hw⟩
  rw [runCode_of_decode hdec]
  unfold checkAvx2Witnesses at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact hw.1.1.1.1.1.1.1.1.1.1.2

/-- A needle length with a nonzero high byte (`L = 2 + 2^56`) is refused with `-1`. -/
theorem witness_needle_len_high_byte :
    runTemplate ([2, 0, 0, 0, 0, 0, 0, 1] ++ List.replicate 64 a) [a, a] 1 =
      some (specOn ([2, 0, 0, 0, 0, 0, 0, 1] ++ List.replicate 64 a) [a, a] 1 2) ∧
    specOn ([2, 0, 0, 0, 0, 0, 0, 1] ++ List.replicate 64 a) [a, a] 1 2 = BitVec.ofInt 64 (-1) := by
  have hspec : specOn ([2, 0, 0, 0, 0, 0, 0, 1] ++ List.replicate 64 a) [a, a] 1 2 = BitVec.ofInt 64 (-1) := by
    decide +kernel
  refine ⟨?_, hspec⟩
  rw [hspec]; unfold runTemplate
  rcases checkAvx2Witnesses_true with ⟨prog, hdec, hw⟩
  rw [runCode_of_decode hdec]
  unfold checkAvx2Witnesses at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact hw.1.1.1.1.1.1.1.1.1.2

/-- Scalar tail, hit: `"bc"` in `"aabc a"` is at offset 2. -/
theorem witness_tail_found :
    runTemplate (ctxOf [b, c]) [a, a, b, c, 32, a] 1 = some (specOn (ctxOf [b, c]) [a, a, b, c, 32, a] 1 6) ∧
    specOn (ctxOf [b, c]) [a, a, b, c, 32, a] 1 6 = 2#64 := by
  have hspec : specOn (ctxOf [b, c]) [a, a, b, c, 32, a] 1 6 = 2#64 := by decide +kernel
  refine ⟨?_, hspec⟩
  rw [hspec]; unfold runTemplate
  rcases checkAvx2Witnesses_true with ⟨prog, hdec, hw⟩
  rw [runCode_of_decode hdec]
  unfold checkAvx2Witnesses at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact hw.1.1.1.1.1.1.1.1.2

/-- Scalar tail, miss: `-2`. -/
theorem witness_tail_none :
    runTemplate (ctxOf [b, c]) [a, a, b, a] 1 = some (specOn (ctxOf [b, c]) [a, a, b, a] 1 4) ∧
    specOn (ctxOf [b, c]) [a, a, b, a] 1 4 = BitVec.ofInt 64 (-2) := by
  have hspec : specOn (ctxOf [b, c]) [a, a, b, a] 1 4 = BitVec.ofInt 64 (-2) := by decide +kernel
  refine ⟨?_, hspec⟩
  rw [hspec]; unfold runTemplate
  rcases checkAvx2Witnesses_true with ⟨prog, hdec, hw⟩
  rw [runCode_of_decode hdec]
  unfold checkAvx2Witnesses at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact hw.1.1.1.1.1.1.1.2

/-- A haystack shorter than the needle: `-2`. -/
theorem witness_haystack_shorter_than_needle :
    runTemplate (ctxOf [a, b, c]) [a, b] 1 = some (specOn (ctxOf [a, b, c]) [a, b] 1 2) ∧
    specOn (ctxOf [a, b, c]) [a, b] 1 2 = BitVec.ofInt 64 (-2) := by
  have hspec : specOn (ctxOf [a, b, c]) [a, b] 1 2 = BitVec.ofInt 64 (-2) := by decide +kernel
  refine ⟨?_, hspec⟩
  rw [hspec]; unfold runTemplate
  rcases checkAvx2Witnesses_true with ⟨prog, hdec, hw⟩
  rw [runCode_of_decode hdec]
  unfold checkAvx2Witnesses at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact hw.1.1.1.1.1.1.2

/-- Vector loop, hit in the second 32-byte step: `"z"` at offset 40 of 72 bytes. -/
theorem witness_vector_found :
    runTemplate (ctxOf [z]) (List.replicate 40 a ++ [z] ++ List.replicate 31 a) 1 =
      some (specOn (ctxOf [z]) (List.replicate 40 a ++ [z] ++ List.replicate 31 a) 1 72) ∧
    specOn (ctxOf [z]) (List.replicate 40 a ++ [z] ++ List.replicate 31 a) 1 72 = 40#64 := by
  have hspec : specOn (ctxOf [z]) (List.replicate 40 a ++ [z] ++ List.replicate 31 a) 1 72 = 40#64 := by
    decide +kernel
  refine ⟨?_, hspec⟩
  rw [hspec]; unfold runTemplate
  rcases checkAvx2Witnesses_true with ⟨prog, hdec, hw⟩
  rw [runCode_of_decode hdec]
  unfold checkAvx2Witnesses at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact hw.1.1.1.1.1.2

/-- Vector loop with a false candidate: `"aqb"` matches the first and last bytes of `"azb"` but
not the middle; the real match follows in the same 32-byte step. -/
theorem witness_vector_false_candidate_then_found :
    runTemplate (ctxOf [a, z, b]) ([a, q, b, a, z, b] ++ List.replicate 40 c) 1 =
      some (specOn (ctxOf [a, z, b]) ([a, q, b, a, z, b] ++ List.replicate 40 c) 1 46) ∧
    specOn (ctxOf [a, z, b]) ([a, q, b, a, z, b] ++ List.replicate 40 c) 1 46 = 3#64 := by
  have hspec : specOn (ctxOf [a, z, b]) ([a, q, b, a, z, b] ++ List.replicate 40 c) 1 46 = 3#64 := by
    decide +kernel
  refine ⟨?_, hspec⟩
  rw [hspec]; unfold runTemplate
  rcases checkAvx2Witnesses_true with ⟨prog, hdec, hw⟩
  rw [runCode_of_decode hdec]
  unfold checkAvx2Witnesses at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact hw.1.1.1.1.2

/-- Vector loop then scalar tail, hit in the tail: `"az"` at offset 69 of 72 bytes. -/
theorem witness_vector_then_tail_found :
    runTemplate (ctxOf [a, z]) (List.replicate 70 a ++ [z, a]) 1 =
      some (specOn (ctxOf [a, z]) (List.replicate 70 a ++ [z, a]) 1 72) ∧
    specOn (ctxOf [a, z]) (List.replicate 70 a ++ [z, a]) 1 72 = 69#64 := by
  have hspec : specOn (ctxOf [a, z]) (List.replicate 70 a ++ [z, a]) 1 72 = 69#64 := by decide +kernel
  refine ⟨?_, hspec⟩
  rw [hspec]; unfold runTemplate
  rcases checkAvx2Witnesses_true with ⟨prog, hdec, hw⟩
  rw [runCode_of_decode hdec]
  unfold checkAvx2Witnesses at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact hw.1.1.1.2

/-- Vector loop then scalar tail, no match anywhere: `-2`. -/
theorem witness_vector_none :
    runTemplate (ctxOf [z, z]) (List.replicate 70 a) 1 =
      some (specOn (ctxOf [z, z]) (List.replicate 70 a) 1 70) ∧
    specOn (ctxOf [z, z]) (List.replicate 70 a) 1 70 = BitVec.ofInt 64 (-2) := by
  have hspec : specOn (ctxOf [z, z]) (List.replicate 70 a) 1 70 = BitVec.ofInt 64 (-2) := by
    decide +kernel
  refine ⟨?_, hspec⟩
  rw [hspec]; unfold runTemplate
  rcases checkAvx2Witnesses_true with ⟨prog, hdec, hw⟩
  rw [runCode_of_decode hdec]
  unfold checkAvx2Witnesses at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact hw.1.1.2

/-- The longest needle (`L = 64`) equal to the whole haystack: offset 0. -/
theorem witness_needle_len_64 :
    runTemplate (ctxOf (List.replicate 63 a ++ [z])) (List.replicate 63 a ++ [z]) 1 =
      some (specOn (ctxOf (List.replicate 63 a ++ [z])) (List.replicate 63 a ++ [z]) 1 64) ∧
    specOn (ctxOf (List.replicate 63 a ++ [z])) (List.replicate 63 a ++ [z]) 1 64 = 0#64 := by
  have hspec : specOn (ctxOf (List.replicate 63 a ++ [z])) (List.replicate 63 a ++ [z]) 1 64 = 0#64 := by
    decide +kernel
  refine ⟨?_, hspec⟩
  rw [hspec]; unfold runTemplate
  rcases checkAvx2Witnesses_true with ⟨prog, hdec, hw⟩
  rw [runCode_of_decode hdec]
  unfold checkAvx2Witnesses at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact hw.1.2

/-! ## 8. Fail-closed controls -/

/-- The model checks every load: with the last haystack byte not readable, the run that needs
it is refused. (Same input as `witness_tail_none`, one readable byte fewer.) -/
theorem neg_read_past_readable_refused :
    runCode literalFindAvx2Bytes (ctxOf [b, c]) [a, a, b, a] 1 4 3 = none := by
  rcases checkAvx2Witnesses_true with ⟨prog, hdec, hw⟩
  rw [runCode_of_decode hdec]
  unfold checkAvx2Witnesses at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact hw.2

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
    specOn (ctxOf [b, c]) [a, a, b, a] 1 4 = BitVec.ofInt 64 (-2) := by
  have hdecRun : (decodeAvx2Program tamperedNotFoundBytes).map (fun prog =>
      runOnProg prog (ctxOf [b, c]) [a, a, b, a] 1 4 4 == some (BitVec.ofInt 64 (-3))) = some true := by
    decide +kernel
  have hspec : specOn (ctxOf [b, c]) [a, a, b, a] 1 4 = BitVec.ofInt 64 (-2) := by decide +kernel
  rcases option_map_eq_some_iff hdecRun with ⟨prog, hdec, hrun⟩
  refine ⟨by rw [hdec]; rfl, ?_, hspec⟩
  rw [runCode_of_decode hdec]
  exact beq_iff_eq.mp hrun

#print axioms literalFindAvx2Bytes_length
#print axioms literalFindAvx2_decodes
#print axioms literalFindAvx2_zero_writes_static
#print axioms literalFindAvx2_callee_saved_static
#print axioms avx2_zero_writes
#print axioms avx2_abi_preserved
#print axioms avx2_refuse_bad_op
#print axioms avx2_refuse_bad_len
#print axioms avx2_refuse_invalid_needle_len
#print axioms avx2_32B_window_reads_in_bounds
#print axioms avx2Mask2_getLsbD
#print axioms avx2_2byte_filter_complete
#print axioms avx2_inner_verify_iff_matchAt
#print axioms popcnt32_ctz_and_clear_lowest_bit
#print axioms avx2_window_first_match_sound
#print axioms avx2_first_match_sound
#print axioms neg_read_past_readable_refused
#print axioms neg_tampered_not_found_differs

end NobleLiteralFindAvx2ByteProof
