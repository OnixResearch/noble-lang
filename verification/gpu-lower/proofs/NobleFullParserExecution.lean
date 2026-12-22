import NobleFullParserRefinement
import X86_64RegAllocLinkedSem

/-! Byte-level witnesses, distinct from the register-word gate certificates.
The executable test and the kernel theorem use the same decoder and postcondition.
`check_sound` is per input: evaluating the test on a corpus is not a proof of
`Universal` and cannot authorize a T1 claim.

Honest Scope Note (`entry` / `Universal`):
`Universal` quantifies universally over ALL `op : BitVec 64`, ALL `input : List UInt8`
with `input.length ≤ 4097`, and ALL arbitrary initial stack memories `stack : Mem`,
while instantiating the caller ABI harness at fixed concrete pointers (`rdi = 0x10000`,
`rsi = 0x20000`, `rsp0 = 0x80008`, `retAddr = 0x90000`), fixed initial callee-saved /
scratch register values (`rax0..r15_0`, initial flags `false`), and `0xAA` canary fill
for uninitialized memory outside `input`. Generalizing to arbitrary symbolic `MemAbiInitState`
pointers/registers is outside the current `Universal` statement. -/
namespace NobleFullParserExecution
open NobleFullParserRefinement
open NobleParseFastByteProof (http1ReqParseSpec dnsWireParseSpec dnsValidQueryPkt dnsSelfLoopPkt)
open NobleMemSem (Mem MemRange)
open X86_64MemSem (MemAbiInitState)
open X86_64RegAllocLinkedSem (RALinkedState mkInitialRAState)
open X86_64RegAllocSem (readMem64Le)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

inductive Parser where | http | dns

def Parser.code : Parser → List UInt8
  | .http => http1ShippedBytes
  | .dns => dnsShippedBytes

-- Frame below entry RSP, excluding the caller-provided return address.
def Parser.stack : Parser → Nat
  | .http => 256
  | .dns => 160

def Parser.spec : Parser → Int → List Nat → Int
  | .http => http1ReqParseSpec
  | .dns => dnsWireParseSpec

def Parser.outputs : Parser → Int → List Nat → Option ParserOutputs
  | .http => http1ReqParseOutputs
  | .dns => dnsWireParseOutputs

-- The input is read-only. The four 64-bit result words are the entire writable heap.
def writable : List MemRange := [(0x10000#64, 32#64)]

def entry (op : BitVec 64) (input : List UInt8) : MemAbiInitState where
  rdi := 0x10000#64
  rsi := 0x20000#64
  rdx := op
  rcx := BitVec.ofNat 64 input.length
  rax0 := 0xa5#64
  rbx0 := 1#64
  rbp0 := 2#64
  r8_0 := 3#64
  r9_0 := 4#64
  r10_0 := 5#64
  r11_0 := 6#64
  r12_0 := 7#64
  r13_0 := 8#64
  r14_0 := 9#64
  r15_0 := 10#64
  zf0 := false
  sf0 := false
  of0 := false
  cf0 := false
  rsp0 := 0x80008#64
  retAddr := 0x90000#64
  mem0 := fun a => input.getD (a - 0x20000#64).toNat 0xaa
  readable := (0x20000#64, BitVec.ofNat 64 input.length) :: writable

def expectedWords (out : Option ParserOutputs) : List (BitVec 64) :=
  match out with
  | none => List.replicate 4 0xaaaaaaaaaaaaaaaa#64
  | some v => [BitVec.ofInt 64 v.rc, BitVec.ofNat 64 v.w1,
      BitVec.ofNat 64 v.w2, BitVec.ofNat 64 v.w3]

def words (m : Mem) : List (BitVec 64) :=
  [readMem64Le m 0x10000#64, readMem64Le m 0x10008#64,
   readMem64Le m 0x10010#64, readMem64Le m 0x10018#64]

def returned (s : RALinkedState) (init : MemAbiInitState) (bound : Nat) : Bool :=
  s.retPc == init.retAddr && s.regs .rsp == init.rsp0 + 8#64 && s.stackDepth == 0 &&
  s.peakStack ≤ bound && s.regs .rbx == init.rbx0 && s.regs .rbp == init.rbp0 &&
  s.regs .r12 == init.r12_0 && s.regs .r13 == init.r13_0 &&
  s.regs .r14 == init.r14_0 && s.regs .r15 == init.r15_0

-- The optimized full parsers also use folded compares, base+displacement
-- loads and fixed-offset output stores. Do not expand them into register
-- instructions: doing so would introduce scratch-register clobbers.
open X86_64RegAllocSem (Gpr leBytesToU32 flagsOfSub updateReg writeMem64Le)
open X86_64RegAllocLinkedSem (decodeLinkedAt stepRANonCall)

def sx8 (b : UInt8) : BitVec 64 := b.toBitVec.signExtend 64

def extension (bs : List UInt8) (rr : List MemRange) (s : RALinkedState) : Option RALinkedState :=
  let cmp := fun (disp imm : BitVec 64) (len : Nat) =>
    let addr := s.regs .rbp + disp
    if NobleMemSem.inAnyRangeSpanB addr 8 [(s.regs .rsp, BitVec.ofNat 64 s.stackDepth)] then
      some { s with flags := flagsOfSub (readMem64Le s.mem addr) imm, pc := s.pc + len }
    else none
  let store := fun (disp : BitVec 64) (len : Nat) =>
    let addr := s.regs .rdi + disp
    if NobleMemSem.inAnyRangeSpanB addr 8 writable then
      some { s with mem := writeMem64Le s.mem addr (s.regs .rax), pc := s.pc + len }
    else none
  match bs with
  | 0x48 :: 0x83 :: 0x7d :: d :: v :: _ => cmp (sx8 d) (sx8 v) 5
  | 0x48 :: 0x83 :: 0xbd :: a :: b :: c :: d :: v :: _ =>
    cmp ((leBytesToU32 a b c d).signExtend 64) (sx8 v) 8
  | 0x48 :: 0x81 :: 0xbd :: a :: b :: c :: d :: i :: j :: k :: l :: _ =>
    cmp ((leBytesToU32 a b c d).signExtend 64) ((leBytesToU32 i j k l).signExtend 64) 11
  -- MOVZX r32, byte [base + index] without REX. decodeSibIdx handles the
  -- optional displacement and no-index sentinel; require unit scale here.
  | 0x0f :: 0xb6 :: modrm :: sib :: tail => do
    guard (sib >>> 6 == 0)
    let (dst, base, idx, len) ← X86_64RegAllocLinkedSem.decodeSibIdx false false false (modrm :: sib :: tail)
    stepRANonCall rr writable (.loadMemSub .u8 dst base idx) s (s.pc + 2 + len)
  | 0x44 :: 0x0f :: 0xb6 :: modrm :: d :: _ => do
    guard (modrm &&& 0xc7 == 0x47)
    let dst ← Gpr.ofExtLow3 true ((modrm >>> 3) &&& 7)
    let addr := s.regs .rdi + sx8 d
    guard (NobleMemSem.inAnyRangeSpanB addr 1 rr)
    return { s with regs := updateReg s.regs dst ((s.mem addr).toBitVec.zeroExtend 64), pc := s.pc + 5 }
  | 0x48 :: 0x89 :: 0x07 :: _ => store 0#64 3
  | 0x48 :: 0x89 :: 0x47 :: d :: _ => store (sx8 d) 4
  | _ => none

def step (p : Parser) (rr : List MemRange) (s : RALinkedState) : Option RALinkedState :=
  match decodeLinkedAt p.code s.pc with
  | some (inst, next) => stepRANonCall rr writable inst s next
  | none => extension (p.code.drop s.pc) rr s

inductive Exec (p : Parser) (rr : List MemRange) : Nat → RALinkedState → RALinkedState → Prop where
  | ret {s : RALinkedState} : s.halted = true → Exec p rr 0 s s
  | cons {s t u : RALinkedState} {n : Nat} : s.halted = false → step p rr s = some t → Exec p rr n t u → Exec p rr (n+1) s u

open X86_64RegAllocSem (writeMem64Le_outside)
open X86_64RegAllocLinkedSem (LinkedX86Inst)

-- Skip all eight equality tests on a miss. Bit-vector subtraction also
-- handles wraparound, including at the end of the address space.
private def put (m : Mem) (a v : BitVec 64) : Mem := fun x =>
  if (x - a).toNat < 8 then writeMem64Le m a v x else m x

private theorem put_eq (m : Mem) (a v : BitVec 64) : put m a v = writeMem64Le m a v := by
  funext x
  unfold put
  split
  · rfl
  · rename_i h
    symm
    apply writeMem64Le_outside
    intro k hk he
    rw [he, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at h
    exact h hk

-- Stack spill chains dominate the kernel reduction cost of long parser runs.
private def replayInst (rr : List MemRange) (i : LinkedX86Inst) (s : RALinkedState) (pc : Nat) :=
  let spill := fun (d : Nat) (r : Gpr) =>
    some {s with mem := put s.mem (s.regs .rbp - BitVec.ofNat 64 d) (s.regs r), pc := pc}
  match i with
  | .base (.storeSpill d r) => spill d.toNat r
  | .storeSpillNeg128 r => spill 128 r
  | .storeSpill32 d r => spill d r
  | _ => stepRANonCall rr writable i s pc

private theorem replayInst_eq (rr i s pc) : replayInst rr i s pc = stepRANonCall rr writable i s pc := by
  unfold replayInst
  dsimp only
  split <;> simp only [put_eq] <;> rfl

-- Avoid a linear scan from byte zero at every fetch. The cursor must
-- coincide with the suffix at the actual PC, including after jumps.
private def fetch (cs : List UInt8) (rr : List MemRange) (s : RALinkedState) :=
  match X86_64RegAllocLinkedSem.decodeLinkedPrefix cs with
  | some (inst, len) => replayInst rr inst s (s.pc + len)
  | none => extension cs rr s

private def cursor (p : Parser) (rr : List MemRange) :
    Nat → RALinkedState → List UInt8 → Option RALinkedState
  | 0, s, _ => if s.halted then some s else none
  | n+1, s, cs => if s.halted then some s else
    match fetch cs rr s with
    | some t => cursor p rr n t (if s.pc ≤ t.pc then cs.drop (t.pc - s.pc) else p.code.drop t.pc)
    | none => none

private theorem cursor_sound {p rr n s u cs} (suffix : cs = p.code.drop s.pc)
    (ok : cursor p rr n s cs = some u) :
    u.halted = true ∧ ∃ k ≤ n, Exec p rr k s u := by
  induction n generalizing s cs with
  | zero =>
    rw [cursor] at ok
    split at ok
    · rename_i h; cases ok; exact ⟨h, 0, Nat.le_refl _, .ret h⟩
    · contradiction
  | succ n ih =>
    rw [cursor] at ok
    split at ok
    · rename_i h; cases ok; exact ⟨h, 0, Nat.zero_le _, .ret h⟩
    · rename_i live
      split at ok
      · rename_i t ht
        have atPc : fetch cs rr s = step p rr s := by
          rw [suffix]; unfold fetch step decodeLinkedAt
          cases X86_64RegAllocLinkedSem.decodeLinkedPrefix (p.code.drop s.pc) with
          | none => rfl
          | some pair => cases pair; exact replayInst_eq ..
        have next : (if s.pc ≤ t.pc then cs.drop (t.pc - s.pc) else p.code.drop t.pc) =
            p.code.drop t.pc := by
          split
          · rename_i le; rw [suffix, List.drop_drop, Nat.add_sub_of_le le]
          · rfl
        obtain ⟨h, k, hk, ex⟩ := ih next ok
        rw [atPc] at ht
        exact ⟨h, k+1, Nat.succ_le_succ hk, .cons (by simpa using live) ht ex⟩
      · contradiction

def run (p : Parser) (rr : List MemRange) (n : Nat) (s : RALinkedState) :=
  cursor p rr n s (p.code.drop s.pc)

theorem run_sound {p rr n s u} (ok : run p rr n s = some u) :
    u.halted = true ∧ ∃ k ≤ n, Exec p rr k s u := cursor_sound rfl ok

def check (p : Parser) (op : BitVec 64) (input : List UInt8) (stack : Mem) (fuel : Nat) : Bool :=
  let i := entry op input
  let bytes := input.map UInt8.toNat
  match run p i.readable fuel (mkInitialRAState i p.stack stack) with
  | none => false
  | some s => returned s i p.stack &&
      decide (s.regs .rax = BitVec.ofInt 64 (p.spec op.toInt bytes)) &&
      decide (words s.mem = expectedWords (p.outputs op.toInt bytes))

def Refines (p : Parser) (op : BitVec 64) (input : List UInt8) (stack : Mem) (fuel : Nat) : Prop :=
  let i := entry op input
  let bytes := input.map UInt8.toNat
  ∃ n s, n ≤ fuel ∧
    Exec p i.readable n (mkInitialRAState i p.stack stack) s ∧
    s.halted = true ∧ returned s i p.stack = true ∧
    s.regs .rax = BitVec.ofInt 64 (p.spec op.toInt bytes) ∧
    words s.mem = expectedWords (p.outputs op.toInt bytes)

theorem check_sound (p : Parser) (op : BitVec 64) (input : List UInt8) (stack : Mem) (fuel : Nat)
    (h : check p op input stack fuel = true) : Refines p op input stack fuel := by
  simp only [check] at h
  split at h
  · contradiction
  · rename_i s he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hh, n, hn, hx⟩ := run_sound he
    exact ⟨n, s, hn, hx, hh, h.1.1, h.1.2, h.2⟩

/-- No free `Exec`, artifact or spec parameters. This requires execution even for
    wrong-op and length refusals, with the untouched `0xAA` canary in all four output words.
    Scope: universally quantified over all `op`, all `input` (`≤ 4097` B), and all `stack : Mem`,
    under the fixed ABI harness `entry` (fixed `%rdi`/`%rsi`/`%rsp0`/`retAddr`, fixed initial
    register values `rax0..r15_0` and flags, and `0xAA` heap canary fill outside `input`). -/
def Universal (p : Parser) : Prop :=
  ∀ (op : BitVec 64) (input : List UInt8) (stack : Mem), input.length ≤ 4097 →
    ∃ fuel, Refines p op input stack fuel

def kat (p : Parser) (xs : List Nat) : Bool :=
  check p 1#64 (xs.map UInt8.ofNat) (fun _ => 0xa5) 20000

-- Concrete witnesses for both outcomes. The reduction is checked by the
-- kernel, unlike the additional interpreter regressions below.
def ExampleRun (p : Parser) (xs : List Nat) :=
  Refines p 1#64 (xs.map UInt8.ofNat) (fun _ => 0xa5) 20000

theorem dns_accept : ExampleRun .dns dnsHeaderOnlyPkt :=
  check_sound _ _ _ _ _ (by decide +kernel)
theorem dns_reject : ExampleRun .dns dnsSelfLoopPkt :=
  check_sound _ _ _ _ _ (by decide +kernel)
theorem http_accept : ExampleRun .http http1NoHeaderBytes :=
  check_sound _ _ _ _ _ (by decide +kernel)
theorem http_reject : ExampleRun .http http1BadVersionBytes :=
  check_sound _ _ _ _ _ (by decide +kernel)

-- Run these under the Lean interpreter. They are deliberately not axioms.
#guard kat .http http1PostClBytes
#guard kat .http http1ClTeBytes
#guard kat .dns dnsValidQueryPkt
#guard kat .dns dnsTruncatedPtrPkt
#guard !(check .dns 1#64 (dnsValidQueryPkt.map UInt8.ofNat) (fun _ => 0xa5) 1)

#guard check .http 0#64 [] (fun _ => 0x55) 100
#guard check .dns 1#64 [] (fun _ => 0x55) 100

end NobleFullParserExecution

#print axioms NobleFullParserExecution.run_sound
#print axioms NobleFullParserExecution.check_sound
