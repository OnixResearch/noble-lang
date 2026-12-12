import NobleBlocksMachine
import NobleBlocksRow
import NobleBlocksSum

set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem
open Packed (Cell Planes Chunk lane eqMask zero)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/-!
Universal symbolic execution of the arithmetic sites. These equations use
actual fetch/decode and do not assume successful execution, a particular
register assignment at entry, or a sample input. Commit additionally
requires all the machine checks in advance, including initialized spills.
-/
inductive Site where
  | tiny | odd | pairA | pairB | west | east | head | even | oddPair | extra | tail

def Site.pc : Site → Nat
  | .tiny => 0x194
  | .odd => 0x44e
  | .pairA => 0x4de
  | .pairB => 0x57f
  | .west => 0x671
  | .east => 0x6ef
  | .head => 0x8ec
  | .even => 0x9a9
  | .oddPair => 0xa69
  | .extra => 0xb4c
  | .tail => 0xc10

def siteAt : Nat → Option Site
  | 0x194 => some .tiny
  | 0x44e => some .odd
  | 0x4de => some .pairA
  | 0x57f => some .pairB
  | 0x671 => some .west
  | 0x6ef => some .east
  | 0x8ec => some .head
  | 0x9a9 => some .even
  | 0xa69 => some .oddPair
  | 0xb4c => some .extra
  | 0xc10 => some .tail
  | _ => none

structure Inputs where
  prev : Planes
  mask : W
  edge : W
  carry : W

def operands (s : Cpu) : Site → Inputs
  | .tiny => ⟨⟨s.r .r12, s.r .r8⟩, s.r .r9, 0, 0⟩
  | .odd => ⟨initial, s.r .r10, 0, 0⟩
  | .pairA => ⟨⟨s.r .r14, s.r .r9⟩, s.r .r10, 0, 0⟩
  | .pairB => ⟨⟨s.r .r13, s.r .r8⟩, s.r .r10, 0, 0⟩
  | .west => ⟨⟨s.r .r15, s.r .r8⟩, s.r .r10, 0, 0⟩
  | .east => ⟨⟨s.slot 0x08, s.r .r9⟩, s.r .r10, s.slot 0x18, s.slot 0x10⟩
  | .head => ⟨⟨s.r .r12, s.r .r8⟩, s.r .r9, 0, 0⟩
  | .even => ⟨⟨s.r .r15, s.r .r8⟩, s.r .rbx, s.slot 0x10, s.slot 0x18⟩
  | .oddPair => ⟨⟨s.r .r14, s.r .r8⟩, s.r .rsi, s.slot 0x38, s.slot 0x30⟩
  | .extra => ⟨⟨s.r .r12, s.r .r8⟩, s.r .r9, s.slot 0x10, s.slot 0x18⟩
  | .tail => ⟨⟨s.r .r13, s.r .r8⟩, s.r .r9, s.slot 0x10, s.slot 0x18⟩

def result (t : Cpu) : Site → Planes
  | .tiny => ⟨t.r .r12, t.r .r8⟩
  | .odd => ⟨t.r .r14, t.r .r9⟩
  | .pairA => ⟨t.r .r13, t.r .r8⟩
  | .pairB => ⟨t.r .r14, t.r .r9⟩
  | .west => ⟨t.slot 0x20, t.slot 0x28⟩
  | .east => ⟨t.slot 0x08, t.r .r9⟩
  | .head => ⟨t.r .rdi, t.r .r8⟩
  | .even => ⟨t.r .r12, t.r .r8⟩
  | .oddPair => ⟨t.r .rbx, t.r .r8⟩
  | .extra => ⟨t.r .rdi, t.r .r8⟩
  | .tail => ⟨t.r .rsi, t.r .r8⟩

-- The short and first-word paths omit the two incoming operations.
def kernel (i : Inputs) (useEdge : Bool) : Planes :=
  let u := i.prev.hi
  let g := u &&& i.mask
  let total := if useEdge then u + g + i.carry else u + g
  let e := i.prev.lo ||| u
  let k := total ^^^ u
  let q := e &&& (k ||| i.mask)
  let a := e ^^^ q
  let shifted := (u ^^^ q) <<< 1
  let v := if useEdge then shifted ||| i.edge else shifted
  ⟨v ^^^ a, (k ^^^ g) ||| (v &&& a)⟩

def formula (site : Site) (i : Inputs) : Planes :=
  match site with
  | .odd => first i.mask
  | .tiny | .pairA | .pairB | .west | .head => kernel i false
  | .east | .even | .oddPair | .extra | .tail => kernel i true

theorem site_effect (a : Call) (s : Cpu) (site : Site) :
    result (tick a site.pc s) site = formula site (operands s site) := by
  cases site <;> rfl

-- The carry/edge slots consumed by the next word are also outputs of
-- the actual code. No outgoing edge is needed at the last word.
def outgoing (t : Cpu) : Site → Option (W × W)
  | .west => some (t.slot 0x18, t.slot 0x10)
  | .head | .oddPair | .extra => some (t.slot 0x10, t.slot 0x18)
  | .even => some (t.slot 0x38, t.slot 0x30)
  | _ => none

def expectedEdge (i : Inputs) (useEdge : Bool) : W × W :=
  let u := i.prev.hi
  let g := u &&& i.mask
  let total := if useEdge then u + g + i.carry else u + g
  let v := (total ^^^ u) ||| i.mask
  let q := (i.prev.lo ||| u) &&& v
  ((u ^^^ q) >>> 63, (u &&& v) >>> 63)

theorem edge_effect (a : Call) (s : Cpu) (site : Site) :
    outgoing (tick a site.pc s) site = match site with
    | .west | .head => some (expectedEdge (operands s site) false)
    | .even | .oddPair | .extra => some (expectedEdge (operands s site) true)
    | _ => none := by
  cases site <;> rfl

private theorem top_bit (x : Word) : x >>> 63 = inject (x.getLsbD 63) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases hz : j = 0
  · simp [hz, inject]
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge x _ (by omega)]
  simp [inject, hz]

def bits (c : Cell) : W × W := (inject c.lo, inject c.hi)

def follows (v : Planes) (m : Word) (c : Cell) := emit (scan v m c.hi) c.lo

private theorem starts_zero {c : Cell} (h : (0, 0) = bits c) : c = zero := by
  obtain ⟨l,u⟩ := c
  cases l <;> cases u <;> simp [bits, inject, zero] at *

private theorem head_eq (v : Planes) (m : Word) (c : Cell) (h : (0, 0) = bits c) :
    kernel ⟨v, m, 0, 0⟩ false = follows v m c := by
  rw [starts_zero h]
  simp [kernel, follows, scan, emit, shiftIn, zero, inject]

private theorem rest_eq (v : Planes) (m e k : Word) (c : Cell) (h : (e,k) = bits c) :
    kernel ⟨v, m, e, k⟩ true = follows v m c := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  simp [kernel, follows, scan, emit, shiftIn]

private theorem edge_eq (v : Planes) (m e k : Word) (c : Cell) (h : (e,k) = bits c) :
    expectedEdge ⟨v, m, e, k⟩ true = bits (lane (scan v m c.hi).r 63) := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  simp only [expectedEdge, top_bit, bits, scan, lane, ↓reduceIte]

private theorem edge_head (v : Planes) (m : Word) (c : Cell) (h : (0,0) = bits c) :
    expectedEdge ⟨v, m, 0, 0⟩ false = bits (lane (scan v m c.hi).r 63) := by
  rw [starts_zero h]
  simpa [expectedEdge, zero, bits, inject] using edge_eq v m 0 0 zero rfl

theorem native_edge (a : Call) (s : Cpu) (site : Site) (c : Cell)
    (h : ((operands s site).edge, (operands s site).carry) = bits c)
    (e : W × W) (out : outgoing (tick a site.pc s) site = some e) :
    e = bits (lane (scan (operands s site).prev (operands s site).mask c.hi).r 63) := by
  rw [edge_effect] at out
  cases site <;> simp only [reduceCtorEq, Option.some.injEq] at out <;> try contradiction
  all_goals rw [← out]
  · exact edge_head _ _ _ h
  · exact edge_head _ _ _ h
  · exact edge_eq _ _ _ _ _ h
  · exact edge_eq _ _ _ _ _ h
  · exact edge_eq _ _ _ _ _ h

theorem native_update (a : Call) (s : Cpu) (site : Site) (c : Cell)
    (h : ((operands s site).edge, (operands s site).carry) = bits c) :
    result (tick a site.pc s) site = follows (operands s site).prev (operands s site).mask c := by
  rw [site_effect]
  cases site
  · exact head_eq _ _ _ h
  · rw [starts_zero h]; exact first_ok _
  · exact head_eq _ _ _ h
  · exact head_eq _ _ _ h
  · exact head_eq _ _ _ h
  · exact rest_eq _ _ _ _ _ h
  · exact head_eq _ _ _ h
  · exact rest_eq _ _ _ _ _ h
  · exact rest_eq _ _ _ _ _ h
  · exact rest_eq _ _ _ _ _ h
  · exact rest_eq _ _ _ _ _ h

theorem reduce_effect (a : Call) (s : Cpu) :
    (tick a 0xd2e s).r .rsi = s.r .rsi + swar (s.r .r10) (s.r .r11) := by rfl

theorem finish_effect (a : Call) (s : Cpu) :
    (tick a 0xe33 (tick a 0xe2c s)).r .rax = s.r .rsi := by rfl

theorem empty_effect (a : Call) (s : Cpu) :
    (tick a 0xe33 (tick a 0x073 s)).r .rax = s.slot 0xb8 := by rfl

end NobleByteLev.Blocks.Native
