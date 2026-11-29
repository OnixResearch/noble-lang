/-
Extended algebraic certificates (`ngraph-cert/3`) for pure, total `I64` DAG rewrites.

This module extends `NobleFoundation.GraphRewrite` without modifying `ngraph-cert/0..2`,
proving wrapping `BitVec 64` soundness for constant sub/mul folding, right/left neutral
elements, zero absorption, self-subtraction cancellation, commutativity, `x * 2 <-> x + x`
strength reduction, and common-subexpression sharing (`ShareDuplicate`).

All theorems hold under strict Lean 4.35 axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`. Traps, effects, `F32`, and unguarded partial operations are outside this
slice; guard-scoped rewrites remain in `NobleFoundation.GuardedRewrite`.
-/
import NobleFoundation.GraphRewrite

namespace NobleFoundation.GraphRewriteAlgebra

open NobleFoundation.PackedSchedule
open NobleFoundation.GraphRewrite

/-- Helper: unpack `value` one step at `index`. -/
private theorem value_eq_evalStep (graph : Graph) (inputs : Nat → BitVec 64) (index : Nat) :
    value graph inputs index = evalStep graph (valuesUpTo graph inputs index) inputs index := by
  simp [value, valuesUpTo]

/-- Constant folding for wrapping subtraction. -/
theorem fold_sub_constants (graph : Graph) (hwf : WellFormed graph)
    (inputs : Nat → BitVec 64) (index first second : Nat) (x y : BitVec 64)
    (hnode : graph.node index = .sub first second)
    (hfirst : graph.node first = .constant x)
    (hsecond : graph.node second = .constant y) :
    value graph inputs index = some (.i64 (x - y)) := by
  rw [value_eq_evalStep]
  have hfirst_val : valuesUpTo graph inputs index first = some (.i64 x) := by
    rw [valuesUpTo_eq_value graph inputs index first
      (hwf.2 index first (by simp [hnode, Node.operands]))]
    exact constant_value graph inputs first x hfirst
  have hsecond_val : valuesUpTo graph inputs index second = some (.i64 y) := by
    rw [valuesUpTo_eq_value graph inputs index second
      (hwf.2 index second (by simp [hnode, Node.operands]))]
    exact constant_value graph inputs second y hsecond
  simp [evalStep, hnode, hfirst_val, hsecond_val]

/-- Constant folding for wrapping multiplication. -/
theorem fold_mul_constants (graph : Graph) (hwf : WellFormed graph)
    (inputs : Nat → BitVec 64) (index first second : Nat) (x y : BitVec 64)
    (hnode : graph.node index = .mul first second)
    (hfirst : graph.node first = .constant x)
    (hsecond : graph.node second = .constant y) :
    value graph inputs index = some (.i64 (x * y)) := by
  rw [value_eq_evalStep]
  have hfirst_val : valuesUpTo graph inputs index first = some (.i64 x) := by
    rw [valuesUpTo_eq_value graph inputs index first
      (hwf.2 index first (by simp [hnode, Node.operands]))]
    exact constant_value graph inputs first x hfirst
  have hsecond_val : valuesUpTo graph inputs index second = some (.i64 y) := by
    rw [valuesUpTo_eq_value graph inputs index second
      (hwf.2 index second (by simp [hnode, Node.operands]))]
    exact constant_value graph inputs second y hsecond
  simp [evalStep, hnode, hfirst_val, hsecond_val]

/-- Right zero identity for addition: `x + 0 = x`. -/
theorem neutral_add_right (graph : Graph) (hwf : WellFormed graph)
    (inputs : Nat → BitVec 64) (index first second : Nat) (x : BitVec 64)
    (hnode : graph.node index = .add first second)
    (hsecond : graph.node second = .constant 0)
    (hfirst : value graph inputs first = some (.i64 x)) :
    value graph inputs index = some (.i64 x) := by
  have hfirst_val : valuesUpTo graph inputs index first = some (.i64 x) := by
    rw [valuesUpTo_eq_value graph inputs index first
      (hwf.2 index first (by simp [hnode, Node.operands]))]
    exact hfirst
  have hsecond_val : valuesUpTo graph inputs index second = some (.i64 0) := by
    rw [valuesUpTo_eq_value graph inputs index second
      (hwf.2 index second (by simp [hnode, Node.operands]))]
    exact constant_value graph inputs second 0 hsecond
  simp [value, valuesUpTo, evalStep, hnode, hfirst_val, hsecond_val, BitVec.add_zero]

/-- Right zero identity for subtraction: `x - 0 = x`. -/
theorem neutral_sub_right (graph : Graph) (hwf : WellFormed graph)
    (inputs : Nat → BitVec 64) (index first second : Nat) (x : BitVec 64)
    (hnode : graph.node index = .sub first second)
    (hsecond : graph.node second = .constant 0)
    (hfirst : value graph inputs first = some (.i64 x)) :
    value graph inputs index = some (.i64 x) := by
  have hfirst_val : valuesUpTo graph inputs index first = some (.i64 x) := by
    rw [valuesUpTo_eq_value graph inputs index first
      (hwf.2 index first (by simp [hnode, Node.operands]))]
    exact hfirst
  have hsecond_val : valuesUpTo graph inputs index second = some (.i64 0) := by
    rw [valuesUpTo_eq_value graph inputs index second
      (hwf.2 index second (by simp [hnode, Node.operands]))]
    exact constant_value graph inputs second 0 hsecond
  simp [value, valuesUpTo, evalStep, hnode, hfirst_val, hsecond_val, BitVec.sub_zero]

/-- Left one identity for multiplication: `1 * y = y`. -/
theorem neutral_mul_left (graph : Graph) (hwf : WellFormed graph)
    (inputs : Nat → BitVec 64) (index first second : Nat) (y : BitVec 64)
    (hnode : graph.node index = .mul first second)
    (hfirst : graph.node first = .constant 1)
    (hsecond : value graph inputs second = some (.i64 y)) :
    value graph inputs index = some (.i64 y) := by
  have hfirst_val : valuesUpTo graph inputs index first = some (.i64 1) := by
    rw [valuesUpTo_eq_value graph inputs index first
      (hwf.2 index first (by simp [hnode, Node.operands]))]
    exact constant_value graph inputs first 1 hfirst
  have hsecond_val : valuesUpTo graph inputs index second = some (.i64 y) := by
    rw [valuesUpTo_eq_value graph inputs index second
      (hwf.2 index second (by simp [hnode, Node.operands]))]
    exact hsecond
  simp [value, valuesUpTo, evalStep, hnode, hfirst_val, hsecond_val, BitVec.one_mul]

/-- Left zero absorption for total `I64` multiplication: `0 * y = 0`. -/
theorem absorb_mul_zero_left (graph : Graph) (hwf : WellFormed graph)
    (inputs : Nat → BitVec 64) (index first second : Nat) (y : BitVec 64)
    (hnode : graph.node index = .mul first second)
    (hfirst : graph.node first = .constant 0)
    (hsecond : value graph inputs second = some (.i64 y)) :
    value graph inputs index = some (.i64 0) := by
  have hfirst_val : valuesUpTo graph inputs index first = some (.i64 0) := by
    rw [valuesUpTo_eq_value graph inputs index first
      (hwf.2 index first (by simp [hnode, Node.operands]))]
    exact constant_value graph inputs first 0 hfirst
  have hsecond_val : valuesUpTo graph inputs index second = some (.i64 y) := by
    rw [valuesUpTo_eq_value graph inputs index second
      (hwf.2 index second (by simp [hnode, Node.operands]))]
    exact hsecond
  simp [value, valuesUpTo, evalStep, hnode, hfirst_val, hsecond_val, BitVec.zero_mul]

/-- Right zero absorption for total `I64` multiplication: `x * 0 = 0`. -/
theorem absorb_mul_zero_right (graph : Graph) (hwf : WellFormed graph)
    (inputs : Nat → BitVec 64) (index first second : Nat) (x : BitVec 64)
    (hnode : graph.node index = .mul first second)
    (hsecond : graph.node second = .constant 0)
    (hfirst : value graph inputs first = some (.i64 x)) :
    value graph inputs index = some (.i64 0) := by
  have hfirst_val : valuesUpTo graph inputs index first = some (.i64 x) := by
    rw [valuesUpTo_eq_value graph inputs index first
      (hwf.2 index first (by simp [hnode, Node.operands]))]
    exact hfirst
  have hsecond_val : valuesUpTo graph inputs index second = some (.i64 0) := by
    rw [valuesUpTo_eq_value graph inputs index second
      (hwf.2 index second (by simp [hnode, Node.operands]))]
    exact constant_value graph inputs second 0 hsecond
  simp [value, valuesUpTo, evalStep, hnode, hfirst_val, hsecond_val, BitVec.mul_zero]

/-- Self-subtraction cancellation for total `I64`: `x - x = 0`. -/
theorem cancel_sub_self (graph : Graph) (hwf : WellFormed graph)
    (inputs : Nat → BitVec 64) (index operand : Nat) (x : BitVec 64)
    (hnode : graph.node index = .sub operand operand)
    (hop : value graph inputs operand = some (.i64 x)) :
    value graph inputs index = some (.i64 0) := by
  have hop_val : valuesUpTo graph inputs index operand = some (.i64 x) := by
    rw [valuesUpTo_eq_value graph inputs index operand
      (hwf.2 index operand (by simp [hnode, Node.operands]))]
    exact hop
  simp [value, valuesUpTo, evalStep, hnode, hop_val, BitVec.sub_self]

/-- Commutativity of `BitVec 64` addition at a graph node. -/
theorem add_comm_node (graph₁ graph₂ : Graph) (hwf₁ : WellFormed graph₁) (hwf₂ : WellFormed graph₂)
    (inputs : Nat → BitVec 64) (index first second : Nat) (x y : BitVec 64)
    (hnode₁ : graph₁.node index = .add first second)
    (hnode₂ : graph₂.node index = .add second first)
    (hfirst₁ : value graph₁ inputs first = some (.i64 x))
    (hsecond₁ : value graph₁ inputs second = some (.i64 y))
    (hfirst₂ : value graph₂ inputs first = some (.i64 x))
    (hsecond₂ : value graph₂ inputs second = some (.i64 y)) :
    value graph₁ inputs index = value graph₂ inputs index := by
  have hf₁ : valuesUpTo graph₁ inputs index first = some (.i64 x) := by
    rw [valuesUpTo_eq_value graph₁ inputs index first
      (hwf₁.2 index first (by simp [hnode₁, Node.operands]))]
    exact hfirst₁
  have hs₁ : valuesUpTo graph₁ inputs index second = some (.i64 y) := by
    rw [valuesUpTo_eq_value graph₁ inputs index second
      (hwf₁.2 index second (by simp [hnode₁, Node.operands]))]
    exact hsecond₁
  have hf₂ : valuesUpTo graph₂ inputs index first = some (.i64 x) := by
    rw [valuesUpTo_eq_value graph₂ inputs index first
      (hwf₂.2 index first (by simp [hnode₂, Node.operands]))]
    exact hfirst₂
  have hs₂ : valuesUpTo graph₂ inputs index second = some (.i64 y) := by
    rw [valuesUpTo_eq_value graph₂ inputs index second
      (hwf₂.2 index second (by simp [hnode₂, Node.operands]))]
    exact hsecond₂
  simp [value, valuesUpTo, evalStep, hnode₁, hnode₂, hf₁, hs₁, hf₂, hs₂, BitVec.add_comm]

/-- Commutativity of `BitVec 64` multiplication at a graph node. -/
theorem mul_comm_node (graph₁ graph₂ : Graph) (hwf₁ : WellFormed graph₁) (hwf₂ : WellFormed graph₂)
    (inputs : Nat → BitVec 64) (index first second : Nat) (x y : BitVec 64)
    (hnode₁ : graph₁.node index = .mul first second)
    (hnode₂ : graph₂.node index = .mul second first)
    (hfirst₁ : value graph₁ inputs first = some (.i64 x))
    (hsecond₁ : value graph₁ inputs second = some (.i64 y))
    (hfirst₂ : value graph₂ inputs first = some (.i64 x))
    (hsecond₂ : value graph₂ inputs second = some (.i64 y)) :
    value graph₁ inputs index = value graph₂ inputs index := by
  have hf₁ : valuesUpTo graph₁ inputs index first = some (.i64 x) := by
    rw [valuesUpTo_eq_value graph₁ inputs index first
      (hwf₁.2 index first (by simp [hnode₁, Node.operands]))]
    exact hfirst₁
  have hs₁ : valuesUpTo graph₁ inputs index second = some (.i64 y) := by
    rw [valuesUpTo_eq_value graph₁ inputs index second
      (hwf₁.2 index second (by simp [hnode₁, Node.operands]))]
    exact hsecond₁
  have hf₂ : valuesUpTo graph₂ inputs index first = some (.i64 x) := by
    rw [valuesUpTo_eq_value graph₂ inputs index first
      (hwf₂.2 index first (by simp [hnode₂, Node.operands]))]
    exact hfirst₂
  have hs₂ : valuesUpTo graph₂ inputs index second = some (.i64 y) := by
    rw [valuesUpTo_eq_value graph₂ inputs index second
      (hwf₂.2 index second (by simp [hnode₂, Node.operands]))]
    exact hsecond₂
  simp [value, valuesUpTo, evalStep, hnode₁, hnode₂, hf₁, hs₁, hf₂, hs₂, BitVec.mul_comm]

/-- Wrapping `BitVec 64` strength-reduction lemma: `x * 2 = x + x`. -/
theorem bitvec64_mul_two (x : BitVec 64) : x * 2#64 = x + x := by
  have htwo : 2#64 = 1#64 + 1#64 := rfl
  rw [htwo, BitVec.mul_add, BitVec.mul_one]

/-- Strength reduction: `mul x (const 2)` equals `add x x`. -/
theorem mul_two_to_add (graph₁ graph₂ : Graph) (hwf₁ : WellFormed graph₁) (hwf₂ : WellFormed graph₂)
    (inputs : Nat → BitVec 64) (index operand twoNode : Nat) (x : BitVec 64)
    (hnode₁ : graph₁.node index = .mul operand twoNode)
    (htwo : graph₁.node twoNode = .constant 2)
    (hnode₂ : graph₂.node index = .add operand operand)
    (hop₁ : value graph₁ inputs operand = some (.i64 x))
    (hop₂ : value graph₂ inputs operand = some (.i64 x)) :
    value graph₁ inputs index = value graph₂ inputs index := by
  have hop₁' : valuesUpTo graph₁ inputs index operand = some (.i64 x) := by
    rw [valuesUpTo_eq_value graph₁ inputs index operand
      (hwf₁.2 index operand (by simp [hnode₁, Node.operands]))]
    exact hop₁
  have htwo' : valuesUpTo graph₁ inputs index twoNode = some (.i64 2) := by
    rw [valuesUpTo_eq_value graph₁ inputs index twoNode
      (hwf₁.2 index twoNode (by simp [hnode₁, Node.operands]))]
    exact constant_value graph₁ inputs twoNode 2 htwo
  have hop₂' : valuesUpTo graph₂ inputs index operand = some (.i64 x) := by
    rw [valuesUpTo_eq_value graph₂ inputs index operand
      (hwf₂.2 index operand (by simp [hnode₂, Node.operands]))]
    exact hop₂
  simp [value, valuesUpTo, evalStep, hnode₁, hnode₂, hop₁', htwo', hop₂', bitvec64_mul_two]

/-- Reverse strength reduction: `add x x` equals `mul x (const 2)`. -/
theorem add_self_to_mul_two (graph₁ graph₂ : Graph) (hwf₁ : WellFormed graph₁) (hwf₂ : WellFormed graph₂)
    (inputs : Nat → BitVec 64) (index operand twoNode : Nat) (x : BitVec 64)
    (hnode₁ : graph₁.node index = .add operand operand)
    (hnode₂ : graph₂.node index = .mul operand twoNode)
    (htwo : graph₂.node twoNode = .constant 2)
    (hop₁ : value graph₁ inputs operand = some (.i64 x))
    (hop₂ : value graph₂ inputs operand = some (.i64 x)) :
    value graph₁ inputs index = value graph₂ inputs index :=
  (mul_two_to_add graph₂ graph₁ hwf₂ hwf₁ inputs index operand twoNode x
    hnode₂ htwo hnode₁ hop₂ hop₁).symm

/-- Common-subexpression sharing (`ShareDuplicate`): two indices with identical node
operations denote the exact same value. -/
theorem share_duplicate_node (graph : Graph) (hwf : WellFormed graph)
    (inputs : Nat → BitVec 64) (earlier later : Nat)
    (hsame : graph.node earlier = graph.node later) :
    value graph inputs later = value graph inputs earlier := by
  have hv_later : value graph inputs later =
      evalStep graph (valuesUpTo graph inputs later) inputs later := by
    simp [value, valuesUpTo]
  have hv_earlier : value graph inputs earlier =
      evalStep graph (valuesUpTo graph inputs earlier) inputs earlier := by
    simp [value, valuesUpTo]
  rw [hv_later, hv_earlier]
  cases hn : graph.node earlier with
  | input slot =>
      have hn' : graph.node later = .input slot := hsame.symm.trans hn
      simp [evalStep, hn, hn']
  | constant bits =>
      have hn' : graph.node later = .constant bits := hsame.symm.trans hn
      simp [evalStep, hn, hn']
  | add a b =>
      have hn' : graph.node later = .add a b := hsame.symm.trans hn
      have ha₁ : a < earlier := hwf.2 earlier a (by simp [hn, Node.operands])
      have hb₁ : b < earlier := hwf.2 earlier b (by simp [hn, Node.operands])
      have ha₂ : a < later := hwf.2 later a (by simp [hn', Node.operands])
      have hb₂ : b < later := hwf.2 later b (by simp [hn', Node.operands])
      simp [evalStep, hn, hn',
        valuesUpTo_eq_value graph inputs earlier a ha₁,
        valuesUpTo_eq_value graph inputs earlier b hb₁,
        valuesUpTo_eq_value graph inputs later a ha₂,
        valuesUpTo_eq_value graph inputs later b hb₂]
  | sub a b =>
      have hn' : graph.node later = .sub a b := hsame.symm.trans hn
      have ha₁ : a < earlier := hwf.2 earlier a (by simp [hn, Node.operands])
      have hb₁ : b < earlier := hwf.2 earlier b (by simp [hn, Node.operands])
      have ha₂ : a < later := hwf.2 later a (by simp [hn', Node.operands])
      have hb₂ : b < later := hwf.2 later b (by simp [hn', Node.operands])
      simp [evalStep, hn, hn',
        valuesUpTo_eq_value graph inputs earlier a ha₁,
        valuesUpTo_eq_value graph inputs earlier b hb₁,
        valuesUpTo_eq_value graph inputs later a ha₂,
        valuesUpTo_eq_value graph inputs later b hb₂]
  | mul a b =>
      have hn' : graph.node later = .mul a b := hsame.symm.trans hn
      have ha₁ : a < earlier := hwf.2 earlier a (by simp [hn, Node.operands])
      have hb₁ : b < earlier := hwf.2 earlier b (by simp [hn, Node.operands])
      have ha₂ : a < later := hwf.2 later a (by simp [hn', Node.operands])
      have hb₂ : b < later := hwf.2 later b (by simp [hn', Node.operands])
      simp [evalStep, hn, hn',
        valuesUpTo_eq_value graph inputs earlier a ha₁,
        valuesUpTo_eq_value graph inputs earlier b hb₁,
        valuesUpTo_eq_value graph inputs later a ha₂,
        valuesUpTo_eq_value graph inputs later b hb₂]
  | eq a b =>
      have hn' : graph.node later = .eq a b := hsame.symm.trans hn
      have ha₁ : a < earlier := hwf.2 earlier a (by simp [hn, Node.operands])
      have hb₁ : b < earlier := hwf.2 earlier b (by simp [hn, Node.operands])
      have ha₂ : a < later := hwf.2 later a (by simp [hn', Node.operands])
      have hb₂ : b < later := hwf.2 later b (by simp [hn', Node.operands])
      simp [evalStep, hn, hn',
        valuesUpTo_eq_value graph inputs earlier a ha₁,
        valuesUpTo_eq_value graph inputs earlier b hb₁,
        valuesUpTo_eq_value graph inputs later a ha₂,
        valuesUpTo_eq_value graph inputs later b hb₂]

end NobleFoundation.GraphRewriteAlgebra
