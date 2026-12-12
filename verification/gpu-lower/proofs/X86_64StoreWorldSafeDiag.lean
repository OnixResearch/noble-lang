/-
  X86_64StoreWorldSafeDiag.lean
  =============================
  Why did the reflective safety checker reject this program?

  `X86_64StoreWorldSem.checkStoreWorldSafeWithCallees` answers yes or no. When the answer is no,
  `explainStoreWorldSafe` walks the program the way `checkSWStmtSafe` does and reports the FIRST
  statement the checker cannot justify, with what the abstract state knows about the slots
  involved: the access that is out of the checker's reach, or the loop whose count has no bound.

  Executable diagnostic only. It states no theorem, nothing imports it, and no proof depends
  on it. The verdict it prints is always the real checker's; only the LOCATION comes from this
  module's walk, which must be kept in step with `checkSWStmtSafe` (branch entry states, loop
  entry state). Run it with `scripts/pcc-safety-diagnose.mjs`.
-/
import X86_64StoreWorldSem

namespace X86_64StoreWorldSafeDiag

open X86_64CallLinkSem X86_64StoreWorldSem

/-- What the abstract state knows about one slot. -/
def describeSlot (st : SWAbsState) (s : Nat) : String :=
  s!"slot {s}: value={repr (getSWAbsSlot st s)} lower={getSWLowerBound st s} upper={getSWUpperBound st s} facts={repr (st.facts.filter (swFactMentions s))}"

def describeAccess (kind : String) (bytes : Nat) (st : SWAbsState) (base idx : Nat) : String :=
  s!"{kind} of {bytes} byte(s) at base+index is not justified.\n  base  {describeSlot st base}\n  index {describeSlot st idx}"

/-- The first statement `checkSWStmtSafe` rejects, found by following its own traversal. -/
def firstSafetyFailure (n : Nat) (lt : List LinkEntry) (pre : StoreWorldEntryPre)
    (pm : List (Nat × StoreWorldEntryPre)) : StoreWorldStmt → SWAbsState → String
  | .pair s1 s2, st =>
    match checkSWStmtSafe n lt pre s1 st pm with
    | none => firstSafetyFailure n lt pre pm s1 st
    | some st1 => firstSafetyFailure n lt pre pm s2 st1
  | .ifNz c t e, st =>
    if !(c < n) then s!"ifNz: condition slot {c} is out of range"
    else
      let stT0 := saturateSWFacts (addSWFacts st (getSWGuardTrue st c))
      let stE0 := addSWFacts st (getSWGuardFalse st c)
      match checkSWStmtSafe n lt pre t stT0 pm, checkSWStmtSafe n lt pre e stE0 pm with
      | none, _ => s!"then-branch of `if slot {c}` > " ++ firstSafetyFailure n lt pre pm t stT0
      | _, none => s!"else-branch of `if slot {c}` > " ++ firstSafetyFailure n lt pre pm e stE0
      | some a, some b =>
        s!"join after `if slot {c}`: the World token is live on one side only (then={a.worldLive}, else={b.worldLive})"
  | .forLoop cnt it body, st =>
    if !(cnt < n && it < n && cnt != it && swSlotNotWritten cnt body && swSlotNotWritten it body) then
      s!"for-loop (count slot {cnt}, iterator slot {it}): the body writes the count or the iterator, or a slot is out of range"
    else
      match getSWUpperBound st cnt with
      | none => s!"for-loop: the count has NO UPPER BOUND.\n  count {describeSlot st cnt}"
      | some hi =>
        if !(hi < 2 ^ 62) then s!"for-loop: the count's upper bound {hi} is not below 2^62"
        else
          let stInv := dropModifiedSWSlots (invalidateSWSlot st it) body n
          let iterV := if hi == 0 then SWAbsVal.range 0 0 else .range 0 (hi - 1)
          let stBody0 := addSWFacts (setSWAbsSlotVal stInv it iterV) [.sumConstLeSlot it 1 cnt]
          match checkSWStmtSafe n lt pre body stBody0 pm with
          | none => s!"for-loop (count slot {cnt} ≤ {hi}, iterator slot {it}) > " ++ firstSafetyFailure n lt pre pm body stBody0
          | some out => s!"for-loop: the body changes whether the World token is live ({stInv.worldLive} before, {out.worldLive} after)"
  | .load rc w _ base idx, st =>
    if rc != .ram then "load from a non-RAM region class" else describeAccess "LOAD" w.byteWidth st base idx
  | .loadBE rc w _ base idx, st =>
    if rc != .ram then "load from a non-RAM region class" else describeAccess "LOAD (big-endian)" w.byteWidth st base idx
  | .store rc w base idx _, st =>
    if rc != .ram then "store to a non-RAM region class"
    else if !st.worldLive then "store while the World token is not live"
    else describeAccess "STORE" w.byteWidth st base idx
  | .storeBE rc w base idx _, st =>
    if rc != .ram then "store to a non-RAM region class"
    else if !st.worldLive then "store while the World token is not live"
    else describeAccess "STORE (big-endian)" w.byteWidth st base idx
  | .call dst i _ args, _ => s!"call (callee {i}, result slot {dst}, args {args}): the callee's precondition is not established"
  | .callSW dst i _ args, _ => s!"StoreWorld call (callee {i}, result slot {dst}, args {args}): the callee's precondition is not established"
  | .setConst dst _, _ => s!"setConst: slot {dst} is out of range (numSlots = {n})"
  | .copy dst src, _ => s!"copy: slot {dst} or {src} is out of range (numSlots = {n})"
  | .binOp _ dst l r, _ => s!"binOp: slot {dst}, {l} or {r} is out of range (numSlots = {n})"
  | .nop, _ => "no rejected statement found: this diagnostic is out of step with checkSWStmtSafe"

/-- The checker's verdict and, when it is a rejection, where it gives up. -/
def explainStoreWorldSafe (prog : StoreWorldProg) (lt : List LinkEntry) (pre : StoreWorldEntryPre)
    (pm : List (Nat × StoreWorldEntryPre)) : String :=
  if checkStoreWorldSafeWithCallees prog lt pre pm then "ACCEPTED: checkStoreWorldSafeWithCallees = true"
  else if !(4 ≤ prog.numSlots) then "REJECTED: fewer than 4 slots"
  else if !(prog.retSlot < prog.numSlots) then "REJECTED: the return slot is out of range"
  else if !(checkSWProgDefInit prog) then "REJECTED: a slot may be read before it is assigned (checkSWProgDefInit)"
  else "REJECTED: " ++ firstSafetyFailure prog.numSlots lt pre pm prog.body (initSWAbsState pre)

end X86_64StoreWorldSafeDiag
