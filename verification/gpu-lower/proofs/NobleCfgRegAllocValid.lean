/-!
# Noble Equation-Based CFG & Register-Allocation Witness Validator (`NobleCfgRegAllocValid`)

Pure Lean 4.35 formalization (`0 sorry`, `0 axiom`, `0 native_decide`, `0 bv_decide`,
`0 partial`, `0 unsafe`, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`) of a
reusable, Rattle-inspired equation-based validator for CFG reshaping (block splitting,
preheaders, hoisted spills, edge splitting, loop unrolling) and register allocation with
stack spills/reloads and System V AMD64 callee-saved register preservation.

Key guarantees (Never-Regress TCB Invariants #1, #6, #17, #18):
1. **Arbitrary Initial Stack Memory (`stackMem0 : CfgMem`):** Never assumes zero-filled or
   empty stack memory; definite assignment over per-block entry equations guarantees that
   no uninitialized stack slot can ever be reloaded into a live value.
2. **Concrete Peak Stack Frame Bound (`peakStackBytes : Nat`):** Concrete byte ceiling
   checked against every executed `spill` and `reload`, proven to bound the instruction-derived
   high-water mark `res.maxStackBytes`.
3. **Reusable Single Meta-Theorem (`validate_cfg_regalloc_sound`):** For ANY `SourceCfg`,
   `TargetCfg`, `CfgReshapeWitness`, and `RegAllocEntriesWitness`, if
   `validateCfgRegAlloc src tgt w_cfg w_ra = true`, then for EVERY arbitrary initial stack
   memory `stackMem0 : CfgMem` and input registers satisfying the ABI precondition, every
   terminating source execution is simulated by target execution reaching `ret` with the
   exact same 64-bit return value, all callee-saved registers preserved, and all stack
   accesses strictly within `w_ra.peakStackBytes`.
4. **Concrete Positive + Fail-Closed Negative Control Theorems:** Includes split-loop /
   hoisted-spill and 2x-unrolled-loop positive controls plus 6 fail-closed negative controls.
-/

set_option autoImplicit false

namespace NobleCfgRegAllocValid

-- ============================================================================
-- 1. Core Architectural & IR Data Structures
-- ============================================================================

/-- System V AMD64 allocatable general-purpose registers (frame/stack pointers `rsp`/`rbp`
are accounted explicitly via concrete stack slots and `peakStackBytes`). -/
inductive CfgPhysReg where
  | rax | rcx | rdx | rbx | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- System V AMD64 callee-saved general-purpose registers. -/
def isCalleeSaved : CfgPhysReg → Bool
  | .rbx | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- Canonical list of all callee-saved registers checked on function exit. -/
def allCalleeSavedRegs : List CfgPhysReg :=
  [.rbx, .r12, .r13, .r14, .r15]

/-- System V AMD64 integer argument register for parameter index `i < 6`. -/
def abiArgReg : Nat → CfgPhysReg
  | 0 => .rdi
  | 1 => .rsi
  | 2 => .rdx
  | 3 => .rcx
  | 4 => .r8
  | _ => .r9

/-- Target storage location: a physical GPR or an 8-byte stack spill slot covering
frame bytes `[idx * 8, (idx + 1) * 8)`. -/
inductive CfgLoc where
  | reg (r : CfgPhysReg)
  | slot (idx : Nat)
  deriving DecidableEq, Repr

/-- End byte offset required for accessing 8-byte stack slot `idx`. -/
def slotEndBytes (idx : Nat) : Nat := (idx + 1) * 8

/-- Pure 64-bit binary ALU operations shared by source and target CFGs. -/
inductive CfgBinOp where
  | add
  | sub
  | mul
  | bitAnd
  | bitOr
  | bitXor
  | shl
  | shr
  deriving DecidableEq, Repr

/-- Pure 64-bit comparison operators for conditional branches. -/
inductive CfgCmpOp where
  | eq
  | ne
  | ult
  | ule
  deriving DecidableEq, Repr

/-- Source CFG instruction over virtual variables (`Nat`). -/
inductive CfgSrcOp where
  | const (dst : Nat) (imm : UInt64)
  | copy (dst : Nat) (src : Nat)
  | binOp (op : CfgBinOp) (dst : Nat) (lhs rhs : Nat)
  deriving DecidableEq, Repr

/-- Source CFG block terminator. -/
inductive CfgSrcTerm where
  | jmp (target : Nat)
  | branch (cmp : CfgCmpOp) (lhs rhs : Nat) (thenBlk elseBlk : Nat)
  | ret (val : Nat)
  deriving DecidableEq, Repr

/-- One basic block in the source CFG. -/
structure CfgSrcBlock where
  ops : List CfgSrcOp
  term : CfgSrcTerm
  deriving DecidableEq, Repr

/-- Source control-flow graph (`arity ≤ 6`, entry block ID, block array). -/
structure SourceCfg where
  arity : Nat
  entry : Nat
  blocks : List CfgSrcBlock
  deriving DecidableEq, Repr

/-- Target CFG instruction over physical registers and stack spill slots. -/
inductive CfgTgtOp where
  | movReg (dst src : CfgPhysReg)
  | movImm (dst : CfgPhysReg) (imm : UInt64)
  | spill (slot : Nat) (src : CfgPhysReg)
  | reload (dst : CfgPhysReg) (slot : Nat)
  | binOp (op : CfgBinOp) (dst lhs rhs : CfgPhysReg)
  deriving DecidableEq, Repr

/-- Target CFG block terminator (`ret` returns the 64-bit word in `.rax`). -/
inductive CfgTgtTerm where
  | jmp (target : Nat)
  | branch (cmp : CfgCmpOp) (lhs rhs : CfgPhysReg) (thenBlk elseBlk : Nat)
  | ret
  deriving DecidableEq, Repr

/-- One basic block in the target CFG. -/
structure CfgTgtBlock where
  ops : List CfgTgtOp
  term : CfgTgtTerm
  deriving DecidableEq, Repr

/-- Target control-flow graph. -/
structure TargetCfg where
  entry : Nat
  blocks : List CfgTgtBlock
  deriving DecidableEq, Repr

-- ============================================================================
-- 2. Rattle-Inspired CFG Reshape & Equation-Based RegAlloc Witnesses
-- ============================================================================

/-- Rattle-inspired block origin annotation for CFG reshaping:
- `fromSrc srcBlock`: target block directly simulates source block `srcBlock`
  (many-to-one, supporting loop unrolling and code duplication).
- `inserted srcAnchor rank`: compiler-inserted shuffle/preheader/split-edge block
  performing pure data movement before reaching `fromSrc srcAnchor`, with strictly
  decreasing `rank` guaranteeing finite acyclic convergence. -/
inductive CfgOrigin where
  | fromSrc (srcBlock : Nat)
  | inserted (srcAnchor : Nat) (rank : Nat)
  deriving DecidableEq, Repr

/-- CFG reshaping witness mapping every target block ID to its `CfgOrigin`. -/
structure CfgReshapeWitness where
  origins : List CfgOrigin
  deriving DecidableEq, Repr

/-- Symbolic value tracked by per-location equations. -/
inductive CfgValRef where
  | srcVar (v : Nat)
  | savedCs (r : CfgPhysReg)
  | constVal (imm : UInt64)
  deriving DecidableEq, Repr

/-- A single location-to-value equivalence equation (`loc = val`). -/
structure CfgLocEq where
  loc : CfgLoc
  val : CfgValRef
  deriving DecidableEq, Repr

/-- Abstract location equation environment (finite association list). -/
abbrev CfgAbsEnv := List CfgLocEq

/-- Per-block entry equation witness plus concrete peak stack frame bound (Inv #17). -/
structure RegAllocEntriesWitness where
  blockEntries : List CfgAbsEnv
  peakStackBytes : Nat
  deriving DecidableEq, Repr

-- ============================================================================
-- 3. Operational Semantics (Arbitrary `stackMem0`, Instruction-Derived Stack)
-- ============================================================================

/-- Arbitrary initial stack slot memory (Never-Regress Inv #17 — NEVER `emptyMem`). -/
abbrev CfgMem := Nat → UInt64

/-- Source variable environment with explicit definite-assignment (`Option UInt64`). -/
abbrev CfgSrcEnv := Nat → Option UInt64

def evalBinOp : CfgBinOp → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .bitAnd, a, b => a &&& b
  | .bitOr, a, b => a ||| b
  | .bitXor, a, b => a ^^^ b
  | .shl, a, b => a <<< (b &&& 63)
  | .shr, a, b => a >>> (b &&& 63)

def evalCmpOp : CfgCmpOp → UInt64 → UInt64 → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .ult, a, b => decide (a.toNat < b.toNat)
  | .ule, a, b => decide (a.toNat ≤ b.toNat)

def updateSrcEnv (env : CfgSrcEnv) (v : Nat) (val : UInt64) : CfgSrcEnv :=
  fun k => if k == v then some val else env k

def initSrcEnv (arity : Nat) (args : Nat → UInt64) : CfgSrcEnv :=
  fun k => if k < arity then some (args k) else none

def execSrcOp (env : CfgSrcEnv) : CfgSrcOp → Option CfgSrcEnv
  | .const dst imm => some (updateSrcEnv env dst imm)
  | .copy dst src =>
      match env src with
      | some v => some (updateSrcEnv env dst v)
      | none => none
  | .binOp op dst lhs rhs =>
      match env lhs, env rhs with
      | some a, some b => some (updateSrcEnv env dst (evalBinOp op a b))
      | _, _ => none

def execSrcOps (env : CfgSrcEnv) : List CfgSrcOp → Option CfgSrcEnv
  | [] => some env
  | op :: rest =>
      match execSrcOp env op with
      | some env' => execSrcOps env' rest
      | none => none

def execSourceLoop (src : SourceCfg) : Nat → CfgSrcEnv → Nat → Option UInt64
  | _, _, 0 => none
  | sIdx, env, fuel + 1 =>
      match src.blocks[sIdx]? with
      | none => none
      | some blk =>
          match execSrcOps env blk.ops with
          | none => none
          | some env' =>
              match blk.term with
              | .jmp next => execSourceLoop src next env' fuel
              | .branch cmp lhs rhs tBlk eBlk =>
                  match env' lhs, env' rhs with
                  | some a, some b =>
                      if evalCmpOp cmp a b then
                        execSourceLoop src tBlk env' fuel
                      else
                        execSourceLoop src eBlk env' fuel
                  | _, _ => none
              | .ret v => env' v

/-- Top-level source CFG execution semantics. -/
@[irreducible]
def execSourceCfg (src : SourceCfg) (args : Nat → UInt64) (fuel : Nat) : Option UInt64 :=
  execSourceLoop src src.entry (initSrcEnv src.arity args) fuel

/-- Concrete target execution state with instruction-derived stack high-water mark (Inv #18). -/
structure CfgTgtState where
  regs : CfgPhysReg → UInt64
  mem : CfgMem
  maxStackBytes : Nat

/-- Concrete target return result observed at `ret`. -/
structure CfgTgtResult where
  retVal : UInt64
  finalRegs : CfgPhysReg → UInt64
  maxStackBytes : Nat

def updateReg (regs : CfgPhysReg → UInt64) (dst : CfgPhysReg) (val : UInt64) :
    CfgPhysReg → UInt64 :=
  fun r => if r == dst then val else regs r

def updateMem (mem : CfgMem) (slot : Nat) (val : UInt64) : CfgMem :=
  fun s => if s == slot then val else mem s

def readLoc (st : CfgTgtState) : CfgLoc → UInt64
  | .reg r => st.regs r
  | .slot idx => st.mem idx

def initTgtState (initRegs : CfgPhysReg → UInt64) (stackMem0 : CfgMem) : CfgTgtState :=
  { regs := initRegs, mem := stackMem0, maxStackBytes := 0 }

def execTgtOp (st : CfgTgtState) : CfgTgtOp → CfgTgtState
  | .movReg dst src =>
      { st with regs := updateReg st.regs dst (st.regs src) }
  | .movImm dst imm =>
      { st with regs := updateReg st.regs dst imm }
  | .spill slot src =>
      { regs := st.regs
        mem := updateMem st.mem slot (st.regs src)
        maxStackBytes := Nat.max st.maxStackBytes (slotEndBytes slot) }
  | .reload dst slot =>
      { regs := updateReg st.regs dst (st.mem slot)
        mem := st.mem
        maxStackBytes := Nat.max st.maxStackBytes (slotEndBytes slot) }
  | .binOp op dst lhs rhs =>
      { st with regs := updateReg st.regs dst (evalBinOp op (st.regs lhs) (st.regs rhs)) }

def execTgtOps (st : CfgTgtState) : List CfgTgtOp → CfgTgtState
  | [] => st
  | op :: rest => execTgtOps (execTgtOp st op) rest

def execTargetLoop (tgt : TargetCfg) : Nat → CfgTgtState → Nat → Option CfgTgtResult
  | _, _, 0 => none
  | tIdx, st, fuel + 1 =>
      match tgt.blocks[tIdx]? with
      | none => none
      | some blk =>
          let st' := execTgtOps st blk.ops
          match blk.term with
          | .jmp next => execTargetLoop tgt next st' fuel
          | .branch cmp lhs rhs tBlk eBlk =>
              if evalCmpOp cmp (st'.regs lhs) (st'.regs rhs) then
                execTargetLoop tgt tBlk st' fuel
              else
                execTargetLoop tgt eBlk st' fuel
          | .ret =>
              some { retVal := st'.regs .rax
                     finalRegs := st'.regs
                     maxStackBytes := st'.maxStackBytes }

/-- Top-level target CFG execution semantics from arbitrary `initRegs` and `stackMem0`. -/
@[irreducible]
def execTargetCfg (tgt : TargetCfg) (initRegs : CfgPhysReg → UInt64)
    (stackMem0 : CfgMem) (fuel : Nat) : Option CfgTgtResult :=
  execTargetLoop tgt tgt.entry (initTgtState initRegs stackMem0) fuel

/-- Entry ABI precondition: the first `arity` SysV ABI argument registers match `args`. -/
@[irreducible]
def initArgsMatch (arity : Nat) (args : Nat → UInt64) (initRegs : CfgPhysReg → UInt64) : Prop :=
  ∀ i : Nat, i < arity → initRegs (abiArgReg i) = args i

/-- Callee-saved register preservation postcondition. -/
@[irreducible]
def calleeSavedPreserved (initRegs finalRegs : CfgPhysReg → UInt64) : Prop :=
  ∀ r : CfgPhysReg, isCalleeSaved r = true → finalRegs r = initRegs r

-- ============================================================================
-- 4. Executable Equation-Based CFG + RegAlloc Witness Validator
-- ============================================================================

def lookupLoc : CfgAbsEnv → CfgLoc → Option CfgValRef
  | [], _ => none
  | e :: rest, loc => if e.loc == loc then some e.val else lookupLoc rest loc

def removeLoc (env : CfgAbsEnv) (loc : CfgLoc) : CfgAbsEnv :=
  env.filter (fun e => e.loc != loc)

def setLoc (env : CfgAbsEnv) (loc : CfgLoc) (val : CfgValRef) : CfgAbsEnv :=
  { loc := loc, val := val } :: removeLoc env loc

def killSrcVar (env : CfgAbsEnv) (v : Nat) : CfgAbsEnv :=
  env.filter (fun e => e.val != .srcVar v)

def locHoldsSrcVar (env : CfgAbsEnv) (loc : CfgLoc) (v : Nat) : Bool :=
  lookupLoc env loc == some (.srcVar v)

/-- Check that every equation required by `req` is entailed by `abs`. -/
def entails (abs req : CfgAbsEnv) : Bool :=
  req.all (fun e => lookupLoc abs e.loc == some e.val)

/-- Build the initial entry equation environment for `arity` input args and all callee-saved
registers. Notice that ZERO stack slots are present (all stack slots are uninitialized and
hold arbitrary `stackMem0`). -/
def buildArgEqs : Nat → CfgAbsEnv
  | 0 => []
  | n + 1 => { loc := .reg (abiArgReg n), val := .srcVar n } :: buildArgEqs n

def buildCalleeSavedEqs : List CfgPhysReg → CfgAbsEnv
  | [] => []
  | r :: rest => { loc := .reg r, val := .savedCs r } :: buildCalleeSavedEqs rest

def initEntryAbsEnv (arity : Nat) : CfgAbsEnv :=
  buildArgEqs arity ++ buildCalleeSavedEqs allCalleeSavedRegs

/-- Verify all callee-saved registers hold their exact initial entry values. -/
def checkCalleeSavedPreserved (abs : CfgAbsEnv) : Bool :=
  allCalleeSavedRegs.all (fun r => lookupLoc abs (.reg r) == some (.savedCs r))

/-- Abstractly execute a pure data-movement instruction inside an `Origin.inserted` block.
Enforces concrete `peakStackBytes` bounds and definite assignment on every read. -/
def stepInsertedOp (peakStack : Nat) (abs : CfgAbsEnv) : CfgTgtOp → Option CfgAbsEnv
  | .movReg dst src =>
      match lookupLoc abs (.reg src) with
      | some sv => some (setLoc abs (.reg dst) sv)
      | none => none
  | .movImm dst imm =>
      some (setLoc abs (.reg dst) (.constVal imm))
  | .spill slot src =>
      if decide (slotEndBytes slot ≤ peakStack) then
        match lookupLoc abs (.reg src) with
        | some sv => some (setLoc abs (.slot slot) sv)
        | none => none
      else
        none
  | .reload dst slot =>
      if decide (slotEndBytes slot ≤ peakStack) then
        match lookupLoc abs (.slot slot) with
        | some sv => some (setLoc abs (.reg dst) sv)
        | none => none
      else
        none
  | .binOp _ _ _ _ => none

def checkInsertedOps (peakStack : Nat) (abs : CfgAbsEnv) : List CfgTgtOp → Option CfgAbsEnv
  | [] => some abs
  | op :: rest =>
      match stepInsertedOp peakStack abs op with
      | some abs' => checkInsertedOps peakStack abs' rest
      | none => none

/-- Abstractly simulate a `fromSrc` target block's instructions in lockstep with `srcOps`,
allowing interleaved pure register-allocation moves, spills, reloads, and constant loads.
Structurally terminates on `tgtOps` (zero `partial`, zero fuel blowup). -/
def checkFromSrcOps (peakStack : Nat) (abs : CfgAbsEnv) :
    List CfgSrcOp → List CfgTgtOp → Option CfgAbsEnv
  | [], [] => some abs
  | _ :: _, [] => none
  | srcOps, top :: trest =>
      match top with
      | .spill slot srcReg =>
          if decide (slotEndBytes slot ≤ peakStack) then
            match lookupLoc abs (.reg srcReg) with
            | some sv => checkFromSrcOps peakStack (setLoc abs (.slot slot) sv) srcOps trest
            | none => none
          else
            none
      | .reload dstReg slot =>
          if decide (slotEndBytes slot ≤ peakStack) then
            match lookupLoc abs (.slot slot) with
            | some sv => checkFromSrcOps peakStack (setLoc abs (.reg dstReg) sv) srcOps trest
            | none => none
          else
            none
      | .binOp op dstReg lhsReg rhsReg =>
          match srcOps with
          | .binOp sop sdst slhs srhs :: srest =>
              if (op == sop) && locHoldsSrcVar abs (.reg lhsReg) slhs &&
                 locHoldsSrcVar abs (.reg rhsReg) srhs then
                let abs' := setLoc (killSrcVar abs sdst) (.reg dstReg) (.srcVar sdst)
                checkFromSrcOps peakStack abs' srest trest
              else
                none
          | _ => none
      | .movImm dstReg imm =>
          match srcOps with
          | .const sdst simm :: srest =>
              if imm == simm then
                let abs' := setLoc (killSrcVar abs sdst) (.reg dstReg) (.srcVar sdst)
                checkFromSrcOps peakStack abs' srest trest
              else
                checkFromSrcOps peakStack (setLoc abs (.reg dstReg) (.constVal imm)) srcOps trest
          | _ =>
              checkFromSrcOps peakStack (setLoc abs (.reg dstReg) (.constVal imm)) srcOps trest
      | .movReg dstReg srcReg =>
          match srcOps with
          | .copy sdst ssrc :: srest =>
              if locHoldsSrcVar abs (.reg srcReg) ssrc then
                let abs' := setLoc (killSrcVar abs sdst) (.reg dstReg) (.srcVar sdst)
                checkFromSrcOps peakStack abs' srest trest
              else
                match lookupLoc abs (.reg srcReg) with
                | some sv =>
                    checkFromSrcOps peakStack (setLoc abs (.reg dstReg) sv) srcOps trest
                | none => none
          | _ =>
              match lookupLoc abs (.reg srcReg) with
              | some sv =>
                  checkFromSrcOps peakStack (setLoc abs (.reg dstReg) sv) srcOps trest
              | none => none

/-- Check an outgoing edge from a `fromSrc` block targeting source block `expectedSrc`. -/
def checkEdgeToSrc (w_cfg : CfgReshapeWitness) (w_ra : RegAllocEntriesWitness)
    (absExit : CfgAbsEnv) (expectedSrc nextTgt : Nat) : Bool :=
  match w_cfg.origins[nextTgt]?, w_ra.blockEntries[nextTgt]? with
  | some (.fromSrc s), some nextEqs =>
      (s == expectedSrc) && entails absExit nextEqs
  | some (.inserted s _), some nextEqs =>
      (s == expectedSrc) && entails absExit nextEqs
  | _, _ => false

/-- Check an outgoing edge from an `inserted srcAnchor rank` block, enforcing strictly
decreasing `rank` on `inserted → inserted` edges to prohibit inserted-block cycles. -/
def checkEdgeFromInserted (w_cfg : CfgReshapeWitness) (w_ra : RegAllocEntriesWitness)
    (absExit : CfgAbsEnv) (srcAnchor rank nextTgt : Nat) : Bool :=
  match w_cfg.origins[nextTgt]?, w_ra.blockEntries[nextTgt]? with
  | some (.fromSrc s), some nextEqs =>
      (s == srcAnchor) && entails absExit nextEqs
  | some (.inserted s nextRank), some nextEqs =>
      (s == srcAnchor) && decide (nextRank < rank) && entails absExit nextEqs
  | _, _ => false

/-- Validate a single target basic block `tIdx` against `src`, `w_cfg`, and `w_ra`. -/
def validateTargetBlock (src : SourceCfg) (tgt : TargetCfg)
    (w_cfg : CfgReshapeWitness) (w_ra : RegAllocEntriesWitness) (tIdx : Nat) : Bool :=
  match tgt.blocks[tIdx]?, w_cfg.origins[tIdx]?, w_ra.blockEntries[tIdx]? with
  | some tBlk, some (.inserted srcAnchor rank), some entryEqs =>
      match checkInsertedOps w_ra.peakStackBytes entryEqs tBlk.ops with
      | none => false
      | some absExit =>
          match tBlk.term with
          | .jmp nextTgt =>
              checkEdgeFromInserted w_cfg w_ra absExit srcAnchor rank nextTgt
          | _ => false
  | some tBlk, some (.fromSrc sIdx), some entryEqs =>
      match src.blocks[sIdx]? with
      | none => false
      | some sBlk =>
          match checkFromSrcOps w_ra.peakStackBytes entryEqs sBlk.ops tBlk.ops with
          | none => false
          | some absExit =>
              match sBlk.term, tBlk.term with
              | .jmp sNext, .jmp tNext =>
                  checkEdgeToSrc w_cfg w_ra absExit sNext tNext
              | .branch scmp slhs srhs sThen sElse, .branch tcmp tlhs trhs tThen tElse =>
                  (scmp == tcmp) &&
                  locHoldsSrcVar absExit (.reg tlhs) slhs &&
                  locHoldsSrcVar absExit (.reg trhs) srhs &&
                  checkEdgeToSrc w_cfg w_ra absExit sThen tThen &&
                  checkEdgeToSrc w_cfg w_ra absExit sElse tElse
              | .ret retVar, .ret =>
                  locHoldsSrcVar absExit (.reg .rax) retVar &&
                  checkCalleeSavedPreserved absExit
              | _, _ => false
  | _, _, _ => false

/-- Validate the entry contract: ABI arity, witness lengths, entry origin match, and
entailment of `tgt.entry`'s claimed equations from `initEntryAbsEnv` (zero stack slots). -/
def validateEntry (src : SourceCfg) (tgt : TargetCfg)
    (w_cfg : CfgReshapeWitness) (w_ra : RegAllocEntriesWitness) : Bool :=
  decide (src.arity ≤ 6) &&
  decide (src.entry < src.blocks.length) &&
  decide (tgt.entry < tgt.blocks.length) &&
  (w_cfg.origins.length == tgt.blocks.length) &&
  (w_ra.blockEntries.length == tgt.blocks.length) &&
  match w_cfg.origins[tgt.entry]?, w_ra.blockEntries[tgt.entry]? with
  | some (.fromSrc s), some entryEqs =>
      (s == src.entry) && entails (initEntryAbsEnv src.arity) entryEqs
  | some (.inserted s _), some entryEqs =>
      (s == src.entry) && entails (initEntryAbsEnv src.arity) entryEqs
  | _, _ => false

/-- Bounded worklist loop over target block IDs (fuel = `worklist.length`). -/
def runBlockWorklist (src : SourceCfg) (tgt : TargetCfg)
    (w_cfg : CfgReshapeWitness) (w_ra : RegAllocEntriesWitness) : List Nat → Bool
  | [] => true
  | tIdx :: rest =>
      validateTargetBlock src tgt w_cfg w_ra tIdx &&
      runBlockWorklist src tgt w_cfg w_ra rest

/-- Pure, bounded-worklist executable CFG + RegAlloc witness validator. -/
def validateCfgRegAlloc (src : SourceCfg) (tgt : TargetCfg)
    (w_cfg : CfgReshapeWitness) (w_ra : RegAllocEntriesWitness) : Bool :=
  validateEntry src tgt w_cfg w_ra &&
  runBlockWorklist src tgt w_cfg w_ra (List.range tgt.blocks.length)

-- ============================================================================
-- 5. Soundness Proof Machinery (Shallow Factoring for 8 MiB `nanoda_bin`)
-- ============================================================================

def evalValRef (srcEnv : CfgSrcEnv) (initRegs : CfgPhysReg → UInt64) : CfgValRef → Option UInt64
  | .srcVar v => srcEnv v
  | .savedCs r => some (initRegs r)
  | .constVal imm => some imm

/-- Core semantic agreement invariant: every equation `(loc = val)` in `abs` holds in the
concrete machine state `st` with respect to `srcEnv` and `initRegs`. Because uninitialized
locations are absent from `abs`, this invariant is completely independent of `stackMem0`. -/
@[irreducible]
def envAgrees (srcEnv : CfgSrcEnv) (initRegs : CfgPhysReg → UInt64)
    (abs : CfgAbsEnv) (st : CfgTgtState) : Prop :=
  ∀ e : CfgLocEq, e ∈ abs → evalValRef srcEnv initRegs e.val = some (readLoc st e.loc)

private theorem mem_of_lookupLoc_some {abs : CfgAbsEnv} {loc : CfgLoc} {sv : CfgValRef}
    (h : lookupLoc abs loc = some sv) : { loc := loc, val := sv } ∈ abs := by
  induction abs with
  | nil => simp [lookupLoc] at h
  | cons e rest ih =>
      unfold lookupLoc at h
      cases hEq : (e.loc == loc)
      · rw [hEq] at h
        exact List.mem_cons_of_mem e (ih h)
      · rw [hEq] at h
        have hLoc : e.loc = loc := eq_of_beq hEq
        have hVal : e.val = sv := Option.some.inj h
        cases e
        simp only at hLoc hVal
        subst hLoc; subst hVal
        exact List.mem_cons_self

private theorem evalValRef_of_lookupLoc {srcEnv : CfgSrcEnv} {initRegs : CfgPhysReg → UInt64}
    {abs : CfgAbsEnv} {st : CfgTgtState} {loc : CfgLoc} {sv : CfgValRef}
    (hAgree : envAgrees srcEnv initRegs abs st)
    (hLook : lookupLoc abs loc = some sv) :
    evalValRef srcEnv initRegs sv = some (readLoc st loc) := by
  unfold envAgrees at hAgree
  exact hAgree { loc := loc, val := sv } (mem_of_lookupLoc_some hLook)

private theorem srcEnv_of_locHoldsSrcVar {srcEnv : CfgSrcEnv} {initRegs : CfgPhysReg → UInt64}
    {abs : CfgAbsEnv} {st : CfgTgtState} {r : CfgPhysReg} {v : Nat}
    (hAgree : envAgrees srcEnv initRegs abs st)
    (hHold : locHoldsSrcVar abs (.reg r) v = true) :
    srcEnv v = some (st.regs r) := by
  unfold locHoldsSrcVar at hHold
  have hLook : lookupLoc abs (.reg r) = some (.srcVar v) := eq_of_beq hHold
  simpa [evalValRef, readLoc] using evalValRef_of_lookupLoc hAgree hLook

private theorem envAgrees_entails {srcEnv : CfgSrcEnv} {initRegs : CfgPhysReg → UInt64}
    {abs req : CfgAbsEnv} {st : CfgTgtState}
    (hAgree : envAgrees srcEnv initRegs abs st)
    (hEnt : entails abs req = true) :
    envAgrees srcEnv initRegs req st := by
  unfold envAgrees
  intro e he
  unfold entails at hEnt
  rw [List.all_eq_true] at hEnt
  have hLook : lookupLoc abs e.loc = some e.val := eq_of_beq (hEnt e he)
  exact evalValRef_of_lookupLoc hAgree hLook

private theorem readLoc_updateReg_ne (st : CfgTgtState) (dst : CfgPhysReg) (val : UInt64)
    (loc : CfgLoc) (hne : loc ≠ .reg dst) :
    readLoc { st with regs := updateReg st.regs dst val } loc = readLoc st loc := by
  cases loc with
  | reg r =>
      have hr : r ≠ dst := fun h => hne (congrArg CfgLoc.reg h)
      have hb : (r == dst) = false := beq_false_of_ne hr
      simp [readLoc, updateReg, hb]
  | slot idx =>
      rfl

private theorem readLoc_updateReg_self (st : CfgTgtState) (dst : CfgPhysReg) (val : UInt64) :
    readLoc { st with regs := updateReg st.regs dst val } (.reg dst) = val := by
  simp [readLoc, updateReg]

private theorem readLoc_updateMem_ne (st : CfgTgtState) (slot : Nat) (val : UInt64)
    (newMax : Nat) (loc : CfgLoc) (hne : loc ≠ .slot slot) :
    readLoc { regs := st.regs, mem := updateMem st.mem slot val, maxStackBytes := newMax } loc =
      readLoc st loc := by
  cases loc with
  | reg r => rfl
  | slot idx =>
      have hs : idx ≠ slot := fun h => hne (congrArg CfgLoc.slot h)
      have hb : (idx == slot) = false := beq_false_of_ne hs
      simp [readLoc, updateMem, hb]

private theorem readLoc_updateMem_self (st : CfgTgtState) (slot : Nat) (val : UInt64)
    (newMax : Nat) :
    readLoc { regs := st.regs, mem := updateMem st.mem slot val, maxStackBytes := newMax }
      (.slot slot) = val := by
  simp [readLoc, updateMem]

private theorem mem_removeLoc_iff {abs : CfgAbsEnv} {loc : CfgLoc} {e : CfgLocEq} :
    e ∈ removeLoc abs loc ↔ e ∈ abs ∧ e.loc ≠ loc := by
  unfold removeLoc
  simp only [List.mem_filter, bne_iff_ne, ne_eq]

private theorem mem_killSrcVar_iff {abs : CfgAbsEnv} {v : Nat} {e : CfgLocEq} :
    e ∈ killSrcVar abs v ↔ e ∈ abs ∧ e.val ≠ .srcVar v := by
  unfold killSrcVar
  simp only [List.mem_filter, bne_iff_ne, ne_eq]

private theorem evalValRef_updateSrcEnv_ne {srcEnv : CfgSrcEnv} {initRegs : CfgPhysReg → UInt64}
    {v : Nat} {val : UInt64} {sv : CfgValRef} (hne : sv ≠ .srcVar v) :
    evalValRef (updateSrcEnv srcEnv v val) initRegs sv = evalValRef srcEnv initRegs sv := by
  cases sv with
  | srcVar w =>
      have hw : w ≠ v := fun h => hne (congrArg CfgValRef.srcVar h)
      have hb : (w == v) = false := beq_false_of_ne hw
      simp [evalValRef, updateSrcEnv, hb]
  | savedCs _ => rfl
  | constVal _ => rfl

private theorem envAgrees_setReg_sameSrc {srcEnv : CfgSrcEnv} {initRegs : CfgPhysReg → UInt64}
    {abs : CfgAbsEnv} {st : CfgTgtState} {dst : CfgPhysReg} {sv : CfgValRef}
    {val : UInt64} {newMax : Nat}
    (hAgree : envAgrees srcEnv initRegs abs st)
    (hVal : evalValRef srcEnv initRegs sv = some val) :
    envAgrees srcEnv initRegs (setLoc abs (.reg dst) sv)
      { regs := updateReg st.regs dst val, mem := st.mem, maxStackBytes := newMax } := by
  unfold envAgrees at hAgree ⊢
  intro e he
  unfold setLoc at he
  cases List.mem_cons.mp he with
  | inl hHead =>
      subst hHead
      simpa [readLoc, updateReg] using hVal
  | inr hTail =>
      have ⟨hMem, hNe⟩ := mem_removeLoc_iff.mp hTail
      have hOld := hAgree e hMem
      have hRead :
          readLoc { regs := updateReg st.regs dst val, mem := st.mem, maxStackBytes := newMax } e.loc =
          readLoc st e.loc := by
        cases hLoc : e.loc with
        | reg r =>
            have hr : r ≠ dst := fun h => hNe (by rw [hLoc, h])
            have hb : (r == dst) = false := beq_false_of_ne hr
            simp [readLoc, updateReg, hb]
        | slot idx => rfl
      rw [hRead]
      exact hOld

private theorem envAgrees_setSlot_sameSrc {srcEnv : CfgSrcEnv} {initRegs : CfgPhysReg → UInt64}
    {abs : CfgAbsEnv} {st : CfgTgtState} {slot : Nat} {sv : CfgValRef}
    {val : UInt64} {newMax : Nat}
    (hAgree : envAgrees srcEnv initRegs abs st)
    (hVal : evalValRef srcEnv initRegs sv = some val) :
    envAgrees srcEnv initRegs (setLoc abs (.slot slot) sv)
      { regs := st.regs, mem := updateMem st.mem slot val, maxStackBytes := newMax } := by
  unfold envAgrees at hAgree ⊢
  intro e he
  unfold setLoc at he
  cases List.mem_cons.mp he with
  | inl hHead =>
      subst hHead
      rw [readLoc_updateMem_self]
      exact hVal
  | inr hTail =>
      have ⟨hMem, hNe⟩ := mem_removeLoc_iff.mp hTail
      rw [readLoc_updateMem_ne st slot val newMax e.loc hNe]
      exact hAgree e hMem

private theorem envAgrees_setReg_updateSrc {srcEnv : CfgSrcEnv} {initRegs : CfgPhysReg → UInt64}
    {abs : CfgAbsEnv} {st : CfgTgtState} {dst : CfgPhysReg} {sdst : Nat} {val : UInt64}
    (hAgree : envAgrees srcEnv initRegs abs st) :
    envAgrees (updateSrcEnv srcEnv sdst val) initRegs
      (setLoc (killSrcVar abs sdst) (.reg dst) (.srcVar sdst))
      { st with regs := updateReg st.regs dst val } := by
  unfold envAgrees at hAgree ⊢
  intro e he
  unfold setLoc at he
  cases List.mem_cons.mp he with
  | inl hHead =>
      subst hHead
      simp [evalValRef, updateSrcEnv, readLoc, updateReg]
  | inr hTail =>
      have ⟨hKill, hNeLoc⟩ := mem_removeLoc_iff.mp hTail
      have ⟨hMem, hNeVal⟩ := mem_killSrcVar_iff.mp hKill
      rw [evalValRef_updateSrcEnv_ne hNeVal]
      rw [readLoc_updateReg_ne st dst val e.loc hNeLoc]
      exact hAgree e hMem

-- ============================================================================
-- 6. Block-Level & Instruction-List Soundness Lemmas
-- ============================================================================

private theorem stepInsertedOp_sound {srcEnv : CfgSrcEnv} {initRegs : CfgPhysReg → UInt64}
    {peakStack : Nat} {abs abs' : CfgAbsEnv} {st : CfgTgtState} {op : CfgTgtOp}
    (hAgree : envAgrees srcEnv initRegs abs st)
    (hStack : st.maxStackBytes ≤ peakStack)
    (hStep : stepInsertedOp peakStack abs op = some abs') :
    envAgrees srcEnv initRegs abs' (execTgtOp st op) ∧
    (execTgtOp st op).maxStackBytes ≤ peakStack := by
  cases op with
  | movReg dst src =>
      unfold stepInsertedOp at hStep
      dsimp only at hStep
      cases hLook : lookupLoc abs (.reg src) with
      | none => rw [hLook] at hStep; cases hStep
      | some sv =>
          rw [hLook] at hStep
          have hEq := Option.some.inj hStep
          subst hEq
          have hVal := evalValRef_of_lookupLoc hAgree hLook
          exact ⟨envAgrees_setReg_sameSrc hAgree (by simpa [readLoc] using hVal), hStack⟩
  | movImm dst imm =>
      unfold stepInsertedOp at hStep
      have hEq := Option.some.inj hStep
      subst hEq
      exact ⟨envAgrees_setReg_sameSrc hAgree rfl, hStack⟩
  | spill slot src =>
      unfold stepInsertedOp at hStep
      by_cases hBound : slotEndBytes slot ≤ peakStack
      · simp only [hBound, decide_true, ↓reduceIte] at hStep
        cases hLook : lookupLoc abs (.reg src) with
        | none => rw [hLook] at hStep; cases hStep
        | some sv =>
            rw [hLook] at hStep
            have hEq := Option.some.inj hStep
            subst hEq
            have hVal := evalValRef_of_lookupLoc hAgree hLook
            refine ⟨envAgrees_setSlot_sameSrc hAgree (by simpa [readLoc] using hVal), ?_⟩
            simp only [execTgtOp]
            exact Nat.max_le.mpr ⟨hStack, hBound⟩
      · simp only [hBound, decide_false, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hStep
  | reload dst slot =>
      unfold stepInsertedOp at hStep
      by_cases hBound : slotEndBytes slot ≤ peakStack
      · simp only [hBound, decide_true, ↓reduceIte] at hStep
        cases hLook : lookupLoc abs (.slot slot) with
        | none => rw [hLook] at hStep; cases hStep
        | some sv =>
            rw [hLook] at hStep
            have hEq := Option.some.inj hStep
            subst hEq
            have hVal := evalValRef_of_lookupLoc hAgree hLook
            refine ⟨envAgrees_setReg_sameSrc hAgree (by simpa [readLoc] using hVal), ?_⟩
            simp only [execTgtOp]
            exact Nat.max_le.mpr ⟨hStack, hBound⟩
      · simp only [hBound, decide_false, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hStep
  | binOp _ _ _ _ =>
      unfold stepInsertedOp at hStep
      cases hStep

private theorem checkInsertedOps_sound {srcEnv : CfgSrcEnv} {initRegs : CfgPhysReg → UInt64}
    {peakStack : Nat} {ops : List CfgTgtOp} {abs abs' : CfgAbsEnv} {st : CfgTgtState}
    (hAgree : envAgrees srcEnv initRegs abs st)
    (hStack : st.maxStackBytes ≤ peakStack)
    (hCheck : checkInsertedOps peakStack abs ops = some abs') :
    envAgrees srcEnv initRegs abs' (execTgtOps st ops) ∧
    (execTgtOps st ops).maxStackBytes ≤ peakStack := by
  induction ops generalizing abs st with
  | nil =>
      unfold checkInsertedOps at hCheck
      have hEq := Option.some.inj hCheck
      subst hEq
      exact ⟨hAgree, hStack⟩
  | cons op rest ih =>
      unfold checkInsertedOps at hCheck
      cases hStep : stepInsertedOp peakStack abs op with
      | none => rw [hStep] at hCheck; cases hCheck
      | some abs1 =>
          rw [hStep] at hCheck
          have ⟨hAgree1, hStack1⟩ := stepInsertedOp_sound hAgree hStack hStep
          exact ih hAgree1 hStack1 hCheck

private theorem checkFromSrcOps_sound {initRegs : CfgPhysReg → UInt64}
    {peakStack : Nat} {tgtOps : List CfgTgtOp} {srcOps : List CfgSrcOp}
    {srcEnv srcEnv' : CfgSrcEnv} {abs abs' : CfgAbsEnv} {st : CfgTgtState}
    (hAgree : envAgrees srcEnv initRegs abs st)
    (hStack : st.maxStackBytes ≤ peakStack)
    (hCheck : checkFromSrcOps peakStack abs srcOps tgtOps = some abs')
    (hSrc : execSrcOps srcEnv srcOps = some srcEnv') :
    envAgrees srcEnv' initRegs abs' (execTgtOps st tgtOps) ∧
    (execTgtOps st tgtOps).maxStackBytes ≤ peakStack := by
  induction tgtOps generalizing srcOps srcEnv abs st with
  | nil =>
      cases srcOps with
      | nil =>
          unfold checkFromSrcOps at hCheck
          unfold execSrcOps at hSrc
          have hAbsEq := Option.some.inj hCheck
          have hEnvEq := Option.some.inj hSrc
          subst hAbsEq; subst hEnvEq
          exact ⟨hAgree, hStack⟩
      | cons _ _ =>
          unfold checkFromSrcOps at hCheck
          cases hCheck
  | cons top trest ih =>
      cases top with
      | spill slot srcReg =>
          unfold checkFromSrcOps at hCheck
          by_cases hBound : slotEndBytes slot ≤ peakStack
          · simp only [hBound, decide_true, ↓reduceIte] at hCheck
            cases hLook : lookupLoc abs (.reg srcReg) with
            | none => rw [hLook] at hCheck; cases hCheck
            | some sv =>
                rw [hLook] at hCheck
                have hVal := evalValRef_of_lookupLoc hAgree hLook
                have hAgree1 :
                    envAgrees srcEnv initRegs (setLoc abs (.slot slot) sv)
                      (execTgtOp st (.spill slot srcReg)) :=
                  envAgrees_setSlot_sameSrc hAgree (by simpa [readLoc] using hVal)
                have hStack1 : (execTgtOp st (.spill slot srcReg)).maxStackBytes ≤ peakStack := by
                  simp only [execTgtOp]
                  exact Nat.max_le.mpr ⟨hStack, hBound⟩
                exact ih hAgree1 hStack1 hCheck hSrc
          · simp only [hBound, decide_false, Bool.false_eq_true, ↓reduceIte] at hCheck
            cases hCheck
      | reload dstReg slot =>
          unfold checkFromSrcOps at hCheck
          by_cases hBound : slotEndBytes slot ≤ peakStack
          · simp only [hBound, decide_true, ↓reduceIte] at hCheck
            cases hLook : lookupLoc abs (.slot slot) with
            | none => rw [hLook] at hCheck; cases hCheck
            | some sv =>
                rw [hLook] at hCheck
                have hVal := evalValRef_of_lookupLoc hAgree hLook
                have hAgree1 :
                    envAgrees srcEnv initRegs (setLoc abs (.reg dstReg) sv)
                      (execTgtOp st (.reload dstReg slot)) :=
                  envAgrees_setReg_sameSrc hAgree (by simpa [readLoc] using hVal)
                have hStack1 : (execTgtOp st (.reload dstReg slot)).maxStackBytes ≤ peakStack := by
                  simp only [execTgtOp]
                  exact Nat.max_le.mpr ⟨hStack, hBound⟩
                exact ih hAgree1 hStack1 hCheck hSrc
          · simp only [hBound, decide_false, Bool.false_eq_true, ↓reduceIte] at hCheck
            cases hCheck
      | binOp op dstReg lhsReg rhsReg =>
          unfold checkFromSrcOps at hCheck
          cases srcOps with
          | nil => cases hCheck
          | cons sop srest =>
              cases sop with
              | const _ _ => cases hCheck
              | copy _ _ => cases hCheck
              | binOp sOp sdst slhs srhs =>
                  dsimp only at hCheck
                  split at hCheck
                  · rename_i hCond
                    simp only [Bool.and_eq_true] at hCond
                    have hOpEq : op = sOp := eq_of_beq hCond.1.1
                    have hLhs := srcEnv_of_locHoldsSrcVar hAgree hCond.1.2
                    have hRhs := srcEnv_of_locHoldsSrcVar hAgree hCond.2
                    subst hOpEq
                    unfold execSrcOps at hSrc
                    simp only [execSrcOp, hLhs, hRhs] at hSrc
                    have hAgree1 := envAgrees_setReg_updateSrc (dst := dstReg) (sdst := sdst)
                      (val := evalBinOp op (st.regs lhsReg) (st.regs rhsReg)) hAgree
                    exact ih hAgree1 hStack hCheck hSrc
                  · cases hCheck
      | movImm dstReg imm =>
          unfold checkFromSrcOps at hCheck
          cases srcOps with
          | nil =>
              dsimp only at hCheck
              have hAgree1 := envAgrees_setReg_sameSrc (dst := dstReg) (sv := .constVal imm)
                (val := imm) (newMax := st.maxStackBytes) hAgree rfl
              exact ih hAgree1 hStack hCheck hSrc
          | cons sop srest =>
              cases sop with
              | const sdst simm =>
                  dsimp only at hCheck
                  split at hCheck
                  · rename_i hImmEq
                    have hEq : imm = simm := eq_of_beq hImmEq
                    subst hEq
                    unfold execSrcOps at hSrc
                    simp only [execSrcOp] at hSrc
                    have hAgree1 := envAgrees_setReg_updateSrc (dst := dstReg) (sdst := sdst)
                      (val := imm) hAgree
                    exact ih hAgree1 hStack hCheck hSrc
                  · have hAgree1 := envAgrees_setReg_sameSrc (dst := dstReg) (sv := .constVal imm)
                      (val := imm) (newMax := st.maxStackBytes) hAgree rfl
                    exact ih hAgree1 hStack hCheck hSrc
              | copy _ _ =>
                  dsimp only at hCheck
                  have hAgree1 := envAgrees_setReg_sameSrc (dst := dstReg) (sv := .constVal imm)
                    (val := imm) (newMax := st.maxStackBytes) hAgree rfl
                  exact ih hAgree1 hStack hCheck hSrc
              | binOp _ _ _ _ =>
                  dsimp only at hCheck
                  have hAgree1 := envAgrees_setReg_sameSrc (dst := dstReg) (sv := .constVal imm)
                    (val := imm) (newMax := st.maxStackBytes) hAgree rfl
                  exact ih hAgree1 hStack hCheck hSrc
      | movReg dstReg srcReg =>
          unfold checkFromSrcOps at hCheck
          cases srcOps with
          | nil =>
              dsimp only at hCheck
              cases hLook : lookupLoc abs (.reg srcReg) with
              | none => rw [hLook] at hCheck; cases hCheck
              | some sv =>
                  rw [hLook] at hCheck
                  have hVal := evalValRef_of_lookupLoc hAgree hLook
                  have hAgree1 := envAgrees_setReg_sameSrc (dst := dstReg) (sv := sv)
                    (val := st.regs srcReg) (newMax := st.maxStackBytes) hAgree
                    (by simpa [readLoc] using hVal)
                  exact ih hAgree1 hStack hCheck hSrc
          | cons sop srest =>
              cases sop with
              | copy sdst ssrc =>
                  dsimp only at hCheck
                  split at hCheck
                  · rename_i hHold
                    have hSrcEq := srcEnv_of_locHoldsSrcVar hAgree hHold
                    unfold execSrcOps at hSrc
                    simp only [execSrcOp, hSrcEq] at hSrc
                    have hAgree1 := envAgrees_setReg_updateSrc (dst := dstReg) (sdst := sdst)
                      (val := st.regs srcReg) hAgree
                    exact ih hAgree1 hStack hCheck hSrc
                  · cases hLook : lookupLoc abs (.reg srcReg) with
                    | none => rw [hLook] at hCheck; cases hCheck
                    | some sv =>
                        rw [hLook] at hCheck
                        have hVal := evalValRef_of_lookupLoc hAgree hLook
                        have hAgree1 := envAgrees_setReg_sameSrc (dst := dstReg) (sv := sv)
                          (val := st.regs srcReg) (newMax := st.maxStackBytes) hAgree
                          (by simpa [readLoc] using hVal)
                        exact ih hAgree1 hStack hCheck hSrc
              | const _ _ =>
                  dsimp only at hCheck
                  cases hLook : lookupLoc abs (.reg srcReg) with
                  | none => rw [hLook] at hCheck; cases hCheck
                  | some sv =>
                      rw [hLook] at hCheck
                      have hVal := evalValRef_of_lookupLoc hAgree hLook
                      have hAgree1 := envAgrees_setReg_sameSrc (dst := dstReg) (sv := sv)
                        (val := st.regs srcReg) (newMax := st.maxStackBytes) hAgree
                        (by simpa [readLoc] using hVal)
                      exact ih hAgree1 hStack hCheck hSrc
              | binOp _ _ _ _ =>
                  dsimp only at hCheck
                  cases hLook : lookupLoc abs (.reg srcReg) with
                  | none => rw [hLook] at hCheck; cases hCheck
                  | some sv =>
                      rw [hLook] at hCheck
                      have hVal := evalValRef_of_lookupLoc hAgree hLook
                      have hAgree1 := envAgrees_setReg_sameSrc (dst := dstReg) (sv := sv)
                        (val := st.regs srcReg) (newMax := st.maxStackBytes) hAgree
                        (by simpa [readLoc] using hVal)
                      exact ih hAgree1 hStack hCheck hSrc

-- ============================================================================
-- 7. Worklist Extraction, Initial Agreement & Callee-Saved Preservation
-- ============================================================================

private theorem runBlockWorklist_mem {src : SourceCfg} {tgt : TargetCfg}
    {w_cfg : CfgReshapeWitness} {w_ra : RegAllocEntriesWitness}
    {wl : List Nat} {tIdx : Nat}
    (hWl : runBlockWorklist src tgt w_cfg w_ra wl = true)
    (hMem : tIdx ∈ wl) :
    validateTargetBlock src tgt w_cfg w_ra tIdx = true := by
  induction wl with
  | nil => cases hMem
  | cons x rest ih =>
      unfold runBlockWorklist at hWl
      simp only [Bool.and_eq_true] at hWl
      cases List.mem_cons.mp hMem with
      | inl hEq => subst hEq; exact hWl.1
      | inr hIn => exact ih hWl.2 hIn

private theorem mem_buildArgEqs {arity : Nat} {e : CfgLocEq} (h : e ∈ buildArgEqs arity) :
    ∃ i : Nat, i < arity ∧ e = { loc := .reg (abiArgReg i), val := .srcVar i } := by
  induction arity with
  | zero => cases h
  | succ n ih =>
      unfold buildArgEqs at h
      cases List.mem_cons.mp h with
      | inl hHead => exact ⟨n, Nat.lt_succ_self n, hHead⟩
      | inr hTail =>
          have ⟨i, hi, he⟩ := ih hTail
          exact ⟨i, Nat.lt_succ_of_lt hi, he⟩

private theorem mem_buildCalleeSavedEqs {regs : List CfgPhysReg} {e : CfgLocEq}
    (h : e ∈ buildCalleeSavedEqs regs) :
    ∃ r : CfgPhysReg, r ∈ regs ∧ e = { loc := .reg r, val := .savedCs r } := by
  induction regs with
  | nil => cases h
  | cons r rest ih =>
      unfold buildCalleeSavedEqs at h
      cases List.mem_cons.mp h with
      | inl hHead => exact ⟨r, List.mem_cons_self, hHead⟩
      | inr hTail =>
          have ⟨r', hr', he⟩ := ih hTail
          exact ⟨r', List.mem_cons_of_mem r hr', he⟩

private theorem initEntryAbsEnv_agrees {arity : Nat} {args : Nat → UInt64}
    {initRegs : CfgPhysReg → UInt64} {stackMem0 : CfgMem}
    (hArgs : initArgsMatch arity args initRegs) :
    envAgrees (initSrcEnv arity args) initRegs (initEntryAbsEnv arity)
      (initTgtState initRegs stackMem0) := by
  unfold envAgrees initEntryAbsEnv
  intro e he
  cases List.mem_append.mp he with
  | inl hArg =>
      have ⟨i, hi, heq⟩ := mem_buildArgEqs hArg
      subst heq
      unfold initArgsMatch at hArgs
      have hReg := hArgs i hi
      simp [evalValRef, initSrcEnv, hi, readLoc, initTgtState, hReg]
  | inr hCs =>
      have ⟨r, _, heq⟩ := mem_buildCalleeSavedEqs hCs
      subst heq
      simp [evalValRef, readLoc, initTgtState]

private theorem mem_allCalleeSavedRegs_of_isCalleeSaved {r : CfgPhysReg}
    (h : isCalleeSaved r = true) : r ∈ allCalleeSavedRegs := by
  cases r <;> simp [isCalleeSaved, allCalleeSavedRegs] at h ⊢

private theorem calleeSavedPreserved_of_check {srcEnv : CfgSrcEnv}
    {initRegs : CfgPhysReg → UInt64} {abs : CfgAbsEnv} {st : CfgTgtState}
    (hAgree : envAgrees srcEnv initRegs abs st)
    (hCs : checkCalleeSavedPreserved abs = true) :
    calleeSavedPreserved initRegs st.regs := by
  unfold calleeSavedPreserved
  intro r hr
  have hMem := mem_allCalleeSavedRegs_of_isCalleeSaved hr
  unfold checkCalleeSavedPreserved at hCs
  rw [List.all_eq_true] at hCs
  have hLook : lookupLoc abs (.reg r) = some (.savedCs r) := eq_of_beq (hCs r hMem)
  have hEval := evalValRef_of_lookupLoc hAgree hLook
  simp only [evalValRef, readLoc] at hEval
  exact (Option.some.inj hEval).symm

-- ============================================================================
-- 8. Inserted-Chain Convergence & Lockstep CFG Simulation
-- ============================================================================

private theorem list_lt_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge => rw [List.getElem?_eq_none hge] at h; cases h

/-- Strong induction on `rank`: any `Origin.inserted srcAnchor rank` target block converges
in finitely many steps (`steps ≥ 1`) to a `Origin.fromSrc srcAnchor` target block while
preserving `srcEnv`, `envAgrees`, and `maxStackBytes ≤ peakStackBytes`. -/
private theorem sim_inserted_chain {src : SourceCfg} {tgt : TargetCfg}
    {w_cfg : CfgReshapeWitness} {w_ra : RegAllocEntriesWitness}
    {srcEnv : CfgSrcEnv} {initRegs : CfgPhysReg → UInt64}
    (hAllValid : ∀ t : Nat, t < tgt.blocks.length → validateTargetBlock src tgt w_cfg w_ra t = true)
    (hOrigLen : w_cfg.origins.length = tgt.blocks.length)
    (rank : Nat) :
    ∀ {r tIdx sIdx : Nat} {entryEqs : CfgAbsEnv} {st : CfgTgtState},
      r ≤ rank →
      w_cfg.origins[tIdx]? = some (.inserted sIdx r) →
      w_ra.blockEntries[tIdx]? = some entryEqs →
      envAgrees srcEnv initRegs entryEqs st →
      st.maxStackBytes ≤ w_ra.peakStackBytes →
      ∃ tIdx' entryEqs' st' steps,
        w_cfg.origins[tIdx']? = some (.fromSrc sIdx) ∧
        w_ra.blockEntries[tIdx']? = some entryEqs' ∧
        envAgrees srcEnv initRegs entryEqs' st' ∧
        st'.maxStackBytes ≤ w_ra.peakStackBytes ∧
        ∀ remFuel : Nat,
          execTargetLoop tgt tIdx st (steps + remFuel) = execTargetLoop tgt tIdx' st' remFuel := by
  induction rank with
  | zero =>
      intro r tIdx sIdx entryEqs st hr hOrig hEnt hAgree hStack
      have hr0 : r = 0 := Nat.le_zero.mp hr
      subst hr0
      have htLt : tIdx < tgt.blocks.length := by
        rw [← hOrigLen]; exact list_lt_of_getElem?_some hOrig
      have hValid := hAllValid tIdx htLt
      unfold validateTargetBlock at hValid
      cases hBlk : tgt.blocks[tIdx]? with
      | none => rw [hBlk, hOrig, hEnt] at hValid; simp at hValid
      | some tBlk =>
          rw [hBlk, hOrig, hEnt] at hValid
          dsimp only at hValid
          cases hOps : checkInsertedOps w_ra.peakStackBytes entryEqs tBlk.ops with
          | none => rw [hOps] at hValid; simp at hValid
          | some absExit =>
              rw [hOps] at hValid
              dsimp only at hValid
              cases hTerm : tBlk.term with
              | branch _ _ _ _ _ => rw [hTerm] at hValid; simp at hValid
              | ret => rw [hTerm] at hValid; simp at hValid
              | jmp nextTgt =>
                  rw [hTerm] at hValid
                  dsimp only at hValid
                  have ⟨hAgree1, hStack1⟩ := checkInsertedOps_sound hAgree hStack hOps
                  unfold checkEdgeFromInserted at hValid
                  cases hNextOrig : w_cfg.origins[nextTgt]? with
                  | none => rw [hNextOrig] at hValid; simp at hValid
                  | some origNext =>
                      cases hNextEnt : w_ra.blockEntries[nextTgt]? with
                      | none => rw [hNextOrig, hNextEnt] at hValid; simp at hValid
                      | some nextEqs =>
                          rw [hNextOrig, hNextEnt] at hValid
                          cases origNext with
                          | fromSrc sNext =>
                              simp only [Bool.and_eq_true] at hValid
                              have hsEq : sNext = sIdx := eq_of_beq hValid.1
                              subst hsEq
                              have hAgreeNext := envAgrees_entails hAgree1 hValid.2
                              refine ⟨nextTgt, nextEqs, execTgtOps st tBlk.ops, 1,
                                hNextOrig, hNextEnt, hAgreeNext, hStack1, ?_⟩
                              intro remFuel
                              have hAdd : 1 + remFuel = remFuel + 1 := Nat.add_comm 1 remFuel
                              rw [hAdd]
                              simp only [execTargetLoop, hBlk, hTerm]
                          | inserted sNext nextRank =>
                              simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
                              exact absurd hValid.1.2 (Nat.not_lt_zero nextRank)
  | succ k ih =>
      intro r tIdx sIdx entryEqs st hr hOrig hEnt hAgree hStack
      have htLt : tIdx < tgt.blocks.length := by
        rw [← hOrigLen]; exact list_lt_of_getElem?_some hOrig
      have hValid := hAllValid tIdx htLt
      unfold validateTargetBlock at hValid
      cases hBlk : tgt.blocks[tIdx]? with
      | none => rw [hBlk, hOrig, hEnt] at hValid; simp at hValid
      | some tBlk =>
          rw [hBlk, hOrig, hEnt] at hValid
          dsimp only at hValid
          cases hOps : checkInsertedOps w_ra.peakStackBytes entryEqs tBlk.ops with
          | none => rw [hOps] at hValid; simp at hValid
          | some absExit =>
              rw [hOps] at hValid
              dsimp only at hValid
              cases hTerm : tBlk.term with
              | branch _ _ _ _ _ => rw [hTerm] at hValid; simp at hValid
              | ret => rw [hTerm] at hValid; simp at hValid
              | jmp nextTgt =>
                  rw [hTerm] at hValid
                  dsimp only at hValid
                  have ⟨hAgree1, hStack1⟩ := checkInsertedOps_sound hAgree hStack hOps
                  unfold checkEdgeFromInserted at hValid
                  cases hNextOrig : w_cfg.origins[nextTgt]? with
                  | none => rw [hNextOrig] at hValid; simp at hValid
                  | some origNext =>
                      cases hNextEnt : w_ra.blockEntries[nextTgt]? with
                      | none => rw [hNextOrig, hNextEnt] at hValid; simp at hValid
                      | some nextEqs =>
                          rw [hNextOrig, hNextEnt] at hValid
                          cases origNext with
                          | fromSrc sNext =>
                              simp only [Bool.and_eq_true] at hValid
                              have hsEq : sNext = sIdx := eq_of_beq hValid.1
                              subst hsEq
                              have hAgreeNext := envAgrees_entails hAgree1 hValid.2
                              refine ⟨nextTgt, nextEqs, execTgtOps st tBlk.ops, 1,
                                hNextOrig, hNextEnt, hAgreeNext, hStack1, ?_⟩
                              intro remFuel
                              have hAdd : 1 + remFuel = remFuel + 1 := Nat.add_comm 1 remFuel
                              rw [hAdd]
                              simp only [execTargetLoop, hBlk, hTerm]
                          | inserted sNext nextRank =>
                              simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
                              have hsEq : sNext = sIdx := eq_of_beq hValid.1.1
                              subst hsEq
                              have hNextLe : nextRank ≤ k :=
                                Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hValid.1.2 hr)
                              have hAgreeNext := envAgrees_entails hAgree1 hValid.2
                              have ⟨tIdx', entryEqs', st', steps', hO', hE', hA', hS', hRun'⟩ :=
                                ih hNextLe hNextOrig hNextEnt hAgreeNext hStack1
                              refine ⟨tIdx', entryEqs', st', 1 + steps', hO', hE', hA', hS', ?_⟩
                              intro remFuel
                              have hAdd : 1 + steps' + remFuel = (steps' + remFuel) + 1 := by omega
                              rw [hAdd]
                              simp only [execTargetLoop, hBlk, hTerm]
                              exact hRun' remFuel

private theorem edgeToSrc_extract {w_cfg : CfgReshapeWitness} {w_ra : RegAllocEntriesWitness}
    {srcEnv : CfgSrcEnv} {initRegs : CfgPhysReg → UInt64} {absExit : CfgAbsEnv}
    {st : CfgTgtState} {expectedSrc nextTgt : Nat}
    (hAgree : envAgrees srcEnv initRegs absExit st)
    (hEdge : checkEdgeToSrc w_cfg w_ra absExit expectedSrc nextTgt = true) :
    ∃ nextEqs : CfgAbsEnv,
      w_ra.blockEntries[nextTgt]? = some nextEqs ∧
      envAgrees srcEnv initRegs nextEqs st ∧
      (w_cfg.origins[nextTgt]? = some (.fromSrc expectedSrc) ∨
       ∃ rank : Nat, w_cfg.origins[nextTgt]? = some (.inserted expectedSrc rank)) := by
  unfold checkEdgeToSrc at hEdge
  cases hOrig : w_cfg.origins[nextTgt]? with
  | none => rw [hOrig] at hEdge; simp at hEdge
  | some orig =>
      cases hEnt : w_ra.blockEntries[nextTgt]? with
      | none => rw [hOrig, hEnt] at hEdge; simp at hEdge
      | some nextEqs =>
          rw [hOrig, hEnt] at hEdge
          cases orig with
          | fromSrc s =>
              simp only [Bool.and_eq_true] at hEdge
              have hsEq : s = expectedSrc := eq_of_beq hEdge.1
              subst hsEq
              exact ⟨nextEqs, rfl, envAgrees_entails hAgree hEdge.2, Or.inl rfl⟩
          | inserted s rank =>
              simp only [Bool.and_eq_true] at hEdge
              have hsEq : s = expectedSrc := eq_of_beq hEdge.1
              subst hsEq
              exact ⟨nextEqs, rfl, envAgrees_entails hAgree hEdge.2, Or.inr ⟨rank, rfl⟩⟩

/-- Outer lockstep simulation on `srcFuel`: every terminating source trace is simulated by
a terminating target trace with identical return value, preserved callee-saved registers,
and stack usage bounded by `w_ra.peakStackBytes`. -/
private theorem sim_source_to_target {src : SourceCfg} {tgt : TargetCfg}
    {w_cfg : CfgReshapeWitness} {w_ra : RegAllocEntriesWitness}
    {initRegs : CfgPhysReg → UInt64}
    (hAllValid : ∀ t : Nat, t < tgt.blocks.length → validateTargetBlock src tgt w_cfg w_ra t = true)
    (hOrigLen : w_cfg.origins.length = tgt.blocks.length)
    (srcFuel : Nat) :
    ∀ {sIdx tIdx : Nat} {srcEnv : CfgSrcEnv} {entryEqs : CfgAbsEnv} {st : CfgTgtState}
      {retVal : UInt64},
      (w_cfg.origins[tIdx]? = some (.fromSrc sIdx) ∨
       ∃ rank : Nat, w_cfg.origins[tIdx]? = some (.inserted sIdx rank)) →
      w_ra.blockEntries[tIdx]? = some entryEqs →
      envAgrees srcEnv initRegs entryEqs st →
      st.maxStackBytes ≤ w_ra.peakStackBytes →
      execSourceLoop src sIdx srcEnv srcFuel = some retVal →
      ∃ tgtFuel res,
        execTargetLoop tgt tIdx st tgtFuel = some res ∧
        res.retVal = retVal ∧
        calleeSavedPreserved initRegs res.finalRegs ∧
        res.maxStackBytes ≤ w_ra.peakStackBytes := by
  induction srcFuel with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ _ hSrc
      simp [execSourceLoop] at hSrc
  | succ n ih =>
      intro sIdx tIdx srcEnv entryEqs st retVal hOrigDisj hEnt hAgree hStack hSrc
      -- First normalize an `inserted` block to its anchored `fromSrc sIdx` target block.
      have hSimFromSrc :
          ∀ {t0 : Nat} {eqs0 : CfgAbsEnv} {st0 : CfgTgtState},
            w_cfg.origins[t0]? = some (.fromSrc sIdx) →
            w_ra.blockEntries[t0]? = some eqs0 →
            envAgrees srcEnv initRegs eqs0 st0 →
            st0.maxStackBytes ≤ w_ra.peakStackBytes →
            ∃ tgtFuel res,
              execTargetLoop tgt t0 st0 tgtFuel = some res ∧
              res.retVal = retVal ∧
              calleeSavedPreserved initRegs res.finalRegs ∧
              res.maxStackBytes ≤ w_ra.peakStackBytes := by
        intro t0 eqs0 st0 hOrig0 hEnt0 hAgree0 hStack0
        have htLt : t0 < tgt.blocks.length := by
          rw [← hOrigLen]; exact list_lt_of_getElem?_some hOrig0
        have hValid := hAllValid t0 htLt
        unfold validateTargetBlock at hValid
        unfold execSourceLoop at hSrc
        cases hTBlk : tgt.blocks[t0]? with
        | none => rw [hTBlk, hOrig0, hEnt0] at hValid; simp at hValid
        | some tBlk =>
            rw [hTBlk, hOrig0, hEnt0] at hValid
            dsimp only at hValid
            cases hSBlk : src.blocks[sIdx]? with
            | none => rw [hSBlk] at hSrc; cases hSrc
            | some sBlk =>
                rw [hSBlk] at hValid hSrc
                dsimp only at hValid hSrc
                cases hSOps : execSrcOps srcEnv sBlk.ops with
                | none => rw [hSOps] at hSrc; cases hSrc
                | some srcEnv1 =>
                    rw [hSOps] at hSrc
                    dsimp only at hSrc
                    cases hCheckOps : checkFromSrcOps w_ra.peakStackBytes eqs0 sBlk.ops tBlk.ops with
                    | none => rw [hCheckOps] at hValid; simp at hValid
                    | some absExit =>
                        rw [hCheckOps] at hValid
                        dsimp only at hValid
                        have ⟨hAgree1, hStack1⟩ :=
                          checkFromSrcOps_sound hAgree0 hStack0 hCheckOps hSOps
                        cases hSTerm : sBlk.term with
                        | jmp sNext =>
                            rw [hSTerm] at hValid hSrc
                            cases hTTerm : tBlk.term with
                            | branch _ _ _ _ _ => rw [hTTerm] at hValid; simp at hValid
                            | ret => rw [hTTerm] at hValid; simp at hValid
                            | jmp tNext =>
                                rw [hTTerm] at hValid
                                have ⟨nextEqs, hNextEnt, hNextAgree, hNextOrig⟩ :=
                                  edgeToSrc_extract hAgree1 hValid
                                have ⟨tf', res, hRun', hRet', hCs', hStk'⟩ :=
                                  ih hNextOrig hNextEnt hNextAgree hStack1 hSrc
                                refine ⟨tf' + 1, res, ?_, hRet', hCs', hStk'⟩
                                simp only [execTargetLoop, hTBlk, hTTerm]
                                exact hRun'
                        | branch scmp slhs srhs sThen sElse =>
                            rw [hSTerm] at hValid hSrc
                            cases hTTerm : tBlk.term with
                            | jmp _ => rw [hTTerm] at hValid; simp at hValid
                            | ret => rw [hTTerm] at hValid; simp at hValid
                            | branch tcmp tlhs trhs tThen tElse =>
                                rw [hTTerm] at hValid
                                simp only [Bool.and_eq_true] at hValid
                                have hCmpEq : scmp = tcmp := eq_of_beq hValid.1.1.1.1
                                have hLhs := srcEnv_of_locHoldsSrcVar hAgree1 hValid.1.1.1.2
                                have hRhs := srcEnv_of_locHoldsSrcVar hAgree1 hValid.1.1.2
                                have hThenEdge := hValid.1.2
                                have hElseEdge := hValid.2
                                subst hCmpEq
                                simp only [hLhs, hRhs] at hSrc
                                by_cases hBr :
                                    evalCmpOp scmp ((execTgtOps st0 tBlk.ops).regs tlhs)
                                      ((execTgtOps st0 tBlk.ops).regs trhs) = true
                                · simp only [hBr, ↓reduceIte] at hSrc
                                  have ⟨nextEqs, hNextEnt, hNextAgree, hNextOrig⟩ :=
                                    edgeToSrc_extract hAgree1 hThenEdge
                                  have ⟨tf', res, hRun', hRet', hCs', hStk'⟩ :=
                                    ih hNextOrig hNextEnt hNextAgree hStack1 hSrc
                                  refine ⟨tf' + 1, res, ?_, hRet', hCs', hStk'⟩
                                  simp only [execTargetLoop, hTBlk, hTTerm, hBr, ↓reduceIte]
                                  exact hRun'
                                · have hBrF :
                                      evalCmpOp scmp ((execTgtOps st0 tBlk.ops).regs tlhs)
                                        ((execTgtOps st0 tBlk.ops).regs trhs) = false :=
                                    Bool.eq_false_iff.mpr hBr
                                  simp only [hBrF, Bool.false_eq_true, ↓reduceIte] at hSrc
                                  have ⟨nextEqs, hNextEnt, hNextAgree, hNextOrig⟩ :=
                                    edgeToSrc_extract hAgree1 hElseEdge
                                  have ⟨tf', res, hRun', hRet', hCs', hStk'⟩ :=
                                    ih hNextOrig hNextEnt hNextAgree hStack1 hSrc
                                  refine ⟨tf' + 1, res, ?_, hRet', hCs', hStk'⟩
                                  simp only [execTargetLoop, hTBlk, hTTerm, hBrF,
                                    Bool.false_eq_true, ↓reduceIte]
                                  exact hRun'
                        | ret retVar =>
                            rw [hSTerm] at hValid hSrc
                            dsimp only at hSrc
                            cases hTTerm : tBlk.term with
                            | jmp _ => rw [hTTerm] at hValid; simp at hValid
                            | branch _ _ _ _ _ => rw [hTTerm] at hValid; simp at hValid
                            | ret =>
                                rw [hTTerm] at hValid
                                simp only [Bool.and_eq_true] at hValid
                                have hRetSrc := srcEnv_of_locHoldsSrcVar hAgree1 hValid.1
                                have hCsPres := calleeSavedPreserved_of_check hAgree1 hValid.2
                                rw [hRetSrc] at hSrc
                                have hValEq : (execTgtOps st0 tBlk.ops).regs .rax = retVal :=
                                  Option.some.inj hSrc
                                refine ⟨1,
                                  { retVal := (execTgtOps st0 tBlk.ops).regs .rax
                                    finalRegs := (execTgtOps st0 tBlk.ops).regs
                                    maxStackBytes := (execTgtOps st0 tBlk.ops).maxStackBytes },
                                  ?_, hValEq, hCsPres, hStack1⟩
                                simp only [execTargetLoop, hTBlk, hTTerm]
      cases hOrigDisj with
      | inl hFrom => exact hSimFromSrc hFrom hEnt hAgree hStack
      | inr hIns =>
          rcases hIns with ⟨rank, hOrigIns⟩
          have ⟨tIdx', entryEqs', st', steps, hO', hE', hA', hS', hRun⟩ :=
            sim_inserted_chain hAllValid hOrigLen rank (Nat.le_refl rank)
              hOrigIns hEnt hAgree hStack
          have ⟨tf', res, hExec', hRet', hCs', hStk'⟩ := hSimFromSrc hO' hE' hA' hS'
          refine ⟨steps + tf', res, ?_, hRet', hCs', hStk'⟩
          rw [hRun tf']
          exact hExec'

-- ============================================================================
-- 9. Single Reusable Meta-Theorem + Fuel Monotonicity / Uniqueness Corollary
-- ============================================================================

/-- **Single Reusable Meta-Theorem (`validate_cfg_regalloc_sound`):**
If `validateCfgRegAlloc src tgt w_cfg w_ra = true`, then for EVERY arbitrary initial stack
memory `(stackMem0 : CfgMem)` (Inv #17), EVERY argument tuple `args`, EVERY initial register
file `initRegs` matching the SysV ABI entry precondition, and EVERY terminating source
execution returning `retVal`, executing `tgt` reaches `ret` with:
1. Exact same 64-bit return value (`res.retVal = retVal`),
2. All System V callee-saved registers preserved (`calleeSavedPreserved initRegs res.finalRegs`),
3. Instruction-derived stack usage bounded by `w_ra.peakStackBytes` (`res.maxStackBytes ≤ w_ra.peakStackBytes`). -/
theorem validate_cfg_regalloc_sound
    (src : SourceCfg) (tgt : TargetCfg)
    (w_cfg : CfgReshapeWitness) (w_ra : RegAllocEntriesWitness)
    (hValid : validateCfgRegAlloc src tgt w_cfg w_ra = true)
    (args : Nat → UInt64) (initRegs : CfgPhysReg → UInt64) (stackMem0 : CfgMem)
    (hArgs : initArgsMatch src.arity args initRegs)
    (srcFuel : Nat) (retVal : UInt64)
    (hSrc : execSourceCfg src args srcFuel = some retVal) :
    ∃ tgtFuel res,
      execTargetCfg tgt initRegs stackMem0 tgtFuel = some res ∧
      res.retVal = retVal ∧
      calleeSavedPreserved initRegs res.finalRegs ∧
      res.maxStackBytes ≤ w_ra.peakStackBytes := by
  unfold validateCfgRegAlloc at hValid
  simp only [Bool.and_eq_true] at hValid
  have hEntry := hValid.1
  have hWl := hValid.2
  have hAllValid : ∀ t : Nat, t < tgt.blocks.length →
      validateTargetBlock src tgt w_cfg w_ra t = true := by
    intro t ht
    exact runBlockWorklist_mem hWl (List.mem_range.mpr ht)
  unfold validateEntry at hEntry
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hEntry
  have hOrigLen : w_cfg.origins.length = tgt.blocks.length := eq_of_beq hEntry.1.1.2
  have hInitAgree := initEntryAbsEnv_agrees (stackMem0 := stackMem0) hArgs
  have hEntryMatch := hEntry.2
  cases hOrig : w_cfg.origins[tgt.entry]? with
  | none => rw [hOrig] at hEntryMatch; simp at hEntryMatch
  | some orig =>
      cases hEnt : w_ra.blockEntries[tgt.entry]? with
      | none => rw [hOrig, hEnt] at hEntryMatch; simp at hEntryMatch
      | some entryEqs =>
          rw [hOrig, hEnt] at hEntryMatch
          have hOrigDisj :
              (w_cfg.origins[tgt.entry]? = some (.fromSrc src.entry) ∨
               ∃ rank : Nat, w_cfg.origins[tgt.entry]? = some (.inserted src.entry rank)) ∧
              envAgrees (initSrcEnv src.arity args) initRegs entryEqs
                (initTgtState initRegs stackMem0) := by
            cases orig with
            | fromSrc s =>
                simp only [Bool.and_eq_true] at hEntryMatch
                have hsEq : s = src.entry := eq_of_beq hEntryMatch.1
                subst hsEq
                exact ⟨Or.inl hOrig, envAgrees_entails hInitAgree hEntryMatch.2⟩
            | inserted s rank =>
                simp only [Bool.and_eq_true] at hEntryMatch
                have hsEq : s = src.entry := eq_of_beq hEntryMatch.1
                subst hsEq
                exact ⟨Or.inr ⟨rank, hOrig⟩, envAgrees_entails hInitAgree hEntryMatch.2⟩
          unfold execSourceCfg at hSrc
          have ⟨tgtFuel, res, hExec, hRet, hCs, hStk⟩ :=
            sim_source_to_target hAllValid hOrigLen srcFuel
              hOrigDisj.1 hEnt hOrigDisj.2 (Nat.zero_le _) hSrc
          refine ⟨tgtFuel, res, ?_, hRet, hCs, hStk⟩
          unfold execTargetCfg
          exact hExec

/-- Fuel monotonicity of `execTargetLoop`: once target execution halts with `some res`,
any greater or equal fuel produces the exact same `res`. -/
private theorem execTargetLoop_mono {tgt : TargetCfg} {f1 f2 : Nat}
    {tIdx : Nat} {st : CfgTgtState} {res : CfgTgtResult}
    (hRun : execTargetLoop tgt tIdx st f1 = some res)
    (hLe : f1 ≤ f2) :
    execTargetLoop tgt tIdx st f2 = some res := by
  induction f1 generalizing f2 tIdx st with
  | zero => simp [execTargetLoop] at hRun
  | succ k ih =>
      cases f2 with
      | zero => exact absurd hLe (Nat.not_succ_le_zero k)
      | succ m =>
          have hKm : k ≤ m := Nat.le_of_succ_le_succ hLe
          unfold execTargetLoop at hRun ⊢
          cases hBlk : tgt.blocks[tIdx]? with
          | none => rw [hBlk] at hRun; cases hRun
          | some blk =>
              rw [hBlk] at hRun
              dsimp only at hRun ⊢
              cases hTerm : blk.term with
              | jmp next =>
                  rw [hTerm] at hRun
                  dsimp only at hRun ⊢
                  exact ih hRun hKm
              | branch cmp lhs rhs tBlk eBlk =>
                  rw [hTerm] at hRun
                  dsimp only at hRun ⊢
                  split at hRun
                  · rename_i hCond
                    simp only [hCond]
                    exact ih hRun hKm
                  · rename_i hCond
                    simp only [hCond]
                    exact ih hRun hKm
              | ret =>
                  rw [hTerm] at hRun
                  dsimp only at hRun ⊢
                  exact hRun

/-- Fuel monotonicity for top-level `execTargetCfg`. -/
theorem execTargetCfg_mono {tgt : TargetCfg} {initRegs : CfgPhysReg → UInt64}
    {stackMem0 : CfgMem} {f1 f2 : Nat} {res : CfgTgtResult}
    (hRun : execTargetCfg tgt initRegs stackMem0 f1 = some res)
    (hLe : f1 ≤ f2) :
    execTargetCfg tgt initRegs stackMem0 f2 = some res := by
  unfold execTargetCfg at hRun ⊢
  exact execTargetLoop_mono hRun hLe

/-- Determinism / any-fuel soundness corollary: if `tgt` terminates under ANY fuel `anyFuel`
with `res`, then `res` MUST match the source return value, preserve all callee-saved
registers, and respect `w_ra.peakStackBytes`. -/
theorem validate_cfg_regalloc_sound_any_fuel
    (src : SourceCfg) (tgt : TargetCfg)
    (w_cfg : CfgReshapeWitness) (w_ra : RegAllocEntriesWitness)
    (hValid : validateCfgRegAlloc src tgt w_cfg w_ra = true)
    (args : Nat → UInt64) (initRegs : CfgPhysReg → UInt64) (stackMem0 : CfgMem)
    (hArgs : initArgsMatch src.arity args initRegs)
    (srcFuel anyFuel : Nat) (retVal : UInt64) (res : CfgTgtResult)
    (hSrc : execSourceCfg src args srcFuel = some retVal)
    (hTgt : execTargetCfg tgt initRegs stackMem0 anyFuel = some res) :
    res.retVal = retVal ∧
    calleeSavedPreserved initRegs res.finalRegs ∧
    res.maxStackBytes ≤ w_ra.peakStackBytes := by
  have ⟨tgtFuel, res0, hTgt0, hRet0, hCs0, hStk0⟩ :=
    validate_cfg_regalloc_sound src tgt w_cfg w_ra hValid args initRegs stackMem0 hArgs
      srcFuel retVal hSrc
  have hEq : res = res0 := by
    cases Nat.le_total anyFuel tgtFuel with
    | inl hLe =>
        have h1 := execTargetCfg_mono hTgt hLe
        rw [hTgt0] at h1
        exact (Option.some.inj h1).symm
    | inr hLe =>
        have h1 := execTargetCfg_mono hTgt0 hLe
        rw [hTgt] at h1
        exact Option.some.inj h1
  subst hEq
  exact ⟨hRet0, hCs0, hStk0⟩

-- ============================================================================
-- 10. Concrete Positive Controls (Split-Loop / Hoisted-Spill & 2x Unrolled Loop)
-- ============================================================================

/-- Source CFG: `fn split_loop_acc(n: i64, seed: i64) -> i64`
- Block 0 (entry): `v2 := 0; v3 := 0; v4 := 1; jmp 1`
- Block 1 (loop_head): `if v3 < v0 then goto 2 else goto 3`
- Block 2 (loop_body): `v2 := v2 + v1; v2 := v2 ^ v3; v3 := v3 + v4; jmp 1`
- Block 3 (exit): `ret v2` -/
def splitLoopSrcCfg : SourceCfg :=
  { arity := 2
    entry := 0
    blocks := [
      -- Block 0: entry
      { ops := [.const 2 0, .const 3 0, .const 4 1]
        term := .jmp 1 },
      -- Block 1: loop_head
      { ops := []
        term := .branch .ult 3 0 2 3 },
      -- Block 2: loop_body
      { ops := [.binOp .add 2 2 1, .binOp .bitXor 2 2 3, .binOp .add 3 3 4]
        term := .jmp 1 },
      -- Block 3: exit
      { ops := []
        term := .ret 2 }
    ] }

/-- Target CFG for `splitLoopSrcCfg` featuring:
- `tBlk 0` (`inserted 0 1`): prologue saving callee-saved `rbx` -> `slot 0`, `r12` -> `slot 1`,
  moving args `rdi -> rbx`, `rsi -> r12`.
- `tBlk 1` (`fromSrc 0`): initializes `rax := 0`, `rcx := 0`, `rdx := 1`.
- `tBlk 2` (`inserted 1 0`): hoisted-spill preheader spilling `seed (v1)` to `slot 2` once.
- `tBlk 3` (`fromSrc 1`): loop head `rcx < rbx ? tBlk 4 : tBlk 6`.
- `tBlk 4` (`inserted 2 0`): split-edge reload block loading `seed (v1)` from `slot 2` into `r8`.
- `tBlk 5` (`fromSrc 2`): loop body `rax += r8; rax ^= rcx; rcx += rdx; jmp 3`.
- `tBlk 6` (`fromSrc 3`): epilogue restoring `rbx` from `slot 0`, `r12` from `slot 1`, `ret`. -/
def splitLoopTgtCfg : TargetCfg :=
  { entry := 0
    blocks := [
      -- tBlk 0 (inserted 0 1): prologue
      { ops := [.spill 0 .rbx, .spill 1 .r12, .movReg .rbx .rdi, .movReg .r12 .rsi]
        term := .jmp 1 },
      -- tBlk 1 (fromSrc 0): entry init
      { ops := [.movImm .rax 0, .movImm .rcx 0, .movImm .rdx 1]
        term := .jmp 2 },
      -- tBlk 2 (inserted 1 0): hoisted spill preheader
      { ops := [.spill 2 .r12]
        term := .jmp 3 },
      -- tBlk 3 (fromSrc 1): loop header
      { ops := []
        term := .branch .ult .rcx .rbx 4 6 },
      -- tBlk 4 (inserted 2 0): split edge reload into r8
      { ops := [.reload .r8 2]
        term := .jmp 5 },
      -- tBlk 5 (fromSrc 2): loop body
      { ops := [.binOp .add .rax .rax .r8, .binOp .bitXor .rax .rax .rcx,
                .binOp .add .rcx .rcx .rdx]
        term := .jmp 3 },
      -- tBlk 6 (fromSrc 3): exit + callee-saved restore
      { ops := [.reload .rbx 0, .reload .r12 1]
        term := .ret }
    ] }

def splitLoopReshapeWitness : CfgReshapeWitness :=
  { origins := [
      .inserted 0 1,
      .fromSrc 0,
      .inserted 1 0,
      .fromSrc 1,
      .inserted 2 0,
      .fromSrc 2,
      .fromSrc 3
    ] }

def splitLoopRegAllocWitness : RegAllocEntriesWitness :=
  let csKeep : CfgAbsEnv := [
    { loc := .reg .r13, val := .savedCs .r13 },
    { loc := .reg .r14, val := .savedCs .r14 },
    { loc := .reg .r15, val := .savedCs .r15 }
  ]
  let csSavedSlots : CfgAbsEnv := [
    { loc := .slot 0, val := .savedCs .rbx },
    { loc := .slot 1, val := .savedCs .r12 }
  ] ++ csKeep
  let loopBase : CfgAbsEnv := [
    { loc := .reg .rbx, val := .srcVar 0 },
    { loc := .slot 2,   val := .srcVar 1 },
    { loc := .reg .rax, val := .srcVar 2 },
    { loc := .reg .rcx, val := .srcVar 3 },
    { loc := .reg .rdx, val := .srcVar 4 }
  ] ++ csSavedSlots
  { peakStackBytes := 24
    blockEntries := [
      -- tBlk 0 (prologue entry): raw SysV ABI args + intact callee-saved regs (zero stack slots!)
      [ { loc := .reg .rdi, val := .srcVar 0 },
        { loc := .reg .rsi, val := .srcVar 1 },
        { loc := .reg .rbx, val := .savedCs .rbx },
        { loc := .reg .r12, val := .savedCs .r12 } ] ++ csKeep,
      -- tBlk 1 (fromSrc 0)
      [ { loc := .reg .rbx, val := .srcVar 0 },
        { loc := .reg .r12, val := .srcVar 1 } ] ++ csSavedSlots,
      -- tBlk 2 (inserted hoisted-spill preheader)
      [ { loc := .reg .rbx, val := .srcVar 0 },
        { loc := .reg .r12, val := .srcVar 1 },
        { loc := .reg .rax, val := .srcVar 2 },
        { loc := .reg .rcx, val := .srcVar 3 },
        { loc := .reg .rdx, val := .srcVar 4 } ] ++ csSavedSlots,
      -- tBlk 3 (fromSrc 1: loop header)
      loopBase,
      -- tBlk 4 (inserted split edge before body)
      loopBase,
      -- tBlk 5 (fromSrc 2: loop body)
      { loc := .reg .r8, val := .srcVar 1 } :: loopBase,
      -- tBlk 6 (fromSrc 3: exit)
      { loc := .reg .rax, val := .srcVar 2 } :: csSavedSlots
    ] }

/-- **Positive Control 1:** The split-loop / hoisted-spill witness is accepted by
`validateCfgRegAlloc` via pure kernel reduction. -/
theorem pos_split_loop_hoisted_spill_valid :
    validateCfgRegAlloc splitLoopSrcCfg splitLoopTgtCfg
      splitLoopReshapeWitness splitLoopRegAllocWitness = true := by
  decide

/-- **Positive Control 1 Soundness Corollary:** For EVERY arbitrary initial stack memory
`(stackMem0 : CfgMem)` and valid input registers, `splitLoopTgtCfg` computes the exact
return value of `splitLoopSrcCfg`, preserves all callee-saved registers, and uses `≤ 24`
bytes of stack. -/
theorem pos_split_loop_hoisted_spill_sound
    (args : Nat → UInt64) (initRegs : CfgPhysReg → UInt64) (stackMem0 : CfgMem)
    (hArgs : initArgsMatch splitLoopSrcCfg.arity args initRegs)
    (srcFuel : Nat) (retVal : UInt64)
    (hSrc : execSourceCfg splitLoopSrcCfg args srcFuel = some retVal) :
    ∃ tgtFuel res,
      execTargetCfg splitLoopTgtCfg initRegs stackMem0 tgtFuel = some res ∧
      res.retVal = retVal ∧
      calleeSavedPreserved initRegs res.finalRegs ∧
      res.maxStackBytes ≤ 24 :=
  validate_cfg_regalloc_sound splitLoopSrcCfg splitLoopTgtCfg
    splitLoopReshapeWitness splitLoopRegAllocWitness
    pos_split_loop_hoisted_spill_valid
    args initRegs stackMem0 hArgs srcFuel retVal hSrc

/-- **Positive Control 2 (2x Loop Unrolling):** Two distinct target loop copies
(`tBlk 1/2` and `tBlk 3/4`) both map many-to-one to `Origin.fromSrc 1` and `Origin.fromSrc 2`
with alternating accumulator/counter register assignments, demonstrating genuine CFG
unrolling validation. -/
def unrolledLoopTgtCfg : TargetCfg :=
  { entry := 0
    blocks := [
      -- tBlk 0 (fromSrc 0): entry init (acc in rax, i in rcx, one in rdx, n in rdi, seed in rsi)
      { ops := [.movImm .rax 0, .movImm .rcx 0, .movImm .rdx 1]
        term := .jmp 1 },
      -- tBlk 1 (fromSrc 1): unrolled header copy A
      { ops := []
        term := .branch .ult .rcx .rdi 2 5 },
      -- tBlk 2 (fromSrc 2): unrolled body copy A -> jumps to header copy B
      { ops := [.binOp .add .rax .rax .rsi, .binOp .bitXor .rax .rax .rcx,
                .binOp .add .rcx .rcx .rdx]
        term := .jmp 3 },
      -- tBlk 3 (fromSrc 1): unrolled header copy B
      { ops := []
        term := .branch .ult .rcx .rdi 4 5 },
      -- tBlk 4 (fromSrc 2): unrolled body copy B -> jumps back to header copy A
      { ops := [.binOp .add .rax .rax .rsi, .binOp .bitXor .rax .rax .rcx,
                .binOp .add .rcx .rcx .rdx]
        term := .jmp 1 },
      -- tBlk 5 (fromSrc 3): exit (zero spills needed, 0 stack bytes!)
      { ops := []
        term := .ret }
    ] }

def unrolledLoopReshapeWitness : CfgReshapeWitness :=
  { origins := [.fromSrc 0, .fromSrc 1, .fromSrc 2, .fromSrc 1, .fromSrc 2, .fromSrc 3] }

def unrolledLoopRegAllocWitness : RegAllocEntriesWitness :=
  let csAll : CfgAbsEnv := buildCalleeSavedEqs allCalleeSavedRegs
  let loopEqs : CfgAbsEnv := [
    { loc := .reg .rdi, val := .srcVar 0 },
    { loc := .reg .rsi, val := .srcVar 1 },
    { loc := .reg .rax, val := .srcVar 2 },
    { loc := .reg .rcx, val := .srcVar 3 },
    { loc := .reg .rdx, val := .srcVar 4 }
  ] ++ csAll
  { peakStackBytes := 0
    blockEntries := [
      [ { loc := .reg .rdi, val := .srcVar 0 },
        { loc := .reg .rsi, val := .srcVar 1 } ] ++ csAll,
      loopEqs,
      loopEqs,
      loopEqs,
      loopEqs,
      { loc := .reg .rax, val := .srcVar 2 } :: csAll
    ] }

theorem pos_unrolled_loop_valid :
    validateCfgRegAlloc splitLoopSrcCfg unrolledLoopTgtCfg
      unrolledLoopReshapeWitness unrolledLoopRegAllocWitness = true := by
  decide

theorem pos_unrolled_loop_sound
    (args : Nat → UInt64) (initRegs : CfgPhysReg → UInt64) (stackMem0 : CfgMem)
    (hArgs : initArgsMatch splitLoopSrcCfg.arity args initRegs)
    (srcFuel : Nat) (retVal : UInt64)
    (hSrc : execSourceCfg splitLoopSrcCfg args srcFuel = some retVal) :
    ∃ tgtFuel res,
      execTargetCfg unrolledLoopTgtCfg initRegs stackMem0 tgtFuel = some res ∧
      res.retVal = retVal ∧
      calleeSavedPreserved initRegs res.finalRegs ∧
      res.maxStackBytes ≤ 0 :=
  validate_cfg_regalloc_sound splitLoopSrcCfg unrolledLoopTgtCfg
    unrolledLoopReshapeWitness unrolledLoopRegAllocWitness
    pos_unrolled_loop_valid
    args initRegs stackMem0 hArgs srcFuel retVal hSrc

-- ============================================================================
-- 11. Fail-Closed Negative Control Theorems (>= 5 Mandatory Controls)
-- ============================================================================

/-- **Negative Control 1 (`neg_forged_entry_equation_rejected`):**
Forging an unestablished entry equation (claiming `.rax = srcVar 0` at function entry when
`v0` arrives in `.rdi`) MUST be rejected fail-closed. -/
theorem neg_forged_entry_equation_rejected :
    let forgedEntries :=
      match splitLoopRegAllocWitness.blockEntries with
      | e0 :: rest => ({ loc := .reg .rax, val := .srcVar 0 } :: e0) :: rest
      | [] => []
    validateCfgRegAlloc splitLoopSrcCfg splitLoopTgtCfg splitLoopReshapeWitness
      { splitLoopRegAllocWitness with blockEntries := forgedEntries } = false := by
  decide

/-- **Negative Control 2 (`neg_clobbered_live_reg_across_split_edge_rejected`):**
Clobbering live register `.rdx` (holding `v4 = 1`) inside the split-edge block (`tBlk 4`)
before jumping to the loop body (`tBlk 5`) MUST be rejected fail-closed. -/
theorem neg_clobbered_live_reg_across_split_edge_rejected :
    let clobberedTgt : TargetCfg :=
      { splitLoopTgtCfg with
        blocks := splitLoopTgtCfg.blocks.set 4
          { ops := [.reload .r8 2, .movImm .rdx 99]
            term := .jmp 5 } }
    validateCfgRegAlloc splitLoopSrcCfg clobberedTgt
      splitLoopReshapeWitness splitLoopRegAllocWitness = false := by
  decide

/-- **Negative Control 3 (`neg_uninit_stack_reload_from_arbitrary_stackMem0_rejected`):**
Removing the hoisted spill `spill 2 .r12` from `tBlk 2` leaves stack `slot 2` uninitialized
(containing arbitrary `stackMem0 2`). Reloading `slot 2` in `tBlk 4` MUST be rejected
fail-closed. -/
theorem neg_uninit_stack_reload_from_arbitrary_stackMem0_rejected :
    let uninitTgt : TargetCfg :=
      { splitLoopTgtCfg with
        blocks := splitLoopTgtCfg.blocks.set 2
          { ops := []
            term := .jmp 3 } }
    validateCfgRegAlloc splitLoopSrcCfg uninitTgt
      splitLoopReshapeWitness splitLoopRegAllocWitness = false := by
  decide

/-- **Negative Control 4 (`neg_exceeded_peak_stack_bound_rejected`):**
Shrinking `peakStackBytes` from `24` to `16` makes accesses to `slot 2` (`[16, 24)`)
exceed the claimed stack frame bound and MUST be rejected fail-closed. -/
theorem neg_exceeded_peak_stack_bound_rejected :
    validateCfgRegAlloc splitLoopSrcCfg splitLoopTgtCfg splitLoopReshapeWitness
      { splitLoopRegAllocWitness with peakStackBytes := 16 } = false := by
  decide

/-- **Negative Control 5 (`neg_callee_saved_clobber_rejected`):**
Omitting `reload .rbx 0` in the epilogue (`tBlk 6`) leaves callee-saved register `.rbx`
clobbered with `v0` at `ret` and MUST be rejected fail-closed. -/
theorem neg_callee_saved_clobber_rejected :
    let clobberedCsTgt : TargetCfg :=
      { splitLoopTgtCfg with
        blocks := splitLoopTgtCfg.blocks.set 6
          { ops := [.reload .r12 1]
            term := .ret } }
    validateCfgRegAlloc splitLoopSrcCfg clobberedCsTgt
      splitLoopReshapeWitness splitLoopRegAllocWitness = false := by
  decide

/-- **Negative Control 6 (`neg_inserted_cycle_rejected`):**
An `Origin.inserted` block jumping to itself (non-decreasing rank cycle) MUST be rejected
fail-closed. -/
theorem neg_inserted_cycle_rejected :
    let cyclicTgt : TargetCfg :=
      { splitLoopTgtCfg with
        blocks := splitLoopTgtCfg.blocks.set 2
          { ops := [.spill 2 .r12]
            term := .jmp 2 } }
    validateCfgRegAlloc splitLoopSrcCfg cyclicTgt
      splitLoopReshapeWitness splitLoopRegAllocWitness = false := by
  decide

end NobleCfgRegAllocValid
