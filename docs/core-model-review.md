# Noble Instruction-Layer Core Model Review & Semantic Bridge Specification

## 1. Purpose & Epistemic Boundary

Independent proof kernels (`lean` 4.35, `nanoda_bin` @ strict 8 MiB stack, `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`) verify that **theorems follow logically from definitions**. They do **not** verify that a machine-model definition faithfully reflects physical x86-64 silicon.

Consequently:
1. Changes to any core instruction-layer semantics file are **TCB-critical** and require **mandatory human review against the AMD64 APM / Intel SDM** plus **live silicon differential verification** (`PROT_NONE` guard pages + `0xA5A5A5A5DEADBEEF` poisoned stack frames).
2. Rather than maintaining unbridged parallel x86-64 models or duplicating core types across proof files, Noble establishes **one explicitly named semantic bridge** (`verification/gpu-lower/proofs/NobleRegionBridge.lean`) and enforces **one authoritative definition per core type** via `noble-ci-gates lean-core-uniqueness`.

---

## 2. Named Endpoints & Core Model Selection

| Role | Module | Semantics Summary |
|---|---|---|
| **Source Model (Candidate Core)** | `NobleRegionMachine.lean` (`NobleNative.Cpu`, `step`, `advance`, `execRegionInsns`) | Validator-facing deterministic x86-64 leaf machine. Arithmetic/ALU/shift/imul/inc/xorSelf32 explicitly clear architectural flags (`flags := none`); flag consumers (`setcc`, `jcc`) fault (`ok := false`) on unknown flags; memory accesses are region-checked against declared `(base, size, writable)` extents with byte-level initialization tracking (`Buf := Array (Option UInt8)`); stack accesses are checked against aligned qword slots in `[sp - frame, sp)` with arbitrary initial `stackMem0 : Mem` and explicit `ret` reading `readMem64Le a.stackMem0 a.sp`. |
| **Target Admitted Model** | `X86_64RegAllocLinkedSem.lean` (`RALinkedState`, `StepRALinked`, `ExecRALinked`) + `X86_64FlagSafety.lean` (`StrictRALinkedState`, `StepRALinkedStrictFlags`, `ExecRALinkedStrictFlags`) | Admitted flat unified-memory x86-64 linked execution model (`mkUnifiedMem`, `unifiedToHeapMem`), supporting both leaves (`callees = []`) and linked `call rel32` + `ret` with concrete `RALinkedCallee` (`execFn`, `peakStackFn`, `CalleeInterfaceHolds`, `CalleeEntryFlagsInvariant`), arbitrary initial stack bytes `stackMem0 : Mem`, honest `ret` popping `[rsp]` into `retPc`, and adversarial caller-saved / flag / child-stack havoc (`RAHavoc`). |
| **Semantic Bridge** | `NobleRegionBridge.lean` (`bridge_entry`, `bridge_step`, `bridge_sim`, `bridge_transfer`) | Reusable simulation transferring `NobleRegionMachine` runs directly into both `ExecRALinkedStrictFlags` and `ExecRALinked` under 7 explicit consumer-checkable invariants (`BridgeInvariants`) over the decidable program class `BridgeProgramClass`. |

---

## 3. The 7 Explicit Bridge Invariants (`BridgeInvariants`)

Every synchronized state pair `(s : NobleNative.Cpu, st : StrictRALinkedState)` related by `BridgeStateRel` satisfies seven concrete, consumer-checkable invariants:

1. **Flag Liveness (`FlagLivenessInv`):**
   - Dynamic invariant: `st.flagsOpt = s.flags` and `∀ fl, st.flagsOpt = some fl → fl = st.base.flags`.
   - Static check: `checkImageFlagLivenessB` verifies per-fragment flag def/use discipline, failing closed (`false`) on stale flag sequences such as `cmp; add; jcc` (exercised by `neg_flag_liveness_stale_cmp_add_jcc`).
   - Arithmetic, shifts, `imul`, `inc`, and `xorSelf32` clear flags to `none` in both models; `mov`, `push`, `pop`, `load`, `store`, `movzx`, `jmp`, and `ret` preserve flags.
2. **Memory Permissions (`MemPermInv`):**
   - `readable = regionsReadable a.regions` (all declared regions) and `writable = regionsWritable a.regions` (only regions with `r.writable = true`), with non-wrapping bounds (`r.base + r.size ≤ 2^64`, `r.size < 2^64`) and pairwise region disjointness (`disjoint a.regions = true`).
   - `locate_to_inAnyRangeSpanB_readable` and `locate_to_inAnyRangeSpanB_writable` prove exact permission transfer; `inRange_writable_implies_locate` establishes outside-footprint frame preservation.
3. **Initialized Reads (`InitReadInv`):**
   - Every initialized region byte (`callerVisibleMem a s.heap p = some b`) equals `st.base.mem p`, and every initialized aligned stack qword (`s.stack d = some v`, `8 ≤ d ≤ L.frame`, `d % 8 = 0`) equals `readMem64Le st.base.mem (a.sp - w d)`.
   - Because `NobleRegionMachine` faults on any uninitialized heap or stack read, every fault-free read reads identical data in unified memory.
4. **Stack Representation (`StackRepInv`):**
   - Parameterized over completely arbitrary initial stack memory `a.stackMem0 : Mem` (never defaulted to `emptyMem` — TCB Invariant #17).
   - Requires System V entry alignment (`a.sp % 16 = 8`), non-wrapping stack+return window (`L.frame ≤ a.sp`, `a.sp + 8 < 2^64`), 8-byte aligned locals (`L.locals % 8 = 0`), `StackMemDisjoint` between `[a.sp - L.frame, a.sp + 8)` and all regions, exact live stack depth `rsp = a.sp - w stackDepth` bounded by `peakStack ≤ L.frame`, and an uncorrupted return-address slot `[a.sp, a.sp + 8)`.
5. **Return Continuations (`RetContInv`):**
   - `s.returned.isSome = st.base.halted`, and upon return (`s.returned = some rv`), `st.base.retPc = rv = readMem64Le a.stackMem0 a.sp` and `st.base.regs .rsp = a.sp + 8`.
6. **Faults (`FaultInv`):**
   - `s.ok = true` on `NobleRegionMachine` (where failure is sticky across all instructions) guarantees fault-free execution (`some st'`) on every bridged instruction in `StepRALinkedStrictFlags`.
7. **Resource Accounting (`ResourceAccInv`):**
   - Every single bridged instruction in `NobleRegionMachine` maps 1-to-1 to one `StepRALinkedStrictFlags` step; every committed fragment at `pc` maps to `fragInsnCount L pc` steps.
   - Multi-step `execRegionInsns L a f (entry a) = some (u, insns)` transfers directly to an `insns`-step trace in both `ExecRALinkedStrictFlags` and `ExecRALinked`, preserving computable inclusive bounds `insns ≤ insnBound L S` (and composing additively across `callRel32` as `callerSteps + calleeInsns`).

---

## 4. Transferred Properties & Explicit Non-Claim Boundaries

### Properties Transferred by `bridge_transfer`
- **Scalar return value:** `stFin.base.regs .rax = u.r .rax`.
- **Caller-visible final memory:** `unifiedToHeapMem a.sp L.frame mem0 stFin.base.mem` agrees byte-for-byte with every held region byte of `u.heap` (`callerVisibleMem`), and satisfies `memFramePreserved mem0 ... (regionsWritable a.regions)` across all `2^64` addresses outside writable regions.
- **System V AMD64 ABI restoration:** `stFin.base.regs = u.r`, `stFin.base.regs .rsp = a.sp + 8`, `stFin.base.retPc = readMem64Le a.stackMem0 a.sp`, `stFin.base.halted = true`, and `stFin.base.peakStack ≤ L.frame`.
- **Termination & inclusive instruction count:** exact `insns`-step execution in both `ExecRALinkedStrictFlags` and `ExecRALinked`.

### Explicit Non-Claim Boundaries
- **No microarchitectural / constant-time leakage claim:** Functional and instruction-count simulation does **not** establish constant-time or side-channel leakage freedom without an accompanying observation-trace correspondence (see `NobleCtComposition.lean` for CT leakage proofs).
- **No physical cycle-WCET claim:** Instruction counts bound architectural native x86-64 instructions executed (`T1_NATIVE_BYTES` OoO step bounds only — never fake cycle-level WCET).
- **Instruction-set scope:** `BridgeProgramClass` admits only instructions explicitly matched by `instBridgeMatch` (base `X86Inst` ops, `[rbp - d]` spill ops, and `[base + idx]` u8/u16/u32/u64 heap ops); unbridged instructions (`lea`, 3-operand `imul`, `cmpSlot`, `mov32`, arbitrary displacement heap addressing) fail closed during `checkProgramBridge`.

---

## 5. Verified Bridge Instances & Pilot Promotion

1. **`bridge_inst_flag_sensitive` + `neg_flag_liveness_stale_cmp_add_jcc`:** Concrete 5-fragment x86-64 program exercising `cmp -> mov (flag-preserving) -> setb -> movzx -> jb` plus `add` clearing flags before a fresh `cmp -> je`, proved directly via `bridge_transfer`; plus negative control proving `cmp; add; jb` fails `checkImageFlagLivenessB`, faults in `NobleRegionMachine`, and gets stuck in `StepRALinkedStrictFlags`.
2. **`bridge_inst_spilling_leaf`:** Concrete spilling leaf (`saved = [.rbx]`, `locals = 16`, `frame = 32`) spilling `rdi`/`rsi` to `[rbp - 8]`/`[rbp - 16]` and reloading them over completely arbitrary initial stack memory `∀ stackMem0 : Mem`, proved directly via `bridge_transfer`.
3. **`bridge_inst_call_return` + `inst3_callee_bridge_certified`:** Concrete linked binary (`callerBytes ++ calleeBytes`) where the caller executes `push rbx; mov rbx, rdx; call +5; add rax, rbx; pop rbx; ret` invoking a bridge-certified `NobleRegionMachine` callee (`mov rax, rdi; add rax, rsi; ret`), transferring return value `rdi + rsi + rdx`, preserved callee-saved registers, stack & return-address restoration, and inclusive native-instruction accounting (`6` caller steps + `3` callee instructions = `9` inclusive instructions) under arbitrary `havoc : RAHavoc` and `stackMem0 : Mem`.
4. **`bridge_promote_mem_fill`:** Connected end-to-end promotion of the Step 3A writable-output pilot `NoblePilot.MemFill.mem_fill_run` (`fixtures/pilot/mem_fill.nssa`, 47 B, 13 instructions, 5 fragments) along `bridge_transfer` into both `ExecRALinkedStrictFlags` and `ExecRALinked`, preserving `ImageBound`, `rax = len`, `memFillSpec` on `unifiedToHeapMem` + `memFramePreserved`, full callee-saved ABI restoration, and the computable inclusive native-instruction bound `insns ≤ insnBound layout (len + 3) = 30 * (len + 3) + 6`.

---

## 6. Mandatory Human-Review Checklist for Core Model Changes

Before approving any PR that modifies a core x86-64 semantics or bridge file (`NobleRegionMachine.lean`, `X86_64ScalarSuperoptSem.lean`, `X86_64RegAllocSem.lean`, `X86_64RegAllocLinkedSem.lean`, `X86_64FlagSafety.lean`, `NobleRegionBridge.lean`):

- [ ] **ISA Manual Faithfulness:** Every new or edited opcode's byte encoding (REX, ModRM, SIB, displacement sign-extension, immediate width) matches the Intel SDM Vol. 2 / AMD64 APM Vol. 3 byte-for-byte.
- [ ] **Flag Behavior Honesty:** Every instruction that modifies any bit of `RFLAGS` (including `xor reg32, reg32`, `inc`, `rol r16, 8` / `bswap16`, shifts, `imul`, `call`) clears flags to `none` in strict/region semantics rather than leaving stale flags intact.
- [ ] **No Uninitialized / Zeroed-Stack Cheats:** Initial stack memory is universally quantified (`∀ stackMem0 : Mem`), never defaulted to `emptyMem`, and `ret` reads the return address from `[rsp]` rather than hardcoding a continuation PC.
- [ ] **Memory Wraparound & Permission Parity:** Address-space wraparound (`base + size ≤ 2^64`, `size < 2^64`) and read/write region permissions match between `NobleRegionMachine` and `X86_64RegAllocLinkedSem`.
- [ ] **Single-Definition-Per-Core-Type Gate:** `target/release/noble-ci-gates lean-core-uniqueness` passes with `0` violations (no duplicated core model types).
- [ ] **Cold Triple-Kernel Replay:** Module compiles with `0` errors / `0` warnings under pinned Lean 4.35, `#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`, and passes `nanoda_bin` @ strict 8 MiB stack (`stack_size_bytes: 8388608`), `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`.
- [ ] **Live Silicon Verification:** Any new or modified codegen/instruction path passes `>= 5,000` live AMD Zen 5 `PROT_NONE` + poisoned-stack (`0xA5A5A5A5DEADBEEF`) differential checks with `0` mismatches and fail-closed negative controls.
