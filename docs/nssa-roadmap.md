# Noble SSA — Architecture & Execution Plan (`NSSA-0` → `NSSA-3`)

> Canonical post-`GPU-HW-54` engineering plan synthesized from architectural review (`GPT 6.2 Astra`, `Claude Fable 5.2`) and finalized project decisions. Governs all milestones after `GPU-HW-54`. See also root [`AGENTS.md`](../AGENTS.md).

## 1. Strategic Architecture

Noble is a **single-language, single-proof-pipeline systems language (`Noble SSA`)** built around four pillars:

1. **Unison-Style BLAKE3 Content-Addressed Functions & Proofs:**
   - Every Noble SSA function and module is identified by its canonical alpha-normalized BLAKE3 Merkle hash (`nssa_merkle`).
   - Verified contracts, exact `.text` bytes, and `nanoda_bin` proofs live in a content-addressed store (`refinement_store`) keyed by `(ssa_blake3, text_blake3, proof_scope)`.
   - Renaming, formatting, or moving files invalidates **zero** proofs; compositional calls bind callees cryptographically by BLAKE3 hash; and the exact same BLAKE3 chain extends into Ring-0 bare-metal RX verification and browser WASM boot checks.
2. **Proof-Carrying Code (PCC) Down to Exact Machine Bytes:**
   - The compiler (`noble-lower`) is **100% untrusted** (it can emit aggressive AVX-512BW, BMI1/BMI2, or AI-superoptimized schedules freely).
   - A minimal trusted consumer (`noble-pcc`) binds the top-level theorem statement by hash and runs **pure Lean 4.35** (`["propext", "Classical.choice", "Quot.sound"]` only — `0 sorryAx`, `0` native axioms), independently re-checked by **`nanoda_bin` (strict 8 MB stack)** and **`leanchecker-paranoid --fresh`**.
3. **Pure Ring-0 Bare-Metal HFT/SmartNIC Model + Explicit FFI Cold Path:**
   - Hot-path code runs in Ring 0 bare-metal (Cloud Hypervisor / QEMU KVM PVH unikernel, zero Linux/BIOS/libc, 4 KB hardware W^X + unmapped `P=0` guard pages) — no Ring 3↔0 `syscall` detour.
   - Cold-path glue (boot, PCI setup, host/OS integration) crosses an **explicit FFI boundary** with explicit call-contract preconditions rather than maintaining a second Charon/Aeneas verification pipeline. The FFI shell shrinks monotonically as **absolute unverified `.text` bytes decrease** over time (never a ratio gate that codegen bloat could game).
4. **Reusable Browser WebAssembly Target (`tools/noble-wasm-unikernel/`):**
   - Second-tier portable deployment (`unkernel`-style `NobleUnikernel.boot()`, `vm.connect()`, `vm.fetch()`, `vm.ping()`) with direct **Noble SSA → WebAssembly 1.0** compilation (`nssa-to-wasm.mjs`, zero Clang/LLVM for Noble code). Browser JIT stays in its TCB.

---

## 2. Current Verified Baseline (End of `GPU-HW-54` / `HW-55`)

| Component | Status | Key Verified Metrics |
|---|---|---|
| `resp_index_lf_avx512` (`.nssa` → x86_64) | **Proved & Load-Bearing Live** | `191 B` AVX-512BW+BMI1/BMI2, `nanoda_bin` `2.45–2.76 s` (`0` native axioms), `5,959` dual-`PROT_NONE` checks, `16.09 GB/s` (`2.84×` scalar Clang), live stub ablation `0/13 FAIL` |
| `bytes_eq_avx512` (`.nssa` → x86_64) | **Proved & Silicon-Fuzzed** | `134 B` AVX-512BW, `nanoda_bin` `6.61 s` (`0` native axioms), `6,882` dual-`PROT_NONE` checks, `354 GB/s` at 4 KiB (`1.67×` `libc memcmp`) |
| `rfc1071_cksum_u8` (`.nssa` → x86_64) | **Proved & Silicon-Fuzzed** | `215 B` 32B carry-chain x86_64, `nanoda_bin` `7.35 s` (`0` native axioms), `6,054` `PROT_NONE` checks, `39.3 GB/s` |
| `fnv1a_hash_u8` (`.nssa` → x86_64) | **Proved & Silicon-Fuzzed** | `47 B` x86_64, `nanoda_bin` `0.90 s` (`0` native axioms), `5,566` `PROT_NONE` checks, `1.22 GB/s` |
| Bare-Metal PVH Unikernel (`Cloud Hypervisor 54.0` + `QEMU KVM`) | **Live Modern VirtIO 1.0 MMIO** | `75.9 KB`, `0` W+X, `22.7 ms` cold boot to ready, `26.6 ms` to first live TCP `PONG`, `12.48 µs` p50 `PING`, `815k req/s` `P=64`, `13/13` conformance on both VMMs |
| Browser WASM Unikernel (`tools/noble-wasm-unikernel/`) | **Live Hybrid (5 `.nssa` → `.wasm` kernels + C shell)** | `791 B` direct-compiled `.nssa`→`.wasm` (`1,250/1,250` diff pass), `0.10 ms` boot, `13/13` virtual Ethernet/TCP conformance, `1.42M req/s` `P=64`, live in-browser compile & hot-swap |

**Honest Gap:** The 4 proved x86_64 leaf kernels total `587 B` (`< 1%` of the `75.9 KB` bare-metal image). Crossing from a verified leaf-kernel collection to a scalable verified systems compiler requires `NSSA-1` → `NSSA-3` below.

---

## 3. Target Crate & Directory Layout (`NSSA-0`)

```text
noble/
├── Cargo.toml                  # Clean root workspace: noble-ssa, noble-lower, noble-pcc
├── crates/
│   ├── noble-ssa/              # Canonical SSA AST/parser, Unison BLAKE3 Merkle store (nssa_merkle), linearity & bounds checks, target profiles (minimal parser/AST subset imported by noble-pcc is transitively part of the statement-binding TCB)
│   ├── noble-lower/            # Untrusted: x86_64/AVX2/AVX-512, direct WASM 1.0, GPU/PTX emitters, PVH unikernel builder, data-only witnesses (ZERO Lean source emission)
│   └── noble-pcc/              # TRUSTED (minimal, #![forbid(unsafe_code)]): loader-view ELF parser, BLAKE3 refinement_store, exclusive consumer-owned hash-pinned Lean statement binder, Lean/nanoda_bin/leanchecker-paranoid runner
├── lean/Noble/                 # TRUSTED semantics (migrated cleanly after NSSA-0 stabilizes)
├── kernels/                    # Canonical .nssa source modules (indexed by BLAKE3)
├── tools/noble-wasm-unikernel/ # Reusable browser WASM unikernel & live SSA->WASM console
├── proofs/                     # Frozen historical v0 foundations (out of SSA dependencies; cherry-pick lemmas like PackedLayout/RegionProtocol on merit)
└── verification/               # End-to-end milestone & Zen 5 silicon fuzz harnesses
```

---

## 4. Milestone Plan (`NSSA-0` → `NSSA-3`)

> **Hard Gate:** Until **`NSSA-1`** passes, do **not** add new unverified shell features or bespoke per-leaf proof scripts.

### `NSSA-0` — Clean Cutover & 3-Crate Split
- **Archive v0:** Create git tag `v0-final` preserving 100% of concatenative Noble (`crates/noble-{kernel,contracts,wasm,cli,syndicate,ngraph*}`, Octet policy, `proofs/`).
- **Clean Workspace:** Remove deprecated v0 crates and the broken host-local `/nix/store/26a8...` Wasmtime pin from root `Cargo.toml` / `flake.nix` (keeping the pinned Lean 4.35 / `nanoda_bin` / LLVM 21 / Clang 21 / `wasm-ld` / Bun devShell intact).
- **3-Crate Split:** Split `tools/noble-gpu-lower` into `crates/noble-ssa`, `crates/noble-lower`, and `crates/noble-pcc`, enforcing a strict one-way dependency boundary (`noble-pcc` depends ONLY on `noble-ssa`, **never** on `noble-lower`).
- **Wire All 4 Proved Kernels:** Expose `resp_index_lf_avx512`, `bytes_eq_avx512`, `rfc1071_cksum_u8`, and `fnv1a_hash_u8` uniformly through `noble-lower` + `noble-pcc` and retire the `GPU-HW-` prefix.
- **Exit Gate:** `cargo test --workspace`, `cargo clippy --workspace --all-targets -- -D warnings`, `milestone-52`, `milestone-54`, and `verify-wasm-unikernel.mjs` all 100% green.

### `NSSA-1` — Generic Compositional `call` & Hash-Bound Linking (Make-or-Break Scaling Gate)
- **Language / IR:** Add `call @callee#<ssa_blake3>(args...)` with exported callee contracts (input/output values, readable/writable spans, frame preservation, callee-saved ABI, static stack bound).
- **Proof Architecture:** Build ONE reusable generic Lean validator + compositional linking theorem + static stack-bound theorem for scalar Noble SSA with `call`. Callees are resolved solely from their immutable BLAKE3-indexed contracts in `refinement_store` — **never** by reopening callee EVEX/x86 instruction traces.
- **Litmus Demo:** Hand `noble-lower` an unseen `>= 2 KB` caller:
  - Bounded KV lookup calling separately certified `fnv1a_hash_u8` + `bytes_eq_avx512`, and/or
  - Ethernet/IPv4/TCP header validator calling separately certified `rfc1071_cksum_u8`.
  Certify result, frame, ABI, and stack bound with **zero hand-written per-function Lean**, plus reject mismatched callee hash / unmet extent precondition fail-closed.
- **Kill Criterion:** Superlinear `nanoda_bin` check-time growth across 3 caller sizes, OR any bespoke per-function Lean proof.

### `NSSA-2` — Packed Wire Views, Tagged Enums, Bounded Slices, Linear `World` State & Pure-Noble Browser WASM MVP
- **Language / IR:**
  - Narrow integers (`u8`, `u16`, `u32`, `u64`) and packed big-endian wire views (importing `PackedLayout` arithmetic where useful).
  - Tagged enums distinguishing partial/truncated stream frames from invalid frames.
  - Length-indexed slices with linear/affine `split_at`/`join` disjointness checked via mathematical integers (`omega`) before wrapping machine pointer arithmetic.
  - Single linear `World` state threaded through bounded `poll_step` / `process_batch` handlers (no hidden mutable globals).
- **Bare-Metal Verification Gate:** Prove one bounded wire decode + stateful fixed-capacity KV/packet transaction against an executable Lean reference spec (covering collisions, truncation, full table, and rejected-frame state invariance).
- **Pure-Noble Browser WASM Unikernel MVP:** Compile a **100% pure Noble SSA** guest (L2/L3/L4 framing + protocol handler + stateful table — **0 lines of C, 0 Clang/LLVM**) directly via `noble-lower --target wasm32` into a standalone `.wasm` image running live in `tools/noble-wasm-unikernel/index.html`.
- **CI Metric Gate:** Publish **absolute unverified `.text` bytes** (`unverified_text_bytes`) on every build and fail CI if absolute unverified `.text` bytes increase (preventing slot-template code bloat from gaming a percentage ratio).

### `NSSA-3` — Volatile/DMA Semantics & Verified VirtIO 1.0 Split-Ring Hot Path
- **Device/DMA Semantics:** Formalize explicit CPU-owned vs device-owned descriptor/buffer states, adversarial fresh-read DMA semantics, ordered observable MMIO/DMA writes, and mandatory copy-out → validate → use (zero double-fetch) under an explicit single-core poll-mode `IF=0` hypothesis.
- **VirtIO Hot Path:** Implement and PCC-verify the VirtIO 1.0 split-ring RX/TX hot path (`consume used ring -> validate descriptor ID/len -> process verified transaction -> recycle to avail ring`), including ring wraparound and malformed/out-of-range device completions.
- **Exit Gate:** Live Cloud Hypervisor KVM execution trace proving every fast-path instruction between used-ring read and avail-ring write executes inside PCC-proven bytes, with remaining boot/PCI/device/hypervisor assumptions documented explicitly.
