# Noble (`Noble SSA`)

**Noble** is a total, UB-free, Unison-style BLAKE3 content-addressed SSA systems language with **Proof-Carrying Code (PCC)** down to exact machine bytes — targeting **bare-metal Ring-0 x86_64 PVH unikernels** (Cloud Hypervisor / QEMU KVM, zero Linux/BIOS/libc) and **reusable Browser WebAssembly (`wasm32`) unikernels**.

> **Archived Concatenative Noble v0:** The historical concatenative stack frontend (`crates/noble-{kernel,contracts,wasm,cli,syndicate,ngraph*}`) is preserved in full at git tag **`v0-final`** (`bf3f4403`). Historical Lean foundations under `proofs/` remain in-tree (outside the SSA TCB) for cherry-picking lemmas on merit.

---

## Architecture: One Language, One Proof Pipeline

1. **Content-Addressed SSA (`nssa_merkle` + `refinement_store`):** Every Noble SSA function, exported contract, and verified binary artifact is identified by its canonical alpha-normalized BLAKE3 Merkle hash. Renaming variables, reformatting, or moving files invalidates zero proofs.
2. **Untrusted Compiler, Minimal Trusted Consumer:** `noble-lower` is **100% out of the TCB**. The minimal trusted consumer `noble-pcc` (`#![forbid(unsafe_code)]`, zero dependency on `noble-lower`) binds the top-level theorem statement by hash and verifies exact `.text` bytes in **pure Lean 4.35** (`["propext", "Classical.choice", "Quot.sound"]` only — `0 sorryAx`, `0` native `bv_decide` axioms), independently re-checked by **`nanoda_bin` (strict 8 MB stack)** and **`leanchecker-paranoid --fresh`**.
3. **Pure Ring-0 Bare-Metal PVH Unikernel:** Direct-boot x86_64 ELF64 (`XEN_ELFNOTE_PHYS32_ENTRY`) under Cloud Hypervisor 54.0 and QEMU KVM — 4 KB hardware W^X (`CR0.WP=1`, `EFER.NXE=1`), unmapped `P=0` guard pages, in-guest BLAKE3 RX self-verification before opening Modern VirtIO 1.0 PCI MMIO networking (`22.1 ms` cold boot to ready, **`1.01M req/s`** pipelined RESP2, `13/13` live conformance).
4. **Reusable Browser WebAssembly Unikernel (`tools/noble-wasm-unikernel/`):** `unkernel`-style JS/browser VM (`NobleUnikernel.boot()`, `vm.connect()`, `vm.fetch()`, `vm.ping()`) featuring a direct **Noble SSA → WebAssembly 1.0** compiler (`nssa-to-wasm.mjs`, zero Clang/LLVM for Noble kernels) with `0.10 ms` boot and `1.42M req/s` virtual Ethernet/TCP throughput.

---

## 3-Crate Workspace Layout (`NSSA-0`)

```text
noble/
├── Cargo.toml                  # Root workspace: noble-ssa, noble-pcc, noble-lower (#![forbid(unsafe_code)])
├── crates/
│   ├── noble-ssa/              # Untrusted: canonical SSA AST/IR, BLAKE3 Merkle hashing (nssa_merkle), affine/bounds checks
│   ├── noble-pcc/              # TRUSTED (minimal): loader-view ELF64 parser, BLAKE3 refinement_store, Lean 4.35 + nanoda_bin verifier (`noble-pcc`)
│   └── noble-lower/            # Untrusted: x86_64/AVX2/AVX-512 PCC kernel emitters, PVH unikernel builder, GPU/PTX emitters, LSP (`noble-lower`)
├── tools/noble-wasm-unikernel/ # Reusable browser WASM unikernel & direct .nssa -> .wasm compiler + live browser console
├── verification/gpu-lower/     # Lean 4.35 semantics/proofs + live Cloud Hypervisor / QEMU KVM / Zen 5 silicon verification harnesses
├── docs/nssa-roadmap.md        # Canonical NSSA-0 -> NSSA-3 architecture & milestone roadmap
└── proofs/                     # Frozen historical v0 Lean foundations (out of SSA dependencies)
```

**Strict TCB Dependency Graph:**
- `noble-ssa` → `blake3`, `serde`, `serde_json`
- `noble-pcc` (**TRUSTED**) → `noble-ssa`, `blake3`, `serde`, `serde_json` *(NEVER depends on `noble-lower`!)*
- `noble-lower` → `noble-ssa`, `noble-pcc`, `blake3`, `serde`, `serde_json`

---

## Proved Noble SSA → x86_64 Kernels

All 4 formally proved Noble `.nssa` kernels are wired directly into `noble-lower` and independently verified by `noble-pcc` (`0` native axioms, `nanoda_bin` 8 MB stack + `leanchecker-paranoid --fresh`):

| Kernel | `noble-lower` Subcommand | Exact `.text` | Lean Proof Module | Verified Highlights |
|---|---|---|---|---|
| `resp_index_lf_avx512` | `emit-resp-index-pcc` | `191 B` AVX-512BW+BMI | `X86_64RespIndexSem.lean` | Load-bearing live RESP2 delimiter indexer (`16.09 GB/s`, `2.84×` scalar Clang, stub ablation `0/13 FAIL`) |
| `bytes_eq_avx512` | `emit-bytes-eq-pcc` | `134 B` AVX-512BW | `X86_64MemEqSem.lean` | Dual-`PROT_NONE`-safe byte equality (`354 GB/s` at 4 KiB, `1.67×` `libc memcmp`) |
| `rfc1071_cksum_u8` | `emit-rfc1071-cksum-pcc` | `215 B` x86_64 | `X86_64CksumSem.lean` | 32B/8B/2B/1B carry-chain IPv4/ICMP/TCP checksum (`39.3 GB/s`) |
| `fnv1a_hash_u8` | `emit-fnv1a-pcc` | `47 B` x86_64 | `X86_64Fnv1aSem.lean` | 64-bit FNV-1a KV key hash (`1.22 GB/s`, `0.90 s` `nanoda_bin`) |

---

## Quick Start

```sh
# Enter pinned Nix devShell (Rust nightly, Bun, b3sum, gcc/binutils)
nix develop

# Build, lint, and test the 3-crate workspace
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
cargo build --release --workspace

# Verify the Browser WASM Unikernel & direct .nssa -> .wasm compiler
bun tools/noble-wasm-unikernel/verify-wasm-unikernel.mjs

# Run live Bare-Metal PVH Unikernel verification (Cloud Hypervisor 54.0 + QEMU KVM)
bun verification/gpu-lower/milestone-52-pvh-unikernel.mjs
bun verification/gpu-lower/milestone-54-loadbearing-virtio1-unikernel.mjs
```

See [`docs/nssa-roadmap.md`](docs/nssa-roadmap.md) and [`AGENTS.md`](AGENTS.md) for the full `NSSA-0` → `NSSA-3` roadmap and verification invariants.
