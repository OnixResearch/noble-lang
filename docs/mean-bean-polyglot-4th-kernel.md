# Polyglot 4th Independent Kernel Probe: OCaml `mean-bean` + Streaming NDJSON Scaling Plan

## 1. Executive Summary

We conducted a live engineering probe of [`paul-snively/mean-bean`](https://github.com/paul-snively/mean-bean) on the reference AMD Zen 5 host as a candidate **4th polyglot independent Lean 4 kernel** (C++ `leanchecker-paranoid` + Rust `nanoda_bin` + Aeneas-verified Rust `con-ron` + **OCaml `bean`/`mean`**) over Noble's exact Lean 4.35 `lean4export` NDJSON proof exports.

Key empirical findings:

1. **Zero-dependency OCaml `bean` builds cleanly on the reference AMD Zen 5 host with bare `ocamlopt` 5.4.1** in `< 2 s` (`1,795` audited LOC total across 4 files, well below the `2,000` LOC budget; native ELF binary `1.9 MiB`, zero third-party libraries).
2. **All 4 independent kernels agree (`exit 0`) on real Noble Lean 4.35 exports** that do not trigger `Nat.pow _ 0` folding (`NobleOptionBTactics.noble_ladder_demo_nonvacuous_witness`, `NobleOptionBTactics.noble_ladder_demo_arith`, and `NobleMemSem.memFramePreserved_refl`), up to `82,792` NDJSON lines / `1,494` declarations.
3. **One concrete upstream bug blocks unpatched `bean` on `BitVec 64` / `UInt64` exports:** in `bean/bean_backend.ml:234`, `small_count` checks `Array.length v = 1` and omits `Array.length v = 0 -> Some 0` (the canonical representation of `Nat.zero` / `"0"`). As a result, unpatched `bean` honestly declines (`exit 2`: `literal application of Nat.pow is outside bean's verified claims`) whenever a proof folds `2 ^ 0` (e.g., `Nat.bitwise_lt_two_pow` inside `BitVec 64` theorems). A diagnostic 1-line fix adding `Array.length v = 0 -> Some 0` (matching `mean_backend.ml:170`) immediately clears both `NobleOptionBTactics.noble_ladder_demo_bv64_xor_inv` (`118,080` lines) and `NobleMemSem.readU64_writeU64_same` (`152,472` lines) with `exit 0`.
4. **Critical security boundary (live-verified):** `bean` — just like `leanchecker-paranoid --fresh --from-export` and `nanoda_bin` for whitelisted axiom names — **accepts (`exit 0`) a forged `axiom propext : False`** and **accepts (`exit 0`) an arbitrary `axiom forged_bad : False`**, because Lean Kernel Arena checkers validate CIC well-formedness (`False : Prop : Type 0`), not an external axiom trust policy. Therefore, OCaml `bean`/`mean` MUST ONLY operate as an **additional polyglot type-checking veto** layered on top of Noble's `ExportDag` transitive Merkle axiom pins (`PINNED_PERMITTED_AXIOM_MERKLE_PINS`), `#print axioms`, `nanoda_bin` (8 MiB hard axiom errors), `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`.

---

## 2. Pinned Upstream Snapshot & LOC Breakdown

- **Repository:** `https://github.com/paul-snively/mean-bean`
- **Pinned Commit SHA:** `c0763341fdac1b8bb14731cbb9937273dc04f2df` (`2026-12-09`)
- **Compiler Probed:** OCaml `5.4.1` (`/nix/store/dkqbkkbxdgps60pk9bqwi1mq2aklywm5-ocaml-5.4.1/bin/ocamlopt`)
- **Build Command (`bean`, zero external deps):**
  ```sh
  ocamlopt -O2 -o bean.exe kernel.ml bean_backend.ml bean_scanner.ml bean.ml
  ```
- **Produced Native Binary (`bean.exe`):** `1.9 MiB` x86_64 ELF, linked solely against `glibc` (`libc.so.6`, `libm.so.6`, `libpthread.so.0`), SHA-256 `9d8438b84ce03203db0163ecfc53f3e829ad40a7136f5e6ab9986e22d2633595`.

| Component | Source File | Exact LOC | Budget Cap | External TCB Deps |
|---|---|---:|---:|---|
| Shared CIC Kernel Functor | `kernel/kernel.ml` | 1,144 | <= 1,550 | OCaml Stdlib only |
| `bean` Hash-Cons / Nat Backend | `bean/bean_backend.ml` | 340 | — | OCaml Stdlib only |
| `bean` NDJSON Scanner | `bean/bean_scanner.ml` | 283 | — | OCaml Stdlib only |
| `bean` CLI Driver | `bean/bean.ml` | 28 | — | OCaml Stdlib only |
| **`bean` Total (`kernel + bean`)** | **4 files** | **1,795** | **<= 2,000** | **Zero (Stdlib only)** |
| `mean` Shared DAG Scheduler | `mean/mean_shared.ml` | 146 | — | `domainslib 0.5.0` |
| `mean` Flat-Array Scanner | `mean/mean_scanner.ml` | 314 | — | `yojson 2.2.2` |
| `mean` Zarith/HC Backend | `mean/mean_backend.ml` | 260 | — | `hc 0.5`, `zarith 1.14` |
| `mean` CLI Driver | `mean/mean.ml` | 65 | — | `domainslib 0.5.0` |
| **`mean` Total (`kernel + mean`)** | **5 files** | **1,929** | **<= 2,000** | **4 pinned `tcb.lock` libs** |

*Note on `mean` availability on the reference AMD Zen 5 host:* `ocaml5.4.1-zarith-1.14` and `ocaml5.4.1-yojson-3.0.0` are already present in the local Nix store, while `hc` (`0.5`) and `domainslib` (`0.5.0`) are not currently pre-built in the local store and require a dedicated Nix derivation (Section 6).

---

## 3. Live 4-Kernel Differential Benchmark (Noble Lean 4.35 Exports)

All positive exports were compiled and exported directly from canonical Noble proofs using the pinned Lean `4.35.0` toolchain (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `lean4export` format `3.1.0`):

1. **Kernel 1 (C++/Lean 4):** `leanchecker-paranoid --fresh --from-export --verbose`
2. **Kernel 2 (Rust #1):** `nanoda_bin` under strict `ulimit -s 8192` (`stack_size_bytes: 8388608`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`)
3. **Kernel 3 (Rust #2, Aeneas-verified):** `con-ron --verified --jobs=1`
4. **Kernel 4 (OCaml, unpatched `c0763341`):** `bean.exe`

Per-process wall-clock latency (`ms`) and exact peak resident set size (`RSS MiB`) were measured via GNU `time -f %M`.

### 3.1 Positive Controls (Real Noble Lean 4.35 Theorems)

| Export Fixture (Noble Theorem) | Size / Lines | Decls (Top / Total) | Axioms | `leanchecker-paranoid` | `nanoda_bin` (8 MiB) | `con-ron --verified` | OCaml `bean` (`c0763341`) |
|---|---:|---:|---|---|---|---|---|
| `optb_nonvac` (`NobleOptionBTactics.noble_ladder_demo_nonvacuous_witness`) | 207.6 KiB / 3,816 | 100 / 139 | `[]` | **PASS (0)** 61.4 ms / 7.8 MiB | **PASS (0)** 20.7 ms / 3.1 MiB | **PASS (0)** 242.6 ms / 40.2 MiB | **PASS (0)** 121.6 ms / 11.9 MiB |
| `memsem_frame_refl` (`NobleMemSem.memFramePreserved_refl`) | 472.1 KiB / 8,601 | 228 / 302 | `[]` | **PASS (0)** 74.7 ms / 8.6 MiB | **PASS (0)** 21.8 ms / 3.3 MiB | **PASS (0)** 152.8 ms / 46.2 MiB | **PASS (0)** 184.9 ms / 21.5 MiB |
| `optb_arith` (`NobleOptionBTactics.noble_ladder_demo_arith`) | 4.22 MiB / 82,792 | 1,332 / 1,494 | `propext`, `Quot.sound` | **PASS (0)** 1,166.3 ms / 16.9 MiB | **PASS (0)** 391.7 ms / 8.7 MiB | **PASS (0)** 691.5 ms / 63.1 MiB | **PASS (0)** 5,626.7 ms / 200.9 MiB |
| `optb_bv64_xor` (`NobleOptionBTactics.noble_ladder_demo_bv64_xor_inv`) | 5.99 MiB / 118,080 | 1,736 / 1,937 | `propext`, `Quot.sound`, `Classical.choice` | **PASS (0)** 1,546.1 ms / 21.1 MiB | **PASS (0)** 404.7 ms / 10.5 MiB | **PASS (0)** 1,052.6 ms / 74.9 MiB | **DECLINED (2)** 756.5 ms / 38.0 MiB (`Nat.pow` line 16730) |
| `memsem_readu64` (`NobleMemSem.readU64_writeU64_same`) | 7.75 MiB / 152,472 | 2,103 / 2,340 | `propext`, `Quot.sound`, `Classical.choice` | **PASS (0)** 1,923.2 ms / 24.0 MiB | **PASS (0)** 1,008.3 ms / 13.9 MiB | **PASS (0)** 1,909.5 ms / 73.1 MiB | **DECLINED (2)** 1,189.7 ms / 45.0 MiB (`Nat.pow` line 20064) |

**Root-cause diagnostic verification (`bean/bean_backend.ml:234`):**
In `bean/bean_backend.ml`, `Nat.zero` and `"0"` normalize to the empty limb array `[||]` (`Array.length v = 0`), while `small_count` checks only `Array.length v = 1 && v.(0) <= 10_000_000` (contrast `int_count` two lines below at line 237, which handles `0 -> Some 0`, and `mean/mean_backend.ml:170`, which checks `Z.sign z >= 0`). In an isolated scratch diagnostic build adding `Array.length v = 0 -> Some 0` to `small_count`, both declined exports passed cleanly with `exit 0`:

- `optb_bv64_xor`: `exit 0`, `6.63 s`, `273.0 MiB` peak RSS
- `memsem_readu64`: `exit 0`, `11.25 s`, `393.7 MiB` peak RSS

This confirms that `kernel.ml` already handles 100% of the CIC constructs emitted by Noble's Lean 4.35 `BitVec 64` / `UInt64` / `NobleMemSem` proofs; the decline in unpatched `bean` is strictly an upstream 1-line omission in `bean/bean_backend.ml:234`.

### 3.2 Adversarial Negative Controls (Forged Axioms & Ill-Typed Proofs)

| Negative Control Fixture | Description | `leanchecker-paranoid --from-export` | `nanoda_bin` (8 MiB) | `con-ron --verified` | OCaml `bean` (`c0763341`) | Noble `ExportDag` (`option_b_sandbox.rs`) |
|---|---|---|---|---|---|---|
| `neg_forged_propext_false` | Forged `axiom propext : False` (valid CIC, poisoned type on whitelisted name) | **ACCEPT (0)** (39.6 ms) | **ACCEPT (0)** (13.4 ms) — checks axiom *name* only! | **DECLINE (2)** (`standard axiom shape mismatch`) | **ACCEPT (0)** (3.4 ms) — no axiom policy | **REJECT** (`E_OPTB_UNPINNED_BASE_DECL` via `PINNED_PERMITTED_AXIOM_MERKLE_PINS`) |
| `neg_real_forged_axiom` | Lean 4.35-compiled `axiom forged_bad : False; theorem evil_false : False := forged_bad` | **ACCEPT (0)** (151.5 ms) | **REJECT (1)** (`unpermitted axiom "forged_bad"`) | **DECLINE (2)** (`non-standard axiom`) | **ACCEPT (0)** (3.9 ms) | **REJECT** (`E_OPTB_FORBIDDEN_AXIOM`) |
| `neg_ill_typed_thm` | Ill-typed `theorem bad_thm : False := False` | **REJECT (1)** (`thmInfo invalid`) | **REJECT (101)** (`def_eq` panic) | **REJECT (1)** (`type mismatch in theorem`) | **REJECT (1)** (`body type mismatch (at line 20)`) | Deferred to kernel replay |

**Security Takeaway:**
Only **Noble's consumer-owned `ExportDag` Merkle axiom pins** (`PINNED_PERMITTED_AXIOM_MERKLE_PINS`) and **`con-ron --verified`** catch a forged `axiom propext : False` in a standalone NDJSON export. `leanchecker-paranoid --from-export`, `nanoda_bin`, and OCaml `bean` all accept `axiom propext : False` with exit code `0`. Conversely, all four kernels independently reject ill-typed theorem bodies (`neg_ill_typed_thm`). Consequently, `bean`/`mean` MUST strictly remain an **additional polyglot type-checking veto**, never a substitute for `ExportDag` or the existing triple-kernel suite.

---

## 4. Lean 4.35 vs Lean 4.36 `lean4export` Compatibility Matrix

| Export Feature / Record | Lean 4.35.0 (`lean4export` 3.1.0) | OCaml `bean` (`c0763341`) | OCaml `mean` (`c0763341`) | Compatibility Notes & Gaps |
|---|---|---|---|---|
| `meta` (`format.version = "3.1.0"`) | Emitted on line 1 (`lean.version = "4.35.0"`) | Ignored (`()`) | Ignored (`()`) | **Compatible.** Upstream `mean_scanner.ml:301-303` explicitly confirms 4.35 vs 4.36 kernel rules are version-stable across `3.1.0`. |
| `in` (`str` / `num` names) | Contiguous 1-based (`0` = anonymous) | Supported (`Hashtbl`) | Supported (`Dyn` flat array) | **Compatible.** Full JSON `\uXXXX` + surrogate-pair decoding in `bean_scanner.ml`. |
| `il` (`succ`, `max`, `imax`, `param`) | Contiguous 1-based (`0` = `Level.zero`) | Supported | Supported | **Compatible.** Canonicalized on insert. |
| `ie` (`bvar`, `sort`, `const`, `app`, `lam`, `forallE`, `letE`, `proj`, `natVal`, `strVal`) | Contiguous 0-based | Supported | Supported | **Compatible.** |
| `ie.mdata` (metadata wrapper) | `0` occurrences across all 5 tested Noble exports | **Declined (`exit 2`)** | **Declined (`exit 2`)** | **Delta:** `option_b_sandbox.rs` strips `mdata`, whereas `bean_scanner.ml` and `mean_scanner.ml` omit `"mdata"` from `pick`. Fail-closed (`exit 2`) if ever emitted. |
| `inductive` (mutual/nested blocks, `types`/`ctors`/`recs`) | Emitted as unified block records | Supported (kernel-derived) | Supported (kernel-derived) | **Compatible.** Recursor types, K-reduction, and positivity re-derived kernel-side. |
| `quot` (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) | Emitted as primitive `quot` records | Supported | Supported | **Compatible.** Verified on `optb_arith`, `optb_bv64_xor`, `memsem_readu64`. |
| `axiom` / `def` / `thm` / `opaque` | Standard `3.1.0` records; `safety = "safe"` enforced | Supported (`unsafe`/`partial` rejected) | Supported (`unsafe`/`partial` rejected) | **Compatible** for type-checking; **no axiom allowlist** (see §3.2). |
| `Nat` primitive folding (`Nat.pow`, `Nat.shiftLeft`, etc.) | `BitVec 64` folds `Nat.pow 2 0` and `2 ^ 64` | **Bug on exponent `0`** (`bean_backend.ml:234`); 10,000-digit cap | **Compatible** (Zarith GMP handles `0` and arbitrary precision) | **Actionable upstream delta:** patch `small_count` in `bean_backend.ml:234` (`Array.length v = 0 -> Some 0`) or build `mean`. |
| `String` literals | `strVal` UTF-8 validated | <= 1,000,000 bytes | <= 1,000,000 bytes | **Compatible.** |
| `ie` numbering contiguity | Always 0-based contiguous from `leanexport` | Accepts sparse earlier IDs | Accepts sparse earlier IDs (`Dyn` array) | Note: `nanoda_bin` strictly requires contiguous 0-based `ie`. |

---

## 5. Streaming NDJSON Export Checking Design (`crates/noble-pcc/src/release/option_b_sandbox.rs`)

### 5.1 Current Full-File Memory Bottlenecks

In the current `crates/noble-pcc/src/release/option_b_sandbox.rs`, Option B export verification holds multiple full copies of the export and its AST in heap memory simultaneously:

1. **Stage 2 Pipe/File Buffering (`validate_crossing_output_dir` L1414–1437, `spawn_bounded_pipe_reader` L1440–1455):** Reads the entire `export.ndjson` into a single `Vec<u8>` (`1x` file size).
2. **Duplicate Raw Storage (`VerifiedOptionBExport::raw_ndjson: Vec<u8>` L2522 & L4525):** Clones the raw bytes (`2x` file size) and writes them out to disk again in `replay_option_b_export_triple_kernel` (L4624).
3. **Full-DAG `BTreeMap` Materialization (`OptionBExportDag::parse` L2961–3133):**
   - Allocates a temporary `serde_json::Value` DOM per line via `parse_strict_json_object`.
   - Stores every `in`, `il`, `ie`, and declaration in `BTreeMap`s (`names`, `levels`, `exprs`, `theorems`, `defs`, `all_decls`, `inductive_siblings`), cloning `LeanName(Vec<LeanNameSeg>)` keys across multiple maps.
   - Empirical heap expansion is ~`5–8x` raw NDJSON size: a `2 GiB` (~40M-line) export peaks at `12–16 GiB` RAM, violating bounded-memory PCC operation.

### 5.2 Target Architecture: `< 256 MiB` Peak RSS for Multi-GB Exports

Replace full-buffer ingestion with a **zero-`unsafe`, disk-backed sealed file + bounded-cache streaming verifier** that preserves **every single one of Noble's 18 TCB invariants** (`#![forbid(unsafe_code)]`, zero `..` wildcards, exact `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle digests, duplicate-key rejection, zero TOCTOU):

#### Component A: `SealedExportFile` (Zero In-Memory Raw Copy)
- Stream Stage 2 stdout through a `64 KiB` `BufWriter` + incremental `blake3::Hasher` directly into a private `0o400` regular file inside `EphemeralPrivateDir`, enforcing `max_export_bytes` incrementally via a byte counter.
- Record `(export_blake3: [u8; 32], byte_len: u64, dev: u64, ino: u64)` inside a private-constructor `SealedExportFile` (zero `Deserialize`) owned by `VerifiedOptionBExport` instead of `raw_ndjson: Vec<u8>`.
- Before each independent kernel replay (`nanoda_bin`, `con-ron`, `leanchecker-paranoid`, `bean`/`mean`), verify `symlink_metadata` matches `(dev, ino, byte_len, mode 0o400)` — eliminating both the `2x` RAM copy and the redundant rewrite in `replay_option_b_export_triple_kernel`.

#### Component B: Zero-DOM Strict Streaming Line Parser
- Reuse a single `String` line buffer via `BufReader::with_capacity(64 * 1024, file).read_line(&mut buf)` (enforcing a strict `MAX_OPTB_NDJSON_LINE_BYTES = 16 MiB` cap per line).
- Replace `parse_strict_json_object` -> `serde_json::Value` with a dedicated single-pass streaming JSON object parser (no `serde_json::Map` heap tree per line) that retains strict duplicate-key detection (tracking seen field bitmask per record kind) and exact JSON escape/UTF-8 validation.

#### Component C: Online Merkle Hashing + Disk-Backed `ExprDigestSlab` (Fixed `64 MiB` Cache)
Because `lean4export` `3.1.0` emits `in`, `il`, and `ie` records strictly before use, **every universe level and expression Merkle digest can be computed online in Pass 1** without retaining AST nodes for proof terms (`thm.value` accounts for `> 90%` of expressions in large exports!):

1. **Compact `NameArena` (`~16 MiB` at 500K names):**
   - Store names as a dense `Vec<CompactNameEntry { parent: u32, seg: CompactSeg, name_hash: [u8; 32] }>` with string bytes packed into a single contiguous `Vec<u8>` arena (eliminating `Vec<LeanNameSeg>` per-name cloning).
   - Maintain a `NameIndex` (`HashMap<u64, u32>` keyed by 64-bit hash prefix with exact verification) only for protected/pinned/target declarations.
2. **Dense `LevelDigestVec` (`~1.6 MiB` at 50K levels):**
   - `Vec<[u8; 32]>` storing each level's canonical `noble-pcc-optb-level/v1` BLAKE3 digest + small `Option<u16>` concrete-nat tag (for `level_matches_nat`). Raw level AST is discarded immediately after computing its digest.
3. **Bounded-RAM `ExprMetaSlab` (`64 MiB` hard cap):**
   - For each `ie` record, compute its exact `noble-pcc-optb-expr/v2` BLAKE3 digest AND propagate a compact `u8` bitflag (`HAS_PROTECTED_PRELUDE_REF | IS_MDATA`) + direct dependency list ONLY for non-`thm.value` expressions.
   - Append the fixed 36-byte `(digest: [u8; 32], flags: u32)` record sequentially to a private `0o600` scratch file (`expr_meta.slab`) inside `EphemeralPrivateDir` and cache hot entries in a fixed-size **`64 MiB` direct-mapped / LRU RAM cache** (`~1.6M` entries). Reads on cache miss use pure safe `std::os::unix::fs::FileExt::read_exact_at` (`#![forbid(unsafe_code)]`, zero `mmap`).
   - Simultaneously track `DeclSummary` (`kind`, `name_id: u32`, `level_params`, `type_expr: u64`, `value_expr: Option<u64>`, `decl_digest: [u8; 32]`) in a compact `Vec` (`~16 MiB` at 200K decls).

#### Component D: Selective Pass-2 Hydration for Target Theorem & Bound Defs Only
- `verify_exact_ast` and `decode_bytes_expr` inspect ONLY the small consumer-bound frontier: the target theorem `type_expr`, companion theorem `type_expr`s, the 5 identity `String` defs, and `expected_defs` (`ByteListMatchingBlake3` / `ExactDefValueAst`) — typically `< 50` roots and `< 50,000` reachable expression nodes even inside a multi-GB proof closure.
- After Pass 1 identifies those exact root `ie` IDs (and verifies all axioms, pinned base closure Merkle digests, and protected namespace anti-injection directly from Pass-1 `DeclSummary` + `ExprMetaSlab`), run a **targeted Pass-2 selective re-stream** over `SealedExportFile`:
  - First (or during Pass 1 for small exports `<= 32 MiB`), collect the reachable `ie` bitset (`1 bit / ie` = `5 MiB` for 40M expressions) or hydrate only `ie` nodes up to `MAX_OPTB_TARGET_AST_NODES = 262_144` (`<= 16 MiB`), then run existing `verify_exact_ast` and `decode_bytes_expr` unchanged.

#### Projected Peak RSS Budget (`2 GiB` / ~40M-line Export)

| Subsystem | Data Structure | Peak RAM Cap |
|---|---|---:|
| Streaming I/O + line buffer | `BufReader(64 KiB)` + reusable `String` | `<= 16 MiB` |
| `NameArena` | Dense `Vec<CompactNameEntry>` + byte slab | `~16 MiB` |
| `LevelDigestVec` | `Vec<[u8; 32]>` | `~2 MiB` |
| `ExprMetaSlab` cache | Fixed LRU over `0o600` flat slab (`FileExt::read_exact_at`) | **`64 MiB` (hard cap)** |
| `DeclSummary` table + axiom/base sets | Compact `u32`-indexed tables | `~16 MiB` |
| Pass-2 `TargetAstSubgraph` + bitset | Bounded `<= 262,144` nodes + `BitVec` | `<= 24 MiB` |
| **Total Streaming Verifier Peak RSS** | **Constant-bounded across multi-GB exports** | **`~138 MiB` (`< 256 MiB`)** |

---

## 6. Pinning OCaml `bean` / `mean` as an Optional 4th Kernel in `crates/noble-pcc/src/release/runner.rs`

### 6.1 Reproducible Nix Derivations

Package `bean` (zero external dependencies) and optionally `mean` (with pinned `tcb.lock` libraries) as pure offline-reproducible Nix derivations:

```nix
noble-mean-bean = pkgs.stdenv.mkDerivation {
  pname = "noble-mean-bean";
  version = "0.1.0-c0763341";
  src = pkgs.fetchFromGitHub {
    owner = "paul-snively";
    repo = "mean-bean";
    rev = "c0763341fdac1b8bb14731cbb9937273dc04f2df";
    hash = "sha256-<SRI-PIN>";
  };
  # Apply upstream small_count zero-exponent fix once landed upstream
  nativeBuildInputs = [ pkgs.ocamlPackages.ocaml ];
  buildPhase = ''
    cp kernel/kernel.ml bean/bean_backend.ml bean/bean_scanner.ml bean/bean.ml .
    ocamlopt -O2 -o bean kernel.ml bean_backend.ml bean_scanner.ml bean.ml
  '';
  installPhase = ''
    install -Dm755 bean "$out/bin/bean"
  '';
};
```

For multi-GB Option B streaming exports (`> 256 MiB` NDJSON), package `mean` similarly using `pkgs.ocamlPackages.{dune_3, ocaml, zarith, yojson, domainslib}` plus a pinned `hc 0.5` derivation matching `tcb.lock`.

### 6.2 SHA-256 Pinning & Typed Opt-In Integration in `noble-pcc`

1. **SHA-256 Binary Pin (`crates/noble-pcc/src/pcc_elf.rs`):**
   Add `pub const PINNED_OCAML_BEAN_435_SHA256: &str = "<64-hex-from-nix-derivation>";` and verify the resolved executable via `verify_tool("bean", PINNED_OCAML_BEAN_435_SHA256)` into a private-constructor newtype `VerifiedOcamlBeanTool { path: PathBuf, sha256: String }` (zero `Deserialize`, zero `..` wildcards).
2. **Closed Policy Enum (`crates/noble-pcc/src/release/runner.rs` & `option_b_sandbox.rs`):**
   ```rust
   #[derive(Clone, Debug, PartialEq, Eq)]
   pub enum FourthKernelPolicy {
       /// Default shipping triple-kernel mode (Lean 4.35 + nanoda_bin 8 MiB + con-ron + leanchecker-paranoid).
       Disabled,
       /// Opt-in 4th polyglot OCaml kernel veto over the exact immutable `export.ndjson`.
       RequireOcamlBean(VerifiedOcamlBeanTool),
   }
   ```
3. **Concurrent Scrubbed Execution (`run_triple_kernels_parallel` -> 4-way `std::thread::scope`):**
   - Allocate an isolated per-kernel scratch triple (`bean_cwd`, `bean_home`, `bean_tmp`) inside `TripleKernelScratchDirs` (extended to `QuadKernelScratchDirs`), invoke `bean <export_path>` under `env_clear()` + `run_pinned_cmd_bounded(..., timeout_ms, "ocaml bean", MAX_RELEASE_DIAG_OUTPUT_BYTES, MAX_RELEASE_DIAG_OUTPUT_BYTES)`.
   - **Strict Fail-Closed Verdict Mapping:**
     - `exit 0` -> `bean_passed = true`
     - `exit 1` -> `Err(ReleaseDenial::new("E_RELEASE_BEAN_REJECTED", ...))`
     - `exit 2` -> `Err(ReleaseDenial::new("E_RELEASE_BEAN_DECLINED", ...))` (declines NEVER count as passes!)
     - `exit >= 3` / timeout -> `Err(ReleaseDenial::new("E_RELEASE_BEAN_INTERNAL_ERROR", ...))`
   - **Trust-Model Labeling (`custody.rs`):** Retain `RELEASE_TRUST_MODEL` for triple-kernel runs and emit a distinct `RELEASE_TRUST_MODEL_QUAD = "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid+ocaml-bean"` ONLY when `FourthKernelPolicy::RequireOcamlBean` is active and all 4 kernels pass.
4. **Standalone CLI Wrapper (`scripts/verify-mean-bean-4th-kernel.sh`):**
   Already delivered in this wave: validates NDJSON structure, enforces optional `--expected-sha256` binary pin, runs `bean`/`mean` under `ulimit -v` and `timeout`, computes BLAKE3 of the exact NDJSON input, and emits structured `noble-mean-bean-4th-kernel/v1` JSON while failing closed on any missing binary, hash mismatch, malformed input, rejection, decline, or crash.

---

Upstream Friction: paul-snively/mean-bean (external): `bean/bean_backend.ml:234` `small_count` omits `Array.length v = 0 -> Some 0`, causing unpatched `bean` at `c0763341` to decline `Nat.pow _ 0` in `BitVec 64` exports -> documented exact root cause + 1-line fix diagnostic for upstream report; `mean` Nix deps (`hc`, `domainslib`) not yet packaged in local Nix store.
