# Pre-Step 6 Store Split Audit (`tools/noble-iroh-store`)

> **Scope:** Offline split readiness, ranking callsites, `spec/` / `contract/` / `impl/` storage layout, pinned step-bound sentinels (`u64::MAX`), and `gossip_mesh.rs` exemptions across `tools/noble-iroh-store`.
> **Baseline:** `dce28382` + Pre-Step Check 2 Option B adapter quarantine.
> **Trust Boundary:** `tools/noble-iroh-store` remains strictly outside Noble's TCB (`noble-pcc`, `noble-pcc-core`, `noble-witness-check`, `noble-ssa`, `verification/`).

---

## 1. Crate Manifest & Module Dependency Matrix

### `tools/noble-iroh-store/Cargo.toml`
Standalone Cargo package (`[workspace]` root in `tools/noble-iroh-store/Cargo.toml`, `#![forbid(unsafe_code)]`) with 6 direct dependencies:
- Offline-safe core dependencies: `blake3 = "1.8.9"`, `hex = "0.4.3"`, `serde = "1.0.228"`, `serde_json = "1.0.157"`
- Network/async runtime dependencies: `iroh = "1.5.0"` (`tls-ring`), `tokio = "1.54.1"` (`rt-multi-thread`, `macros`, `sync`, `time`, `io-util`, `net`, `signal`)

### Per-Module Exact Dependency Audit

| Module | Direct Crate Deps | Internal Module Deps | Uses `iroh`? | Uses `tokio`? | Offline-Split Ready? |
|---|---|---|---|---|---|
| `src/core.rs` | `std`, `blake3`, `hex`, `serde`, `serde_json` | *(none)* | **No** | **No** | **Yes (100% pure FCIS core)** |
| `src/fs_slot.rs` | `std` (`fs`, `io`, `os::unix::fs::OpenOptionsExt`), `serde`, `serde_json` | `crate::core`, **`crate::disk_store`** (`parse_tmp_pid`, `is_pid_alive` at lines 514–515) | **No** | **No** | **Almost — 2-function reverse coupling to `disk_store.rs`** |
| `src/witness_adapter.rs` | `std` (`fs`, `process::Command`, `thread`), `serde`, `serde_json` | `crate::core`, `crate::fs_slot` | **No** | **No** | **Yes (100% offline)** |
| `src/disk_store.rs` | `std`, `blake3`, `hex`, **`iroh`**, `serde`, `serde_json` | `crate::core`, `crate::fs_slot` | **Yes** (`EndpointAddr`, `EndpointId`, `SecretKey` at line 13) | **No** | **Mixed — cleanly separable into local vs peer/key modules** |
| `src/iroh_transport.rs` | `std`, **`iroh`**, **`tokio`**, `serde`, `serde_json` | `crate::core` | **Yes** | **Yes** | Network adapter only |
| `src/gossip_mesh.rs` | `std`, **`iroh`**, **`tokio`**, `serde`, `serde_json` | `crate::core`, `crate::disk_store`, `crate::fs_slot`, `crate::iroh_transport`, **`crate::witness_adapter`** (`PACKAGE_SO_PINNED_STEP_BOUND` at line 1179) | **Yes** | **Yes** | Network daemon only |
| `src/main.rs` | `std`, **`iroh`**, **`tokio`**, `serde_json` | All 6 library modules | **Yes** | **Yes** | Mixed CLI (`publish`/`inspect-slot`/`admit`/`gc` are offline; `serve`/`pull`/`watch-sync`/`daemon` are network; `sync` is quarantined) |

### Key Findings for `core.rs`, `fs_slot.rs`, and `disk_store.rs` Split

1. **`src/core.rs` is completely isolated (zero `iroh`, zero `tokio`, zero filesystem/process/network I/O).**
   - Only uses `std::collections::{BTreeMap, BTreeSet}`, `std::fmt`, `blake3`, `hex`, `serde`, `serde_json`.
   - Defines all domain newtypes (`Blake3Hex32`, `SpecId`, `ContractId`, `AbiId`, `BundleHash`, `AuthorId`), `DocKey`, `ImplBundle`, `PerformanceRank`, private-constructor `AdmissionReceipt` & `VerifiedImplSlot` (zero `Deserialize`), hexagonal ports (`BlobStorePort`, `DocIndexPort`, `DiscoveryPort`, `AdmissionVerifierPort`, `SlotTablePort`), `InMemorySlotTable`, and `WorldStoreSyncEngine`.

2. **`src/fs_slot.rs` has zero `iroh` and zero `tokio` dependencies, but carries ONE reverse internal dependency into `src/disk_store.rs`:**
   - `src/fs_slot.rs:514`: `crate::disk_store::parse_tmp_pid(&name)`
   - `src/fs_slot.rs:515`: `crate::disk_store::is_pid_alive(pid)`
   - Both helpers (`src/disk_store.rs:839-861`) are pure `std` functions (string parsing + `/proc/<pid>` check on Linux) with zero `iroh` usage. Moving them into `fs_slot.rs` (or a small `fs_util.rs` in the offline store crate) immediately breaks the `fs_slot -> disk_store` cycle and allows `core` + `fs_slot` + `witness_adapter` to compile with zero `iroh`/`tokio` crates.

3. **`src/disk_store.rs` has zero `tokio` usage, and its `iroh` usage is strictly confined to two items:**
   - `load_or_create_node_secret_key` (`src/disk_store.rs:173-214`): uses `iroh::SecretKey` to persist `<data_dir>/node.key` (`0o600`).
   - `DiskPeerBook` + `PeerBookWire` (`src/disk_store.rs:601-824`): uses `iroh::{EndpointAddr, EndpointId}` to persist `<data_dir>/peers.json`.
   - Everything else in `disk_store.rs` — `write_file_atomic_nofollow` (lines 84–106), `DataDirLayout` (lines 117–169), `DiskBlobStore` (lines 222–388), `DiskDocIndex` (lines 423–595), `parse_tmp_pid` / `is_pid_alive` (lines 839–861), and `gc_unreferenced_blobs` (lines 958–1048) — is **100% `iroh`-free and `tokio`-free** and belongs directly in the Step 6 offline local store crate.

---

## 2. Complete Callsite Audit: `PerformanceRank::strictly_better_than`

### Definition
- **`tools/noble-iroh-store/src/core.rs:911-922`**:
  ```rust
  pub const fn strictly_better_than(self, other: Self) -> bool {
      if self.proven_step_bound != other.proven_step_bound {
          return self.proven_step_bound < other.proven_step_bound;
      }
      if self.proven_stack_bytes != other.proven_stack_bytes {
          return self.proven_stack_bytes < other.proven_stack_bytes;
      }
      match (self.local_bench_ns, other.local_bench_ns) {
          (Some(a), Some(b)) => a < b,
          _ => false,
      }
  }
  ```

### All Production Callsites (2 total)
1. **`tools/noble-iroh-store/src/core.rs:1203`** — `InMemorySlotTable::install_or_swap`:
   - Compares `slot.rank().strictly_better_than(current.rank())` to decide between `SwapOutcome::HotSwapped` and `SwapOutcome::RetainedCurrent`.
2. **`tools/noble-iroh-store/src/fs_slot.rs:696`** — `AtomicFsSlotTable::install_or_swap`:
   - Pre-checks `slot.rank().strictly_better_than(current.rank())` before calling `persist_slot_atomically(&slot)` so non-improving verified candidates never rewrite on-disk `<abi_id>.slot.json` or write new artifacts, then delegates to `self.inner.install_or_swap(slot)` (`fs_slot.rs:706`).

### Ranking Semantics & Coupling Notes for Step 6
- `local_bench_ns` is unconditionally passed as `None` at both `VerifiedImplSlot::admit` callsites (`core.rs:1444` in `admit_verified_receipt`, `core.rs:1513` in `process_candidate`).
- Because `proven_step_bound` is the primary lexicographic key, any candidate with a finite `proven_step_bound < u64::MAX` strictly beats every `NPKG_PINNED_STEP_BOUND` / `PACKAGE_SO_PINNED_STEP_BOUND` (`u64::MAX`) candidate regardless of `proven_stack_bytes`. Conversely, two `u64::MAX`-pinned candidates compare equal on `proven_step_bound` and fall through to `proven_stack_bytes`.
- Step 6 must make step-bound availability explicit in the type system (e.g. a closed `ProvenStepBound` enum or requiring real checker-proven step bounds) rather than encoding "step bound not proven" as a magic `u64::MAX` sentinel.

---

## 3. Storage Layout Audit: `spec/` vs `contract/` vs `impl/`

### Logical Key Schema (`DocKey` in `src/core.rs:244-300`)
| Variant | Canonical Key String | Intended Payload | Currently Stored / Indexed? | Currently Queried / Synced? |
|---|---|---|---|---|
| `DocKey::Spec { spec_id }` | `spec/<spec_id>` | `DualSpecDossier` blob hash | Parsed/serialized by `DocKey` & accepted by `DiskDocIndex::publish_entry` | **No** — skipped by `list_impls_for_abi` (`disk_store.rs:590`), no QUIC RPC, rejected by `WorldStoreSyncEngine::process_candidate` with `SyncRejectionReason::KeyKindMismatch` (`core.rs:1468-1470`) |
| `DocKey::Contract { spec_id, contract_id }` | `contract/<spec_id>/<contract_id>` | `ContractManifest` blob hash | Parsed/serialized by `DocKey` & accepted by `DiskDocIndex::publish_entry` | **No** — skipped by `list_impls_for_abi` (`disk_store.rs:590`), no QUIC RPC, rejected by `WorldStoreSyncEngine::process_candidate` with `SyncRejectionReason::KeyKindMismatch` (`core.rs:1468-1470`) |
| `DocKey::Impl { abi_id, artifact_blake3 }` | `impl/<abi_id>/<artifact_blake3>` | `ImplBundle` blob hash | **Yes** — produced by `ImplBundle::doc_key()` (`core.rs:824-829`), stored in `docs/`, `blobs/`, and `slots/` | **Yes** — sole active path in `DocIndexPort::list_impls_for_abi`, `WireRequest::ListImpls`, `GossipAnnounce`, `WorldStoreSyncEngine`, and `AtomicFsSlotTable` |

### Physical On-Disk Layout (`DataDirLayout` in `src/disk_store.rs:117-169` & `AtomicFsSlotTable` in `src/fs_slot.rs:561-685`)
```text
<data_dir>/
├── blobs/
│   └── <bundle_hash>.blob                           # Raw ImplBundle wire JSON (DiskBlobStore)
├── docs/
│   └── <blake3("noble-disk-doc/v1\0" || key || author || blob_hash)>.doc.json
│                                                    # Flat directory for ALL DocKey kinds;
│                                                    # schema: "noble-disk-doc-record/v1"
├── slots/
│   ├── <abi_id>.<artifact_blake3>.artifact.bin      # Content-addressed executable bytes (impl/ only)
│   └── <abi_id>.slot.json                           # Sole atomic commit point; schema: "noble-iroh-slot-receipt/v1"
├── peers.json                                       # DiskPeerBook (iroh::EndpointAddr list; network-only)
├── node.key                                         # 0o600 iroh::SecretKey (network-only)
└── .gc.lock                                         # Transient PID lockfile during gc_unreferenced_blobs
```

### Gaps to Address in Step 6 Split
- **No separated `contract/` vs `impl/` directory partitioning:** `DiskDocIndex` stores all `.doc.json` files flat under `docs/` and scans every file on every `list_impls_for_abi` call (`disk_store.rs:581`).
- **No `ContractManifest` / `DualSpecDossier` wire types or query ports:** `DocIndexPort` (`core.rs:1122-1129`) exposes only `publish_entry` and `list_impls_for_abi`; `iroh_transport::WireRequest` (`iroh_transport.rs:38-46`) exposes only `ListImpls` and `FetchBlob`.
- **Slot commit files (`<abi_id>.slot.json`) record `abi_id`, `artifact_blake3`, `bundle_blake3`, `step_bound`, `stack_bytes`, `artifact_len`, `checker_summary`** (`fs_slot.rs:637-648`), but do **not** persist `spec_id`, `contract_id`, or `isa_required` on disk (even though `VerifiedImplSlot` carries them in memory at `core.rs:995-1005`).

---

## 4. Pinned Step-Bound Sentinels (`u64::MAX`) & `gossip_mesh.rs` Exemptions

### Every Occurrence of `PACKAGE_SO_PINNED_STEP_BOUND` / `NPKG_PINNED_STEP_BOUND` (`u64::MAX`)

| Location | Symbol / Usage | Details |
|---|---|---|
| `src/witness_adapter.rs:43` | `pub const PACKAGE_SO_PINNED_STEP_BOUND: u64 = u64::MAX;` | Sentinel used in `verify-package-so` mode because `noble-witness-check verify-package-so` verifies ELF/symbol integrity and LMS-signed `static_stack_bound_bytes`, not a per-call step bound. |
| `src/witness_adapter.rs:47` | `pub const NPKG_PINNED_STEP_BOUND: u64 = u64::MAX;` | Sentinel used in `verify-npkg` mode for the same reason (prevents trusting untrusted `bundle.claimed_step_bound()`). |
| `src/witness_adapter.rs:717` | `parse_package_so_witness_output` | Passes `PACKAGE_SO_PINNED_STEP_BOUND` as `proven_step_bound` to `AdmissionReceipt::from_live_verified_verdict(...)`. |
| `src/witness_adapter.rs:1038` | `parse_npkg_witness_output` | Passes `NPKG_PINNED_STEP_BOUND` as `proven_step_bound` to `AdmissionReceipt::from_live_verified_verdict(...)`. |
| `src/gossip_mesh.rs:1178-1180` | **Gossip bound-check exemption** | `let step_bound_exceeded = receipt.proven_step_bound() != crate::witness_adapter::PACKAGE_SO_PINNED_STEP_BOUND && receipt.proven_step_bound() > step_bound;` |
| `src/witness_adapter.rs:1547, 1914, 2022` | Unit test assertions | Verify `receipt.proven_step_bound()` equals `PACKAGE_SO_PINNED_STEP_BOUND` / `NPKG_PINNED_STEP_BOUND`. |
| `tests/daemon_gossip_persistence.rs:734, 789` | Integration test (`audit_w15_p1_a_and_p2_a_...`) | Explicitly exercises the `gossip_mesh.rs:1178-1180` exemption so a `PACKAGE_SO_PINNED_STEP_BOUND` receipt is admitted over gossip despite `bundle.claimed_step_bound() < u64::MAX`. |
| `tests/e2e_iroh_subprocess.rs`, `tests/chaos_three_node_quic.rs` | E2E / chaos tests | Assert `NPKG_PINNED_STEP_BOUND` in committed `.slot.json` and `PerformanceRank`. |

### Exact Analysis of the `gossip_mesh.rs:1178-1180` Exemption
```rust
let step_bound_exceeded =
    receipt.proven_step_bound() != crate::witness_adapter::PACKAGE_SO_PINNED_STEP_BOUND
        && receipt.proven_step_bound() > step_bound;
if receipt.abi_id() != &abi_id
    || receipt.artifact_blake3() != &artifact_blake3
    || receipt.bundle_blake3() != bundle.bundle_blake3()
    || step_bound_exceeded
    || receipt.proven_stack_bytes() > stack_bytes
{
    self.record_quarantine(sender_id, quarantine_key, QuarantineScope::RecordBundle);
    return Err("verifier receipt binding or proven bound mismatch (quarantined)".to_string());
}
```
Three structural problems for Step 6 to eliminate:
1. **Sentinel aliasing bug waiting to happen:** The exemption only checks `PACKAGE_SO_PINNED_STEP_BOUND`; it only works for `SubprocessNpkgVerifier` because `NPKG_PINNED_STEP_BOUND` also happens to equal `u64::MAX`.
2. **Unwanted cross-layer import:** `gossip_mesh.rs` imports a verifier-adapter constant (`crate::witness_adapter::PACKAGE_SO_PINNED_STEP_BOUND`) solely to bypass its own bound check.
3. **Unchecked `claimed_step_bound` in gossip announcements:** Because `u64::MAX` bypasses `proven_step_bound() > step_bound`, a peer can advertise any arbitrary `step_bound` in `GossipAnnounce` for a verified `.npkg`/`.so` bundle (matching its untrusted `bundle.claimed_step_bound()`), and gossip accepts it even though no step bound was proven. Step 6 should enforce the proven-bound rule uniformly on `.npkg` and `package-so` (or model unproven step bounds as an explicit closed enum variant rather than `u64::MAX` + a hardcoded exemption).

---

## 5. Recommended Step 6 Split Blueprint

1. **Extract `noble-store-core` (100% offline; zero `iroh`, zero `tokio`):**
   - Modules: `core.rs`, `fs_slot.rs` (moving `parse_tmp_pid` + `is_pid_alive` in), offline local persistence from `disk_store.rs` (`DataDirLayout`, `DiskBlobStore`, `DiskDocIndex`, `write_file_atomic_nofollow`, `gc_unreferenced_blobs`), and `witness_adapter.rs`.
   - Dependencies: `{ blake3, hex, serde, serde_json }` only.
   - Offline CLI subcommands (`publish`, `inspect-slot`, `admit`, `gc`) run with zero async runtime or QUIC stack.
2. **Keep `noble-iroh-store` as thin network/gossip adapter crate depending on `noble-store-core` + `{ iroh, tokio }`:**
   - Modules: `peer_book.rs` (`load_or_create_node_secret_key` + `DiskPeerBook` split out of `disk_store.rs`), `iroh_transport.rs`, `gossip_mesh.rs`, and network CLI subcommands (`serve`, `pull`, `watch-sync`, `daemon`).
3. **Replace Option B quarantine & `u64::MAX` sentinels in Steps 3/5/6:**
   - Wire consumer-owned certification receipts into a new Option B adapter only after Steps 3/5 land (removing `OPTION_B_ADAPTER_QUARANTINE_CODE` only when spec/contract/ABI/ISA + proven bounds are bound by the checker itself).
   - Replace `PACKAGE_SO_PINNED_STEP_BOUND` / `NPKG_PINNED_STEP_BOUND` (`u64::MAX`) and the `gossip_mesh.rs:1178-1180` exemption with an explicit typed bound representation enforced across all adapters and `PerformanceRank::strictly_better_than`.

---

Upstream Friction: none
