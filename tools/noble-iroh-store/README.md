# `noble-iroh-store` — Zero-Trust Distributed World Store Daemon over Iroh QUIC

> **Trust Boundary Disclosure:** `noble-iroh-store` (including `iroh`, `tokio`, QUIC transport, gossip mesh, on-disk blob/doc persistence, and distributed doc indexing) is **100% OUTSIDE** Noble's Trusted Computing Base (`crates/noble-pcc`, `crates/noble-pcc-core`, `crates/noble-witness-check`, `crates/noble-ssa`, and `verification/`).
> A malicious peer, relay, gossip neighbor, DHT node, or index author can **never** cause a local node to admit, hot-swap, or re-gossip unverified or tampered machine code.

## Architecture (Hexagonal / FCIS)

- **Pure Core (`src/core.rs`)**:
  - 4-layer BLAKE3 key schema:
    - `spec/<spec_id>` -> `DualSpecDossier` blob hash
    - `contract/<spec_id>/<contract_id>` -> `ContractManifest` blob hash
    - `impl/<abi_id>/<artifact_blake3>` -> `ImplBundle` blob hash (disjoint keys for conflict-free monotonic superoptimization)
  - Strict `ImplBundle` wire format with canonical BLAKE3 self-verification (`bundle_blake3` + `artifact_blake3`), duplicate-JSON-key rejection, and hard anti-DoS caps (`MAX_BUNDLE_BYTES`, `MAX_ARTIFACT_BYTES`, `MAX_WITNESS_BYTES`, `MAX_DOCS_PER_ABI`, `MAX_AUTHORS_PER_SYNC`).
  - Private-constructor domain newtypes (`SpecId`, `ContractId`, `AbiId`, `Blake3Hex32`, `BundleHash`, `VerifiedImplSlot`, `AdmissionReceipt`) with zero `Deserialize` on proof/admission witnesses and zero `#[allow(...)]`.
  - Explicit hexagonal ports (`BlobStorePort`, `DocIndexPort`, `DiscoveryPort`, `AdmissionVerifierPort`, `SlotTablePort`) and deterministic `WorldStoreSyncEngine`:
    - Demand-filtered pull (fetches only `impl/<abi_id>/*` for locally subscribed `AbiId`s).
    - Hot-swaps an executable slot **only** when `AdmissionVerifierPort` returns a live-replayed `Verified` receipt bound to the exact `(abi_id, artifact_blake3, bundle_blake3)` **and** the new implementation strictly improves the proven `(step_bound, stack_bytes)` rank.
- **Persistent Crash-Safe On-Disk Store (`src/disk_store.rs`)**:
  - Unified `--data-dir <DIR>` layout (`blobs/`, `docs/`, `slots/`, `peers.json`, `node.key`) reusing `src/fs_slot.rs`'s hardened `O_NOFOLLOW` + `create_new(true)` + parent-traversal/symlink rejection + temp-fsync-rename durability primitives.
  - Persistent `0o600` `node.key` yields a deterministic `iroh::EndpointId` across daemon restarts.
  - Hard capacity bounds (`MAX_DISK_BLOBS`, `MAX_DISK_DOC_ENTRIES`, `MAX_PERSISTED_PEERS`, `MAX_GOSSIP_INV_ENTRIES`).
  - Pinned-slot garbage collector (`gc_unreferenced_blobs`) retains every blob referenced by any active `VerifiedImplSlot`, recovered committed slot, or live `DocIndexEntry`, deletes unreferenced orphan blobs and stale `.tmp.*` files, and emits exact `{ retained_blobs, deleted_blobs, stale_tmps_deleted, reclaimed_bytes }`.
- **Real Iroh QUIC Transport (`src/iroh_transport.rs`) & Multi-Hop Gossip Mesh (`src/gossip_mesh.rs`)**:
  - Single persistent `iroh` 1.5.0 `Endpoint` serving both `noble-world-store/v1` (backward-compatible `ListImpls` / `FetchBlob`) and `noble-world-gossip/v1` (`GossipHello`, `GossipAnnounce`, `GossipPeerList`).
  - Bounded seen/quarantine sets with loop prevention and decremented `hop_ttl` (capped at `MAX_GOSSIP_HOPS = 4`).
  - **Zero-trust quarantine:** Every announced bundle is fetched over QUIC, BLAKE3-verified, cost-claim checked, and verified across `AdmissionVerifierPort` before being stored, committed to `AtomicFsSlotTable`, or forwarded to peers; tampered, unverifiable, or forged-cost bundles are quarantined and never re-gossiped.
- **Subprocess Verifier Adapters (`src/witness_adapter.rs`)**:
  - `SubprocessNpkgVerifier` (**DEFAULT** `--verify-mode npkg`): invokes the real `noble-witness-check verify-npkg --npkg <STAGED_NPKG> (--pubkey-json <PUBKEY> | --pubkey-hex <HEX>) --require-replayed` across the OS process boundary. For live `.npkg` v3 admission, pass `--base-ndjson <BASE.ndjson> --admission-policy-json <POLICY.json> --require-con-ron` (consumer-owned `expected_statements`, `symbol_bindings`, `expected_symbol_spec_ids`, and certified bound metadata), routing through `verify_npkg_v3_and_admit` + Aeneas `con-ron --verified --jobs=1` to emit `status == "verified_live_replayed"`, `verification_depth == "spec_verified"`, `code_bound == true`, `admitted == true`, `verified == true`, `live_replayed == true`, `independent_kernel_verified == true`, and `unverified_text_bytes == 0`. Without `--admission-policy-json`, `verify-npkg` emits `replayed_unbound_unadmitted` (`admitted == false`) and fails closed.
  - `SubprocessPackageSoVerifier` (`--verify-mode package-so`): invokes `noble-witness-check verify-package-so --require-replayed` across the OS process boundary, requiring `status == "verified_live_replayed"`, `admitted == true`, `verified == true`, `live_replayed == true`, `independent_kernel_verified == true`, `unverified_text_bytes == 0`, `wx_clean == true`, `so_blake3 == bundle.artifact_blake3`, and 100% bound multi-symbol receipts (`exported_symbol_count > 0 && exported_symbol_count == verified_symbol_count`).
  - `SubprocessWitnessVerifier` (`--verify-mode option-b`): invokes consumer-owned Option B certification (`verify-option-b-export --nonvacuous-theorem ... --live-replay`) accepting only `statement_authority == "consumer_generated"` v2 `ReleaseReceipt`s.
- **Autonomous Foundry (`foundry-run`) & Market Demo (`rsi-market-hotswap`)**:
  - `foundry-run --standard blake3 --rounds 1 --repo-root .` runs the real code-bound BLAKE3 ISA-refinement Foundry loop (`473 B` x86-64 AVX2 V1 baseline -> `427 B` x86-64 AVX-512 EVEX Fast winner against `NobleBlake3NpkgV3Contract.Blake3Op1RefinesStd` and `blake3.standard.json`), verifying `standards_lib_blake3` and `standard_spec_theorem_blake3` against on-disk `NobleStandardsSpecLib.lean` and rejecting all 7 adversarial attacks fail-closed. Standards without code-bound ISA-refinement proofs refuse fail-closed with `E_FOUNDRY_NO_CODE_BOUND_PROOFS`.
  - `rsi-market-hotswap` exercises the 4-round market tournament, W^X hot-swap, and SP 800-208 LMS revocation rollback using fixture `x86ZeroRet` semantics (not production crypto ISA semantics).

## CLI Subcommands

```bash
# Build a self-consistent (unverified) ImplBundle JSON from artifact + witness
noble-iroh-store publish \
  --spec-id <64-hex> --contract-id <64-hex> --abi-id <64-hex> \
  --isa x86_64_avx512 --step-bound 80 --stack-bytes 64 \
  --artifact kernel.bin --witness export.ndjson --out bundle.json

# Inspect a bundle locally (reports self_consistent_unverified; never claims admission)
noble-iroh-store inspect-slot --bundle bundle.json

# Run a persistent multi-hop gossip + world-store daemon (graceful SIGINT/SIGTERM)
noble-iroh-store daemon \
  --data-dir ./node-data \
  --seed-peer '<EndpointAddr JSON>' \
  --subscribe-abi <64-hex> \
  --publish-bundle bundle.json \
  --gossip-interval-ms 1000 \
  --status-out ./node-data/status.json

# Garbage-collect unreferenced orphan blobs and stale temp files
noble-iroh-store gc --data-dir ./node-data

# Serve a single bundle over real Iroh QUIC (backward-compatible)
noble-iroh-store serve --bundle bundle.json --author peer-a

# Legacy Option B `sync` subcommand is QUARANTINED / UNAVAILABLE (fails closed with
# `E_STORE_OPTION_B_ADAPTER_QUARANTINED`); use `pull`, `admit`, or `daemon` with
# `--verify-mode npkg` (default) or `--verify-mode package-so` instead.
```

## Verification

```bash
cargo test --offline --manifest-path tools/noble-iroh-store/Cargo.toml
cargo clippy --offline --manifest-path tools/noble-iroh-store/Cargo.toml --all-targets -- -D warnings
(cd tools/noble-iroh-store && cargo-octet check -- --offline --lib)
cargo xtask check-tcb-hygiene
```
