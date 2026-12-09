# `noble-iroh-store` — Zero-Trust Distributed Code/Proof Store over Iroh QUIC

> **Trust Boundary Disclosure:** `noble-iroh-store` (including `iroh`, `tokio`, QUIC transport, and distributed doc indexing) is **100% OUTSIDE** Noble's Trusted Computing Base (`crates/noble-pcc`, `crates/noble-pcc-core`, `crates/noble-witness-check`, `crates/noble-ssa`, and `verification/`).
> A malicious peer, relay, DHT node, or index author can **never** cause a local node to admit or hot-swap unverified or tampered machine code.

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
- **Real Iroh QUIC Transport (`src/iroh_transport.rs`)**:
  - Uses `iroh` 1.5.0 (`iroh::Endpoint` with ALPN `noble-world-store/v1` over TLS 1.3 QUIC bi-directional streams).
  - Enforces bounded frame reads and BLAKE3 content verification on every fetched blob.
- **Subprocess Verifier Adapter (`src/witness_adapter.rs`)**:
  - Bridges `AdmissionVerifierPort` across an explicit OS process boundary to `noble-witness-check verify-option-b-export --live-replay`.
  - Fails closed on non-zero exit status, `format_validated_unreplayed`, `admitted: false`, `independent_kernel_verified: false`, duplicate JSON keys, or `artifact_blake3` mismatch.

## CLI Subcommands

```bash
# Build a self-consistent (unverified) ImplBundle JSON from artifact + NDJSON witness
noble-iroh-store publish \
  --spec-id <64-hex> --contract-id <64-hex> --abi-id <64-hex> \
  --isa x86_64_avx512 --step-bound 80 --stack-bytes 64 \
  --artifact kernel.bin --witness export.ndjson --out bundle.json

# Inspect a bundle locally (reports self_consistent_unverified; never claims admission)
noble-iroh-store inspect-slot --bundle bundle.json

# Serve a bundle over real Iroh QUIC
noble-iroh-store serve --bundle bundle.json --author peer-a

# Sync from a remote Iroh peer and verify across the noble-witness-check boundary
noble-iroh-store sync \
  --peer-addr-json '<EndpointAddr JSON>' \
  --abi-id <64-hex> \
  --manifest manifest.json \
  --lms-pubkey-hex <64-hex> \
  --target-theorem <name> \
  --artifact-def <name> \
  --candidate-ssa-blake3 <64-hex> \
  --expected-prop-merkle <64-hex>
```

## Verification

```bash
CARGO_TARGET_DIR="$PWD/target-iroh" cargo test --offline --manifest-path tools/noble-iroh-store/Cargo.toml
CARGO_TARGET_DIR="$PWD/target-iroh" cargo clippy --offline --manifest-path tools/noble-iroh-store/Cargo.toml --all-targets -- -D warnings
./scripts/check-tcb-hygiene.sh
```
