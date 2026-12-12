# Noble Release Key Ceremony & Keyless Verification Runbook

Noble separates **mathematical proof of code correctness** from **release and specification authority**:

- **Implementation correctness (`impl_bytes ⊑ spec_id`) requires zero keys.** `noble-pcc` and `noble-witness-check` verify exact machine bytes against pinned Lean 4.35 semantics across three independent proof kernels (`nanoda_bin` under strict `8 MiB` stack, `con-ron --verified`, and `leanchecker-paranoid --fresh`).
- **Release & specification signing uses NIST SP 800-208 2-level HSS/LMS (`LMS_SHAKE_M32_H10` / `H5` + `LMOTS_SHAKE_N32_W8`) exclusively.** Zero classical Ed25519, RSA, or ECDSA keys are accepted anywhere in default verification or ceremony paths (`E_CEREMONY_CLASSICAL_KEY_FORBIDDEN`).

Choose **Mode A (Keyless BLAKE3 Pinning)** if you want zero key management, or **Mode B (Air-Gapped SP 800-208 `H10×H10` Root Ceremony)** if you distribute signed updates to consumers pinning a long-lived post-quantum root key.

---

## Mode A — Keyless BLAKE3 Verification (`spec-pins.json` / `noble.lock`)

If your deployment pins every exported symbol's exact code in a `noble-pinned-spec-manifest/v2` file (for example `pins/spec-pins.json` or a repository `noble.lock`), no root key, delegate key, or ceremony is needed:

```json
{
  "schema": "noble-pinned-spec-manifest/v2",
  "abi_id": "<64-hex BLAKE3 abi_id>",
  "contract_id": "<64-hex BLAKE3 contract_id>",
  "symbols": {
    "noble_blake3_compress": {
      "spec_id": "<64-hex BLAKE3 spec_id>",
      "artifact_blake3": "<64-hex BLAKE3 of the symbol's exact PF_X bytes>",
      "exec_offset": 0
    }
  }
}
```

```sh
# Verify an .npkg container strictly against pinned per-symbol code hashes and offsets
noble-witness-check verify-npkg \
  --npkg lib/libnoble_crypto.npkg \
  --pinned-spec-manifest pins/spec-pins.json
```

What this enforces fail-closed (`"auth_mode": "pinned_spec_id_zero_key"`):
1. Full `.npkg` container header, section, and executable `.text` BLAKE3-256 integrity.
2. Exact loader-view ELF64 `PF_X` / `.dynsym` equivalence (`0 B` unverified RX, W^X clean, zero `DT_NEEDED`, zero relocations).
3. Exact equality of every exported symbol's code BLAKE3 (`artifact_blake3`) and `exec_offset` with the pins (`E_NPKG_PINNED_ARTIFACT_MISMATCH`), with the same symbol set on both sides.
4. Exact equality of every symbol's `spec_id` and the `abi_id` / `contract_id` with the pins.

The pins are the only trusted input in this mode, so they must reach consumers through a channel an attacker cannot edit (for example a reviewed `noble.lock` in the consumer's repository), never the same download as the package. Offsets are pinned because composed kernels call each other through relative `call rel32` displacements. Spec-only `noble-pinned-spec-manifest/v1` files and the former `--pinned-spec-id` flag are rejected: a `spec_id` is public, so it cannot authenticate code bytes.

---

## Mode B — Air-Gapped SP 800-208 2-Level HSS/LMS (`H10×H10`) Release Root Ceremony

When distributing signed `.npkg` bundles, release tarballs, or spec-pin updates to downstream consumers who cannot re-pin every release manually, operators run an **air-gapped 2-level NIST SP 800-208 HSS/LMS ceremony** using [`tools/noble-human-signer/`](../tools/noble-human-signer/).

### 1. Hierarchy & Capacity

| Level | Location | Parameter Set | Leaf Capacity | Role |
|---|---|---|---:|---|
| **Level 0 (Offline Root)** | Air-gapped machine / encrypted removable media | `LMS_SHAKE_M32_H10` + `LMOTS_SHAKE_N32_W8` | `1,024` delegations | Signs Level-1 release delegate public keys only (`56 B` RFC 8554 wire key). Never touches online build hosts. |
| **Level 1 (Release Delegate)** | Controlled release signing host | `LMS_SHAKE_M32_H10` (`H10×H10`) or `LMS_SHAKE_M32_H5` (`H10×H5`) | `1,024` (`H10`) or `32` (`H5`) per delegate | Signs release artifacts, `.npkg` manifests, and `BLAKE3SUMS`. Uniform `H10×H10` emits a standard `2,964 B` RFC 8554 §6 2-level `HssSignature` (`1,048,576` total leaves). |

### 2. Critical Security Invariants (Stateful Hash-Based Signatures)

In NIST SP 800-208 LMS/HSS, **reusing a one-time signature (LM-OTS) leaf index `q` on two different messages catastrophically compromises that leaf**. `noble-human-signer` enforces fail-closed state monotonicity on every operation:

1. **Git-Repository Refusal (`E_SIGNER_KEY_IN_GIT_REPO`):** Refuses to create or load private keys anywhere inside a git repository or git worktree (checks both logical and canonicalized ancestors).
2. **Strict Permissions & Symlink Refusal:** Enforces `0o700` key directories, `0o600` secret files, `O_NOFOLLOW`, `create_new`, exclusive `signer.lock`, and `fsync` + atomic rename + parent-directory `fsync`.
3. **Pre-Sign Monotonic State Barrier (`E_CEREMONY_LEAF_REUSE` / `E_CEREMONY_EXHAUSTED`):**
   - Each key directory maintains **both** `state.json` (`0o600`) and an append-only BLAKE3 hash-chained `leaf_journal.ndjson` (`0o600`).
   - Before any LM-OTS signature is computed, `noble-human-signer` verifies `state.json` against `leaf_journal.ndjson` and any caller-supplied `--expected-leaf-index <N>`, then durably appends+`fsync`s the journal and atomically replaces+`fsync`s `state.json`.
   - Any backup/snapshot rollback of `state.json`, stale `--expected-leaf-index`, or journal discontinuity fails closed with `E_CEREMONY_LEAF_REUSE`.
   - Exhausting all `2^H` leaves fails closed with `E_CEREMONY_EXHAUSTED`.
4. **Zero Classical Algorithms (`E_CEREMONY_CLASSICAL_KEY_FORBIDDEN`):** Rejects `ed25519`, `rsa`, `ecdsa`, `p256`, `secp256k1`, and any non-SP-800-208 algorithm identifier at delegation and verification boundaries.

> **Operational Rule:** **NEVER** restore `state.json` or `leaf_journal.ndjson` from a backup or VM snapshot. If a power failure occurs mid-signing, the reserved leaf is already burned on disk; advance to the next leaf index rather than rolling back.

---

### 3. Build the Ceremony Tool

Build `noble-human-signer` offline from the pinned Rust toolchain (`nix develop`):

```sh
cargo build --locked --release --manifest-path tools/noble-human-signer/Cargo.toml
```

Copy the verified release binary (`tools/noble-human-signer/target/release/noble-human-signer`) and its `b3sum` digest to the air-gapped ceremony machine.

---

### 4. Step-by-Step Ceremony Procedure

Use dedicated directories outside any git checkout (for example, `$OFFLINE_ROOT_DIR` on encrypted air-gapped storage and `$DELEGATE_DIR` on the release host).

#### Phase 1 — Initialize Offline `H10` Release Root (Air-Gapped Machine)

```sh
noble-human-signer ceremony-init \
  --root-dir "$OFFLINE_ROOT_DIR" \
  --height 10 \
  --owner "Noble Release Root Authority" \
  --ceremony-id "noble-v1-root-2026" \
  --out-root-pubkey "$CEREMONY_OUT/root_pubkey.json" \
  --out-transcript "$CEREMONY_OUT/ceremony_transcript.json"
```

Record and verify the ceremony artifacts immediately:
- Inspect `$CEREMONY_OUT/ceremony_transcript.json` and transcribe **`root_pubkey_blake3`** and **`transcript_blake3`** into the signed physical/out-of-band ceremony log.
- Confirm secret files inside `$OFFLINE_ROOT_DIR` (`ceremony_key.json`, `state.json`, `leaf_journal.ndjson`) are `0o600` inside a `0o700` directory and never leave the air-gapped medium.
- Publish `$CEREMONY_OUT/root_pubkey.json` and `$CEREMONY_OUT/ceremony_transcript.json` to the release repository and verification docs.

#### Phase 2 — Delegate a Release Signing Key (Air-Gapped Root -> Release Delegate)

Generate a fresh Level-1 release delegate (`H10` for `H10×H10` full RFC 8554 HSS signatures, or `H5` for a 32-signature hotfix delegate) and sign its 56-byte LMS public key using root leaf `0`:

```sh
noble-human-signer ceremony-delegate \
  --root-dir "$OFFLINE_ROOT_DIR" \
  --generate-delegate-dir "$DELEGATE_DIR" \
  --delegate-id "noble-release-2026-q4" \
  --delegate-height 10 \
  --out-delegate-pubkey "$CEREMONY_OUT/delegate_pubkey.json" \
  --out-delegation "$CEREMONY_OUT/delegation_q0.json" \
  --expected-leaf-index 0
```

Alternatively, if the delegate keypair was generated separately, pass `--delegate-pubkey "$DELEGATE_PUB_JSON"` instead of `--generate-delegate-dir`.

Record the new `root_leaf_q` (`0`) and `state_chain_blake3` in the ceremony log, unmount/power off the air-gapped root medium, and transfer only `$DELEGATE_DIR` (encrypted) + `delegation_q0.json` to the release signing host.

#### Phase 3 — Sign Release Artifacts (Release Host — Offline Root Stays Unplugged)

```sh
noble-human-signer ceremony-sign-artifact \
  --delegate-dir "$DELEGATE_DIR" \
  --delegation "$CEREMONY_OUT/delegation_q0.json" \
  --artifact dist/noble-v1.0-x86_64-linux-consumer.tar.gz \
  --label "noble-v1.0-x86_64-linux-consumer.tar.gz" \
  --out-signature dist/noble-v1.0-x86_64-linux-consumer.tar.gz.hss-sig.json \
  --expected-leaf-index 0
```

Because both root and delegate use `H10`, the output signature carries both `delegate_sig1_hex` and the standard 2-level RFC 8554 `hss_signature_hex` (`2,964 B`).

#### Phase 4 — Consumer / CI Verification (Zero Private Keys)

Any consumer verifies the entire 2-level `root -> delegate -> artifact` chain against the pinned BLAKE3 root hash using `noble_pcc::pqc_lms` (zero classical crypto):

```sh
noble-human-signer ceremony-verify \
  --root-pubkey pins/root_pubkey.json \
  --expected-root-blake3 "<64-hex-char-root-pubkey-blake3>" \
  --delegation dist/delegation_q0.json \
  --artifact-sig dist/noble-v1.0-x86_64-linux-consumer.tar.gz.hss-sig.json \
  --artifact dist/noble-v1.0-x86_64-linux-consumer.tar.gz
```

Expected output contains `"verified": true`, cryptographic `level0_audit`, `level1_audit`, and (for uniform `H10×H10` / `H5×H5`) `hss_l2_audit` minted strictly by `noble_pcc::pqc_lms::verify_hss_signature`.

---

### 5. Rotation, Revocation & Recovery Checklist

- **Planned Delegate Rotation:** Bring the air-gapped root online, increment `--expected-leaf-index` to the next unused integer recorded in the physical log, and run `ceremony-delegate`. Destroy the retired `$DELEGATE_DIR` securely once rotated.
- **Emergency Delegate Compromise:** Rotate immediately to a new root leaf `q0 + 1` and publish the revoked `delegate_pubkey_blake3` in the release revocation list. The offline root key remains uncompromised.
- **Crash Mid-Ceremony:** Inspect `state.json` (`next_leaf_index`) and `leaf_journal.ndjson`. Never roll back either file; resume from the persisted `next_leaf_index`.
- **Root Exhaustion (`E_CEREMONY_EXHAUSTED`):** When `next_leaf_index == 1024`, run a fresh `ceremony-init` with a new `ceremony_id` and transition consumers via a dual-signed overlap release before retiring the exhausted root.
