# Noble `.npkg` Zero-Dependency Python Consumer SDK (`examples/sdk-python`)

Pure Python stdlib consumer SDK (`ctypes`, `mmap`, `struct`, `json`, `hmac` + built-in pure-Python BLAKE3-256) for verifying and executing Noble `.npkg` v1/v2 containers with strict W^X memory protection (`PROT_READ | PROT_WRITE` -> `mprotect(PROT_READ | PROT_EXEC)`).

## Honest Trust Boundary
- **`trust_level = "authenticated_pinned_code"` (`lean_proof_replayed = False`):** Validates the 512-byte `.npkg` header, zero-padding gaps, all 6 section BLAKE3-256 digests, `NFAT` multi-ISA slices, and `noble-pinned-spec-manifest/v2` exact symbol code & `exec_offset` pins BEFORE mapping executable memory.
- Rejects spec-only `noble-pinned-spec-manifest/v1` manifests (`E_NPKG_PINNED_SPEC_V1_REJECTED`) and any 1-bit tamper fail-closed.
- Does **not** replay Lean 4.35 proof exports; run `noble verify` / `noble-pcc` for proof replay.
- **Nothing here admits code.** `load_unadmitted_npkg` (formerly `load_verified_npkg`) and `load_unadmitted_npkg_nld1` (formerly `load_verified_npkg_nld1`) map code that is authenticated but not admitted: no proof is bound to the consumer's statements or to these bytes. The NLD1 sidecar replay reports `admitted = False`, `trust_level = "replayed_unbound_unadmitted"` (audit F2). Admission is `noble_stdlib_admit_npkg_v3`, or `verify_npkg_v3_and_admit` in Rust.

## Run Tests
```sh
python3 examples/sdk-python/test_noble_npkg.py
```
