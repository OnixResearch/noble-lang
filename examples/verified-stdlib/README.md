# Noble Verified C-ABI Stdlib (`examples/verified-stdlib`)

Drop-in alignment-safe (`read_unaligned` / `write_unaligned`), panic-safe, fail-closed C-ABI library (`libnoble_verify_abi.so` / `libnoble_verify_abi.a`) backed directly by Verus-verified `noble-pcc-elf-core` and `#![no_std]` `NoStdLeanKernel` (`noble-verify-core`).

## Exported Symbols (`noble_stdlib.h`)

| Symbol | Verified Backing Core | Security Guarantees |
|---|---|---|
| `noble_stdlib_blake3_256` / `noble_stdlib_blake3_256_chunks` | Pure `#![no_std]` BLAKE3 | Streaming chunked hashing, bounded lengths, NULL guards |
| `noble_stdlib_lms_verify` | SP 800-208 1-level LMS & 2-level HSS | Unconditional `DEV_CI_LMS_PUBKEY_BLAKE3` firewall (`-130`) |
| `noble_stdlib_strict_json_validate` | Verus-verified `strict_json_core` | Rejects duplicate keys, depth `> 32`, invalid escapes/surrogates, trailing garbage |
| `noble_stdlib_utf8_validate` | Verus-verified `validate_utf8_char_at` | Zero-alloc, rejects overlongs, UTF-16 surrogates, OOB codepoints |
| `noble_stdlib_dns_label_validate` | Zero-alloc RFC 1035 / RFC 1123 validator | Rejects empty/long labels, leading/trailing hyphens, injection bytes |
| `noble_stdlib_asn1_der_header` | Zero-alloc X.690 canonical DER parser | Rejects indefinite/non-minimal lengths, leading-zero length octets, truncation |
| `noble_stdlib_mcp_policy_eval` | Verus `strict_json_core` + MCP gatekeeper | Strict ASCII egress, `\uXXXX` traversal (`..`) & shell metachar blocking, MCP allowlist |
| `noble_stdlib_admit_npkg_v3` | `verify_npkg_v3_and_admit` + `NoStdLeanKernel` | Consumer-pinned `expected_statements`, unconditional CIC replay, dev-key firewall |

## Build & Run Examples

```bash
# Build shared library
cargo --offline build --manifest-path tools/noble-verify-abi/Cargo.toml --lib

# C smoke & negative exploit suite
clang -std=c11 -Wall -Wextra -Werror examples/verified-stdlib/test_stdlib.c \
  -I examples/verified-stdlib -L "$CARGO_TARGET_DIR/debug" -lnoble_verify_abi \
  -Wl,-rpath,"$CARGO_TARGET_DIR/debug" -o "$CARGO_TARGET_DIR/test_stdlib"
"$CARGO_TARGET_DIR/test_stdlib"

# Python ctypes suite
python3 examples/verified-stdlib/demo.py "$CARGO_TARGET_DIR/debug/libnoble_verify_abi.so"
```
