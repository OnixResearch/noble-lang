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
| `noble_stdlib_admit_npkg_v3` | `verify_npkg_v3_and_admit` + `NoStdLeanKernel` | Consumer-pinned `expected_statements` plus a code binding per symbol (theorem about the exact bytes, pinned meaning digest), LMS/HSS signature required (keyless `-139`), unconditional CIC replay, dev-key firewall |
| `noble_adler32` *(optional `.nssa` `.so`)* | `kernels/crypto/adler32_swar.nssa` (**UNPROVED IN LEAN** — 8/8 RFC 1950 KATs) | 32-byte SWAR scalar x86-64 (1,288 B superopt), alignment-safe, `len > 1 GiB -> -1` fail-closed |

## Build & Run Examples

```bash
# Build shared library
cargo --offline build --manifest-path tools/noble-verify-abi/Cargo.toml --lib

# C smoke, alignment/overlap, Adler-32 KATs & negative exploit suite
clang -std=c11 -Wall -Wextra -Werror examples/verified-stdlib/test_stdlib.c \
  -I examples/verified-stdlib -L "$CARGO_TARGET_DIR/debug" -lnoble_verify_abi \
  -Wl,-rpath,"$CARGO_TARGET_DIR/debug" -o "$CARGO_TARGET_DIR/test_stdlib"
"$CARGO_TARGET_DIR/test_stdlib"

# Optional: also link & run live lowered `kernels/crypto/adler32_swar.nssa` x86-64 .so
cargo --offline run -p noble-lower --bin noble-lower -- compile-store-world-superopt \
  --ssa kernels/crypto/adler32_swar.nssa \
  --out-elf "$CARGO_TARGET_DIR/libnoble_adler32_swar.so"
clang -std=c11 -Wall -Wextra -Werror -DNOBLE_LINK_ADLER32_NSSA examples/verified-stdlib/test_stdlib.c \
  -I examples/verified-stdlib -L "$CARGO_TARGET_DIR/debug" -L "$CARGO_TARGET_DIR" \
  -lnoble_verify_abi -lnoble_adler32_swar \
  -Wl,-rpath,"$CARGO_TARGET_DIR/debug:$CARGO_TARGET_DIR" -o "$CARGO_TARGET_DIR/test_stdlib_nssa"
"$CARGO_TARGET_DIR/test_stdlib_nssa"

# Rust FFI example (optionally add `--cfg noble_link_adler32_nssa -L "$CARGO_TARGET_DIR" -l noble_adler32_swar`)
rustc --edition 2021 examples/verified-stdlib/rust_ffi_example.rs \
  -L "$CARGO_TARGET_DIR/debug" -l noble_verify_abi \
  -C link-arg="-Wl,-rpath,$CARGO_TARGET_DIR/debug" -o "$CARGO_TARGET_DIR/rust_ffi_example"
"$CARGO_TARGET_DIR/rust_ffi_example"
```

## Python `ctypes` Drop-In Snippet

```python
import ctypes


class NobleStdlibJsonOut(ctypes.Structure):
    _fields_ = [
        ("valid", ctypes.c_uint32),
        ("max_depth_allowed", ctypes.c_uint32),
        ("bytes_scanned", ctypes.c_uint64),
        ("doc_blake3", ctypes.c_uint8 * 32),
    ]


lib = ctypes.CDLL("./target/debug/libnoble_verify_abi.so")

lib.noble_stdlib_blake3_256.argtypes = [
    ctypes.c_char_p,
    ctypes.c_size_t,
    ctypes.POINTER(ctypes.c_uint8),
]
lib.noble_stdlib_blake3_256.restype = ctypes.c_int32

lib.noble_stdlib_strict_json_validate.argtypes = [
    ctypes.c_char_p,
    ctypes.c_size_t,
    ctypes.c_uint32,
    ctypes.POINTER(NobleStdlibJsonOut),
]
lib.noble_stdlib_strict_json_validate.restype = ctypes.c_int32

out = (ctypes.c_uint8 * 32)()
rc = lib.noble_stdlib_blake3_256(b"noble", 5, out)
assert rc == 0

dup_json = b'{"a":1,"a":2}'
json_out = NobleStdlibJsonOut()
rc_json = lib.noble_stdlib_strict_json_validate(
    dup_json, len(dup_json), 16, ctypes.byref(json_out)
)
assert rc_json != 0 and json_out.valid == 0  # duplicate key rejected fail-closed by Verus strict_json_core
```
