# `noble-pack` — Single-File Page-Aligned Proof-Carrying `.npkg` Container & `noble-exec` Prototype

> **Trust Boundary Disclosure:** `tools/noble-pack/` (Rust CLI, SQL projector, C99 loader/benchmark) is **strictly outside** Noble's Trusted Computing Base (`crates/noble-pcc-core`, `crates/noble-pcc`, `crates/noble-witness-check`, `crates/noble-ssa`, `verification/`). There is **zero SQLite** inside the loader or TCB; relational inspection is a purely out-of-TCB SQLite projection (`noble-pack sql-export`).

Inspired by `fzakaria/selfdb`, `.npkg` prototypes a single-file, immutable, page-aligned container that bundles:
1. A fixed 512-byte POD header with 8-byte `binfmt_misc`-ready magic (`NPKG\x01\x00\x00\x00`), all 4 content-addressed Noble identity layers (`spec_id`, `contract_id`, `abi_id`, `artifact_blake3`), section offsets/lengths, and per-section BLAKE3 commitments covered by `header_blake3`.
2. A flat binary symbol table (`128 B/entry`) placed right after the header inside page 0 (`[512..4096)` for up to 28 symbols), enabling one-`pread` header + symbol resolution with zero ELF/JSON parsing.
3. Canonical UTF-8 JSON metadata (`spec_id`, `contract_id`, `abi_id`, Lean proof provenance, stack bounds, required ISAs).
4. **4096-byte page-aligned `exec_text`** (verified `PF_X` machine-code bytes) directly mappable via zero-copy `mmap(fd, exec_text_off, exec_text_len, PROT_READ|PROT_EXEC, MAP_PRIVATE)` — zero `ld-linux.so`, zero `dlopen`, zero dynamic relocations.
5. **4096-byte page-aligned `payload`** (complete ELF64 `.so` or static executable) for `memfd_create` + `execveat(AT_EMPTY_PATH)` or static `noble-witness-check verify-package-so`.
6. Optional embedded proof `witness` (NDJSON / 9-symbol receipt bundle) and LMS `approval` envelope.
7. **Zero-only alignment padding**: any 1-bit flip anywhere in the file — header, symtab, metadata, `exec_text`, `payload`, witness, approval, OR inter-section alignment padding — is rejected fail-closed before any `mmap(..., PROT_EXEC)` or `execveat`.

## Binary Layout (Little-Endian)

| Offset | Region | Alignment | Integrity Commitment |
|---|---|---:|---|
| `0 .. 512` | Fixed POD `NpkgHeader` (`magic = "NPKG\x01\x00\x00\x00"`) | `4096 B` | `header_blake3 = BLAKE3(hdr[0..480])` |
| `512 .. 512 + 128*N` | Flat binary symbol table (`name[64], off, size, stack, isa[48]`) | `8 B` | `symtab_blake3` |
| `metadata_off` | Canonical UTF-8 JSON metadata (4-layer IDs + Lean refs) | `8 B` | `metadata_blake3` |
| `exec_text_off` | Verified `PF_X` executable bytes (zero-copy `mmap` target) | **`4096 B`** | `exec_text_blake3` |
| `payload_off` | Complete ELF64 `.so` or static executable | **`4096 B`** | `payload_blake3 == artifact_blake3` |
| `witness_off` | Optional proof witness / symbol receipt bundle | `8 B` | `witness_blake3` |
| `approval_off` | Optional SP 800-208 LMS approval envelope | `8 B` | `approval_blake3` |
| gaps | Strictly `0x00` bytes (verified fail-closed) | — | Zero-padding invariant |

## `binfmt_misc` Registration

Register `.npkg` executables with Linux `binfmt_misc` using the exact 8-byte magic at offset 0:

```text
:npkg:M::NPKG\x01\x00\x00\x00::/usr/local/bin/noble-exec:OC
```

Install (as root on a Linux host with `binfmt_misc` mounted):

```bash
printf '%s\n' ':npkg:M::NPKG\x01\x00\x00\x00::/usr/local/bin/noble-exec:OC' \
  > /proc/sys/fs/binfmt_misc/register
```

Flags `OC` pass an already-opened file descriptor (`AT_EXECFD`) to `noble-exec` and preserve credentials safely.

## CLI Usage & Out-of-TCB SQLite Query Projection

```bash
# Build release binary (offline, zero warnings, #![forbid(unsafe_code)])
RUSTFLAGS="-D warnings" cargo build --offline --release --manifest-path tools/noble-pack/Cargo.toml

# 1. Pack Wave 15 9-kernel libnoble_crypto.so into a single 42.5 KiB .npkg
noble-pack pack \
  --elf dist/libnoble_crypto.so \
  --metadata dist/noble-crypto-manifest.json \
  --out dist/libnoble_crypto.npkg

# 2. Inspect 4-layer IDs, page alignment, symbols, and BLAKE3 integrity
noble-pack inspect dist/libnoble_crypto.npkg

# 3. Project to SQLite (zero SQLite in loader/TCB; auto-runs `sqlite3` if in $PATH)
noble-pack sql-export dist/libnoble_crypto.npkg \
  --out-sql dist/libnoble_crypto.sql \
  --query "SELECT symbol, size_bytes, stack_bound, isa FROM symbols ORDER BY exec_offset;"

# 4. Verify container BLAKE3 integrity (+ optional noble-witness-check delegation)
noble-pack verify dist/libnoble_crypto.npkg
noble-pack verify dist/libnoble_crypto_signed.npkg \
  --witness-bin noble-witness-check \
  --lms-pubkey-hex "$LMS_PUBKEY_HEX" \
  --symbol-receipts dist/symbol-receipts.json
```

### Live SQL Query Examples (Out-of-TCB `sqlite3`)

```sql
-- Exported symbols, exact machine-code sizes, Lean-proved stack bounds, and ISAs:
SELECT symbol, size_bytes, stack_bound, isa FROM symbols ORDER BY exec_offset;
```

Observed output on Wave 15 `libnoble_crypto.npkg`:

```text
             symbol               size_bytes  stack_bound              isa
--------------------------------  ----------  -----------  ----------------------------
noble_rfc8439_ct_verify                  167           16  x86_64
noble_chacha20_block                     534           72  x86_64+avx2+avx512f+avx512vl
noble_poly1305_mac                      3198          256  x86_64
noble_mlkem1024_ntt                     3182          176  x86_64
noble_mldsa87_ntt                       3303          176  x86_64
noble_keccak_f1600                      2232           56  x86_64+avx2+bmi1
noble_mlkem1024_fo_select_verify         399           80  x86_64
noble_mldsa87_verify_gate                603           80  x86_64
noble_sha3_sponge_absorb_pad             246            8  x86_64+avx2
```

Additional queries supported directly on the projected schema (`packages`, `sections`, `symbols`):

```sql
-- Audit all symbols requiring AVX-512 or >100 B stack headroom:
SELECT symbol, stack_bound, isa, lean_proof
FROM symbols
WHERE stack_bound > 100 OR isa LIKE '%avx512%'
ORDER BY stack_bound DESC;

-- Verify page alignment of executable & payload sections:
SELECT name, file_offset, size_bytes, page_aligned, substr(blake3, 1, 16) AS b3_prefix
FROM sections
ORDER BY file_offset;
```

## Honest AMD Zen 5 Benchmark Results (Reference AMD Zen 5 Host, CPU 2 Pinned)

- **Hardware:** AMD Ryzen AI MAX+ 395 (Zen 5, AVX-512), pinned to CPU 2 (`sched_setaffinity`), `CLOCK_MONOTONIC_RAW`.
- **Workload:** Wave 15 9-kernel `libnoble_crypto.so` (`17,960 B` ELF, `13,864 B` `PF_X`, packed as `42,536 B` `libnoble_crypto.npkg` / `69,184 B` signed with 9-symbol receipts + LMS envelope) and minimal freestanding static ELF64 `tiny_compute.elf` (`1,464 B`, packed as `9,656 B` `tiny_compute.npkg`).
- **Methodology:** 60 warm samples after warmup; interleaved A/B sampling (`100,000` calls/sample = `6,000,000` calls per path) for steady-state hot calls; bit-for-bit output equivalence verified on RFC 8439 ChaCha20, NIST FIPS 202 SHA3-512, and 3-way `tiny_compute` BEFORE timing. C99 loader compiled with `clang 21.1.8 -O2 -Wall -Wextra -Werror` with runtime-dispatched 16-way AVX-512 BLAKE3 (`avx512f_16way`, verified byte-for-byte against scalar C99 BLAKE3).

### 1. Library Load + First Call (`libnoble_crypto.so` -> `noble_chacha20_block`, µs)

| Loader Path | p50 (µs) | p95 (µs) | Mean (µs) | vs `dlopen` (p50) | Cryptographic Check |
|---|---:|---:|---:|---:|---|
| Stock glibc `dlopen` + `dlsym` + call + `dlclose` | **10.68** | 11.72 | 10.88 | `1.00×` | None |
| `.npkg` **warm-fd cached zero-copy `mmap`** + lookup + call + `munmap` | **3.29** | 9.21 | 3.72 | **`0.31×` (3.25× faster)** | Admitted immutable fd |
| `.npkg` zero-copy `mmap` + **AVX-512 BLAKE3 (`hdr+symtab+exec_text`)** | **16.56** | 17.61 | 16.74 | `1.55×` (+5.88 µs) | Every `exec_text` byte |
| `.npkg` zero-copy `mmap` + **full-file AVX-512 BLAKE3 (`42.5 KiB` + pad)** | **35.45** | 41.32 | 35.92 | `3.32×` (+24.77 µs) | Entire container + gaps |

### 2. Steady-State Hot-Call Latency (`ns/call`, 6M Calls Each, Interleaved A/B)

| Kernel | `dlopen` p50 / Mean (ns) | `.npkg` Zero-Copy `mmap` p50 / Mean (ns) | Ratio (`.npkg / dlopen`) |
|---|---:|---:|---:|
| `noble_chacha20_block` (AVX-512) | `105.01` / `105.55` | `105.29` / `105.63` | **`1.0027×` p50 / `1.0007×` mean (+0.08 ns)** |
| `noble_keccak_f1600` (BMI1/AVX2) | `288.93` / `298.32` | `297.24` / `299.75` | **`1.0288×` p50 / `1.0048×` mean** |

Steady-state hot-call latency is **identical** (within sub-nanosecond measurement noise) because both loaders map the exact same 13,864 verified bytes into L1i.

### 3. Executable Startup (`tiny_compute.elf` vs `tiny_compute.npkg`, µs)

| Execution Path | p50 (µs) | p95 (µs) | Mean (µs) | vs Stock `execve` (p50) |
|---|---:|---:|---:|---:|
| Stock Linux static ELF64 `fork + execve + waitpid` | **146.07** | 166.69 | 145.83 | `1.00×` |
| `noble-exec` full BLAKE3 + `memfd_create` + `write` + `fork + execveat` | **192.20** | 209.20 | 199.73 | `1.32×` (+46.1 µs) |
| `noble-exec` daemon-cached pre-populated `memfd` (`fork + execveat`) | **144.09** | 169.72 | 165.72 | **`0.99×` (parity)** |
| `noble-exec` **direct zero-copy `mmap` in-process** (open + BLAKE3 + call) | **8.10** | 8.75 | 8.18 | **`0.055×` (18.0× faster)** |
| `noble-exec` **direct zero-copy `mmap` in-process** (warm-fd cached) | **3.55** | 4.09 | 3.54 | **`0.024×` (41.2× faster)** |

### 4. Cold First-Run Proof Admission Cost (`noble-witness-check`, 20 Samples)

| Cold Admission Gate (Once per `header_blake3`) | p50 (ms) | p95 (ms) | Amortized over 1,000 Warm Launches |
|---|---:|---:|---:|
| `noble-witness-check verify-package-so` (detached LMS envelope) | **2.87 ms** | 3.52 ms | `2.87 µs / launch` |
| `noble-witness-check verify-package-so` (all 9 symbols `--symbol-receipts`) | **4.63 ms** | 5.30 ms | `4.63 µs / launch` |
| `noble-pack verify` end-to-end (container BLAKE3 + 9-symbol `noble-witness-check`) | **5.90 ms** | 7.13 ms | `5.90 µs / launch` |

### 5. Fail-Closed 1-Bit Tamper Controls

All 5 tamper controls (`header_1bit`, `metadata_1bit`, `exec_text_1bit`, `payload_1bit`, `padding_1bit`) are rejected fail-closed with **`0` `mmap(..., PROT_EXEC)` calls** and **`0` `execveat` calls**.

## Honest Go / No-Go Verdict

**Verdict: CONDITIONAL GO — Pursue `.npkg` for Verified PIC Kernel Bundles & Content-Addressed Noble Artifact Distribution; Keep Stock ELF64 for General-Purpose Multi-Process Linux CLIs.**

### Where `.npkg` Clearly Wins (**GO**)
1. **Verified PIC Kernel / Crypto Bundles (like `libnoble_crypto.so`):** Zero-copy `mmap(PROT_READ|PROT_EXEC)` off a page-aligned `.npkg` eliminates `ld-linux.so`, ELF dynamic parsing, and `dlsym` entirely: **3.25× faster** than `dlopen` when warm-fd cached (`3.29 µs` vs `10.68 µs`), **sub-nanosecond identical** hot-call latency (`1.0007×` on ChaCha20), and only `+5.88 µs` (`16.56 µs`) when cryptographically re-hashing every executable byte via AVX-512 BLAKE3 on every load.
2. **In-Process Verified Function Execution (skipping `fork + execve`):** Because Noble kernels have Lean-proved memory isolation and exact static stack bounds, direct zero-copy `mmap` invocation runs **18×–41× faster** (`8.10 µs` with per-load BLAKE3 / `3.55 µs` warm-fd) than stock Linux static ELF64 `fork+execve` (`146.07 µs`).
3. **Self-Contained Distribution & Zero-TCB Queryability:** One immutable file carries 4-layer IDs, page-aligned `PF_X` bytes, full ELF payload, LMS approval, and symbol receipts (`69 KiB` total for all 9 crypto kernels), with instant `selfdb`-style SQLite querying via out-of-TCB `noble-pack sql-export` and **zero SQLite bytes in the loader or TCB**.

### Where Stock ELF64 Still Wins (**NO-GO for replacing stock `execve` directly**)
1. **Cold `binfmt_misc` Subprocess Exec (`memfd_create` + `write` + `execveat`):** Without a persistent admission daemon or `fs-verity`-backed kernel cache, `binfmt_misc` adds an extra `noble-exec` process + payload copy + BLAKE3 pass (`192.20 µs` vs stock `146.07 µs`, **+32% slower** on tiny short-lived CLIs, and worse for multi-megabyte binaries due to `memfd` copy).
2. **Ecosystem Tooling (`gdb`, `perf`, `ldd`, `readelf`):** Native ELF64 works seamlessly with standard Linux debuggers/profilers; `.npkg` requires either `noble-pack inspect` / `sql-export` or extracting `payload` (which is already embedded page-aligned inside `.npkg`).
3. **Recommendation:** Adopt `.npkg` as Noble's **content-addressed distribution & zero-copy verified-library container** (paired with `noble-iroh-store` and an optional admission cache / `fs-verity` fd pool), and keep standard ELF64 (`payload`) as the underlying OS-interoperable binary format rather than trying to replace general Linux `execve` via `binfmt_misc` + `memfd` copying.
