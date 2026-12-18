#![forbid(unsafe_code)]
//! Integration & live Zen 5 `PROT_NONE` + poisoned-stack silicon fuzzing tests for
//! `noble_lower::adler32_avx512` (`noble_adler32` AVX-512 VNNI/BW emitter).

use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::adler32_avx512::{
    adler32_avx512_text_blake3, adler32_reference_checked, emit_adler32_avx512_text,
    package_adler32_avx512_so, ADLER32_AVX512_TEXT_BLAKE3, ADLER32_AVX512_TEXT_LEN,
    ADLER32_MAX_LEN,
};
use noble_pcc::pcc_elf::extract_elf_dynamic_symbol_text_loader_view_only;

const FUZZ_CASES: usize = 6_000;

/// Assembly trampoline that:
/// 1. Saves callee-saved GPRs and aligns the stack.
/// 2. Poisons 4096 bytes below `%rsp` with `0xA5A5A5A5DEADBEEF`.
/// 3. Loads distinct sentinels into `rbx, rbp, r12, r13, r14, r15`.
/// 4. Invokes `fn(ctx, io, init, len)` under the System V AMD64 ABI.
/// 5. Checks every callee-saved GPR, `%rsp`, AND all 512 poisoned stack qwords.
const TRAMPOLINE_ASM: &str = r#"
.text
.globl call_adler_abi_checked
.type call_adler_abi_checked, @function
call_adler_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)
    movq %r9, 16(%rsp)
    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8, %rcx

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_fill:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_fill

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r10
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je 1f
    orq $1, %rcx
1:  movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je 2f
    orq $2, %rcx
2:  movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je 3f
    orq $4, %rcx
3:  movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je 4f
    orq $8, %rcx
4:  movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je 5f
    orq $16, %rcx
5:  movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je 6f
    orq $32, %rcx
6:  cmpq 8(%rsp), %rsp
    je 7f
    orq $64, %rcx
7:
    /* Verify the 4096-byte poisoned red/stack zone below the return slot (skip top 8 bytes for call retaddr). */
    movabsq $0xA5A5A5A5DEADBEEF, %rdx
    leaq -4096(%rsp), %r11
    movq $511, %rbx
.Lpoison_check:
    cmpq %rdx, (%r11)
    je 8f
    orq $256, %rcx
8:
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_check

    movq 16(%rsp), %r9
    movq %rcx, (%r9)
    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_adler_abi_checked, .-call_adler_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

/// C11 guarded silicon harness that loads an ELF64 `.so` via `dlopen` (or raw `.bin` via `mmap`),
/// places `PROT_NONE` guard pages on both sides of `io` and `ctx`, marks `io` `PROT_READ` during
/// every call, and writes `(int64_t ret, uint64_t clobber_mask)` per case.
const HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

int64_t call_adler_abi_checked(
    void *fn,
    uint64_t ctx,
    uint64_t io,
    uint64_t init,
    uint64_t len,
    uint64_t *clobber
);

static uint8_t *slurp(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(3); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *buf = malloc((size_t)n + 1);
    if (!buf) { perror("malloc"); exit(3); }
    if (n > 0 && fread(buf, 1, (size_t)n, f) != (size_t)n) { perror(path); exit(3); }
    fclose(f);
    *len = (size_t)n;
    return buf;
}

static void *load_kernel(const char *mode, const char *path) {
    if (strcmp(mode, "so") == 0) {
        void *h = dlopen(path, RTLD_NOW | RTLD_LOCAL);
        if (!h) { fprintf(stderr, "dlopen(%s): %s\n", path, dlerror()); exit(3); }
        void *fn = dlsym(h, "noble_adler32");
        if (!fn) { fprintf(stderr, "dlsym: %s\n", dlerror()); exit(3); }
        return fn;
    }
    size_t n = 0;
    uint8_t *bytes = slurp(path, &n);
    void *m = mmap(NULL, 65536, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(3); }
    memcpy(m, bytes, n);
    free(bytes);
    if (mprotect(m, 65536, PROT_READ | PROT_EXEC) != 0) { perror("mprotect"); exit(3); }
    return m;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: harness <so|bin> <kernel> <cases.bin> <results.bin>\n");
        return 2;
    }
    void *fn = load_kernel(argv[1], argv[2]);

    const size_t pg = 4096;
    const size_t usable = 1048576 + 4096;
    uint8_t *region = mmap(NULL, usable + 2 * pg, PROT_READ | PROT_WRITE,
                           MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *ctx_page = mmap(NULL, pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (region == MAP_FAILED || ctx_page == MAP_FAILED) { perror("mmap"); return 3; }
    if (mprotect(region, pg, PROT_NONE) || mprotect(region + pg + usable, pg, PROT_NONE)) {
        perror("mprotect guard");
        return 3;
    }
    uint8_t *lo = region + pg;
    uint8_t *hi = region + pg + usable;

    size_t clen = 0;
    uint8_t *cases = slurp(argv[3], &clen);
    FILE *out = fopen(argv[4], "wb");
    if (!out) { perror(argv[4]); return 3; }

    uint32_t count = 0;
    memcpy(&count, cases, 4);
    size_t at = 4;

    for (uint32_t i = 0; i < count; i++) {
        int64_t init = 0, len = 0;
        uint32_t data_len = 0;
        uint8_t flush_end = 0;
        memcpy(&init, cases + at, 8);
        memcpy(&len, cases + at + 8, 8);
        memcpy(&data_len, cases + at + 16, 4);
        flush_end = cases[at + 20];
        const uint8_t *src = cases + at + 24;
        at += 24 + (size_t)data_len;

        uint8_t *io = flush_end ? (hi - data_len) : lo;
        if (data_len > 0) {
            memcpy(io, src, data_len);
        }
        /* Mark entire io region strictly PROT_READ so any write triggers SIGSEGV.
           ctx_page is PROT_NONE so even a 1-byte read of ctx triggers SIGSEGV. */
        if (mprotect(lo, usable, PROT_READ) != 0) { perror("mprotect ro"); return 3; }
        uint64_t clobber = 0;
        int64_t res = call_adler_abi_checked(
            fn, (uint64_t)ctx_page, (uint64_t)io, (uint64_t)init, (uint64_t)len, &clobber
        );
        if (mprotect(lo, usable, PROT_READ | PROT_WRITE) != 0) { perror("mprotect rw"); return 3; }
        if (data_len > 0 && memcmp(io, src, data_len) != 0) {
            clobber |= 128;
        }
        fwrite(&res, 8, 1, out);
        fwrite(&clobber, 8, 1, out);
    }

    fclose(out);
    free(cases);
    return 0;
}
"#;

struct FuzzCase {
    init: i64,
    len: i64,
    data: Vec<u8>,
    flush_end: bool,
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn splitmix64_fill(len: usize, seed: u64) -> Vec<u8> {
    let mut out = vec![0u8; len];
    let mut st = seed;
    let mut i = 0;
    while i < len {
        st = st.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = st;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        let w = z ^ (z >> 31);
        for b in 0..8 {
            if i + b < len {
                out[i + b] = (w >> (8 * b)) as u8;
            }
        }
        i += 8;
    }
    out
}

fn host_has_avx512_vnni() -> bool {
    let info = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    info.lines()
        .find(|l| l.starts_with("flags"))
        .is_some_and(|l| {
            let flags: Vec<&str> = l.split_whitespace().collect();
            flags.contains(&"avx512f")
                && flags.contains(&"avx512bw")
                && flags.contains(&"avx512_vnni")
        })
}

fn encode_cases(cases: &[FuzzCase]) -> Vec<u8> {
    let mut out = (cases.len() as u32).to_le_bytes().to_vec();
    for c in cases {
        out.extend_from_slice(&c.init.to_le_bytes());
        out.extend_from_slice(&c.len.to_le_bytes());
        out.extend_from_slice(&(c.data.len() as u32).to_le_bytes());
        out.extend_from_slice(&[u8::from(c.flush_end), 0, 0, 0]);
        out.extend_from_slice(&c.data);
    }
    out
}

fn read_results(path: &Path) -> Vec<(i64, u64)> {
    let bytes = std::fs::read(path).expect("read results");
    bytes
        .chunks_exact(16)
        .map(|chunk| {
            let mut a = [0u8; 8];
            let mut b = [0u8; 8];
            a.copy_from_slice(&chunk[0..8]);
            b.copy_from_slice(&chunk[8..16]);
            (i64::from_le_bytes(a), u64::from_le_bytes(b))
        })
        .collect()
}

fn run_harness(
    tag: &str,
    mode: &str,
    kernel_bytes: &[u8],
    cases: &[FuzzCase],
) -> Result<Vec<(i64, u64)>, std::process::ExitStatus> {
    let dir = std::env::temp_dir().join(format!(
        "noble-adler32-avx512-{tag}-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos())
    ));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let write = |name: &str, bytes: &[u8]| -> PathBuf {
        let p = dir.join(name);
        std::fs::write(&p, bytes).expect("write temp file");
        p
    };
    let kernel_name = if mode == "so" {
        "libnoble_adler32_avx512.so"
    } else {
        "kernel.bin"
    };
    let kernel_path = write(kernel_name, kernel_bytes);
    let cases_path = write("cases.bin", &encode_cases(cases));
    let tramp_path = write("trampoline.S", TRAMPOLINE_ASM.as_bytes());
    let harness_c = write("harness.c", HARNESS_C.as_bytes());
    let results_path = dir.join("results.bin");
    let harness_bin = dir.join("harness");

    let cc = std::env::var("CC")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| "cc".to_string());
    let built = Command::new(&cc)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(&harness_c)
        .arg(&tramp_path)
        .args(["-ldl", "-o"])
        .arg(&harness_bin)
        .output()
        .expect("spawn C compiler");
    assert!(
        built.status.success(),
        "harness build failed: {}",
        String::from_utf8_lossy(&built.stderr)
    );

    let status = Command::new(&harness_bin)
        .arg(mode)
        .arg(&kernel_path)
        .arg(&cases_path)
        .arg(&results_path)
        .status()
        .expect("spawn harness");
    let out = if status.success() {
        Ok(read_results(&results_path))
    } else {
        Err(status)
    };
    let _ = std::fs::remove_dir_all(&dir);
    out
}

fn parse_lean_byte_list(lean_src: &str, def_name: &str) -> Vec<u8> {
    let needle = format!("def {def_name} : List UInt8 := [");
    let start = lean_src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing `{needle}` in Lean proof file"))
        + needle.len();
    let rest = &lean_src[start..];
    let end = rest.find(']').expect("unterminated byte list in Lean proof");
    let body = &rest[..end];
    body.split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|tok| {
            if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
                u8::from_str_radix(hex, 16).expect("valid hex byte")
            } else {
                tok.parse::<u8>().expect("valid decimal byte")
            }
        })
        .collect()
}

#[test]
fn emitted_bytes_match_hash_and_lean_proof_file() {
    let text = emit_adler32_avx512_text().expect("emit adler32 avx512");
    assert_eq!(text.len(), ADLER32_AVX512_TEXT_LEN);
    assert_eq!(
        adler32_avx512_text_blake3().expect("hash"),
        ADLER32_AVX512_TEXT_BLAKE3
    );

    let elf = package_adler32_avx512_so().expect("package so");
    let extracted =
        extract_elf_dynamic_symbol_text_loader_view_only(&elf, "noble_adler32", 262_144)
            .expect("loader-view extraction");
    assert_eq!(extracted.bytes, text);

    if let Ok(out_path) = std::env::var("NOBLE_ADLER32_SO_OUT") {
        if !out_path.trim().is_empty() {
            std::fs::write(&out_path, &elf).expect("write NOBLE_ADLER32_SO_OUT");
        }
    }

    let lean_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verification/gpu-lower/proofs/NobleAdler32Avx512ByteProof.lean");
    let lean_src = std::fs::read_to_string(&lean_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", lean_path.display()));
    let lean_bytes = parse_lean_byte_list(&lean_src, "adler32Avx512Bytes");
    assert_eq!(
        lean_bytes, text,
        "NobleAdler32Avx512ByteProof.lean bytes must match emit_adler32_avx512_text() byte-for-byte"
    );
}

#[test]
fn packaged_so_matches_all_official_kats_on_silicon() {
    if !host_has_avx512_vnni() {
        eprintln!("SKIP: host CPU lacks AVX-512F/BW/VNNI");
        return;
    }
    let elf = package_adler32_avx512_so().expect("package so");
    let buf1m = splitmix64_fill(1_048_576, 0x4144_4c45_5233_3201);
    assert_eq!(
        &buf1m[..8],
        &[0x01, 0x7b, 0x38, 0xc5, 0xe6, 0xf0, 0xbe, 0xb3]
    );

    let cases = vec![
        FuzzCase {
            init: 1,
            len: 0,
            data: vec![],
            flush_end: true,
        },
        FuzzCase {
            init: 1,
            len: 9,
            data: b"Wikipedia".to_vec(),
            flush_end: true,
        },
        FuzzCase {
            init: 1,
            len: 1023,
            data: buf1m[..1023].to_vec(),
            flush_end: true,
        },
        FuzzCase {
            init: 1,
            len: 4096,
            data: buf1m[..4096].to_vec(),
            flush_end: false,
        },
        FuzzCase {
            init: 1,
            len: 65536,
            data: buf1m[..65536].to_vec(),
            flush_end: true,
        },
        FuzzCase {
            init: 1,
            len: 1_048_576,
            data: buf1m,
            flush_end: false,
        },
        // Streaming split check: "Wiki" then "pedia"
        FuzzCase {
            init: 1,
            len: 4,
            data: b"Wiki".to_vec(),
            flush_end: true,
        },
        FuzzCase {
            init: 0x03da_0195,
            len: 5,
            data: b"pedia".to_vec(),
            flush_end: true,
        },
        // Fail-closed length refusals
        FuzzCase {
            init: 1,
            len: (ADLER32_MAX_LEN + 1) as i64,
            data: vec![],
            flush_end: true,
        },
        FuzzCase {
            init: 1,
            len: -1,
            data: vec![],
            flush_end: true,
        },
    ];
    let expected: [i64; 10] = [
        0x0000_0001,
        0x11e6_0398,
        0xeafe_f384,
        0x5716_f17f,
        0x738a_d0ce,
        0x79b9_4f1d,
        0x03da_0195,
        0x11e6_0398,
        -1,
        -1,
    ];

    let rows = run_harness("kats", "so", &elf, &cases).expect("KAT harness ran cleanly");
    assert_eq!(rows.len(), expected.len());
    for (i, (&(got, clobber), &exp)) in rows.iter().zip(&expected).enumerate() {
        assert_eq!(got, exp, "KAT {i} mismatch: got={got:#x} exp={exp:#x}");
        assert_eq!(clobber, 0, "KAT {i} ABI/stack clobber mask={clobber:#x}");
    }
}

#[test]
fn guarded_silicon_fuzz_6000_calls_zero_mismatches_clobbers_sigsegv() {
    if !host_has_avx512_vnni() {
        eprintln!("SKIP: host CPU lacks AVX-512F/BW/VNNI");
        return;
    }
    let elf = package_adler32_avx512_so().expect("package so");
    let mut rng = Rng(0xAD1E_3251_2026_5552);
    let mut cases = Vec::with_capacity(FUZZ_CASES);

    // 1. Exhaustive lengths 0..=520 (both flush-start and flush-end).
    for len in 0..=520usize {
        let data: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        let init = if len % 7 == 0 {
            (rng.next() & 0xFFFF_FFFF) as i64
        } else {
            1
        };
        cases.push(FuzzCase {
            init,
            len: len as i64,
            data,
            flush_end: len % 2 == 0,
        });
    }

    // 2. NMAX & chunk-boundary max-0xFF overflow stress cases.
    for &len in &[
        5375usize, 5376, 5377, 5504, 5551, 5552, 5553, 10751, 10752, 10753, 11104, 16384,
    ] {
        cases.push(FuzzCase {
            init: 0xFFF0_FFF0u32 as i64,
            len: len as i64,
            data: vec![0xFFu8; len],
            flush_end: true,
        });
        cases.push(FuzzCase {
            init: 0xFFFF_FFFFu32 as i64,
            len: len as i64,
            data: vec![0xFFu8; len],
            flush_end: false,
        });
    }

    // 3. Fill up to FUZZ_CASES (6,000) with randomized inputs, high-bit init noise, and refusals.
    while cases.len() < FUZZ_CASES {
        let idx = cases.len();
        if idx % 50 == 0 {
            let bad_len = match (idx / 50) % 4 {
                0 => -1i64,
                1 => (ADLER32_MAX_LEN + 1) as i64,
                2 => i64::MIN,
                _ => i64::MAX,
            };
            cases.push(FuzzCase {
                init: rng.next() as i64,
                len: bad_len,
                data: vec![],
                flush_end: true,
            });
            continue;
        }
        let len = if idx % 40 == 0 {
            (5300 + rng.below(12_000)) as usize
        } else {
            rng.below(1_200) as usize
        };
        let fill_mode = rng.below(5);
        let data: Vec<u8> = match fill_mode {
            0 => vec![0xFFu8; len],
            1 => vec![0x00u8; len],
            _ => (0..len).map(|_| rng.next() as u8).collect(),
        };
        let init = if idx % 3 == 0 {
            rng.next() as i64 // includes high 32-bit garbage and >= 65521 lanes
        } else {
            1
        };
        cases.push(FuzzCase {
            init,
            len: len as i64,
            data,
            flush_end: idx % 2 == 0,
        });
    }
    assert_eq!(cases.len(), FUZZ_CASES);

    let rows = run_harness("fuzz6000", "so", &elf, &cases).expect("6000-case fuzz harness ran");
    assert_eq!(rows.len(), FUZZ_CASES);
    let mut refused = 0usize;
    for (i, (c, &(got, clobber))) in cases.iter().zip(&rows).enumerate() {
        let want = adler32_reference_checked(c.init, c.len, &c.data);
        assert_eq!(
            got, want,
            "fuzz case {i} (len={}, init={:#x}): got={got:#x} want={want:#x}",
            c.len, c.init
        );
        assert_eq!(
            clobber, 0,
            "fuzz case {i}: ABI/stack/RO clobber mask={clobber:#x}"
        );
        if want == -1 {
            refused += 1;
        }
    }
    assert!(refused >= 100, "expected >= 100 refusal cases, got {refused}");
    eprintln!(
        "{FUZZ_CASES} guarded Zen 5 calls (PROT_NONE + 0xA5A5A5A5DEADBEEF stack poison): 0 mismatches, 0 SIGSEGV, 0 clobbers ({refused} refusals)"
    );
}

#[test]
fn negative_control_tampered_refusal_detected() {
    if !host_has_avx512_vnni() {
        eprintln!("SKIP: host CPU lacks AVX-512F/BW/VNNI");
        return;
    }
    let mut mutant = emit_adler32_avx512_text().expect("emit");
    // Final refusal instruction is `mov rax, -1; ret` = `48 C7 C0 FF FF FF FF C3`.
    let n = mutant.len();
    assert_eq!(&mutant[n - 8..n], &[0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF, 0xC3]);
    mutant[n - 5] = 0xFE; // returns -2 instead of -1

    let cases = vec![FuzzCase {
        init: 1,
        len: -1,
        data: vec![],
        flush_end: true,
    }];
    let rows = run_harness("neg-tamper", "bin", &mutant, &cases).expect("mutant ran");
    assert_eq!(rows[0].0, -2);
    assert_ne!(rows[0].0, adler32_reference_checked(1, -1, &[]));
}

#[test]
fn negative_control_read_past_len_triggers_sigsegv() {
    if !host_has_avx512_vnni() {
        eprintln!("SKIP: host CPU lacks AVX-512F/BW/VNNI");
        return;
    }
    let mut mutant = emit_adler32_avx512_text().expect("emit");
    // Tamper the 256-byte chunk guard `cmp rcx, 256` (`48 81 F9 00 01 00 00`) -> `cmp rcx, 64`
    // so a 64-byte flush-end buffer enters `.Lloop256` and reads [rsi + 64] from the PROT_NONE guard page.
    let pos = mutant
        .windows(7)
        .position(|w| w == [0x48, 0x81, 0xF9, 0x00, 0x01, 0x00, 0x00])
        .expect("cmp rcx, 256 must exist");
    mutant[pos + 3] = 0x40;
    mutant[pos + 4] = 0x00;

    let cases = vec![FuzzCase {
        init: 1,
        len: 64,
        data: vec![0x42u8; 64],
        flush_end: true,
    }];
    let status = run_harness("neg-oob", "bin", &mutant, &cases)
        .expect_err("OOB 256-byte vector load must SIGSEGV on PROT_NONE guard page");
    assert_eq!(
        status.signal(),
        Some(11),
        "expected SIGSEGV (11), got {status:?}"
    );
}
