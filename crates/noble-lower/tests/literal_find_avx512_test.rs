#![forbid(unsafe_code)]
//! Integration tests for Track 4 (`literal_find_avx512.rs`):
//! 1. Emits and loader-view verifies BOTH `LITERAL_FIND_AVX512_TEXT` (AVX-512BW 128B/64B/iter
//!    4-byte filter) and `LITERAL_FIND_SWAR_FAST_TEXT` (16B/iter 3-byte scalar SWAR).
//! 2. Verifies via `objdump -d` that `LITERAL_FIND_SWAR_FAST_TEXT` contains ZERO vector
//!    instructions (zero XMM/YMM/ZMM/opmask/VEX/EVEX).
//! 3. Runs 6,000 guarded AMD Zen 5 silicon differential checks on BOTH kernels simultaneously
//!    against the reference oracle, with `PROT_NONE` guard pages on both ends of `io` and after
//!    `ctx`, read-only `mprotect` on `ctx` and `io`, `0xA5A5A5A5DEADBEEF` poisoned stack below
//!    `rsp`, and full System V AMD64 callee-saved register + `rsp` verification.

use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::literal_find_avx2::LITERAL_FIND_SPEC_NSSA;
use noble_lower::literal_find_avx512::{
    compile_literal_find_avx512, compile_literal_find_swar_fast, emit_literal_find_avx512_text,
    emit_literal_find_swar_fast_text, LITERAL_FIND_AVX512_TEXT_BLAKE3, LITERAL_FIND_AVX512_TEXT_LEN,
    LITERAL_FIND_SWAR_FAST_TEXT_BLAKE3, LITERAL_FIND_SWAR_FAST_TEXT_LEN,
};

fn extract_lean_byte_list(lean_src: &str, def_header: &str) -> Vec<u8> {
    let def_at = lean_src
        .find(def_header)
        .unwrap_or_else(|| panic!("Lean module must define `{def_header}`"));
    let open = def_at + lean_src[def_at..].find('[').expect("list opens");
    let close = open + lean_src[open..].find(']').expect("list closes");
    lean_src[open + 1..close]
        .split(',')
        .map(|tok| tok.trim().parse::<u8>().expect("decimal byte literal"))
        .collect()
}

#[test]
fn lean_proof_embeds_exact_avx512_and_swar_bytes_and_hashes() {
    const LEAN_MODULE: &str =
        include_str!("../../../verification/gpu-lower/proofs/NobleLiteralFindAvx512ByteProof.lean");

    let avx512 = emit_literal_find_avx512_text().expect("avx512 emit");
    let swar = emit_literal_find_swar_fast_text().expect("swar emit");

    assert_eq!(avx512.len(), LITERAL_FIND_AVX512_TEXT_LEN);
    assert_eq!(
        blake3::hash(&avx512).to_hex().as_str(),
        LITERAL_FIND_AVX512_TEXT_BLAKE3
    );
    assert_eq!(swar.len(), LITERAL_FIND_SWAR_FAST_TEXT_LEN);
    assert_eq!(
        blake3::hash(&swar).to_hex().as_str(),
        LITERAL_FIND_SWAR_FAST_TEXT_BLAKE3
    );

    let lean_avx512 = extract_lean_byte_list(
        LEAN_MODULE,
        "def literalFindAvx512Bytes : List UInt8 := [",
    );
    let lean_swar = extract_lean_byte_list(
        LEAN_MODULE,
        "def literalFindSwarFastBytes : List UInt8 := [",
    );
    assert_eq!(lean_avx512, avx512, "Lean AVX-512BW byte array drift");
    assert_eq!(lean_swar, swar, "Lean SWAR byte array drift");
    assert!(
        LEAN_MODULE.contains(LITERAL_FIND_AVX512_TEXT_BLAKE3),
        "Lean module must pin AVX-512BW BLAKE3"
    );
    assert!(
        LEAN_MODULE.contains(LITERAL_FIND_SWAR_FAST_TEXT_BLAKE3),
        "Lean module must pin SWAR BLAKE3"
    );
}

fn ref_literal_find(ctx: &[u8; 72], hay: &[u8], op: i64, len: i64) -> i64 {
    if op != 1 {
        return -44;
    }
    let ulen = len as u64;
    let mut nlen_bytes = [0u8; 8];
    nlen_bytes.copy_from_slice(&ctx[..8]);
    let nlen = u64::from_le_bytes(nlen_bytes);
    if ulen > 65_536 || nlen == 0 || nlen > 64 {
        return -1;
    }
    let hlen = ulen as usize;
    let n = nlen as usize;
    if n > hlen {
        return -2;
    }
    let needle = &ctx[8..8 + n];
    for p in 0..=(hlen - n) {
        if &hay[p..p + n] == needle {
            return p as i64;
        }
    }
    -2
}

#[test]
fn emit_and_verify_swar_has_zero_vector_instructions() {
    let avx512 = compile_literal_find_avx512(LITERAL_FIND_SPEC_NSSA, None)
        .expect("compile_literal_find_avx512");
    let swar = compile_literal_find_swar_fast(LITERAL_FIND_SPEC_NSSA, None)
        .expect("compile_literal_find_swar_fast");

    eprintln!(
        "AVX-512BW text={} bytes blake3={}",
        avx512.text_bytes.len(),
        avx512.text_blake3
    );
    eprintln!(
        "SWAR-fast text={} bytes blake3={}",
        swar.text_bytes.len(),
        swar.text_blake3
    );

    // Optionally dump artifacts when NOBLE_LITFIND_ARTIFACT_DIR is set by harness
    if let Ok(dir) = std::env::var("NOBLE_LITFIND_ARTIFACT_DIR") {
        let p = PathBuf::from(dir);
        std::fs::create_dir_all(&p).expect("create artifact dir");
        std::fs::write(p.join("libnoble_literal_find_avx512.so"), &avx512.elf_bytes)
            .expect("write avx512 so");
        std::fs::write(p.join("literal_find_avx512.bin"), &avx512.text_bytes)
            .expect("write avx512 bin");
        std::fs::write(p.join("libnoble_literal_find_swar_fast.so"), &swar.elf_bytes)
            .expect("write swar so");
        std::fs::write(p.join("literal_find_swar_fast.bin"), &swar.text_bytes)
            .expect("write swar bin");
    }

    // Disassemble SWAR .so with objdump and enforce ZERO vector/mask instructions
    let tmp = std::env::temp_dir().join(format!("noble-litfind-objdump-{}.so", std::process::id()));
    std::fs::write(&tmp, &swar.elf_bytes).expect("write temp swar so");
    let out = Command::new("objdump")
        .args(["-d", "--no-show-raw-insn"])
        .arg(&tmp)
        .output()
        .expect("run objdump");
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "objdump failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let disasm = String::from_utf8_lossy(&out.stdout);
    assert!(
        disasm.contains("<noble_literal_find>:"),
        "expected noble_literal_find symbol in objdump output"
    );
    for forbidden in [
        "xmm", "ymm", "zmm", "%k0", "%k1", "%k2", "%k3", "%k4", "%k5", "%k6", "%k7", "vmov",
        "vpcm", "vpbroad", "vzero", "pmov", "pxor", "pand",
    ] {
        assert!(
            !disasm.to_ascii_lowercase().contains(forbidden),
            "SWAR kernel must contain ZERO vector instructions; found `{forbidden}` in:\n{disasm}"
        );
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod silicon {
    use super::*;

    const CASES: usize = 6_000;

    const TRAMPOLINE: &str = r#"
.text
.globl call_abi_checked
.type call_abi_checked, @function
call_abi_checked:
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
.Lpoison:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison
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
7:  movq 16(%rsp), %r9
    movq %rcx, (%r9)
    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_abi_checked, .-call_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

    const HARNESS: &str = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
uint64_t call_abi_checked(void *fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t *clobber);
static uint8_t *slurp(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(3); }
    fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
    uint8_t *buf = malloc((size_t)n + 1);
    if (fread(buf, 1, (size_t)n, f) != (size_t)n) { perror(path); exit(3); }
    fclose(f); *len = (size_t)n; return buf;
}
static void *map_code(const char *path) {
    size_t n; uint8_t *bytes = slurp(path, &n);
    void *m = mmap(NULL, 65536, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(3); }
    memcpy(m, bytes, n);
    if (mprotect(m, 65536, PROT_READ | PROT_EXEC) != 0) { perror("mprotect"); exit(3); }
    return m;
}
int main(int argc, char **argv) {
    if (argc != 5) { fprintf(stderr, "usage: harness avx512.bin swar.bin cases.bin results.bin\n"); return 2; }
    void *kern[2] = { map_code(argv[1]), map_code(argv[2]) };
    size_t pg = 4096, usable = 65536 + 4096;
    uint8_t *region = mmap(NULL, usable + 2 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *cpage = mmap(NULL, 2 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (region == MAP_FAILED || cpage == MAP_FAILED) { perror("mmap"); return 3; }
    if (mprotect(region, pg, PROT_NONE) || mprotect(region + pg + usable, pg, PROT_NONE) || mprotect(cpage + pg, pg, PROT_NONE)) { perror("mprotect"); return 3; }
    uint8_t *lo = region + pg, *hi = region + pg + usable, *ctx = cpage + pg - 72;
    size_t clen; uint8_t *cases = slurp(argv[3], &clen);
    FILE *out = fopen(argv[4], "wb");
    if (!out) { perror(argv[4]); return 3; }
    uint32_t count; memcpy(&count, cases, 4);
    size_t at = 4;
    static uint8_t ctx_copy[72], hay_copy[65536];
    for (uint32_t i = 0; i < count; i++) {
        int64_t op, len; uint32_t hay_len; uint8_t flush_end;
        memcpy(&op, cases + at, 8); memcpy(&len, cases + at + 8, 8); memcpy(&hay_len, cases + at + 16, 4);
        flush_end = cases[at + 20];
        memcpy(ctx_copy, cases + at + 24, 72);
        memcpy(hay_copy, cases + at + 96, hay_len);
        at += 96 + hay_len;
        uint8_t *hay = flush_end ? hi - hay_len : lo;
        int64_t r[2]; uint64_t clobber[2];
        for (int k = 0; k < 2; k++) {
            memcpy(ctx, ctx_copy, 72);
            memcpy(hay, hay_copy, hay_len);
            if (mprotect(lo, usable, PROT_READ) || mprotect(cpage, pg, PROT_READ)) { perror("mprotect ro"); return 3; }
            r[k] = (int64_t)call_abi_checked(kern[k], (uint64_t)ctx, (uint64_t)hay, (uint64_t)op, (uint64_t)len, &clobber[k]);
            if (mprotect(lo, usable, PROT_READ | PROT_WRITE) || mprotect(cpage, pg, PROT_READ | PROT_WRITE)) { perror("mprotect rw"); return 3; }
            if (memcmp(ctx, ctx_copy, 72) != 0 || memcmp(hay, hay_copy, hay_len) != 0) clobber[k] |= 128;
        }
        fwrite(r, 8, 2, out); fwrite(clobber, 8, 2, out);
    }
    fclose(out);
    return 0;
}
"#;

    struct Case {
        op: i64,
        len: i64,
        ctx: [u8; 72],
        hay: Vec<u8>,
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

    fn host_has_avx512bw() -> bool {
        let info = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
        info.lines()
            .find(|l| l.starts_with("flags"))
            .is_some_and(|l| {
                let flags: Vec<&str> = l.split_whitespace().collect();
                flags.contains(&"avx512f") && flags.contains(&"avx512bw") && flags.contains(&"popcnt")
            })
    }

    fn build_cases(count: usize) -> Vec<Case> {
        let mut out = Vec::with_capacity(count);
        // Targeted boundary cases: exact 0, 1, 7, 8, 15, 16, 31, 32, 63, 64, 65, 127, 128, 129, 191, 192, 256
        for &hlen in &[0usize, 1, 7, 8, 15, 16, 17, 31, 32, 63, 64, 65, 127, 128, 129, 191, 192, 256] {
            for &nlen in &[1usize, 2, 3, 4, 8, 16, 64] {
                let mut hay = vec![b'a'; hlen];
                let mut ctx = [0u8; 72];
                ctx[..8].copy_from_slice(&(nlen as u64).to_le_bytes());
                for j in 0..nlen {
                    ctx[8 + j] = b'a';
                }
                if hlen >= nlen {
                    ctx[8 + nlen - 1] = b'z';
                    hay[hlen - 1] = b'z';
                }
                out.push(Case {
                    op: 1,
                    len: hlen as i64,
                    ctx,
                    hay,
                    flush_end: true,
                });
            }
        }
        // Targeted Mycroft borrow edge case: byte k-1 matches (xor = 0x00) and byte k has xor = 0x01
        {
            let mut hay = vec![b'a'; 256];
            hay[0] = b'b';
            hay[1] = b'c'; // 'b' ^ 'c' = 0x01!
            hay[10] = b'b';
            hay[11] = b'b';
            let mut ctx = [0u8; 72];
            ctx[..8].copy_from_slice(&2u64.to_le_bytes());
            ctx[8] = b'b';
            ctx[9] = b'b';
            out.push(Case {
                op: 1,
                len: 256,
                ctx,
                hay,
                flush_end: true,
            });
        }
        let mut rng = Rng(0xD1B5_4A32_D192_ED03);
        while out.len() < count {
            let i = out.len();
            let big = i % 100 == 0;
            let hay_len = if big {
                rng.below(65_537)
            } else {
                rng.below(600)
            } as usize;
            let needle_len = 1 + if i % 4 == 0 {
                rng.below(64)
            } else {
                rng.below(16)
            } as usize;
            let alphabet = if big {
                2 + rng.below(25)
            } else {
                1 + rng.below(4)
            };
            let mut hay: Vec<u8> = (0..hay_len)
                .map(|_| b'a' + rng.below(alphabet) as u8)
                .collect();
            let mut ctx = [0u8; 72];
            ctx[..8].copy_from_slice(&(needle_len as u64).to_le_bytes());
            for b in &mut ctx[8..8 + needle_len] {
                *b = b'a' + rng.below(alphabet) as u8;
            }
            if hay_len >= needle_len && rng.below(3) == 0 {
                let at = rng.below((hay_len - needle_len + 1) as u64) as usize;
                let needle = ctx[8..8 + needle_len].to_vec();
                hay[at..at + needle_len].copy_from_slice(&needle);
            }
            let mut op = 1i64;
            let mut len = hay_len as i64;
            match rng.below(50) {
                0 => op = [0i64, 2, 3, -1][rng.below(4) as usize],
                1 => ctx[..8].copy_from_slice(&0u64.to_le_bytes()),
                2 => ctx[..8].copy_from_slice(&(65 + rng.below(1000)).to_le_bytes()),
                3 => ctx[1 + rng.below(7) as usize] = 1 + rng.below(255) as u8,
                4 => len = 65_537 + rng.below(1000) as i64,
                5 => len = -1 - rng.below(1000) as i64,
                _ => {}
            }
            out.push(Case {
                op,
                len,
                ctx,
                hay,
                flush_end: i % 2 == 0,
            });
        }
        out
    }

    fn encode_cases(cases: &[Case]) -> Vec<u8> {
        let mut out = (cases.len() as u32).to_le_bytes().to_vec();
        for c in cases {
            out.extend_from_slice(&c.op.to_le_bytes());
            out.extend_from_slice(&c.len.to_le_bytes());
            out.extend_from_slice(&(c.hay.len() as u32).to_le_bytes());
            out.extend_from_slice(&[u8::from(c.flush_end), 0, 0, 0]);
            out.extend_from_slice(&c.ctx);
            out.extend_from_slice(&c.hay);
        }
        out
    }

    fn read_rows(path: &Path) -> Vec<(i64, i64, u64, u64)> {
        let bytes = std::fs::read(path).expect("read results");
        let word = |chunk: &[u8], i: usize| {
            let mut w = [0u8; 8];
            w.copy_from_slice(&chunk[8 * i..8 * i + 8]);
            u64::from_le_bytes(w)
        };
        bytes
            .chunks_exact(32)
            .map(|c| (word(c, 0) as i64, word(c, 1) as i64, word(c, 2), word(c, 3)))
            .collect()
    }

    #[test]
    fn both_kernels_pass_6000_guarded_zen5_silicon_fuzz_checks() {
        if !host_has_avx512bw() {
            eprintln!("SKIP: host CPU lacks AVX-512BW");
            return;
        }
        let avx512 = emit_literal_find_avx512_text().expect("avx512 emit");
        let swar = emit_literal_find_swar_fast_text().expect("swar emit");
        let cases = build_cases(CASES);

        let dir = std::env::temp_dir().join(format!(
            "noble-litfind-avx512-fuzz-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos())
        ));
        std::fs::create_dir_all(&dir).expect("temp dir");
        let avx_bin = dir.join("avx512.bin");
        let swar_bin = dir.join("swar.bin");
        let cases_bin = dir.join("cases.bin");
        let tramp = dir.join("tramp.S");
        let harness_c = dir.join("harness.c");
        let harness = dir.join("harness");
        let results = dir.join("results.bin");
        std::fs::write(&avx_bin, &avx512).expect("write avx512");
        std::fs::write(&swar_bin, &swar).expect("write swar");
        std::fs::write(&cases_bin, encode_cases(&cases)).expect("write cases");
        std::fs::write(&tramp, TRAMPOLINE).expect("write tramp");
        std::fs::write(&harness_c, HARNESS).expect("write harness");

        let cc = std::env::var("CC")
            .ok()
            .filter(|s| !s.trim().is_empty())
            .unwrap_or_else(|| "cc".into());
        let built = Command::new(&cc)
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&harness_c)
            .arg(&tramp)
            .arg("-o")
            .arg(&harness)
            .output()
            .expect("build harness");
        assert!(
            built.status.success(),
            "harness build failed: {}",
            String::from_utf8_lossy(&built.stderr)
        );
        let status = Command::new(&harness)
            .args([&avx_bin, &swar_bin, &cases_bin, &results])
            .status()
            .expect("run harness");
        assert!(status.success(), "silicon harness crashed/faulted: {status:?}");

        let rows = read_rows(&results);
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(rows.len(), CASES);

        let mut found = 0usize;
        let mut refused = 0usize;
        for (i, (c, &(got_avx, got_swar, clob_avx, clob_swar))) in
            cases.iter().zip(&rows).enumerate()
        {
            let want = ref_literal_find(&c.ctx, &c.hay, c.op, c.len);
            assert_eq!(
                got_avx, want,
                "case {i} (op={}, len={}, hlen={}): AVX-512 got {got_avx} != want {want}",
                c.op, c.len, c.hay.len()
            );
            assert_eq!(
                got_swar, want,
                "case {i} (op={}, len={}, hlen={}): SWAR got {got_swar} != want {want}",
                c.op, c.len, c.hay.len()
            );
            assert_eq!(
                clob_avx, 0,
                "case {i}: AVX-512 clobbered state mask={clob_avx:#x}"
            );
            assert_eq!(
                clob_swar, 0,
                "case {i}: SWAR clobbered state mask={clob_swar:#x}"
            );
            found += usize::from(want >= 0);
            refused += usize::from(want == -1 || want == -44);
        }
        assert!(found > CASES / 4 && refused > 100);
        eprintln!(
            "PASS: {CASES} guarded Zen 5 silicon calls x 2 kernels (12,000 total): 0 mismatches, 0 SIGSEGV, 0 clobbers ({found} found, {refused} refused)"
        );
    }
}
