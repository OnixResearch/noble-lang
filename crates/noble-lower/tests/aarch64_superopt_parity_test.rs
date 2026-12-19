#![forbid(unsafe_code)]
//! Differential Parity & Fail-Closed Security Tests for Multi-ISA Typed LAP AArch64 Superopt
//! Kernels (`adler32_a64`, `blake3_compress_a64`, `levenshtein_a64`, `literal_find_a64`).
//!
//! Runs `>= 5,000` randomized + adversarial-boundary differential parity vectors across all 4
//! flagship AArch64 kernels:
//! - Executes live static AArch64 ELF64 harnesses under `qemu-aarch64` (`QemuAarch64Emulated`)
//!   whenever `NOBLE_QEMU_AARCH64` or `qemu-aarch64` on `PATH` is available, verifying exact
//!   return values, output buffers, AND `x19..=x29` + `sp` callee-saved preservation on every
//!   vector.
//! - Cross-checks all 4 kernels against the deterministic architectural evaluator
//!   (`eval_a64_insts` / `Aarch64FormalModelSim`).
//! - Verifies fail-closed negative controls (callee-saved `x19` clobber, unbalanced `sp`,
//!   corrupted machine word, and semantic tamper parity failure) and honest provenance
//!   enforcement (refusing `Aarch64NativeSilicon` on non-`aarch64` hosts).

use std::io::{Read, Write};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_lower::aarch64_lower::{audit_aapcs64_callee_saved, Aarch64LowerError, Aarch64LoweredKernel};
use noble_lower::aarch64_superopt::{
    audit_aarch64_bytes_strict, build_aarch64_static_elf_harness, emit_superopt_aarch64_kernel,
    probe_qemu_aarch64, ref_adler32_a64, ref_blake3_compress_a64, ref_levenshtein_a64,
    ref_literal_find_a64, run_a64_kernel_formal_model, Aarch64ExecutionProvenance,
    Aarch64SuperoptKernelReceipt, SuperoptAarch64Kernel, ADLER32_A64_STACK_BYTES,
    BLAKE3_COMPRESS_A64_STACK_BYTES, LEVENSHTEIN_A64_STACK_BYTES, LITERAL_FIND_A64_STACK_BYTES,
};
use noble_lower::aarch64_typed::{decode_stream, encode, A64Inst, A64Reg};
use noble_lower::adler32_avx512::ADLER32_MAX_LEN;
use noble_lower::blake3_superopt_x86::BLAKE3_IV;
use noble_lower::levenshtein_superopt::LEVENSHTEIN_MAX_LEN;

/// Deterministic SplitMix64 PRNG (zero external RNG dependencies).
struct Rng(u64);

impl Rng {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn range(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        (self.next_u64() as usize) % bound
    }

    fn fill_bytes(&mut self, buf: &mut [u8]) {
        for b in buf.iter_mut() {
            *b = (self.next_u64() & 0xff) as u8;
        }
    }
}

struct TempElfGuard {
    path: PathBuf,
}

impl TempElfGuard {
    fn write_executable(tag: &str, elf_bytes: &[u8]) -> Self {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join("noble-a64-superopt-parity");
        std::fs::create_dir_all(&dir).expect("create temp dir for a64 harness");
        let path = dir.join(format!("{tag}_{}_{id}.elf", std::process::id()));
        std::fs::write(&path, elf_bytes).expect("write a64 static elf");
        let mut perms = std::fs::metadata(&path).expect("stat elf").permissions();
        perms.set_mode(0o700);
        std::fs::set_permissions(&path, perms).expect("chmod 700 elf");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempElfGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

struct BatchCase {
    ctx: Vec<u8>,
    io: Vec<u8>,
    arg2: u64,
    arg3: u64,
    dump_io_off: u64,
    dump_io_len: u64,
    expected_ret: i64,
    expected_dump: Vec<u8>,
}

/// Execute an entire batch of test vectors in a SINGLE live `qemu-aarch64` process,
/// asserting 0 return mismatches, 0 output-byte mismatches, and 0 callee-saved ABI violations.
fn run_batch_under_qemu_aarch64(
    qemu_bin: &Path,
    kernel: &Aarch64LoweredKernel,
    cases: &[BatchCase],
) {
    let elf = build_aarch64_static_elf_harness(kernel).expect("build static aarch64 elf harness");
    let guard = TempElfGuard::write_executable(&kernel.kernel_name, &elf);

    let mut child = Command::new(qemu_bin)
        .arg(guard.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn qemu-aarch64");

    let mut stdin = child.stdin.take().expect("child stdin");
    let mut stdout = child.stdout.take().expect("child stdout");

    // Serialize entire request stream in a background writer thread so pipes never deadlock.
    let mut req_buf = Vec::new();
    for c in cases {
        req_buf.extend_from_slice(&(c.ctx.len() as u64).to_le_bytes());
        req_buf.extend_from_slice(&(c.io.len() as u64).to_le_bytes());
        req_buf.extend_from_slice(&c.arg2.to_le_bytes());
        req_buf.extend_from_slice(&c.arg3.to_le_bytes());
        req_buf.extend_from_slice(&c.dump_io_off.to_le_bytes());
        req_buf.extend_from_slice(&c.dump_io_len.to_le_bytes());
        req_buf.extend_from_slice(&c.ctx);
        req_buf.extend_from_slice(&c.io);
    }

    let writer = std::thread::spawn(move || {
        stdin.write_all(&req_buf).expect("write batch to qemu stdin");
        drop(stdin);
    });

    for (idx, c) in cases.iter().enumerate() {
        let mut hdr = [0u8; 16];
        stdout
            .read_exact(&mut hdr)
            .unwrap_or_else(|e| panic!("{}: failed reading response hdr[{idx}]: {e}", kernel.kernel_name));
        let got_ret = i64::from_le_bytes([
            hdr[0], hdr[1], hdr[2], hdr[3], hdr[4], hdr[5], hdr[6], hdr[7],
        ]);
        let abi_mask = u64::from_le_bytes([
            hdr[8], hdr[9], hdr[10], hdr[11], hdr[12], hdr[13], hdr[14], hdr[15],
        ]);
        assert_eq!(
            abi_mask, 0,
            "{}: case {idx} violated AAPCS64 callee-saved/SP preservation (mask=0x{abi_mask:x})",
            kernel.kernel_name
        );
        assert_eq!(
            got_ret, c.expected_ret,
            "{}: case {idx} return mismatch (arg2={}, arg3={})",
            kernel.kernel_name, c.arg2, c.arg3
        );
        if c.dump_io_len > 0 {
            let mut dump = vec![0u8; c.dump_io_len as usize];
            stdout.read_exact(&mut dump).unwrap_or_else(|e| {
                panic!("{}: failed reading dump[{idx}]: {e}", kernel.kernel_name)
            });
            assert_eq!(
                dump, c.expected_dump,
                "{}: case {idx} output buffer mismatch",
                kernel.kernel_name
            );
        }
    }

    writer.join().expect("writer thread join");
    let status = child.wait_with_output().expect("wait qemu-aarch64");
    assert!(
        status.status.success(),
        "{}: qemu-aarch64 exited with {:?}, stderr={}",
        kernel.kernel_name,
        status.status,
        String::from_utf8_lossy(&status.stderr)
    );
}

fn gen_adler32_cases(count: usize) -> Vec<BatchCase> {
    let mut rng = Rng::new(0xAD1E_3200_0000_0001);
    let mut cases = Vec::with_capacity(count);

    // Edge cases: empty, small lengths 1..32, NMAX=5552 boundaries, invalid lengths
    let fixed_specs: &[(i64, usize)] = &[
        (1, 0),
        (0, 0),
        (0xFFFF_FFFFu32 as i64, 0),
        (1, 1),
        (1, 7),
        (1, 8),
        (1, 9),
        (1, 15),
        (1, 16),
        (1, 5551),
        (1, 5552),
        (1, 5553),
        (1, 5560),
        (0x1234_5678, 11105),
    ];
    for &(init, len) in fixed_specs {
        let mut data = vec![0u8; len];
        if len >= 5551 {
            data.fill(0xFF); // Stress maximum NMAX overflow boundary!
        } else {
            rng.fill_bytes(&mut data);
        }
        let expected_ret = ref_adler32_a64(init, len as i64, &data);
        cases.push(BatchCase {
            ctx: Vec::new(),
            io: data,
            arg2: init as u64,
            arg3: len as u64,
            dump_io_off: 0,
            dump_io_len: 0,
            expected_ret,
            expected_dump: Vec::new(),
        });
    }
    // Invalid length refusals
    for bad_len in [-1i64, i64::MIN, (ADLER32_MAX_LEN + 1) as i64] {
        cases.push(BatchCase {
            ctx: Vec::new(),
            io: Vec::new(),
            arg2: 1,
            arg3: bad_len as u64,
            dump_io_off: 0,
            dump_io_len: 0,
            expected_ret: -1,
            expected_dump: Vec::new(),
        });
    }

    // Randomized vectors
    while cases.len() < count {
        let bucket = rng.range(10);
        let len = match bucket {
            0..=4 => rng.range(64),
            5..=8 => rng.range(512),
            _ => 5540 + rng.range(64),
        };
        let mut data = vec![0u8; len];
        rng.fill_bytes(&mut data);
        let init = (rng.next_u64() & 0xFFFF_FFFF) as i64;
        let expected_ret = ref_adler32_a64(init, len as i64, &data);
        cases.push(BatchCase {
            ctx: Vec::new(),
            io: data,
            arg2: init as u64,
            arg3: len as u64,
            dump_io_off: 0,
            dump_io_len: 0,
            expected_ret,
            expected_dump: Vec::new(),
        });
    }
    cases
}

fn gen_blake3_cases(count: usize) -> Vec<BatchCase> {
    let mut rng = Rng::new(0xB1A3_0000_0000_0002);
    let mut cases = Vec::with_capacity(count);

    // Official empty BLAKE3 KAT (op=1 and op=2)
    {
        let mut ctx = vec![0u8; 48];
        for (i, &w) in BLAKE3_IV.iter().enumerate() {
            ctx[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
        }
        ctx[44..48].copy_from_slice(&11u32.to_le_bytes());
        let mut io = vec![0u8; 128];
        io[64..128].fill(0xCC);
        for op in [1i64, 2i64, 0i64, 3i64, -1i64] {
            let (expected_ret, expected_io) = ref_blake3_compress_a64(&ctx, &io, op);
            cases.push(BatchCase {
                ctx: ctx.clone(),
                io: io.clone(),
                arg2: op as u64,
                arg3: 64,
                dump_io_off: 64,
                dump_io_len: 64,
                expected_ret,
                expected_dump: expected_io[64..128].to_vec(),
            });
        }
    }

    while cases.len() < count {
        let mut ctx = vec![0u8; 48];
        rng.fill_bytes(&mut ctx);
        let mut io = vec![0u8; 128];
        rng.fill_bytes(&mut io);
        let op = match rng.range(10) {
            0..=4 => 1i64,
            5..=8 => 2i64,
            _ => {
                let bad = [0i64, 3, -1, 44, i64::MAX, i64::MIN];
                bad[rng.range(bad.len())]
            }
        };
        let (expected_ret, expected_io) = ref_blake3_compress_a64(&ctx, &io, op);
        cases.push(BatchCase {
            ctx,
            io,
            arg2: op as u64,
            arg3: 64,
            dump_io_off: 64,
            dump_io_len: 64,
            expected_ret,
            expected_dump: expected_io[64..128].to_vec(),
        });
    }
    cases
}

fn make_levenshtein_case(x: &[u8], y: &[u8], dirty_byte: u8) -> BatchCase {
    let m = x.len();
    let n = y.len();
    let scratch_len = 16 + 2048 + 40 * m.max(1);
    let mut ctx = vec![dirty_byte; scratch_len];
    let x_off = 0u64;
    let y_off = m as u64;
    ctx[0..8].copy_from_slice(&x_off.to_le_bytes());
    ctx[8..16].copy_from_slice(&y_off.to_le_bytes());
    let mut io = Vec::with_capacity(m + n);
    io.extend_from_slice(x);
    io.extend_from_slice(y);
    let expected_ret = ref_levenshtein_a64(m as i64, n as i64, x, y);
    BatchCase {
        ctx,
        io,
        arg2: m as u64,
        arg3: n as u64,
        dump_io_off: 0,
        dump_io_len: 0,
        expected_ret,
        expected_dump: Vec::new(),
    }
}

fn gen_levenshtein_cases(count: usize) -> Vec<BatchCase> {
    let mut rng = Rng::new(0x1E7E_0000_0000_0003);
    let mut cases = Vec::with_capacity(count);

    // Known-answer tests & boundary lengths across W=0, m=1, W=1 (m=2..64), W=2..4 (m=65..260)
    cases.push(make_levenshtein_case(b"", b"", 0xA5));
    cases.push(make_levenshtein_case(b"", b"abcdefg", 0xA5));
    cases.push(make_levenshtein_case(b"a", b"bcdef", 0xA5));
    cases.push(make_levenshtein_case(b"a", b"bcadf", 0xA5));
    cases.push(make_levenshtein_case(b"kitten", b"sitting", 0xA5));

    // Invalid arg rejections
    for &(bad_m, bad_n) in &[
        (5i64, 4i64),
        (0, (LEVENSHTEIN_MAX_LEN + 1) as i64),
        (-1, 10),
        (10, -1),
    ] {
        cases.push(BatchCase {
            ctx: vec![0xA5; 32],
            io: Vec::new(),
            arg2: bad_m as u64,
            arg3: bad_n as u64,
            dump_io_off: 0,
            dump_io_len: 0,
            expected_ret: -1,
            expected_dump: Vec::new(),
        });
    }

    // Explicit W=1/W=2/W=3/W=4 boundary lengths
    for &(m, n) in &[
        (2usize, 2usize),
        (2, 50),
        (63, 63),
        (64, 64),
        (64, 100),
        (65, 65),
        (65, 90),
        (127, 130),
        (128, 128),
        (129, 140),
        (192, 200),
        (193, 210),
        (256, 260),
    ] {
        let mut x = vec![0u8; m];
        let mut y = vec![0u8; n];
        for b in &mut x {
            *b = b'a' + (rng.range(4) as u8);
        }
        for b in &mut y {
            *b = b'a' + (rng.range(4) as u8);
        }
        cases.push(make_levenshtein_case(&x, &y, 0x5A));
    }

    while cases.len() < count {
        let bucket = rng.range(10);
        let (m, n) = match bucket {
            0 => (0, rng.range(40)),
            1 => (1, 1 + rng.range(40)),
            2..=5 => {
                let m = 2 + rng.range(63); // 2..=64 (W=1)
                let n = m + rng.range(40);
                (m, n)
            }
            6..=8 => {
                let m = 65 + rng.range(64); // 65..=128 (W=2)
                let n = m + rng.range(32);
                (m, n)
            }
            _ => {
                let m = 129 + rng.range(80); // 129..=208 (W=3..4)
                let n = m + rng.range(24);
                (m, n)
            }
        };
        let alpha = match rng.range(3) {
            0 => 2,
            1 => 4,
            _ => 256,
        };
        let mut x = vec![0u8; m];
        let mut y = vec![0u8; n];
        for b in &mut x {
            *b = (rng.range(alpha)) as u8;
        }
        for b in &mut y {
            *b = (rng.range(alpha)) as u8;
        }
        // Occasionally test identical strings or near-identical mutations
        if rng.range(6) == 0 && m > 0 {
            y[..m].copy_from_slice(&x);
            let edits = rng.range(4);
            for _ in 0..edits {
                let idx = rng.range(n);
                y[idx] ^= 1;
            }
        }
        cases.push(make_levenshtein_case(&x, &y, 0xA5));
    }
    cases
}

fn gen_literal_find_cases(count: usize) -> Vec<BatchCase> {
    let mut rng = Rng::new(0xF1AD_0000_0000_0004);
    let mut cases = Vec::with_capacity(count);

    // Invalid op & invalid length & invalid needle_len controls
    let make_ctx = |nlen_u64: u64, needle: &[u8]| -> Vec<u8> {
        let mut ctx = vec![0u8; 8 + needle.len()];
        ctx[0..8].copy_from_slice(&nlen_u64.to_le_bytes());
        ctx[8..].copy_from_slice(needle);
        ctx
    };
    cases.push(BatchCase {
        ctx: make_ctx(3, b"abc"),
        io: b"abcdef".to_vec(),
        arg2: 0, // bad op -> -44
        arg3: 6,
        dump_io_off: 0,
        dump_io_len: 0,
        expected_ret: -44,
        expected_dump: Vec::new(),
    });
    cases.push(BatchCase {
        ctx: make_ctx(0, b""),
        io: b"abcdef".to_vec(),
        arg2: 1,
        arg3: 6,
        dump_io_off: 0,
        dump_io_len: 0,
        expected_ret: -1,
        expected_dump: Vec::new(),
    });
    cases.push(BatchCase {
        ctx: make_ctx(65, &[b'x'; 65]),
        io: vec![b'x'; 128],
        arg2: 1,
        arg3: 128,
        dump_io_off: 0,
        dump_io_len: 0,
        expected_ret: -1,
        expected_dump: Vec::new(),
    });
    cases.push(BatchCase {
        ctx: make_ctx(4, b"abcd"),
        io: Vec::new(),
        arg2: 1,
        arg3: 65537,
        dump_io_off: 0,
        dump_io_len: 0,
        expected_ret: -1,
        expected_dump: Vec::new(),
    });
    cases.push(BatchCase {
        ctx: make_ctx(5, b"hello"),
        io: b"hel".to_vec(),
        arg2: 1,
        arg3: 3,
        dump_io_off: 0,
        dump_io_len: 0,
        expected_ret: -2,
        expected_dump: Vec::new(),
    });

    // Adversarial near-miss test: matching first+last bytes at many offsets, 1 diff in middle
    {
        let needle = b"AxxxxZ";
        let mut hay = b"Axxx0ZAxx0xZAx0xxZA0xxxZAxxxxZ".to_vec();
        let ctx = make_ctx(needle.len() as u64, needle);
        let expected_ret = ref_literal_find_a64(&ctx, &hay, 1, hay.len() as i64);
        assert_eq!(expected_ret, 24);
        cases.push(BatchCase {
            ctx,
            io: std::mem::take(&mut hay),
            arg2: 1,
            arg3: 30,
            dump_io_off: 0,
            dump_io_len: 0,
            expected_ret,
            expected_dump: Vec::new(),
        });
    }

    while cases.len() < count {
        let needle_len = match rng.range(10) {
            0 => 1,
            1 => 2,
            2 => 3,
            3 => 8,
            4 => 64,
            _ => 1 + rng.range(64),
        };
        let hay_len = match rng.range(10) {
            0 => rng.range(8),
            1..=5 => rng.range(128),
            _ => 128 + rng.range(512),
        };
        let alpha = match rng.range(3) {
            0 => 2,
            1 => 4,
            _ => 256,
        };
        let mut needle = vec![0u8; needle_len];
        let mut hay = vec![0u8; hay_len];
        for b in &mut needle {
            *b = (rng.range(alpha)) as u8;
        }
        for b in &mut hay {
            *b = (rng.range(alpha)) as u8;
        }
        // Inject planted match ~60% of the time when hay_len >= needle_len
        if hay_len >= needle_len && rng.range(5) < 3 {
            let pos = rng.range(hay_len - needle_len + 1);
            hay[pos..pos + needle_len].copy_from_slice(&needle);
        }
        let ctx = make_ctx(needle_len as u64, &needle);
        let expected_ret = ref_literal_find_a64(&ctx, &hay, 1, hay_len as i64);
        cases.push(BatchCase {
            ctx,
            io: hay,
            arg2: 1,
            arg3: hay_len as u64,
            dump_io_off: 0,
            dump_io_len: 0,
            expected_ret,
            expected_dump: Vec::new(),
        });
    }
    cases
}

#[test]
fn all_four_aarch64_superopt_kernels_pass_lap_roundtrip_aapcs64_audit_and_honest_provenance() {
    // Host provenance honesty check: native silicon MUST fail closed on non-aarch64 hosts.
    if cfg!(target_arch = "aarch64") {
        assert!(Aarch64ExecutionProvenance::Aarch64NativeSilicon
            .validate_host_honesty()
            .is_ok());
    } else {
        assert!(Aarch64ExecutionProvenance::Aarch64NativeSilicon
            .validate_host_honesty()
            .is_err());
    }
    assert!(Aarch64ExecutionProvenance::QemuAarch64Emulated
        .validate_host_honesty()
        .is_ok());
    assert!(Aarch64ExecutionProvenance::Aarch64FormalModelSim
        .validate_host_honesty()
        .is_ok());

    for &k in &SuperoptAarch64Kernel::ALL {
        let lowered = emit_superopt_aarch64_kernel(k).expect("emit a64 superopt kernel");
        let lowered_repeat = emit_superopt_aarch64_kernel(k).expect("deterministic repeat emit");
        assert_eq!(lowered.bytes, lowered_repeat.bytes, "emission must be deterministic");
        assert!(lowered.lap_roundtrip_verified);
        assert!(lowered.aapcs64_callee_saved_audit_passed);
        assert_eq!(lowered.byte_len, lowered.bytes.len());
        assert_eq!(lowered.byte_len, lowered.insts.len() * 4);
        assert_eq!(decode_stream(&lowered.bytes), Ok(lowered.insts.clone()));
        assert_eq!(SuperoptAarch64Kernel::parse_strict(k.as_str()), Ok(k));

        let expected_stack = match k {
            SuperoptAarch64Kernel::Adler32A64 => ADLER32_A64_STACK_BYTES,
            SuperoptAarch64Kernel::Blake3CompressA64 => BLAKE3_COMPRESS_A64_STACK_BYTES,
            SuperoptAarch64Kernel::LevenshteinA64 => LEVENSHTEIN_A64_STACK_BYTES,
            SuperoptAarch64Kernel::LiteralFindA64 => LITERAL_FIND_A64_STACK_BYTES,
        };
        assert_eq!(lowered.static_stack_bound_bytes, expected_stack);
        assert_eq!(
            audit_aarch64_bytes_strict(&lowered.bytes, expected_stack),
            Ok(lowered.insts.clone())
        );

        let receipt = Aarch64SuperoptKernelReceipt::from_lowered(k, &lowered);
        assert!(!receipt.independent_kernel_verified);
        assert_eq!(receipt.compiler_trust_role, "untrusted");
        assert_eq!(receipt.canonical_blake3(), receipt.canonical_blake3());

        eprintln!(
            "[A64_SUPEROPT_EMIT] kernel={} insts={} bytes={} stack_bytes={} blake3={} lap_roundtrip=true aapcs64_audit=true",
            k.as_str(),
            lowered.insts.len(),
            lowered.byte_len,
            lowered.static_stack_bound_bytes,
            lowered.blake3_hex
        );
    }
}

#[test]
fn differential_parity_5500_vectors_across_all_four_aarch64_superopt_kernels() {
    let adler = emit_superopt_aarch64_kernel(SuperoptAarch64Kernel::Adler32A64).unwrap();
    let blake3 = emit_superopt_aarch64_kernel(SuperoptAarch64Kernel::Blake3CompressA64).unwrap();
    let lev = emit_superopt_aarch64_kernel(SuperoptAarch64Kernel::LevenshteinA64).unwrap();
    let lit = emit_superopt_aarch64_kernel(SuperoptAarch64Kernel::LiteralFindA64).unwrap();

    // 1,500 + 1,250 + 1,250 + 1,500 = 5,500 differential parity vectors (>= 5,000 required)
    let adler_cases = gen_adler32_cases(1_500);
    let blake3_cases = gen_blake3_cases(1_250);
    let lev_cases = gen_levenshtein_cases(1_250);
    let lit_cases = gen_literal_find_cases(1_500);
    let total_vectors = adler_cases.len() + blake3_cases.len() + lev_cases.len() + lit_cases.len();
    assert!(total_vectors >= 5_000);

    // 1. Cross-check all 4 kernels under deterministic architectural evaluator (`Aarch64FormalModelSim`)
    let mut model_vectors = 0usize;
    for (kernel, cases, limit) in [
        (&adler, &adler_cases, 25usize),
        (&blake3, &blake3_cases, 16usize),
        (&lev, &lev_cases, 25usize),
        (&lit, &lit_cases, 25usize),
    ] {
        for (idx, c) in cases.iter().take(limit).enumerate() {
            // Skip huge 11KB NMAX test in slow sparse-BTreeMap interpreter
            if c.io.len() > 2048 {
                continue;
            }
            let res = run_a64_kernel_formal_model(kernel, &c.ctx, &c.io, c.arg2, c.arg3, 2_000_000)
                .unwrap_or_else(|e| panic!("{} model[{idx}] failed: {e}", kernel.kernel_name));
            assert_eq!(res.provenance, Aarch64ExecutionProvenance::Aarch64FormalModelSim);
            assert!(res.callee_saved_preserved, "{} model[{idx}] clobbered callee-saved", kernel.kernel_name);
            assert!(res.sp_preserved, "{} model[{idx}] unbalanced sp", kernel.kernel_name);
            assert_eq!(res.ret_val, c.expected_ret, "{} model[{idx}] ret mismatch", kernel.kernel_name);
            if c.dump_io_len > 0 {
                let start = c.dump_io_off as usize;
                let end = start + c.dump_io_len as usize;
                assert_eq!(&res.out_io[start..end], c.expected_dump.as_slice());
            }
            model_vectors += 1;
        }
    }

    // 2. Run ALL 5,500 vectors on live `qemu-aarch64` (`QemuAarch64Emulated`) when available;
    //    otherwise run ALL 5,500 vectors on `Aarch64FormalModelSim` (honest provenance).
    let provenance = if let Some(qemu_bin) = probe_qemu_aarch64() {
        run_batch_under_qemu_aarch64(&qemu_bin, &adler, &adler_cases);
        run_batch_under_qemu_aarch64(&qemu_bin, &blake3, &blake3_cases);
        run_batch_under_qemu_aarch64(&qemu_bin, &lev, &lev_cases);
        run_batch_under_qemu_aarch64(&qemu_bin, &lit, &lit_cases);
        Aarch64ExecutionProvenance::QemuAarch64Emulated
    } else {
        for (kernel, cases) in [
            (&adler, &adler_cases),
            (&blake3, &blake3_cases),
            (&lev, &lev_cases),
            (&lit, &lit_cases),
        ] {
            for (idx, c) in cases.iter().enumerate() {
                let res = run_a64_kernel_formal_model(
                    kernel,
                    &c.ctx,
                    &c.io,
                    c.arg2,
                    c.arg3,
                    50_000_000,
                )
                .unwrap_or_else(|e| panic!("{} fallback model[{idx}] failed: {e}", kernel.kernel_name));
                assert!(res.callee_saved_preserved);
                assert!(res.sp_preserved);
                assert_eq!(res.ret_val, c.expected_ret);
                if c.dump_io_len > 0 {
                    let start = c.dump_io_off as usize;
                    let end = start + c.dump_io_len as usize;
                    assert_eq!(&res.out_io[start..end], c.expected_dump.as_slice());
                }
            }
        }
        Aarch64ExecutionProvenance::Aarch64FormalModelSim
    };

    assert!(provenance.validate_host_honesty().is_ok());
    eprintln!(
        "[A64_SUPEROPT_PARITY] provenance={} total_vectors={} adler32={} blake3={} levenshtein={} literal_find={} model_crosscheck={} mismatches=0 callee_saved_violations=0",
        provenance.as_str(),
        total_vectors,
        adler_cases.len(),
        blake3_cases.len(),
        lev_cases.len(),
        lit_cases.len(),
        model_vectors
    );
}

#[test]
fn fail_closed_negative_controls_reject_callee_saved_clobber_sp_imbalance_corrupt_word_and_tamper() {
    let adler = emit_superopt_aarch64_kernel(SuperoptAarch64Kernel::Adler32A64).unwrap();

    // Negative Control 1: Tampered instruction writing callee-saved `x19` MUST fail audit
    let mut bad_x19_insts = adler.insts.clone();
    bad_x19_insts.insert(
        0,
        A64Inst::AddReg {
            rd: A64Reg::X19,
            rn: A64Reg::X0,
            rm: A64Reg::X1,
        },
    );
    let err_x19 = audit_aapcs64_callee_saved(&bad_x19_insts, ADLER32_A64_STACK_BYTES)
        .expect_err("writing callee-saved x19 MUST fail static AAPCS64 audit");
    assert_eq!(
        err_x19,
        Aarch64LowerError::CalleeSavedViolation {
            pc_offset: 0,
            reg: A64Reg::X19,
        }
    );
    // Also verify encoded bytes fail `audit_aarch64_bytes_strict`
    let mut bad_x19_bytes = Vec::with_capacity(bad_x19_insts.len() * 4);
    for inst in &bad_x19_insts {
        bad_x19_bytes.extend_from_slice(&encode(inst).expect("encode bad_x19"));
    }
    assert!(matches!(
        audit_aarch64_bytes_strict(&bad_x19_bytes, ADLER32_A64_STACK_BYTES),
        Err(Aarch64LowerError::CalleeSavedViolation {
            pc_offset: 0,
            reg: A64Reg::X19,
        })
    ));

    // Negative Control 2: Unbalanced SP adjustment MUST fail static AAPCS64 audit
    let mut bad_sp_insts = adler.insts.clone();
    bad_sp_insts.insert(
        0,
        A64Inst::SubImm {
            rd: A64Reg::SP,
            rn: A64Reg::SP,
            imm12: 16,
        },
    );
    assert!(matches!(
        audit_aapcs64_callee_saved(&bad_sp_insts, 16),
        Err(Aarch64LowerError::StackPointerViolation {
            pc_offset: _,
            detail: _,
        })
    ));

    // Negative Control 3: Corrupted machine word (`0x0000_0000`, invalid ARM64 encoding) MUST fail LAP decode
    let mut corrupt_bytes = adler.bytes.clone();
    corrupt_bytes[0..4].copy_from_slice(&0x0000_0000u32.to_le_bytes());
    assert!(
        decode_stream(&corrupt_bytes).is_err(),
        "corrupted 0x00000000 word MUST fail LAP decode_stream"
    );
    assert!(matches!(
        audit_aarch64_bytes_strict(&corrupt_bytes, ADLER32_A64_STACK_BYTES),
        Err(Aarch64LowerError::LapRoundtripMismatch { detail: _ })
    ));

    // Negative Control 4: Semantic byte tamper (mutating final s2<<16 shift to s2<<15) MUST fail parity
    let mut tampered = adler.clone();
    let shift_pos = tampered
        .insts
        .iter()
        .position(|inst| {
            matches!(
                inst,
                A64Inst::LslImm {
                    rd: A64Reg::X5,
                    rn: A64Reg::X5,
                    shamt: 16
                }
            )
        })
        .expect("find final s2<<16 shift in adler32_a64");
    tampered.insts[shift_pos] = A64Inst::LslImm {
        rd: A64Reg::X5,
        rn: A64Reg::X5,
        shamt: 15,
    };
    let sample = vec![0xFFu8; 300];
    let expected = ref_adler32_a64(1, sample.len() as i64, &sample);
    let tampered_res =
        run_a64_kernel_formal_model(&tampered, &[], &sample, 1, sample.len() as u64, 1_000_000)
            .expect("run tampered adler32");
    assert_ne!(
        tampered_res.ret_val, expected,
        "semantically tampered kernel MUST diverge from reference spec"
    );
}
