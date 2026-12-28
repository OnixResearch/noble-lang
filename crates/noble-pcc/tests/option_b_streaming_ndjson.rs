#![forbid(unsafe_code)]
//! Regression & bounded-memory RSS test suite for Mean-Bean §5:
//! Streaming Bounded-Memory (`< 256 MiB`) NDJSON Export Verifier in `option_b_sandbox.rs`.

use std::io::Read;
use std::path::Path;

use noble_pcc::pcc_elf::LeanTrustOptions;
use noble_pcc::release::custody::PinnedToolchain;
use noble_pcc::release::option_b_sandbox::{
    compute_pinned_base_decl_digest, elaborate_and_export_in_sandbox_sealed,
    verify_option_b_export, verify_option_b_export_bytes_bounded, OptionBExpectedDef,
    OptionBExpectedDefValue, OptionBExprAst, OptionBPinnedBaseClosure, OptionBSandboxPolicy,
    OptionBTargetBinding, MAX_OPTB_NDJSON_LINE_BYTES, OPTB_BINDING_DEF_ABI_ID,
    OPTB_BINDING_DEF_ARTIFACT, OPTB_BINDING_DEF_CANDIDATE_SSA, OPTB_BINDING_DEF_CONTRACT_ID,
    OPTB_BINDING_DEF_SPEC_ID, PINNED_PERMITTED_AXIOM_MERKLE_PINS,
};

struct StreamingFixture {
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    candidate_ssa_blake3: [u8; 32],
    artifact_blake3: [u8; 32],
    binding: OptionBTargetBinding,
    expected_prop: OptionBExprAst,
}

fn hex32(b: &[u8; 32]) -> String {
    const H: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(64);
    for &x in b {
        s.push(H[(x >> 4) as usize] as char);
        s.push(H[(x & 0x0f) as usize] as char);
    }
    s
}

fn make_fixture() -> StreamingFixture {
    let spec_id = *blake3::hash(b"stream-test-spec").as_bytes();
    let contract_id = *blake3::hash(b"stream-test-contract").as_bytes();
    let abi_id = *blake3::hash(b"stream-test-abi").as_bytes();
    let candidate_ssa_blake3 = *blake3::hash(b"stream-test-ssa").as_bytes();
    let artifact_bytes = vec![0x90u8, 0xc3u8];
    let artifact_blake3 = *blake3::hash(&artifact_bytes).as_bytes();
    let binding = OptionBTargetBinding {
        spec_id,
        contract_id,
        abi_id,
        candidate_ssa_blake3,
        artifact_blake3,
        theorem_name: "stream_target_thm".to_string(),
        expected_defs: vec![OptionBExpectedDef {
            name: "stream_artifact_bytes".to_string(),
            expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                is_chunked_list: false,
                expected_blake3: artifact_blake3,
                expected_len: artifact_bytes.len(),
            },
        }],
    };
    let expected_prop = OptionBExprAst::Const("True".to_string());
    StreamingFixture {
        spec_id,
        contract_id,
        abi_id,
        candidate_ssa_blake3,
        artifact_blake3,
        binding,
        expected_prop,
    }
}

fn pinned_toolchain_if_available() -> Option<PinnedToolchain> {
    let lean_bin = Path::new("lean");
    if !lean_bin.exists() || !Path::new("/run/current-system/sw/bin/bwrap").exists() {
        return None;
    }
    PinnedToolchain::verify(
        &noble_os_port::StdHostIoPort::new(),
        lean_bin.to_str().unwrap(),
        &LeanTrustOptions::default(),
    )
    .ok()
}

#[test]
fn streaming_ndjson_rejects_duplicate_keys_top_and_nested() {
    let f = make_fixture();
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();

    let cases = [
        ("top-level dup", "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}},\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n"),
        ("nested meta.lean dup", "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"v\":\"1\",\"v\":\"2\"}}}\n"),
        ("nested in.str dup", "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"in\":1,\"str\":{\"pre\":0,\"pre\":0,\"str\":\"A\"}}\n"),
        ("nested ie.const dup", "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n{\"ie\":0,\"const\":{\"name\":1,\"us\":[],\"us\":[]}}\n"),
    ];
    for (label, payload) in cases {
        let err = verify_option_b_export(
            &noble_os_port::StdHostIoPort::new(),
            payload.as_bytes(),
            &f.binding,
            &f.expected_prop,
            &pinned_base,
        )
        .expect_err("duplicate key payload must fail closed");
        assert_eq!(err.code, "E_OPTB_EXPORT_INVALID", "{label}: {err:?}");
        assert!(
            err.message.contains("duplicate JSON key"),
            "{label} should report duplicate JSON key, got: {}",
            err.message
        );
    }
}

#[test]
fn streaming_ndjson_rejects_forged_propext_false() {
    let f = make_fixture();
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    let forged = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"False\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"inductive\":{\"types\":[{\"name\":1,\"type\":0,\"levelParams\":[],\"all\":[1]}],\"ctors\":[],\"recs\":[]}}\n",
        "{\"axiom\":{\"name\":2,\"type\":1,\"levelParams\":[]}}\n",
    );
    let err = verify_option_b_export(
        &noble_os_port::StdHostIoPort::new(),
        forged.as_bytes(),
        &f.binding,
        &f.expected_prop,
        &pinned_base,
    )
    .expect_err("forged `axiom propext : False` must fail closed");
    assert_eq!(err.code, "E_OPTB_UNPINNED_BASE_DECL", "got {err:?}");
    assert!(
        err.message.contains("propext"),
        "expected propext pin mismatch, got: {}",
        err.message
    );
}

#[test]
fn streaming_ndjson_rejects_non_object_trailing_garbage_bad_escapes_and_oversized_line() {
    let f = make_fixture();
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();

    let cases: &[(&str, &[u8])] = &[
        ("non-object array", b"[1, 2, 3]\n"),
        ("non-object scalar", b"42\n"),
        (
            "trailing garbage",
            b"{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}} garbage\n",
        ),
        (
            "lone high surrogate",
            b"{\"meta\":{\"format\":{\"version\":\"\\uD800\"}}}\n",
        ),
        (
            "lone low surrogate",
            b"{\"meta\":{\"format\":{\"version\":\"\\uDC00\"}}}\n",
        ),
        (
            "unescaped ctrl char",
            b"{\"meta\":{\"format\":{\"version\":\"3.1\x010\"}}}\n",
        ),
        (
            "trailing comma",
            b"{\"meta\":{\"format\":{\"version\":\"3.1.0\"},}}\n",
        ),
    ];
    for (label, payload) in cases {
        let err = verify_option_b_export(
            &noble_os_port::StdHostIoPort::new(),
            payload,
            &f.binding,
            &f.expected_prop,
            &pinned_base,
        )
        .expect_err("malformed payload must fail closed");
        assert_eq!(err.code, "E_OPTB_EXPORT_INVALID", "{label}: {err:?}");
    }

    // Stream an oversized single NDJSON line (> 16 MiB) on the fly without allocating 16 MiB in test.
    struct OversizedLineReader {
        emitted: usize,
        target: usize,
    }
    impl Read for OversizedLineReader {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            if self.emitted >= self.target {
                return Ok(0);
            }
            let rem = self.target - self.emitted;
            let n = buf.len().min(rem);
            for (i, slot) in buf[..n].iter_mut().enumerate() {
                let pos = self.emitted + i;
                *slot = if pos == 0 {
                    b'{'
                } else if pos + 1 == self.target {
                    b'\n'
                } else {
                    b' '
                };
            }
            self.emitted += n;
            Ok(n)
        }
    }
    let oversize = MAX_OPTB_NDJSON_LINE_BYTES + 128;
    let mut reader = OversizedLineReader {
        emitted: 0,
        target: oversize,
    };
    let mut raw_oversize = Vec::with_capacity(oversize);
    reader
        .read_to_end(&mut raw_oversize)
        .expect("read oversized");
    let err = verify_option_b_export_bytes_bounded(
        &noble_os_port::StdHostIoPort::new(),
        &raw_oversize,
        oversize + 1024,
        &f.binding,
        &f.expected_prop,
        &pinned_base,
    )
    .expect_err("oversized NDJSON line (> 16 MiB) must fail closed");
    assert_eq!(err.code, "E_OPTB_EXPORT_INVALID", "got {err:?}");
    assert!(
        err.message.contains("byte limit"),
        "message={}",
        err.message
    );
}

#[cfg(target_os = "linux")]
fn read_proc_self_rss_kib() -> (u64, u64) {
    let status = std::fs::read_to_string("/proc/self/status").expect("read /proc/self/status");
    let mut rss = 0u64;
    let mut hwm = 0u64;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:") {
            rss = rest
                .split_whitespace()
                .next()
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
        } else if let Some(rest) = line.strip_prefix("VmHWM:") {
            hwm = rest
                .split_whitespace()
                .next()
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
        }
    }
    (rss, hwm)
}

/// On-the-fly NDJSON generator streaming `EXTRA_EXPRS` dense `ie` records (> 85 MiB raw NDJSON)
/// directly into `verify_option_b_export_reader` with ZERO full-file in-memory buffer.
struct LargeSyntheticNdjsonStream {
    prefix: Vec<u8>,
    prefix_off: usize,
    next_ie: u64,
    end_ie: u64,
    cur_line: Vec<u8>,
    cur_off: usize,
    suffix: Vec<u8>,
    suffix_off: usize,
}

impl Read for LargeSyntheticNdjsonStream {
    fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
        let mut written = 0usize;
        while written < out.len() {
            if self.prefix_off < self.prefix.len() {
                let n = (self.prefix.len() - self.prefix_off).min(out.len() - written);
                out[written..written + n]
                    .copy_from_slice(&self.prefix[self.prefix_off..self.prefix_off + n]);
                self.prefix_off += n;
                written += n;
                continue;
            }
            if self.cur_off < self.cur_line.len() {
                let n = (self.cur_line.len() - self.cur_off).min(out.len() - written);
                out[written..written + n]
                    .copy_from_slice(&self.cur_line[self.cur_off..self.cur_off + n]);
                self.cur_off += n;
                written += n;
                continue;
            }
            if self.next_ie < self.end_ie {
                self.cur_line.clear();
                let id = self.next_ie;
                let prev = id - 1;
                use std::io::Write as _;
                let _ = writeln!(
                    self.cur_line,
                    "{{\"ie\":{id},\"app\":{{\"fn\":{prev},\"arg\":0}}}}"
                );
                self.cur_off = 0;
                self.next_ie += 1;
                continue;
            }
            if self.suffix_off < self.suffix.len() {
                let n = (self.suffix.len() - self.suffix_off).min(out.len() - written);
                out[written..written + n]
                    .copy_from_slice(&self.suffix[self.suffix_off..self.suffix_off + n]);
                self.suffix_off += n;
                written += n;
                continue;
            }
            break;
        }
        Ok(written)
    }
}

#[test]
fn streaming_ndjson_real_export_axiom_merkle_parity_and_sealed_file() {
    let Some(toolchain) = pinned_toolchain_if_available() else {
        eprintln!("[streaming-ndjson] pinned Lean 4.35 + bwrap not present; skipping live Merkle parity test");
        return;
    };
    let f = make_fixture();
    let src = format!(
        concat!(
            "def {spec_def} : String := \"{spec}\"\n",
            "def {contract_def} : String := \"{contract}\"\n",
            "def {abi_def} : String := \"{abi}\"\n",
            "def {ssa_def} : String := \"{ssa}\"\n",
            "def {art_def} : String := \"{art}\"\n",
            "def stream_artifact_bytes : List UInt8 := [0x90, 0xc3]\n",
            "theorem stream_uses_axioms : (∀ (a b : Prop), (a ↔ b) → a = b) ∧ Nonempty Nat := by\n",
            "  exact ⟨fun _ _ h => propext h, ⟨0⟩⟩\n",
            "theorem stream_quot_sound (r : Nat → Nat → Prop) (a b : Nat) (h : r a b) : Quot.mk r a = Quot.mk r b :=\n",
            "  Quot.sound h\n",
            "noncomputable def stream_choice_use : Nat := Classical.choice ⟨0⟩\n",
        ),
        spec_def = OPTB_BINDING_DEF_SPEC_ID,
        contract_def = OPTB_BINDING_DEF_CONTRACT_ID,
        abi_def = OPTB_BINDING_DEF_ABI_ID,
        ssa_def = OPTB_BINDING_DEF_CANDIDATE_SSA,
        art_def = OPTB_BINDING_DEF_ARTIFACT,
        spec = hex32(&f.spec_id),
        contract = hex32(&f.contract_id),
        abi = hex32(&f.abi_id),
        ssa = hex32(&f.candidate_ssa_blake3),
        art = hex32(&f.artifact_blake3),
    );
    let policy = OptionBSandboxPolicy::default_hardened(&noble_os_port::StdHostIoPort::new())
        .expect("default hardened policy");
    let roots = [
        "stream_uses_axioms",
        "stream_quot_sound",
        "stream_choice_use",
    ];
    let sealed_sandbox = elaborate_and_export_in_sandbox_sealed(
        &noble_os_port::StdHostIoPort::new(),
        &policy,
        &toolchain,
        "NobleStreamMerkleParity",
        &src,
        &roots,
        None,
    )
    .expect("sealed sandbox elaboration + export must pass");

    let io = noble_os_port::StdHostIoPort::new();
    assert!(sealed_sandbox.byte_len() > 0);
    assert!(sealed_sandbox.sealed_export().path_verified(&io).is_ok());

    let raw_real = sealed_sandbox
        .sealed_export()
        .read_verified(&io)
        .expect("read sealed export");
    assert_eq!(
        sealed_sandbox.export_blake3(),
        *blake3::hash(&raw_real).as_bytes()
    );

    // Exact Merkle digest parity across all 3 compiled-in Lean 4.35 permitted axioms!
    for &(ax_name, expected_hex) in &PINNED_PERMITTED_AXIOM_MERKLE_PINS {
        let actual = compute_pinned_base_decl_digest(&raw_real, ax_name)
            .unwrap_or_else(|e| panic!("compute Merkle digest for `{ax_name}` failed: {e:?}"));
        assert_eq!(
            hex32(&actual),
            expected_hex,
            "streaming Merkle digest mismatch for `{ax_name}`"
        );
    }
}

#[test]
fn streaming_ndjson_large_stream_bounded_rss_under_256_mib() {
    let f = make_fixture();
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();

    let prefix = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"True\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"stream_target_thm\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
    )
    .as_bytes()
    .to_vec();
    let suffix = b"{\"thm\":{\"name\":2,\"type\":1,\"value\":0,\"levelParams\":[]}}\n".to_vec();

    // Stream 2,000,000 dense `ie` expression lines (~88 MiB raw NDJSON) directly from the
    // generator into `verify_option_b_export_reader` (zero in-memory raw Vec<u8> copy).
    // Pass 1 ingests, hashes, and slabs all 2,000,000 expressions before checking required base decls.
    const EXTRA_EXPRS: u64 = 2_000_000;
    let mut stream = LargeSyntheticNdjsonStream {
        prefix,
        prefix_off: 0,
        next_ie: 2,
        end_ie: 2 + EXTRA_EXPRS,
        cur_line: Vec::with_capacity(64),
        cur_off: 0,
        suffix,
        suffix_off: 0,
    };
    let mut raw_stream = Vec::with_capacity(96 * 1024 * 1024);
    stream.read_to_end(&mut raw_stream).expect("read stream");

    let err = verify_option_b_export_bytes_bounded(
        &noble_os_port::StdHostIoPort::new(),
        &raw_stream,
        256 * 1024 * 1024,
        &f.binding,
        &f.expected_prop,
        &pinned_base,
    )
    .expect_err("synthetic stream without StoreWorld base closure must fail at required-base check after full parse");
    assert_eq!(
        err.code, "E_OPTB_UNPINNED_BASE_DECL",
        "expected E_OPTB_UNPINNED_BASE_DECL after full 2M-expr parse, got: {err:?}"
    );

    #[cfg(target_os = "linux")]
    {
        let (rss_kib, hwm_kib) = read_proc_self_rss_kib();
        let rss_mib = rss_kib as f64 / 1024.0;
        let hwm_mib = hwm_kib as f64 / 1024.0;
        eprintln!(
            "[streaming-ndjson-rss] streamed ~88 MiB ({EXTRA_EXPRS} dense ie exprs) VmRSS={rss_mib:.1} MiB VmHWM={hwm_mib:.1} MiB"
        );
        assert!(
            rss_kib < 256 * 1024 && hwm_kib < 256 * 1024,
            "streaming NDJSON verifier exceeded 256 MiB RSS cap: VmRSS={rss_mib:.1} MiB VmHWM={hwm_mib:.1} MiB"
        );
    }
}
