#![forbid(unsafe_code)]
//! Track 4 (`acvp-pqc-streaming`) — Live Option B Sandbox + Triple-Kernel Replay,
//! `noble-ssa-ast` Parsing & Merkle Hashing of Pure `.nssa` ACVP/BLAKE3 Kernels, and
//! Bit-for-Bit Streaming BLAKE3 Tree + XOF Parity Against the Rust `blake3` Crate.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::pqc_lms::encode_hex;
use noble_pcc::release::option_b_sandbox::{
    elaborate_and_export_in_sandbox_sealed, preflight_check_option_b_lean_source,
    replay_option_b_export_triple_kernel_with_jobs, verify_option_b_export_file, ConRonJobs,
    OptionBExpectedDef, OptionBExpectedDefValue, OptionBExprAst, OptionBPinnedBaseClosure,
    OptionBSandboxPolicy, OptionBTargetBinding, OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT,
    OPTB_BINDING_DEF_CANDIDATE_SSA, OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
};
use noble_pcc::release::{
    BaseOleanCachePolicy, BaseOleanClosure, PinnedToolchain, VerifiedBaseOleanStage,
    RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL,
};
use noble_ssa_ast::{
    compute_portable_store_world_prog_blake3, hash_store_world_as_merkle_v2, parse_store_world_ssa,
};

const NOBLE_BASE_DEFS_EXPORT_ROOTS: &[&str] = &[
    "NobleBaseDefs.evalStoreWorldProg",
    "NobleBaseDefs.SWEntryPreSat",
    "NobleBaseDefs.CtSecretIndependent",
    "NobleBaseDefs.memFramePreserved",
    "NobleBaseDefs.MemAbiInitState",
    "NobleBaseDefs.EntryPreSat",
    "NobleBaseDefs.StackMemDisjoint",
    "NobleBaseDefs.linkTableWellFormed",
    "NobleBaseDefs.mkLinkEnv",
    "NobleBaseDefs.seqSWStmts",
    "NobleBaseDefs.condMem",
    "NobleBaseDefs.spanAuthorized",
    "NobleBaseDefs.readU64",
    "NobleBaseDefs.writeU64",
    "NobleBaseDefs.CtLeakEvent",
    "NobleBaseDefs.CtTrace",
];

const REQUIRED_THEOREMS: &[&str] = &[
    "NobleFipsAcvpCodecSem.byteDecode12_byteEncode12_roundtrip",
    "NobleFipsAcvpCodecSem.checkEncapKeyModulus_sound",
    "NobleFipsAcvpCodecSem.checkEncapKeyModulus_rejects_3329",
    "NobleFipsAcvpCodecSem.compress_fast_eq_exact",
    "NobleFipsAcvpCodecSem.sampleNttPair_canonical",
    "NobleFipsAcvpCodecSem.sampleNttStream_canonical",
    "NobleFipsAcvpCodecSem.samplePolyCbd2_bounded",
    "NobleFipsAcvpCodecSem.simpleBitPack10_roundtrip",
    "NobleFipsAcvpCodecSem.bitPack_bitUnpack_roundtrip",
    "NobleFipsAcvpCodecSem.hintBitUnpack_strictly_increasing_and_bounded",
    "NobleFipsAcvpCodecSem.hintBitUnpack_rejects_duplicate_index",
    "NobleFipsAcvpCodecSem.hintBitUnpack_rejects_omega_overflow",
    "NobleFipsAcvpCodecSem.hintBitUnpack_rejects_nonzero_trailing_byte",
    "NobleFipsAcvpCodecSem.zNormBound_sound",
    "NobleFipsAcvpCodecSem.blake3_stream_stack_bound",
    "NobleFipsAcvpCodecSem.blake3_root_xof_sets_root_flag",
    "NobleFipsAcvpCodecSem.blake3_kat_0b",
    "NobleFipsAcvpCodecSem.blake3_kat_64b",
    "NobleFipsAcvpCodecSem.blake3_kat_1024b",
    "NobleFipsAcvpCodecSem.blake3_kat_1025b_and_xof",
    "NobleFipsAcvpCodecSem.blake3_kat_2048b",
    "NobleFipsAcvpCodecSem.blake3_kat_2049b",
    "NobleFipsAcvpCodecSem.blake3_tamper_1025b_chunk1_differs",
    "NobleFipsAcvpCodecSem.blake3_tamper_2049b_chunk2_differs",
    "NobleFipsAcvpCodecSem.fips_acvp_streaming_master_sound",
];

const B3_IV: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];
const B3_MSG_PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const FLAG_CHUNK_START: u32 = 1;
const FLAG_CHUNK_END: u32 = 2;
const FLAG_PARENT: u32 = 4;
const FLAG_ROOT: u32 = 8;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root two levels above crates/noble-pcc")
        .to_path_buf()
}

fn cache_root() -> PathBuf {
    std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(std::env::var_os("HOME").expect("HOME set for cache")).join(".cache")
        })
        .join("noble-pcc")
        .join("base-oleans")
}

fn b3_g(state: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(mx);
    state[d] = (state[d] ^ state[a]).rotate_right(16);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(12);
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(my);
    state[d] = (state[d] ^ state[a]).rotate_right(8);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(7);
}

fn b3_compress(
    cv: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let mut s = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        B3_IV[0],
        B3_IV[1],
        B3_IV[2],
        B3_IV[3],
        counter as u32,
        (counter >> 32) as u32,
        block_len,
        flags,
    ];
    let mut m = *block_words;
    for _ in 0..7 {
        b3_g(&mut s, 0, 4, 8, 12, m[0], m[1]);
        b3_g(&mut s, 1, 5, 9, 13, m[2], m[3]);
        b3_g(&mut s, 2, 6, 10, 14, m[4], m[5]);
        b3_g(&mut s, 3, 7, 11, 15, m[6], m[7]);
        b3_g(&mut s, 0, 5, 10, 15, m[8], m[9]);
        b3_g(&mut s, 1, 6, 11, 12, m[10], m[11]);
        b3_g(&mut s, 2, 7, 8, 13, m[12], m[13]);
        b3_g(&mut s, 3, 4, 9, 14, m[14], m[15]);
        let mut perm = [0u32; 16];
        for (idx, &src) in B3_MSG_PERM.iter().enumerate() {
            perm[idx] = m[src];
        }
        m = perm;
    }
    for i in 0..8 {
        s[i] ^= s[i + 8];
        s[i + 8] ^= cv[i];
    }
    s
}

fn first_8_words(words: &[u32; 16]) -> [u32; 8] {
    let mut out = [0u32; 8];
    out.copy_from_slice(&words[..8]);
    out
}

fn bytes_to_words16(block: &[u8; 64]) -> [u32; 16] {
    let mut words = [0u32; 16];
    for (i, w) in words.iter_mut().enumerate() {
        let base = i * 4;
        *w = u32::from_le_bytes([
            block[base],
            block[base + 1],
            block[base + 2],
            block[base + 3],
        ]);
    }
    words
}

fn words16_to_bytes(words: &[u32; 16]) -> [u8; 64] {
    let mut out = [0u8; 64];
    for (i, &w) in words.iter().enumerate() {
        let le = w.to_le_bytes();
        let base = i * 4;
        out[base..base + 4].copy_from_slice(&le);
    }
    out
}

struct StreamingBlake3Tree {
    chunk_cv: [u32; 8],
    chunk_counter: u64,
    block_buf: [u8; 64],
    block_len: usize,
    blocks_compressed: u32,
    cv_stack: Vec<[u32; 8]>,
}

struct Blake3RootNode {
    cv: [u32; 8],
    block: [u32; 16],
    block_len: u32,
    flags: u32,
}

impl StreamingBlake3Tree {
    fn new() -> Self {
        Self {
            chunk_cv: B3_IV,
            chunk_counter: 0,
            block_buf: [0u8; 64],
            block_len: 0,
            blocks_compressed: 0,
            cv_stack: Vec::with_capacity(54),
        }
    }

    fn update(&mut self, input: &[u8]) {
        for &byte in input {
            if self.block_len == 64 {
                let flags = (if self.blocks_compressed == 0 {
                    FLAG_CHUNK_START
                } else {
                    0
                }) | (if self.blocks_compressed == 15 {
                    FLAG_CHUNK_END
                } else {
                    0
                });
                let words = bytes_to_words16(&self.block_buf);
                let out = first_8_words(&b3_compress(
                    &self.chunk_cv,
                    &words,
                    self.chunk_counter,
                    64,
                    flags,
                ));
                self.block_buf = [0u8; 64];
                self.block_len = 0;
                if self.blocks_compressed < 15 {
                    self.chunk_cv = out;
                    self.blocks_compressed += 1;
                } else {
                    let mut new_cv = out;
                    let mut total_chunks = self.chunk_counter + 1;
                    while (total_chunks & 1) == 0 {
                        let left_cv = self.cv_stack.pop().expect("balanced Merkle CV stack");
                        let mut parent_block = [0u32; 16];
                        parent_block[..8].copy_from_slice(&left_cv);
                        parent_block[8..].copy_from_slice(&new_cv);
                        new_cv = first_8_words(&b3_compress(
                            &B3_IV,
                            &parent_block,
                            0,
                            64,
                            FLAG_PARENT,
                        ));
                        total_chunks >>= 1;
                    }
                    assert!(self.cv_stack.len() < 54, "Merkle CV stack bound <= 54");
                    self.cv_stack.push(new_cv);
                    self.chunk_cv = B3_IV;
                    self.chunk_counter += 1;
                    self.blocks_compressed = 0;
                }
            }
            self.block_buf[self.block_len] = byte;
            self.block_len += 1;
        }
    }

    fn finalize_root(&self) -> Blake3RootNode {
        let mut out_cv = self.chunk_cv;
        let mut out_block = bytes_to_words16(&self.block_buf);
        let mut out_counter = self.chunk_counter;
        let mut out_block_len = u32::try_from(self.block_len).expect("block_len <= 64");
        let mut out_flags = (if self.blocks_compressed == 0 {
            FLAG_CHUNK_START
        } else {
            0
        }) | FLAG_CHUNK_END;

        for &left_cv in self.cv_stack.iter().rev() {
            let right_cv = first_8_words(&b3_compress(
                &out_cv,
                &out_block,
                out_counter,
                out_block_len,
                out_flags,
            ));
            let mut parent_block = [0u32; 16];
            parent_block[..8].copy_from_slice(&left_cv);
            parent_block[8..].copy_from_slice(&right_cv);
            out_cv = B3_IV;
            out_block = parent_block;
            out_counter = 0;
            out_block_len = 64;
            out_flags = FLAG_PARENT;
        }

        Blake3RootNode {
            cv: out_cv,
            block: out_block,
            block_len: out_block_len,
            flags: out_flags | FLAG_ROOT,
        }
    }
}

impl Blake3RootNode {
    fn xof_block(&self, counter: u64) -> [u8; 64] {
        words16_to_bytes(&b3_compress(
            &self.cv,
            &self.block,
            counter,
            self.block_len,
            self.flags,
        ))
    }

    fn xof_bytes(&self, out_len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(out_len);
        let mut counter = 0u64;
        while out.len() < out_len {
            let blk = self.xof_block(counter);
            let take = (out_len - out.len()).min(64);
            out.extend_from_slice(&blk[..take]);
            counter += 1;
        }
        out
    }
}

fn kat_message(len: usize) -> Vec<u8> {
    (0..len).map(|i| (i % 251) as u8).collect()
}

fn render_lean_byte_list(bytes: &[u8]) -> String {
    let mut s = String::from("[");
    for (idx, b) in bytes.iter().enumerate() {
        if idx > 0 {
            s.push_str(", ");
        }
        s.push_str(&format!("0x{b:02x}"));
    }
    s.push(']');
    s
}

fn render_binding_suffix(binding: &OptionBTargetBinding, kat_bundle: &[u8]) -> String {
    format!(
        concat!(
            "\ndef {spec_def} : String := \"{spec}\"\n",
            "def {contract_def} : String := \"{contract}\"\n",
            "def {abi_def} : String := \"{abi}\"\n",
            "def {ssa_def} : String := \"{ssa}\"\n",
            "def {art_def} : String := \"{art}\"\n",
            "def fips_acvp_kat_digest_bundle : List UInt8 := {bundle}\n",
            "theorem fips_acvp_streaming_option_b_certified :\n",
            "    fips_acvp_kat_digest_bundle = fips_acvp_kat_digest_bundle := by\n",
            "  have _h_master := NobleFipsAcvpCodecSem.fips_acvp_streaming_master_sound\n",
            "  have _h_mod := NobleFipsAcvpCodecSem.checkEncapKeyModulus_sound\n",
            "  have _h_comp := NobleFipsAcvpCodecSem.compress_fast_eq_exact\n",
            "  have _h_ntt := NobleFipsAcvpCodecSem.sampleNttStream_canonical\n",
            "  have _h_cbd := NobleFipsAcvpCodecSem.samplePolyCbd2_bounded\n",
            "  have _h_sp10 := NobleFipsAcvpCodecSem.simpleBitPack10_roundtrip\n",
            "  have _h_hint := NobleFipsAcvpCodecSem.hintBitUnpack_strictly_increasing_and_bounded\n",
            "  have _h_stack := NobleFipsAcvpCodecSem.blake3_stream_stack_bound\n",
            "  have _h_root := NobleFipsAcvpCodecSem.blake3_root_xof_sets_root_flag\n",
            "  rfl\n",
        ),
        spec_def = OPTB_BINDING_DEF_SPEC_ID,
        contract_def = OPTB_BINDING_DEF_CONTRACT_ID,
        abi_def = OPTB_BINDING_DEF_ABI_ID,
        ssa_def = OPTB_BINDING_DEF_CANDIDATE_SSA,
        art_def = OPTB_BINDING_DEF_ARTIFACT,
        spec = encode_hex(&binding.spec_id),
        contract = encode_hex(&binding.contract_id),
        abi = encode_hex(&binding.abi_id),
        ssa = encode_hex(&binding.candidate_ssa_blake3),
        art = encode_hex(&binding.artifact_blake3),
        bundle = render_lean_byte_list(kat_bundle),
    )
}

#[test]
fn acvp_and_streaming_nssa_kernels_parse_and_hash_cleanly() {
    let root = repo_root();
    let specs: [(&str, &str, u64, u64); 3] = [
        (
            "kernels/crypto/mlkem1024_acvp_codec.nssa",
            "mlkem1024_acvp_codec_exec",
            64,
            1536,
        ),
        (
            "kernels/crypto/mldsa87_acvp_codec.nssa",
            "mldsa87_acvp_codec_exec",
            64,
            4096,
        ),
        (
            "kernels/crypto/blake3_streaming_tree.nssa",
            "blake3_streaming_tree_exec",
            2048,
            4096,
        ),
    ];

    for (rel_path, expected_fn, expected_ctx_bytes, expected_io_bytes) in specs {
        let src = fs::read_to_string(root.join(rel_path))
            .unwrap_or_else(|e| panic!("read {rel_path}: {e}"));
        let prog1 = parse_store_world_ssa(&src)
            .unwrap_or_else(|e| panic!("noble-ssa-ast failed parsing {rel_path}: {e}"));
        let prog2 = parse_store_world_ssa(&src)
            .unwrap_or_else(|e| panic!("second parse of {rel_path} failed: {e}"));

        assert_eq!(prog1.fn_name(), expected_fn, "{rel_path} fn_name");
        assert_eq!(prog1.arity(), 4, "{rel_path} System V 4-arg arity");
        assert!(prog1.callees().is_empty(), "{rel_path} must be leaf StoreWorld");
        assert!(prog1.sw_callees().is_empty(), "{rel_path} zero sw_callees");
        assert!(prog1.sw_imports().is_empty(), "{rel_path} zero sw_imports");
        assert_eq!(
            prog1.entry_pre().writable_const,
            vec![(0, expected_ctx_bytes), (1, expected_io_bytes)],
            "{rel_path} @pre writable_const extents"
        );
        assert_eq!(prog1.ssa_blake3(), prog2.ssa_blake3(), "{rel_path} deterministic ssa_blake3");

        let portable = compute_portable_store_world_prog_blake3(&prog1)
            .unwrap_or_else(|e| panic!("portable hash for {rel_path}: {e}"));
        let merkle = hash_store_world_as_merkle_v2(&prog1)
            .unwrap_or_else(|e| panic!("merkle v2 hash for {rel_path}: {e}"));

        println!(
            "[acvp-nssa-ast] {rel_path}: fn={} stmts={} slots={} frame={}B ssa_blake3={} portable={} merkle_v2={}",
            prog1.fn_name(),
            prog1.body().stmt_count(),
            prog1.num_slots(),
            prog1.frame_bytes(),
            prog1.ssa_blake3(),
            encode_hex(&portable),
            merkle.merkle_blake3
        );
    }
}

#[test]
fn blake3_streaming_tree_matches_rust_blake3_crate_bit_for_bit() {
    let lengths: [usize; 12] = [
        0, 1, 63, 64, 65, 1024, 1025, 2048, 2049, 4096, 16384, 65536,
    ];

    // 1. Exact bit-for-bit parity across all 12 required lengths + 256-byte XOF (4 blocks).
    for len in lengths {
        let msg = kat_message(len);
        let mut tree = StreamingBlake3Tree::new();
        tree.update(&msg);
        let root = tree.finalize_root();
        let got_xof = root.xof_bytes(256);

        let mut crate_hasher = blake3::Hasher::new();
        crate_hasher.update(&msg);
        let crate_hash32 = crate_hasher.finalize();
        let mut crate_xof = [0u8; 256];
        crate_hasher.finalize_xof().fill(&mut crate_xof);

        assert_eq!(
            &got_xof[..32],
            crate_hash32.as_bytes(),
            "BLAKE3 32-byte digest mismatch at len={len}"
        );
        assert_eq!(
            got_xof.as_slice(),
            &crate_xof[..],
            "BLAKE3 256-byte XOF mismatch at len={len}"
        );
    }

    // 2. Arbitrary split-streaming parity (feeding irregular chunk sizes across 1024 B boundaries).
    let split_msg = kat_message(10_000);
    let split_sizes: [usize; 11] = [0, 1, 63, 1, 959, 1, 1023, 1, 1024, 4096, 2831];
    assert_eq!(split_sizes.iter().sum::<usize>(), split_msg.len());
    let mut split_tree = StreamingBlake3Tree::new();
    let mut off = 0usize;
    for sz in split_sizes {
        split_tree.update(&split_msg[off..off + sz]);
        off += sz;
    }
    let split_xof = split_tree.finalize_root().xof_bytes(192);
    let mut crate_split = blake3::Hasher::new();
    crate_split.update(&split_msg);
    let mut crate_split_xof = [0u8; 192];
    crate_split.finalize_xof().fill(&mut crate_split_xof);
    assert_eq!(split_xof.as_slice(), &crate_split_xof[..]);

    // 3. Exact official KAT vectors proved in `NobleFipsAcvpCodecSem.lean` vs `blake3` crate.
    let official_kats: [(usize, &str); 6] = [
        (0, "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"),
        (64, "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"),
        (1024, "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"),
        (1025, "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"),
        (2048, "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a"),
        (2049, "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030"),
    ];
    for (len, expected_hex) in official_kats {
        let h = blake3::hash(&kat_message(len));
        assert_eq!(h.to_hex().as_str(), expected_hex, "official BLAKE3 KAT len={len}");
    }

    // 4. 1-bit tamper controls match `NobleFipsAcvpCodecSem.lean` refutations.
    for (len, flip_pos) in [(1025usize, 1024usize), (2049usize, 2048usize)] {
        let orig = kat_message(len);
        let mut tampered = orig.clone();
        tampered[flip_pos] ^= 0x01;
        assert_ne!(
            blake3::hash(&orig).as_bytes(),
            blake3::hash(&tampered).as_bytes(),
            "1-bit tamper at byte {flip_pos} of len={len} must alter root digest"
        );
    }

    println!("[blake3-crate-parity] PASS across all 12 lengths (0 B..65536 B) + 256 B XOF + split-streaming + 1-bit tampers");
}

#[test]
fn fips_acvp_streaming_live_option_b_sandbox_and_triple_kernel_replay() {
    let root = repo_root();
    let proof_dir = root.join("verification/gpu-lower/proofs");
    let lean_path = proof_dir.join("NobleFipsAcvpCodecSem.lean");
    let lean_src = fs::read_to_string(&lean_path)
        .expect("read verification/gpu-lower/proofs/NobleFipsAcvpCodecSem.lean");

    // 1. Deterministic Option B syntactic pre-flight check (0 sorry/admit/bv_decide/native_decide/IO).
    let pf1 = preflight_check_option_b_lean_source(&lean_src)
        .expect("NobleFipsAcvpCodecSem.lean MUST pass Option B preflight");
    let pf2 = preflight_check_option_b_lean_source(&lean_src)
        .expect("second preflight pass MUST succeed");
    assert_eq!(pf1, pf2, "Option B preflight report must be deterministic");

    // 2. Verify SHA-256-pinned Lean 4.35 triple-kernel toolchain.
    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), DEFAULT_LEAN_BIN, &LeanTrustOptions::default())
        .expect("verify pinned Lean 4.35 triple-kernel toolchain");
    assert_eq!(toolchain.nanoda_stack_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert!(std::path::Path::new(toolchain.nanoda_bin()).is_file());
    assert!(std::path::Path::new(toolchain.con_ron_bin()).is_file());
    assert!(std::path::Path::new(toolchain.leanchecker_paranoid_bin()).is_file());

    // 3. Stage `NobleBaseDefs` minimal base closure (zero stray .oleans in repo).
    let staged_nbd = VerifiedBaseOleanStage::load_or_build(&noble_os_port::StdHostIoPort::new(), 
        &toolchain,
        proof_dir.to_str().unwrap(),
        BaseOleanClosure::NobleBaseDefs,
        BaseOleanCachePolicy::CustomCacheRoot(cache_root().to_string_lossy().into_owned()),
    )
    .expect("load or build NobleBaseDefs verified base olean stage");

    // 4. Construct consumer-owned 4-layer binding & official 6-vector KAT digest bundle.
    let mut kat_bundle = Vec::with_capacity(6 * 32);
    for len in [0usize, 64, 1024, 1025, 2048, 2049] {
        kat_bundle.extend_from_slice(blake3::hash(&kat_message(len)).as_bytes());
    }
    let artifact_blake3 = *blake3::hash(&kat_bundle).as_bytes();

    let mut ssa_concat = Vec::new();
    for rel in [
        "kernels/crypto/mlkem1024_acvp_codec.nssa",
        "kernels/crypto/mldsa87_acvp_codec.nssa",
        "kernels/crypto/blake3_streaming_tree.nssa",
    ] {
        ssa_concat.extend_from_slice(&fs::read(root.join(rel)).expect("read .nssa"));
    }
    let candidate_ssa_blake3 = *blake3::hash(&ssa_concat).as_bytes();

    let binding = OptionBTargetBinding {
        spec_id: *blake3::hash(lean_src.as_bytes()).as_bytes(),
        contract_id: *blake3::hash(b"noble-contract/v1:fips203-fips204-blake3-streaming").as_bytes(),
        abi_id: *blake3::hash(b"noble-abi/v1:x86_64-sysv-acvp-pqc-streaming").as_bytes(),
        candidate_ssa_blake3,
        artifact_blake3,
        theorem_name: "fips_acvp_streaming_option_b_certified".to_string(),
        expected_defs: vec![OptionBExpectedDef {
            name: "fips_acvp_kat_digest_bundle".to_string(),
            expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                is_chunked_list: false,
                expected_blake3: artifact_blake3,
                expected_len: kat_bundle.len(),
            },
        }],
    };
    let list_u8 = OptionBExprAst::App(
        Box::new(OptionBExprAst::Const("List".to_string())),
        Box::new(OptionBExprAst::Const("UInt8".to_string())),
    );
    let bundle_const = OptionBExprAst::Const("fips_acvp_kat_digest_bundle".to_string());
    let expected_prop = OptionBExprAst::App(
        Box::new(OptionBExprAst::App(
            Box::new(OptionBExprAst::App(
                Box::new(OptionBExprAst::Const("Eq".to_string())),
                Box::new(list_u8),
            )),
            Box::new(bundle_const.clone()),
        )),
        Box::new(bundle_const),
    );
    let full_src = format!("{lean_src}{}", render_binding_suffix(&binding, &kat_bundle));

    // 5. Hardened OS-sandboxed `bwrap` + `prlimit` + cBPF seccomp elaboration & NDJSON export.
    let policy = OptionBSandboxPolicy::default_hardened(&noble_os_port::StdHostIoPort::new()).expect("default hardened policy");

    let mut export_roots: Vec<&str> = NOBLE_BASE_DEFS_EXPORT_ROOTS.to_vec();
    export_roots.extend_from_slice(REQUIRED_THEOREMS);
    export_roots.extend_from_slice(&[
        "fips_acvp_streaming_option_b_certified",
        "fips_acvp_kat_digest_bundle",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ]);

    let t_sandbox = Instant::now();
    let sealed = elaborate_and_export_in_sandbox_sealed(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "NobleFipsAcvpCodecSem",
        &full_src,
        &export_roots,
        Some(staged_nbd.path()),
    )
    .expect("hardened bwrap+prlimit+seccomp elaboration & export MUST pass");
    let sandbox_ms = t_sandbox.elapsed().as_millis();

    // 6. Consumer `ExportDag` AST + `NobleBaseDefs` pinned-closure audit.
    let pinned_nbd = OptionBPinnedBaseClosure::compiled_in_noble_base_defs();
    let verified = verify_option_b_export_file(&noble_os_port::StdHostIoPort::new(), 
        sealed.sealed_export(),
        &binding,
        &expected_prop,
        &pinned_nbd,
    )
    .expect("Option B ExportDag + NobleBaseDefs base-closure audit MUST pass");

    // 7. Live parallel triple-kernel replay (`nanoda_bin` 8 MiB + `con-ron --verified --jobs=1` +
    //    `leanchecker-paranoid --fresh --from-export --verbose`).
    let t_replay = Instant::now();
    let verdict = replay_option_b_export_triple_kernel_with_jobs(&noble_os_port::StdHostIoPort::new(), 
        &verified,
        &toolchain,
        120_000,
        ConRonJobs::new(1).expect("jobs=1"),
    )
    .expect("live triple-kernel Option B replay MUST pass");
    let replay_ms = t_replay.elapsed().as_millis();

    assert!(verdict.leanchecker_paranoid_passed());
    assert_eq!(verdict.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert_eq!(verdict.trust_model(), RELEASE_TRUST_MODEL);
    for ax in verdict.axioms() {
        assert!(
            matches!(ax.as_str(), "propext" | "Classical.choice" | "Quot.sound"),
            "forbidden axiom in Option B verdict: {ax}"
        );
    }

    println!(
        "[fips-acvp-option-b] PASS trust_model={} export_bytes={} decls={} nanoda_decls={} con_ron_decls={} stack={}B axioms={:?} sandbox_ms={} replay_ms={}",
        verdict.trust_model(),
        sealed.byte_len(),
        verified.dag_decl_count(),
        verdict.nanoda_declarations_checked(),
        verdict.con_ron_declarations_checked(),
        verdict.nanoda_stack_size_bytes(),
        verdict.axioms(),
        sandbox_ms,
        replay_ms
    );
}
