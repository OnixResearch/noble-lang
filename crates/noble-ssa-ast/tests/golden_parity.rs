#![forbid(unsafe_code)]
//! Golden parity, alpha-invariance, fail-closed negative control, and TCB source-hygiene tests
//! for `noble-ssa-ast`.
//!
//! Every `(path, expected_ssa_blake3, expected_merkle_v2_blake3)` tuple in `GOLDEN_KERNELS` was
//! cross-verified bit-for-bit against `crates/noble-ssa` (`parse_store_world_ssa` +
//! `hash_store_world_as_merkle_v2`) across all 15 `kernels/crypto/*.nssa` and all 31 leaf
//! `kernels/os/*.nssa` production kernels.

use std::fs;
use std::path::PathBuf;

use noble_ssa_ast::{
    compute_portable_store_world_prog_blake3, hash_store_world_as_merkle_v2,
    hash_store_world_as_merkle_v2_with_alias, parse_store_world_ssa,
    parse_store_world_ssa_with_resolver, AstError, Blake3Hex, BuiltinCalleeKind, CalleeLookup,
    ResolvedBuiltinCallee, ResolvedSwImport, ResolvedSwTarget, StoreWorldEntryPre,
};

const GOLDEN_KERNELS: &[(&str, &str, &str)] = &[
    ("kernels/crypto/chacha20_block.nssa", "fd01302fcc957977cc04fd68fd5a8e70cb242fad102d88ba54a3755a554eb2dd", "244d4e8efdc4018e896f610a22a9d910a9b9d94994f43a74a91a67eefd523d08"),
    ("kernels/crypto/chacha20_poly1305_aead.nssa", "e18679a2c4cf0f5d0758164434b3b8843769590d5073ceb2e47ebdc2defe724a", "9e94ec2ec12e584eb60b7be45f738fd89f39cd3356b89df5b1c512c7dc987ea5"),
    ("kernels/crypto/keccak_f1600.nssa", "6c0404f02969ef520ef3e4a46057e2b787b4e0c40b4604122f1ab2fbaaf32096", "0bd73818985fcc45d2b55aba7b48b05bb77daa30d1f96f56d034401972990a6e"),
    ("kernels/crypto/lms_ct_root_eq.nssa", "2c65104ee83f41cbf122e74224420715af3dc3826a127ecd5e9fb9becfc24ac1", "28fca8007b181f974d8519a6826a0c1520869b6a3dcec0625af8ddd54c30da9c"),
    ("kernels/crypto/lms_verify.nssa", "ababef92db41cf333497dc43cefcf703b9e5c44bb7d7981aa02ad9564e409314", "fe2830d9e817110cd32df5977105c779b159ee76dc40bc4e46be0dbbae4261a5"),
    ("kernels/crypto/ml_dsa87_ntt.nssa", "5fd3ed0e30362091027af782f2ff064edaa405fd54f4cd1d4b8ba972e99b907c", "19a2bfb6bd0c44758984baeefba2ee1dbf5e804e2d5584d5cd921a148f24a198"),
    ("kernels/crypto/ml_dsa87_ntt_fast.nssa", "cf49d87b7c372c18ec1ee3789d9c667d63d08bda47d56c37d5df996ea554d441", "67669f3f1c59ac4ee2913ee36fb2b5d2571be40c75f55324d85502c88ff5cb54"),
    ("kernels/crypto/ml_dsa87_poly.nssa", "e0687c9bb6ed6f4c002de09b4e85afc32553329cf1787f2d721918f282309d32", "35844cf01cfbe5e7194f5fd33500e8192ca67f7037a8e2ed720d160b9cdf3a45"),
    ("kernels/crypto/ml_dsa87_verify_gate.nssa", "2da0694e96e6ef6ec25715bc4c52134d3040a44b9aa20ab3ac15a2a9c221ac02", "e47b867eb3ba2857b48aacc187cee48af8a9af64e8b1413d2e3c3ef573a1cca6"),
    ("kernels/crypto/mlkem1024_ct_select.nssa", "cfd0d8c39eafb97b3a013ea7b4c37bbc98da0a8002cf9bb128cb38983dfbf262", "cf18bf372cc5a814931c262f0c27c0a11672f15aafe35a909b7ef9a7b67e92f2"),
    ("kernels/crypto/mlkem1024_ntt.nssa", "1fd016f76070bdba11de70dc3f31cfc77112f02f6e70b9fa54ea8b5c3d4c9654", "55c147f7beabfa54152b3b57fe85752a6c8167f57f42ddf10bbbc3f16f672a67"),
    ("kernels/crypto/mlkem1024_ntt_fast.nssa", "70d83c2fcbba1883a66fa1c67cec9b4772b3f63266be142cebf2ab7867a79cf5", "74a3fefdc7399de17e6d1fd4fdbd46bdf5a7a964818501b553ad4130fa9f6edb"),
    ("kernels/crypto/mlkem1024_poly.nssa", "5f6ba8f48d3e850a7bb21bf3d7577881041cb92f0e356b01e0ae2f63c8fcdc78", "16be628cc0df24a34db694bab1d15d4a0610a37e40fb69020ea825403b51d213"),
    ("kernels/crypto/poly1305_mac.nssa", "72a0710d0d85e0b3f594b4a6b335406c85aa2066a9b0d7b4c4ec09212e502a27", "cf77f20900db81e0d08e6b62833ba204408e5ed06b835b0c145fa67b2e2a1aa2"),
    ("kernels/crypto/rfc8439_ct_verify.nssa", "9d146e19f9f7855c56e6cff52c548c3f31cc6181abd42fd683378e56d4845a37", "771cf7e9314481ed32c9065c1d63360286337075594e5c4a6af1c3ee55f0112f"),
    ("kernels/os/os_aead_chacha.nssa", "b2574118e25822f8ef021f3d83bde6ae80c1037a564b1fffaf4eff52ef6136d6", "93bdbfc7f45cdca067064199dc4ca845a1783320c89201456a47f0966f27213d"),
    ("kernels/os/os_bao_stream.nssa", "5f136a45d8355303c7a28c177e5e4751af21018f83af52d85a18f336ddb6505e", "31d069d5a1286cb71eaba312e65128a34d7570ccec04324a8edee351579f6187"),
    ("kernels/os/os_blake3_auth.nssa", "7a3d4ed30d84faee8d69b860c213ef9224902071f3cceeb989b6beb2849757bf", "2a667e5bcfea8e03f3fe49acf9600e81f858972bb379cbf741d108389c9fa0a2"),
    ("kernels/os/os_cafs_engine.nssa", "0ca4ca8e6521ea6519b844341acbff9d991d62fe7877082c682b05941b55b73e", "26604988568771a88969cab7e5553fde54fb171330f44066b0ba7008e84c8841"),
    ("kernels/os/os_cap_arena.nssa", "8d17960fd0d1fb3276e37d6cde59e11190df2e8b2a4871358204e5dba329faef", "7c510112f2ad275376eec796c35f2a0d1032ba78fb42bc82978994fd73c3fe16"),
    ("kernels/os/os_cont_suspend.nssa", "36cb99c08643f61ad5764e00bb0dd50a42165e9efb1521fa89fbf3a29ccda753", "0c70b1c01d845507c82221afb3ee243d2c1189caa0491d06fb5d772a068c4748"),
    ("kernels/os/os_curve25519_id.nssa", "a34557ae85cf069d92e19da146701423e39f6305abdbdbf19f5759ac9ad536cc", "ddaf1e07eb2464d5adc836619f24c0e6cff0f91aff4bd9b3a324a54d4c8e1d2e"),
    ("kernels/os/os_gossip_peer.nssa", "d160ae62254955e39f067f82157ffbc2eea1204b7019094ce0379e754bb16ca0", "c20c1dc950edec4b6f0dd9e3ccbc6ac3398526e372632d1e31ea312eba42c58d"),
    ("kernels/os/os_gpu_compositor.nssa", "f6de613fb347c3a26710959f7ccb4821e01c4c902375d329e3d0525c395503c6", "80631f6f98243671efde0660d79819516a63689c2e750a711728e054c6857aa2"),
    ("kernels/os/os_gpu_compositor_auth.nssa", "00f6971f7a3b3c4087558a4eceda6f634b3f970f49b5c0d0f874ea3cda340791", "950da77bf7a6904a57551b0a010eed0fc7d1b424a40912bfe7c9cb6f410ac665"),
    ("kernels/os/os_http1_router.nssa", "ab3fbbd135a00d91ac1740e0390d1ae8ed5c56b470b9f44a38a9c6f0c0bba3cb", "97c995b4792c8525ce4639253d0bc8b9bed05516da6894da315a0cd804ab2ca9"),
    ("kernels/os/os_kv_engine.nssa", "f004195eebaae2685e5ab5d3b29a8ac9f0106c6a8017e88988fa5aed65ccd385", "5e97b398023674afe0a94a84367bcc267bbe0e071fa6e6f67bcbcb0d7364d1eb"),
    ("kernels/os/os_linear_ring.nssa", "d868989b90381c69b07fff82d0b4fa173b17a8c99dddacae47cc002c00a0e556", "c8373c345dcbb8913ee1150b97ed7086e0c0a1de00cf7ed7e9323df4d79ab8ac"),
    ("kernels/os/os_merkle_cafs.nssa", "90f5ba42eb511578779ade1f30007ec643360362c3cf522b65d62d209e2edf5a", "98f521f787eb278c45340e952c6befd3b0cc8fa5b909730ff38c4f71603d42a8"),
    ("kernels/os/os_mesh_proto.nssa", "f722349c59519563296d9f6efa98b06f00df8504211947b929958a89c359bd2c", "b61418710589797429aefc999aee2fc75180cb314285793001ecb56072c2fb26"),
    ("kernels/os/os_napi_dma_ring.nssa", "e1e0185be5f76c744fc9d72fc165c06efbaf55c69ebae935ecbe0f45a48ab964", "723e1ea8d0544c7b679706ff32edd717f86e423f908d2ea34358ae178c93a580"),
    ("kernels/os/os_net_frame.nssa", "79ad560fb0464774f0e8320e85869932d1be8ae3e9a02cb65f423e6298d48591", "f0756a48ed057b5aa0a74aa0225ef9ab8bc14a653d24c7531cae60cb97c3996b"),
    ("kernels/os/os_nvme_boot_init.nssa", "c38f73dd8f598f2c0038cb7082b2c78b00fad2dfcda3d1f51e0610c009a810af", "adf54899702d247cb5cee15ecde2c1b6314b22f61b8187df4a1d6152f4029211"),
    ("kernels/os/os_nvme_queue.nssa", "2d959111ddee38ad8775ae533dc5d61a453de1d99e3e48aa1310df1704667698", "52978f1f311d1ceaec87504b5e13d1216f0cd2a5dd57a762c633f27355390f6d"),
    ("kernels/os/os_nvme_queue_v2.nssa", "ecaddc94e8dd7c755b5c2ecad5b1a890234c5a97c9d30f540f890aa7a924efa6", "0a7daea07df58ccf0e80d7fa2870c170c18c658093e5111710143b4eadf5de0e"),
    ("kernels/os/os_nvme_queue_v2_ai_b.nssa", "7943cda3460a53b7e4e9329d148c7a78091f7abca3e6bbcae0c493dd59634317", "c2daeed2c3df611640fb3f798753f5c470f1e1d06674e5bef52222d51ff64caf"),
    ("kernels/os/os_pddb_aead.nssa", "83c5a0f992f56777488b50ebe0b399548c8f4e89da084088c6879f4ac75dab9e", "3c382e355f7cb43946a4cb1e8e891e458eacef4ec6454554ca39fcec63578750"),
    ("kernels/os/os_pddb_basis.nssa", "63454a7c176b7e059b9aa9a1e7aa27f67e8814f1d5b7f390753786f476674915", "54fb182485d3bf3a10efb63f12ac202e362ec5e57c7bca7c285973bbfb8a38ac"),
    ("kernels/os/os_quic_tls13.nssa", "432cffc76fa4a5a5d73845006bacfd60fa74631349218f039159ee1ae4bd1ef6", "db221ed1b210b568514600d57d70cb6257a19184dd1756f6266d2c302f5c50e3"),
    ("kernels/os/os_sandbox_policy.nssa", "98db7e64aaacfd0a1ee32e81242529453000a99ba9062fb7257763cdc41c9cac", "3ba2383394c1cfffef08f10764419e61fba54d197109e9fef141c1a49ae4a0e2"),
    ("kernels/os/os_shell_parse.nssa", "b75e9c809a1d117f9ea824ae5a29df65aa1dc2115944f42c223089aa2e6b72d0", "f58cdac4be02582db2738a0895608e6d4ba357f6e1c81d5e1b4474f3f3184999"),
    ("kernels/os/os_sip_exec.nssa", "cb0e2378e2db1a40f4d21d9d5c25c3add0c6a6ef42ee08706949b06478c1db5f", "072854393fda2d7d5fe1e56baa4291c337723f1c7ce3806a56971c6a52ee7dcd"),
    ("kernels/os/os_smp_sched.nssa", "277666d0f075b4910cc712c15b5e22a0b711d390031debce6c96f036f5493975", "27f3d467762debcf68faa1fe745cad520c1f836b7153ac8c09ee027df17dc6af"),
    ("kernels/os/os_virtio_blk_ring.nssa", "30f315651bdc8ecb6d2e1134f623e3aeaf57bb2a26b478884e8d69873b569a49", "3d9b1d4f46a7f0c7eda1da66f927713b62576dfe4a355f23713c4ebf958993c0"),
    ("kernels/os/os_wasi_cap_bridge.nssa", "70b5e00480dc1ee0391b816c8b1a93831e7f26814261fc74b4d430960cac9991", "8e5b3a658b404b251dd5c1979cbd28ca07225a5ab2b21b89a6150316964d9e12"),
    ("kernels/os/os_xous_ipc.nssa", "cccfccee43520f035747f8552c8ffb7afc512019008e1316906b343f93e7a59b", "4df3e5193cc0f3d52384988950b63a338cbc2b7d37f09df7657f32fca417a537"),
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

#[test]
fn golden_parity_all_46_crypto_and_os_kernels() {
    let root = repo_root();
    assert_eq!(GOLDEN_KERNELS.len(), 46);
    for &(rel_path, expected_ssa_b3, expected_merkle_v2) in GOLDEN_KERNELS {
        let src = fs::read_to_string(root.join(rel_path))
            .unwrap_or_else(|e| panic!("failed reading {rel_path}: {e}"));
        let prog = parse_store_world_ssa(&src)
            .unwrap_or_else(|e| panic!("failed parsing {rel_path}: {e}"));
        assert_eq!(
            prog.ssa_blake3(),
            expected_ssa_b3,
            "ssa_blake3 mismatch on {rel_path}"
        );
        let node = hash_store_world_as_merkle_v2_with_alias(&prog, Some(rel_path))
            .unwrap_or_else(|e| panic!("merkle v2 failed on {rel_path}: {e}"));
        assert_eq!(
            node.merkle_blake3.as_str(),
            expected_merkle_v2,
            "merkle_v2_blake3 mismatch on {rel_path}"
        );
        node.verify_digest()
            .unwrap_or_else(|e| panic!("verify_digest failed on {rel_path}: {e}"));
        let _portable = compute_portable_store_world_prog_blake3(&prog)
            .unwrap_or_else(|e| panic!("portable hash failed on {rel_path}: {e}"));
    }
}

#[test]
fn alpha_renaming_and_comment_invariance() {
    let src_a = r#"
// original kernel with descriptive names
@pre writable_const 0 64
fn alpha_one(buf.u8 %buf, %n: i64) -> i64 {
  %zero = const 0
  %v = buf.load.u64 %buf, %zero
  %res = i64.add %v, %n
  buf.store.u64 %buf, %zero, %res
  ret %res
}
"#;
    let src_b = r#"
@pre writable_const 0 64
fn completely_different_name(buf.u8 %p0, %k1: i64) -> i64 {
  %c = const 0
  %x = buf.load.u64 %p0, %c
  %y = i64.add %x, %k1
  buf.store.u64 %p0, %c, %y
  ret %y
}
"#;
    let pa = parse_store_world_ssa(src_a).expect("parse src_a");
    let pb = parse_store_world_ssa(src_b).expect("parse src_b");
    assert_eq!(pa.ssa_blake3(), pb.ssa_blake3());
    assert_eq!(
        hash_store_world_as_merkle_v2(&pa).expect("ma").merkle_blake3,
        hash_store_world_as_merkle_v2(&pb).expect("mb").merkle_blake3
    );
    assert_eq!(
        compute_portable_store_world_prog_blake3(&pa).expect("pa"),
        compute_portable_store_world_prog_blake3(&pb).expect("pb")
    );
}

#[test]
fn fail_closed_negative_controls() {
    let uninit = r#"
fn bad_uninit(%a: i64) -> i64 {
  if %a {
    %x = const 1
  }
  ret %x
}
"#;
    assert_eq!(
        parse_store_world_ssa(uninit).expect_err("uninit must fail").code,
        "E_SW_UNINIT_VAR"
    );

    let trailing = r#"
fn bad_trailing(%a: i64) -> i64 {
  ret %a
}
fn second(%b: i64) -> i64 { ret %b }
"#;
    assert_eq!(
        parse_store_world_ssa(trailing).expect_err("trailing must fail").code,
        "E_SW_TRAILING_SOURCE"
    );

    let after_ret = r#"
fn bad_after_ret(%a: i64) -> i64 {
  ret %a
  %dead = const 7
}
"#;
    assert_eq!(
        parse_store_world_ssa(after_ret).expect_err("after ret must fail").code,
        "E_SW_UNREACHABLE_AFTER_RET"
    );

    let break_outside = r#"
fn bad_break(%a: i64) -> i64 {
  break_if %a
  ret %a
}
"#;
    assert_eq!(
        parse_store_world_ssa(break_outside).expect_err("break outside loop must fail").code,
        "E_SW_BREAK_OUTSIDE_LOOP"
    );

    let mut deep = String::from("fn too_deep(%a: i64) -> i64 {\n");
    for _ in 0..66 {
        deep.push_str("  if %a {\n");
    }
    for _ in 0..66 {
        deep.push_str("  }\n");
    }
    deep.push_str("  ret %a\n}\n");
    assert_eq!(
        parse_store_world_ssa(&deep).expect_err("deep nesting must fail").code,
        "E_SW_NESTING_TOO_DEEP"
    );

    // P3-16: reject signed hex/decimal immediates with leading `+` and negative @pre arg indices.
    for bad_imm_src in [
        "fn f(%a: i64) -> i64 {\n  %x = const 0x+10\n  ret %x\n}\n",
        "fn f(%a: i64) -> i64 {\n  %x = const -+5\n  ret %x\n}\n",
        "fn f(%a: i64) -> i64 {\n  %x = const +5\n  ret %x\n}\n",
        "@pre readable_const -0 16\nfn f(buf.u8 %a) -> i64 {\n  ret 0\n}\n",
    ] {
        assert_eq!(
            parse_store_world_ssa(bad_imm_src)
                .expect_err("signed `+` immediate or negative @pre arg index must fail")
                .code,
            "E_SW_PARSE"
        );
    }

    // P1-26a: verify_digest rejects spoofed structured fields in noble-ssa-ast::StoreWorldMerkleNode.
    let ok_prog = parse_store_world_ssa("fn ok(%a: i64) -> i64 {\n  ret %a\n}\n").expect("ok");
    let clean_node = hash_store_world_as_merkle_v2(&ok_prog).expect("merkle");
    clean_node.verify_digest().expect("clean node");
    let mut bad_arity = clean_node.clone();
    bad_arity.arity = bad_arity.arity.saturating_add(1);
    assert_eq!(
        bad_arity.verify_digest().expect_err("spoofed arity").code,
        "E_SW_MERKLE_HEADER_MISMATCH"
    );
}

struct MockResolver;

impl CalleeLookup for MockResolver {
    fn resolve_builtin(
        &self,
        hash_selector: &str,
        arity: usize,
        callee_idx: usize,
    ) -> Result<ResolvedBuiltinCallee, AstError> {
        let hex = Blake3Hex::parse(hash_selector)?;
        Ok(ResolvedBuiltinCallee {
            callee_idx,
            builtin_kind: BuiltinCalleeKind::Fnv1aHashU8,
            canonical_name: "fnv1a_hash_u8".to_string(),
            arity,
            static_stack_bytes: 0,
            ssa_blake3: hex.clone(),
            raw_text_blake3: hex,
        })
    }

    fn resolve_sw(
        &self,
        hash_selector: &str,
        arity: usize,
        callee_idx: usize,
    ) -> Result<ResolvedSwTarget, AstError> {
        let hex = Blake3Hex::parse(hash_selector)?;
        let mut pre = StoreWorldEntryPre::default();
        pre.writable_const.push((0, 64));
        Ok(ResolvedSwTarget::V2Import(ResolvedSwImport {
            callee_idx,
            diagnostic_label: "mock_sw".to_string(),
            import_id_hex: hex,
            depth: 1,
            arity,
            static_stack_bytes: 64,
            entry_pre: pre,
        }))
    }
}

#[test]
fn call_sw_writable_escape_guard_and_resolution() {
    let h = "a".repeat(64);
    let escaped = format!(
        "@pre readable_const 0 64\nfn no_write(buf.u8 %p) -> i64 {{\n  %r = call_sw @child#{h}(%p)\n  ret %r\n}}\n"
    );
    assert_eq!(
        parse_store_world_ssa_with_resolver(&escaped, &MockResolver)
            .expect_err("mutating call_sw without writable extent must fail")
            .code,
        "E_SW_WRITABLE_EXTENT_ESCAPE"
    );

    let ok_src = format!(
        "@pre writable_const 0 64\nfn with_write(buf.u8 %p) -> i64 {{\n  %r = call_sw @child#{h}(%p)\n  ret %r\n}}\n"
    );
    let prog = parse_store_world_ssa_with_resolver(&ok_src, &MockResolver).expect("valid call_sw");
    assert_eq!(prog.sw_imports().len(), 1);
    assert_eq!(prog.depth(), 2);
    let node = hash_store_world_as_merkle_v2(&prog).expect("merkle v2");
    node.verify_digest().expect("digest ok");
}

#[test]
fn source_hygiene_zero_unsafe_allow_command_or_bool_params() {
    let src_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut file_count = 0usize;
    for entry in fs::read_dir(&src_dir).expect("read src/") {
        let path = entry.expect("dir entry").path();
        if path.extension().and_then(|s| s.to_str()) != Some("rs") {
            continue;
        }
        file_count += 1;
        let text = fs::read_to_string(&path).expect("read .rs");
        assert!(text.contains("#![forbid(unsafe_code)]"), "missing forbid(unsafe_code) in {}", path.display());
        for (idx, line) in text.lines().enumerate() {
            let code = match line.find("//") {
                Some(pos) => &line[..pos],
                None => line,
            };
            assert!(!code.contains("#[allow("), "forbidden #[allow(...)] at {}:{}", path.display(), idx + 1);
            assert!(!code.contains("Command::new"), "forbidden Command::new at {}:{}", path.display(), idx + 1);
            assert!(!code.contains("std::process"), "forbidden std::process at {}:{}", path.display(), idx + 1);
            assert!(!code.contains("unsafe "), "forbidden unsafe keyword at {}:{}", path.display(), idx + 1);
            let trimmed = code.trim();
            if trimmed.starts_with("fn ") || trimmed.starts_with("pub fn ") || trimmed.starts_with("pub const fn ") {
                if let Some(paren_start) = trimmed.find('(') {
                    if let Some(paren_end) = trimmed[paren_start..].find(')') {
                        let params = &trimmed[paren_start..paren_start + paren_end];
                        assert!(
                            !params.contains(": bool"),
                            "forbidden raw bool param at {}:{}: {trimmed}",
                            path.display(),
                            idx + 1
                        );
                    }
                }
            }
        }
    }
    assert_eq!(file_count, 7);
}

#[test]
fn builtin_resolver_and_sw_import_id_and_pcc_types_parity() {
    use noble_ssa_ast::{
        bytes_to_hex, hash_pcc_ssa_source, hash_pcc_text_bytes, validate_carrier_fn_name,
        validate_carrier_ssa_ident, BuiltinCalleeResolver, OwnedEffectSet, ParamContractKind,
        PermitProductionSpec, PortableSwContract, SwImportId,
    };
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    // Resolve fnv1a_hash_u8 by ssa_blake3 prefix
    let src = "\
@pre readable_slice 0 1 1024
fn call_fnv1a(buf.u8 %buf, %n: i64) -> i64 {
  %h = call @fnv1a_hash_u8#8e0f023e72f4(%buf, %n)
  ret %h
}
";
    let prog = parse_store_world_ssa_with_resolver(src, &resolver).expect("parse builtin call");
    assert_eq!(prog.callees().len(), 1);
    assert_eq!(prog.callees()[0].builtin_kind, BuiltinCalleeKind::Fnv1aHashU8);

    // Derive SwImportId from parsed leaf program (alpha-invariant)
    let leaf_a = "\
@pre writable_const 0 8
fn leaf_a(buf.u8 %buf, %delta: i64) -> i64 {
  %z = const 0
  %v = buf.load.u64 %buf, %z
  %r = i64.add %v, %delta
  buf.store.u64 %buf, %z, %r
  ret %r
}
";
    let leaf_b = "\
@pre writable_const 0 8
fn leaf_renamed(buf.u8 %ptr, %inc: i64) -> i64 {
  %zero = const 0
  %cur = buf.load.u64 %ptr, %zero
  %out = i64.add %cur, %inc
  buf.store.u64 %ptr, %zero, %out
  ret %out
}
";
    let pa = parse_store_world_ssa(leaf_a).expect("parse leaf_a");
    let pb = parse_store_world_ssa(leaf_b).expect("parse leaf_b");
    let spec_id = Blake3Hex::parse(&noble_ssa_ast::blake3_domain(
        "noble-sw-store-portable-spec/v1",
        &compute_portable_store_world_prog_blake3(&pa).expect("portable hash"),
    ))
    .expect("spec_id");
    let contract = PortableSwContract {
        spec_id,
        contract_name: "noble-sw-store-canonical-contract/v1".to_string(),
        arity: 2,
        param_kinds: vec![
            ParamContractKind::WritableBuffer { byte_len: 8 },
            ParamContractKind::Scalar,
        ],
        entry_pre: pa.entry_pre().clone(),
        produces_permit: PermitProductionSpec::None,
        consumes_permit: None,
    };
    let effects = OwnedEffectSet::default();
    let id_a = SwImportId::derive(&pa, &contract, &effects).expect("derive id_a");
    let id_b = SwImportId::derive(&pb, &contract, &effects).expect("derive id_b");
    assert_eq!(id_a, id_b, "SwImportId MUST be alpha-invariant across renames");
    assert_eq!(id_a.to_hex().len(), 64);

    assert_eq!(bytes_to_hex(&[0xde, 0xad, 0xbe, 0xef]), "deadbeef");
    assert_eq!(hash_pcc_text_bytes(b"\xc3").len(), 64);
    assert_eq!(hash_pcc_ssa_source(leaf_a).len(), 64);
    validate_carrier_fn_name("valid_fn_1").expect("valid fn");
    validate_carrier_ssa_ident("%x0").expect("valid ssa ident");
    assert!(validate_carrier_fn_name("1bad").is_err());
    assert!(validate_carrier_ssa_ident("no_pct").is_err());
}
