//! Real Lean 4.35 end-to-end tests for `.npkg` v3 code-bound admission (audit findings C1, C2,
//! H1, M1, M2).
//!
//! A fat x86-64 + AArch64 package carries two theorems whose statements mention the exact symbol
//! bytes through `NobleCodeBind.x86Code` / `NobleCodeBind.a64Code`. The consumer derives its
//! meaning pins from its own specification build (semantics plus placeholder code defs, no
//! proof) and admits the package only when every theorem is about the package's RX bytes and
//! every definition the statements reach matches the specification.
//!
//! `x86ZeroRet` / `a64ZeroRet` are test-fixture semantics, not ISA models: they exist to exercise
//! the binding, not to prove anything about real instruction behaviour.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_pcc_elf_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_AARCH64, EM_X86_64,
    ET_DYN, EV_CURRENT,
};

use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3,
    verify_binary_delta_export_with_code_binding, BaseCheckpointRoots, BaseEnvCheckpoint,
    DeltaCodeBinding, DeltaVerifyPolicy, KernelCheckLimits, KernelEvalMode,
    E_DELTA_CODE_BINDING_MISMATCH, E_DELTA_CODE_NOT_REFERENCED,
};
use noble_verify_core::npkg_core::{
    NpkgAuthVerdict, NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit, verify_npkg_v3_and_replay_nld1, verify_npkg_v3_structural_bytes,
    NpkgExecArch, NpkgV3AdmissionPolicy, NpkgV3Auth, NpkgV3ErrorKind, NpkgV3ReplayPolicy,
    ReleaseKeyCustodyProfile, E_NPKG_V3_BINDING_REQUIRED, E_NPKG_V3_CODE_BINDING_MISMATCH,
    E_NPKG_V3_EXEC_ARCH_ABSENT, E_NPKG_V3_MEANING_CLOSURE_MISMATCH, E_NPKG_V3_UNAUTHENTICATED,
    E_NPKG_V3_UNBOUND_STATEMENT,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::pqc_lms::{
    shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
};
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};

const X86_CODE: [u8; 3] = [0x31, 0xc0, 0xc3]; // xor eax, eax ; ret
const A64_CODE: [u8; 8] = [0x00, 0x00, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6]; // mov x0, #0 ; ret
const A64_OFFSET: usize = 8;
const SYMBOL: &str = "noble_zero_ret";
const X86_ROOT: &str = "NobleCodeBind.x86_code_returns_zero";
const A64_ROOT: &str = "NobleCodeBind.a64_code_returns_zero";

const BASE_SRC: &str = r#"
/-- Anchors the `Init` closure the fixtures use (List, UInt8, Option, Nat, decidable equality). -/
def codeBindBaseAnchor (xs : List UInt8) : Option Nat :=
  if xs = [0x00] then some 0 else none

theorem code_bind_base_anchor_thm : codeBindBaseAnchor [0x00] = some 0 := by decide
"#;

const SEMANTICS_SRC: &str = r#"
/-- Test-fixture semantics (not an ISA model): `some 0` for `xor eax, eax; ret`, else `none`. -/
def x86ZeroRet (code : List UInt8) : Option Nat :=
  if code = [0x31, 0xC0, 0xC3] then some 0 else none

/-- Test-fixture semantics (not an ISA model): `some 0` for `mov x0, #0; ret`, else `none`. -/
def a64ZeroRet (code : List UInt8) : Option Nat :=
  if code = [0x00, 0x00, 0x80, 0xD2, 0xC0, 0x03, 0x5F, 0xD6] then some 0 else none
"#;

/// Lean 4.35 `bin` directory (with `lean` and `leanexport`): `NOBLE_LEAN_BIN_DIR`, else the
/// first `PATH` entry that holds `lean`.
fn lean_bin_dir() -> String {
    if let Some(dir) = std::env::var("NOBLE_LEAN_BIN_DIR")
        .ok()
        .filter(|d| !d.trim().is_empty())
    {
        return dir;
    }
    std::env::var_os("PATH")
        .and_then(|paths| std::env::split_paths(&paths).find(|dir| dir.join("lean").is_file()))
        .map(|dir| dir.to_string_lossy().into_owned())
        .expect(
            "Lean 4.35 not found: set NOBLE_LEAN_BIN_DIR or put `lean` and `leanexport` on PATH",
        )
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(tag: &str) -> Self {
        let pid = std::process::id();
        let digest = blake3::hash(format!("noble-code-binding-{tag}-{pid}").as_bytes());
        let dir = std::env::temp_dir().join(format!(
            "noble-codebind-{tag}-{pid}-{}",
            &digest.to_hex()[..12]
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn path_env(bin: &str) -> String {
    format!("{bin}:{}", std::env::var("PATH").unwrap_or_default())
}

fn compile_module(dir: &Path, module: &str, source: &str) {
    let bin = lean_bin_dir();
    let src = dir.join(format!("{module}.lean"));
    std::fs::write(&src, source).expect("write lean source");
    let out = Command::new(format!("{bin}/lean"))
        .env("PATH", path_env(&bin))
        .env("LEAN_PATH", dir)
        .arg("-R")
        .arg(dir)
        .arg("-o")
        .arg(dir.join(format!("{module}.olean")))
        .arg(&src)
        .output()
        .expect("run lean 4.35");
    assert!(
        out.status.success(),
        "lean 4.35 compile failed for {module}:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn export_roots(dir: &Path, module: &str, roots: &[&str]) -> String {
    let bin = lean_bin_dir();
    let mut cmd = Command::new(format!("{bin}/leanexport"));
    cmd.env("PATH", path_env(&bin))
        .env("LEAN_PATH", dir)
        .arg(module)
        .arg("--");
    for root in roots {
        cmd.arg(root);
    }
    let out = cmd.output().expect("run leanexport 4.35");
    assert!(
        out.status.success(),
        "leanexport 4.35 failed for {module}:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("leanexport output is UTF-8")
}

fn module_src(x86_semantics: &str, x86_code: &str, a64_code: &str, theorems: bool) -> String {
    let mut src = String::from("import CodeBindBase\n\nnamespace NobleCodeBind\n");
    src.push_str(x86_semantics);
    src.push_str(&format!("\ndef x86Code : List UInt8 := {x86_code}\n"));
    src.push_str(&format!("def a64Code : List UInt8 := {a64_code}\n"));
    if theorems {
        src.push_str(
            "\ntheorem x86_code_returns_zero : x86ZeroRet x86Code = some 0 := by decide\n\
             theorem a64_code_returns_zero : a64ZeroRet a64Code = some 0 := by decide\n",
        );
    }
    src.push_str("\nend NobleCodeBind\n");
    src
}

fn limits() -> KernelCheckLimits {
    KernelCheckLimits {
        max_steps: 20_000_000,
        max_depth: 512,
        max_expr_nodes: 1_000_000,
        max_decls: 100_000,
    }
}

struct Fixture {
    checkpoint: BaseEnvCheckpoint,
    spec_nld1: Vec<u8>,
    honest_nld1: Vec<u8>,
    sabotaged_nld1: Vec<u8>,
}

fn build_fixture() -> Fixture {
    let tmp = TempDirGuard::create("e2e");
    compile_module(&tmp.0, "CodeBindBase", BASE_SRC);
    let a64_list = "[0x00, 0x00, 0x80, 0xD2, 0xC0, 0x03, 0x5F, 0xD6]";
    // Consumer's specification build: semantics + placeholder code defs, no proof.
    compile_module(
        &tmp.0,
        "CodeBindSpec",
        &module_src(SEMANTICS_SRC, "[]", "[]", false),
    );
    // Honest producer: same semantics, exact symbol bytes, proofs.
    compile_module(
        &tmp.0,
        "CodeBindProof",
        &module_src(SEMANTICS_SRC, "[0x31, 0xC0, 0xC3]", a64_list, true),
    );
    // Attacker with the signing key: redefines `x86ZeroRet` under the same name so that any
    // bytes "return zero", then proves the expected statement about `int3; ret`.
    let sabotaged_semantics = SEMANTICS_SRC.replace(
        "def x86ZeroRet (code : List UInt8) : Option Nat :=\n  if code = [0x31, 0xC0, 0xC3] then some 0 else none",
        "def x86ZeroRet (_code : List UInt8) : Option Nat := some 0",
    );
    assert_ne!(sabotaged_semantics, SEMANTICS_SRC);
    compile_module(
        &tmp.0,
        "CodeBindSabotaged",
        &module_src(&sabotaged_semantics, "[0xCC, 0xC3]", a64_list, true),
    );

    let base_ndjson = export_roots(
        &tmp.0,
        "CodeBindBase",
        &["codeBindBaseAnchor", "code_bind_base_anchor_thm"],
    );
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &limits(),
    )
    .expect("checkpoint real Lean 4.35 base");
    let encode = |text: &str| {
        encode_delta_from_text_export(
            text,
            checkpoint.base_decl_names(),
            checkpoint.closure_blake3(),
        )
        .expect("encode NLD1 delta")
    };
    let spec_nld1 = encode(&export_roots(
        &tmp.0,
        "CodeBindSpec",
        &[
            "NobleCodeBind.x86ZeroRet",
            "NobleCodeBind.a64ZeroRet",
            "NobleCodeBind.x86Code",
            "NobleCodeBind.a64Code",
        ],
    ));
    let honest_nld1 = encode(&export_roots(
        &tmp.0,
        "CodeBindProof",
        &[X86_ROOT, A64_ROOT],
    ));
    let sabotaged_nld1 = encode(&export_roots(
        &tmp.0,
        "CodeBindSabotaged",
        &[X86_ROOT, A64_ROOT],
    ));
    Fixture {
        checkpoint,
        spec_nld1,
        honest_nld1,
        sabotaged_nld1,
    }
}

fn c(name: &str) -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::Const(name.to_string())
}

fn app(f: OptionBNoStdExprAst, args: Vec<OptionBNoStdExprAst>) -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app_chain(f, args)
}

/// `@Eq (Option Nat) (<semantics> <code>) (@Option.some Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)))`
fn returns_zero_statement(semantics: &str, code: &str) -> OptionBNoStdExprAst {
    let zero = app(
        c("OfNat.ofNat"),
        vec![
            c("Nat"),
            OptionBNoStdExprAst::NatVal("0".into()),
            app(
                c("instOfNatNat"),
                vec![OptionBNoStdExprAst::NatVal("0".into())],
            ),
        ],
    );
    app(
        c("Eq"),
        vec![
            app(c("Option"), vec![c("Nat")]),
            app(c(semantics), vec![c(code)]),
            app(c("Option.some"), vec![c("Nat"), zero]),
        ],
    )
}

fn mock_elf64(e_machine: u16, code: &[u8]) -> Vec<u8> {
    use noble_pcc_elf_core::elf64_loader::{PF_R, PF_X, PT_LOAD};
    let text_off = 4096usize;
    let mut buf = vec![0u8; text_off + code.len()];
    buf[0..4].copy_from_slice(&ELF_MAGIC);
    buf[4] = ELFCLASS64;
    buf[5] = ELFDATA2LSB;
    buf[6] = EV_CURRENT;
    buf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
    buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    buf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
    buf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes()); // e_entry
    buf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes()); // e_phoff
    buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
    buf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum = 2

    let p0 = ELF64_EHDR_SIZE as usize;
    let ro_sz = (ELF64_EHDR_SIZE as usize + 2 * usize::from(ELF64_PHENTSIZE)) as u64;
    buf[p0..p0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&PF_R.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&ro_sz.to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&ro_sz.to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    let p1 = p0 + usize::from(ELF64_PHENTSIZE);
    let clen = code.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());

    buf[text_off..text_off + code.len()].copy_from_slice(code);
    buf
}

fn nfat_payload(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(profile, bytes)) in slices.iter().enumerate() {
        let off = out.len().div_ceil(16) * 16;
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        out[rec + 32..rec + 64].copy_from_slice(blake3::hash(bytes).as_bytes());
    }
    out
}

/// Fat x86-64 + AArch64 package with the given symbol bytes and one NLD1 per symbol.
fn fat_package(x86: &[u8], a64: &[u8; 8], x86_nld1: &[u8], a64_nld1: &[u8]) -> Vec<u8> {
    let mut exec_text = vec![0u8; A64_OFFSET + a64.len()];
    exec_text[..x86.len()].copy_from_slice(x86);
    exec_text[A64_OFFSET..].copy_from_slice(a64);
    let x86_elf = mock_elf64(EM_X86_64, x86);
    let a64_elf = mock_elf64(EM_AARCH64, a64);
    let payload = nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, &x86_elf),
        (NpkgCoreIsaProfile::Aarch64Neon, &a64_elf),
    ]);
    let symbols = [
        NpkgV3BuildSymbol {
            name: SYMBOL,
            exec_offset: 0,
            size_bytes: x86.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *blake3::hash(b"noble-code-bind-x86").as_bytes(),
            target_root: X86_ROOT,
            nld1_bytes: x86_nld1,
        },
        NpkgV3BuildSymbol {
            name: SYMBOL,
            exec_offset: A64_OFFSET as u32,
            size_bytes: a64.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
            spec_id: *blake3::hash(b"noble-code-bind-a64").as_bytes(),
            target_root: A64_ROOT,
            nld1_bytes: a64_nld1,
        },
    ];
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::FatMultiIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"noble-code-bind-spec").as_bytes(),
        contract_id: *blake3::hash(b"noble-code-bind-contract").as_bytes(),
        abi_id: *blake3::hash(b"noble-code-bind-abi").as_bytes(),
        metadata_bytes: br#"{"schema":"npkg-v3-code-bind-test/v1"}"#,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &symbols,
    })
    .expect("build fat code-bound .npkg v3")
}

// SP 800-208 `LMS_SHAKE_M32_H5` / `LMOTS_SHAKE_N32_W8` test signer built from the public
// verifier primitives. Only the first `ACTIVE_LEAVES` one-time keys are real; the rest are
// placeholder leaves that keep the tree well-formed.
const LMS_H5_LEAVES: u32 = 32;
const ACTIVE_LEAVES: u32 = 8;
const D_PBLC: [u8; 2] = [0x80, 0x80];
const D_MESG: [u8; 2] = [0x81, 0x81];
const D_LEAF: [u8; 2] = [0x82, 0x82];
const D_INTR: [u8; 2] = [0x83, 0x83];

struct Signer {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
    next_leaf: u32,
}

impl Signer {
    fn ots_secret(&self, q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(&self.tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(&self.seed);
        shake256_32(&buf)
    }

    fn chain_step(&self, q: u32, i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(&self.tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(tmp);
        shake256_32(&buf)
    }

    fn new() -> Self {
        let mut signer = Self {
            tree_i: [0x5a; 16],
            seed: [0xa5; 32],
            nodes: vec![[0u8; 32]; (LMS_H5_LEAVES as usize) * 2],
            next_leaf: 0,
        };
        for q in 0..LMS_H5_LEAVES {
            let k_pub = if q < ACTIVE_LEAVES {
                let mut kc = Vec::with_capacity(22 + LMOTS_P * 32);
                kc.extend_from_slice(&signer.tree_i);
                kc.extend_from_slice(&q.to_be_bytes());
                kc.extend_from_slice(&D_PBLC);
                for i in 0..LMOTS_P as u16 {
                    let mut tmp = signer.ots_secret(q, i);
                    for j in 0u8..255 {
                        tmp = signer.chain_step(q, i, j, &tmp);
                    }
                    kc.extend_from_slice(&tmp);
                }
                shake256_32(&kc)
            } else {
                shake256_32(&q.to_be_bytes())
            };
            let r = LMS_H5_LEAVES + q;
            let mut leaf_in = Vec::with_capacity(54);
            leaf_in.extend_from_slice(&signer.tree_i);
            leaf_in.extend_from_slice(&r.to_be_bytes());
            leaf_in.extend_from_slice(&D_LEAF);
            leaf_in.extend_from_slice(&k_pub);
            signer.nodes[r as usize] = shake256_32(&leaf_in);
        }
        for r in (1..LMS_H5_LEAVES as usize).rev() {
            let mut buf = Vec::with_capacity(86);
            buf.extend_from_slice(&signer.tree_i);
            buf.extend_from_slice(&(r as u32).to_be_bytes());
            buf.extend_from_slice(&D_INTR);
            buf.extend_from_slice(&signer.nodes[2 * r]);
            buf.extend_from_slice(&signer.nodes[2 * r + 1]);
            signer.nodes[r] = shake256_32(&buf);
        }
        signer
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid LMS public key")
    }

    fn sign(&mut self, npkg: &[u8]) -> LmsSignature {
        let msg = verify_npkg_v3_structural_bytes(npkg)
            .expect("structural v3")
            .canonical_lms_signing_message_v3();
        let q = self.next_leaf;
        assert!(q < ACTIVE_LEAVES, "test signer ran out of one-time keys");
        self.next_leaf += 1;
        let c = [q as u8 ^ 0x3c; 32];
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q.to_be_bytes());
        q_in.extend_from_slice(&D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(&msg);
        let q_hash = shake256_32(&q_in);
        let checksum: u16 = q_hash.iter().map(|&b| 255 - u16::from(b)).sum();
        let mut digits = [0u8; LMOTS_P];
        digits[0..32].copy_from_slice(&q_hash);
        digits[32..34].copy_from_slice(&checksum.to_be_bytes());

        let mut sig = Vec::with_capacity(4 + 4 + 32 + LMOTS_P * 32 + 4 + 5 * 32);
        sig.extend_from_slice(&q.to_be_bytes());
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for (i, &a) in digits.iter().enumerate() {
            let mut tmp = self.ots_secret(q, i as u16);
            for j in 0..a {
                tmp = self.chain_step(q, i as u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut r = (LMS_H5_LEAVES + q) as usize;
        for _ in 0..5 {
            sig.extend_from_slice(&self.nodes[r ^ 1]);
            r >>= 1;
        }
        LmsSignature::from_bytes(&sig).expect("valid LMS signature")
    }
}

fn lms_auth<'a>(pk: &'a LmsPublicKey, sig: &'a LmsSignature) -> NpkgV3Auth<'a> {
    NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: pk,
        signature: sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    }
}

fn key(isa: NpkgCoreIsaProfile) -> (String, String) {
    (isa.as_str().to_owned(), SYMBOL.to_owned())
}

#[test]
fn code_bound_fat_package_admits_only_exact_bytes_and_pinned_meaning() {
    let fx = build_fixture();
    let x86_stmt = returns_zero_statement("NobleCodeBind.x86ZeroRet", "NobleCodeBind.x86Code");
    let a64_stmt = returns_zero_statement("NobleCodeBind.a64ZeroRet", "NobleCodeBind.a64Code");

    // Consumer derives its pins from its OWN spec build (placeholder code, no proof).
    let derive = |nld1: &[u8], stmt: &OptionBNoStdExprAst, code_def: &str| {
        derive_delta_meaning_closure_blake3(
            &fx.checkpoint,
            nld1,
            stmt,
            code_def,
            ByteListLayout::FlatU8,
            limits(),
        )
    };
    let x86_pin = derive(&fx.spec_nld1, &x86_stmt, "NobleCodeBind.x86Code").expect("x86 pin");
    let a64_pin = derive(&fx.spec_nld1, &a64_stmt, "NobleCodeBind.a64Code").expect("a64 pin");
    assert_ne!(x86_pin, a64_pin);
    // The pin ignores the code def's value and every proof, so the honest build agrees with it,
    // while a build that redefines the semantics does not.
    assert_eq!(
        derive(&fx.honest_nld1, &x86_stmt, "NobleCodeBind.x86Code").expect("honest x86 pin"),
        x86_pin
    );
    assert_ne!(
        derive(&fx.sabotaged_nld1, &x86_stmt, "NobleCodeBind.x86Code").expect("sabotaged pin"),
        x86_pin
    );
    // A statement that never mentions the code def cannot be pinned at all.
    let derive_err = derive(&fx.spec_nld1, &x86_stmt, "NobleCodeBind.a64Code").unwrap_err();
    assert_eq!(derive_err.code, E_DELTA_CODE_NOT_REFERENCED);

    let mut stmts: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
    stmts.insert(key(NpkgCoreIsaProfile::X86_64Baseline), x86_stmt.clone());
    stmts.insert(key(NpkgCoreIsaProfile::Aarch64Neon), a64_stmt.clone());
    let mut bindings: BTreeMap<(String, String), DeltaCodeBinding> = BTreeMap::new();
    bindings.insert(
        key(NpkgCoreIsaProfile::X86_64Baseline),
        DeltaCodeBinding {
            code_def: "NobleCodeBind.x86Code".into(),
            code_layout: ByteListLayout::FlatU8,
            meaning_closure_blake3: x86_pin,
        },
    );
    bindings.insert(
        key(NpkgCoreIsaProfile::Aarch64Neon),
        DeltaCodeBinding {
            code_def: "NobleCodeBind.a64Code".into(),
            code_layout: ByteListLayout::FlatU8,
            meaning_closure_blake3: a64_pin,
        },
    );
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits: limits(),
    };

    let mut signer = Signer::new();
    let pk = signer.public_key();
    let honest = fat_package(&X86_CODE, &A64_CODE, &fx.honest_nld1, &fx.honest_nld1);
    let honest_sig = signer.sign(&honest);

    // 1. Positive: both ISAs bound to their exact bytes and pinned meaning.
    let admitted = verify_npkg_v3_and_admit(&honest, &lms_auth(&pk, &honest_sig), &policy)
        .expect("honest code-bound fat package must be admitted");
    let view = admitted.view();
    assert!(view.statement_bound() && view.code_bound() && view.authenticated());
    assert!(view.spec_verified() && view.admitted());
    assert_eq!(view.replayed_symbol_count(), 2);
    let mut seen: Vec<[u8; 32]> = Vec::new();
    for rec in view.replayed_symbols() {
        let pin = rec
            .kernel_report()
            .meaning_closure_blake3()
            .expect("code-bound receipt carries its meaning pin");
        seen.push(pin);
        assert_eq!(rec.kernel_report().target_axioms_used(), Some(&[][..]));
    }
    seen.sort_unstable();
    let mut want = vec![x86_pin, a64_pin];
    want.sort_unstable();
    assert_eq!(seen, want);

    // 1b. Audit F5: a host maps only its own architecture's code. The x86-64 image keeps the
    //     x86 symbol at its offset and turns the AArch64 slice into `int3`; the AArch64 image
    //     keeps the AArch64 symbol and zero-fills (`udf #0`) the x86 bytes. No RISC-V code here.
    let structure = view.structure();
    let exec_text = structure.exec_text_slice();
    let x86_image = structure
        .exec_image_for_arch(NpkgExecArch::X86_64)
        .expect("x86-64 image");
    assert_eq!(x86_image.len(), exec_text.len());
    assert_eq!(&x86_image[..X86_CODE.len()], &X86_CODE[..]);
    assert!(x86_image[X86_CODE.len()..].iter().all(|&b| b == 0xCC));
    let a64_image = structure
        .exec_image_for_arch(NpkgExecArch::Aarch64)
        .expect("aarch64 image");
    assert_eq!(a64_image.len(), exec_text.len());
    assert_eq!(&a64_image[A64_OFFSET..], &A64_CODE[..]);
    assert!(a64_image[..A64_OFFSET].iter().all(|&b| b == 0x00));
    let err = structure
        .exec_image_for_arch(NpkgExecArch::Riscv64)
        .expect_err("no riscv64 code in this package");
    assert_eq!(err.code, E_NPKG_V3_EXEC_ARCH_ABSENT);
    if NpkgExecArch::native() == Some(NpkgExecArch::X86_64) {
        assert_eq!(
            structure.native_exec_image().expect("native image"),
            x86_image
        );
    }

    // 2. M1/M2: keep the valid proof, change one code byte, re-sign with the real key.
    //    Must fail on EACH ISA of the fat package.
    let x86_swapped = [0x31u8, 0xc9, 0xc3]; // xor ecx, ecx ; ret
    let pkg = fat_package(&x86_swapped, &A64_CODE, &fx.honest_nld1, &fx.honest_nld1);
    let sig = signer.sign(&pkg);
    let err = verify_npkg_v3_and_admit(&pkg, &lms_auth(&pk, &sig), &policy).unwrap_err();
    assert_eq!(err.code, E_NPKG_V3_CODE_BINDING_MISMATCH, "{err}");
    assert_eq!(err.kind, NpkgV3ErrorKind::CodeBindingMismatch, "{err}");
    let a64_swapped = [0x20u8, 0x00, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6]; // mov x0, #1 ; ret
    let pkg = fat_package(&X86_CODE, &a64_swapped, &fx.honest_nld1, &fx.honest_nld1);
    let sig = signer.sign(&pkg);
    let err = verify_npkg_v3_and_admit(&pkg, &lms_auth(&pk, &sig), &policy).unwrap_err();
    assert_eq!(err.code, E_NPKG_V3_CODE_BINDING_MISMATCH, "{err}");
    assert_eq!(err.kind, NpkgV3ErrorKind::CodeBindingMismatch, "{err}");

    // 3. C1 with a compromised key: same names, same statement, kernel-valid proof, but the
    //    package redefines `x86ZeroRet` so that `int3; ret` "returns zero".
    let int3_ret = [0xccu8, 0xc3];
    let pkg = fat_package(&int3_ret, &A64_CODE, &fx.sabotaged_nld1, &fx.honest_nld1);
    let sig = signer.sign(&pkg);
    // Without the code binding this is exactly the audit's C1 bypass: the replay goes through.
    // Statement-only replay can only report; `verify_npkg_v3_and_admit` takes an
    // `NpkgV3AdmissionPolicy`, so passing this policy to it does not compile.
    let stmt_only = NpkgV3ReplayPolicy {
        symbol_bindings: None,
        ..policy.replay_policy()
    };
    let bypass = verify_npkg_v3_and_replay_nld1(&pkg, &lms_auth(&pk, &sig), &stmt_only)
        .expect("statement-only replay accepts the sabotaged definitions");
    assert!(bypass.statement_bound() && !bypass.code_bound() && !bypass.admitted());
    let err = verify_npkg_v3_and_admit(&pkg, &lms_auth(&pk, &sig), &policy).unwrap_err();
    assert_eq!(err.code, E_NPKG_V3_MEANING_CLOSURE_MISMATCH, "{err}");

    // 4. H1: keyless with no byte pin is unauthenticated and never admitted; a pin admits.
    let keyless = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(
            *verify_npkg_v3_structural_bytes(&honest)
                .expect("structural")
                .spec_id(),
        ),
        expected_exec_text_blake3: None,
        expected_artifact_blake3: None,
    };
    let err = verify_npkg_v3_and_admit(&honest, &keyless, &policy).unwrap_err();
    assert_eq!(err.code, E_NPKG_V3_UNAUTHENTICATED);
    let replayed = verify_npkg_v3_and_replay_nld1(&honest, &keyless, &policy.replay_policy())
        .expect("replay itself still runs");
    assert_eq!(replayed.auth_verdict(), &NpkgAuthVerdict::Unauthenticated);
    assert!(replayed.spec_verified() && !replayed.authenticated() && !replayed.admitted());
    let honest_struct = verify_npkg_v3_structural_bytes(&honest).expect("structural");
    // Single-pin keyless (exec_text only without artifact_blake3) MUST fail closed as Unauthenticated!
    let exec_only_pinned = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: Some(*honest_struct.exec_text_blake3()),
        expected_artifact_blake3: None,
    };
    let err_exec_only = verify_npkg_v3_and_admit(&honest, &exec_only_pinned, &policy)
        .expect_err("keyless with only exec_text_blake3 (no artifact pin) must fail closed");
    assert_eq!(err_exec_only.code, E_NPKG_V3_UNAUTHENTICATED);

    let pinned = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: Some(*honest_struct.exec_text_blake3()),
        expected_artifact_blake3: Some(*honest_struct.artifact_blake3()),
    };
    let admitted =
        verify_npkg_v3_and_admit(&honest, &pinned, &policy).expect("pinned keyless admits");
    assert_eq!(
        admitted.view().auth_verdict(),
        &NpkgAuthVerdict::KeylessBlake3Pin
    );

    // 4b. CRITICAL-1 FatMultiIsa split-brain attack: keep honest exec_text + honest NLD1 proofs,
    //     swap the NFAT x86_64 ELF64 slice in-place to malicious W^X-clean ELF64 code, recompute
    //     NFAT slice BLAKE3 + outer header BLAKE3s + re-sign with REAL LMS key -> MUST FAIL CLOSED!
    {
        let mut split_pkg = honest.clone();
        let mal_x86_elf = mock_elf64(EM_X86_64, &[0xccu8, 0xeb, 0xfe]);
        let honest_a64_elf = mock_elf64(EM_AARCH64, &A64_CODE);
        let mal_nfat = nfat_payload(&[
            (NpkgCoreIsaProfile::X86_64Baseline, &mal_x86_elf),
            (NpkgCoreIsaProfile::Aarch64Neon, &honest_a64_elf),
        ]);
        let payload_off = u64::from_le_bytes(split_pkg[176..184].try_into().unwrap()) as usize;
        let payload_len = u64::from_le_bytes(split_pkg[184..192].try_into().unwrap()) as usize;
        assert_eq!(payload_len, mal_nfat.len());
        split_pkg[payload_off..payload_off + payload_len].copy_from_slice(&mal_nfat);
        let mal_b3 = *blake3::hash(&mal_nfat).as_bytes();
        split_pkg[112..144].copy_from_slice(&mal_b3);
        split_pkg[320..352].copy_from_slice(&mal_b3);
        let hdr_b3 = *blake3::hash(&split_pkg[0..480]).as_bytes();
        split_pkg[480..512].copy_from_slice(&hdr_b3);
        let err_struct = verify_npkg_v3_structural_bytes(&split_pkg)
            .expect_err("FatMultiIsa split-brain NFAT swap must fail structural verification");
        assert_eq!(
            err_struct.code,
            noble_verify_core::npkg_v3_core::E_NPKG_V3_ARTIFACT_BINDING_MISMATCH
        );
        let err_admit = verify_npkg_v3_and_admit(
            &split_pkg,
            &NpkgV3Auth::ProofReplayWithOptionalPins {
                expected_spec_id: None,
                expected_exec_text_blake3: Some(*honest_struct.exec_text_blake3()),
                expected_artifact_blake3: Some(mal_b3),
            },
            &policy,
        )
        .expect_err("FatMultiIsa split-brain NFAT swap must fail verify_npkg_v3_and_admit");
        assert_eq!(
            err_admit.code,
            noble_verify_core::npkg_v3_core::E_NPKG_V3_ARTIFACT_BINDING_MISMATCH
        );
    }

    // 5. Every symbol needs a consumer binding and statement.
    let mut partial = bindings.clone();
    partial.remove(&key(NpkgCoreIsaProfile::Aarch64Neon));
    let partial_policy = NpkgV3AdmissionPolicy {
        symbol_bindings: &partial,
        ..policy
    };
    let err = verify_npkg_v3_and_admit(&honest, &lms_auth(&pk, &honest_sig), &partial_policy)
        .unwrap_err();
    assert_eq!(err.code, E_NPKG_V3_BINDING_REQUIRED);
    let no_stmts: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
    let unbound = NpkgV3AdmissionPolicy {
        expected_statements: &no_stmts,
        ..policy
    };
    let err = verify_npkg_v3_and_admit(&honest, &lms_auth(&pk, &honest_sig), &unbound).unwrap_err();
    assert_eq!(err.code, E_NPKG_V3_UNBOUND_STATEMENT, "{err}");
    assert_eq!(err.kind, NpkgV3ErrorKind::UnboundStatement, "{err}");

    // 6. Kernel-level: wrong layout, and a statement that never mentions the bound code def.
    let mut x86_policy = DeltaVerifyPolicy::for_target_root(X86_ROOT);
    x86_policy.expected_statement = Some(x86_stmt.clone());
    x86_policy.limits = limits();
    let chunked = DeltaCodeBinding {
        code_layout: ByteListLayout::ChunkedListU8,
        ..bindings[&key(NpkgCoreIsaProfile::X86_64Baseline)].clone()
    };
    let err = verify_binary_delta_export_with_code_binding(
        &fx.checkpoint,
        &fx.honest_nld1,
        &x86_policy,
        KernelEvalMode::Standard,
        &chunked,
        &X86_CODE,
    )
    .unwrap_err();
    assert_eq!(err.code, E_DELTA_CODE_BINDING_MISMATCH);
    let other_code = DeltaCodeBinding {
        code_def: "NobleCodeBind.a64Code".into(),
        code_layout: ByteListLayout::FlatU8,
        meaning_closure_blake3: a64_pin,
    };
    let err = verify_binary_delta_export_with_code_binding(
        &fx.checkpoint,
        &fx.honest_nld1,
        &x86_policy,
        KernelEvalMode::Standard,
        &other_code,
        &A64_CODE,
    )
    .unwrap_err();
    assert_eq!(err.code, E_DELTA_CODE_NOT_REFERENCED);
    let report = verify_binary_delta_export_with_code_binding(
        &fx.checkpoint,
        &fx.honest_nld1,
        &x86_policy,
        KernelEvalMode::Standard,
        &bindings[&key(NpkgCoreIsaProfile::X86_64Baseline)],
        &X86_CODE,
    )
    .expect("kernel-level code binding accepts the honest x86 theorem");
    assert_eq!(report.meaning_closure_blake3(), Some(x86_pin));

    // 7. Track A: Linear `SealPermit` minted ONLY from `NpkgV3Admitted` / `NpkgV3CodeBound`,
    //    plus `VerifiedTheoremRef` minted from live `BinaryDeltaKernelReport`.
    {
        use noble_pcc_elf_core::wx_hotswap_core::{wx_begin_stage, WxHotswapError};
        use noble_verify_core::evidence::VerifiedTheoremRef;
        use noble_verify_core::npkg_v3_core::{
            verify_npkg_v3_and_replay_code_bound, wx_seal_rx_with_permit, SealPermitProvenance,
        };

        let admitted_for_permit =
            verify_npkg_v3_and_admit(&honest, &lms_auth(&pk, &honest_sig), &policy)
                .expect("honest admitted");
        let permit = admitted_for_permit
            .mint_seal_permit()
            .expect("mint linear SealPermit from NpkgV3Admitted");
        assert!(permit.is_admitted());
        assert_eq!(permit.provenance(), SealPermitProvenance::Admitted);
        let native_img = admitted_for_permit
            .view()
            .structure()
            .native_exec_image()
            .expect("native exec image");
        assert!(permit.matches_staged_bytes(&native_img));

        let staged_ok =
            wx_begin_stage(0x20_0000, 1, native_img.len() as u64, 1).expect("stage writable");
        let sealed = wx_seal_rx_with_permit(staged_ok, &permit, &native_img)
            .expect("wx_seal_rx_with_permit succeeds with exact admitted bytes");
        assert_eq!(sealed.code_len(), native_img.len() as u64);

        // Tampered staged code byte MUST fail closed with BytesHashMismatch.
        let mut tampered_img = native_img.to_vec();
        tampered_img[0] ^= 0xff;
        assert!(!permit.matches_staged_bytes(&tampered_img));
        let staged_tamper =
            wx_begin_stage(0x20_0000, 1, tampered_img.len() as u64, 1).expect("stage");
        assert_eq!(
            wx_seal_rx_with_permit(staged_tamper, &permit, &tampered_img).unwrap_err(),
            WxHotswapError::BytesHashMismatch
        );

        // `CodeBoundOnly` permit (from `verify_npkg_v3_and_replay_code_bound` without consumer admission)
        // MUST be refused by `wx_seal_rx_with_permit` with `AdmissionNotVerified`!
        let code_bound =
            verify_npkg_v3_and_replay_code_bound(&honest, &lms_auth(&pk, &honest_sig), &policy)
                .expect("code-bound replay succeeds");
        let cb_permit = code_bound
            .mint_code_bound_seal_permit()
            .expect("mint code-bound permit");
        assert!(!cb_permit.is_admitted());
        assert_eq!(cb_permit.provenance(), SealPermitProvenance::CodeBoundOnly);
        let staged_cb = wx_begin_stage(0x20_0000, 1, native_img.len() as u64, 1).expect("stage");
        assert_eq!(
            wx_seal_rx_with_permit(staged_cb, &cb_permit, &native_img).unwrap_err(),
            WxHotswapError::AdmissionNotVerified
        );

        // Replay-minted `VerifiedTheoremRef` from `BinaryDeltaKernelReport`.
        let stmt_b3 = *blake3::hash(b"NobleCodeBind.x86ZeroRet").as_bytes();
        let vref = VerifiedTheoremRef::from_binary_delta_report(&report, "NobleCodeBind", stmt_b3)
            .expect("mint VerifiedTheoremRef from code-bound BinaryDeltaKernelReport");
        assert_eq!(vref.module(), "NobleCodeBind");
        assert_eq!(vref.theorem_name(), X86_ROOT);
        assert_eq!(vref.statement_blake3(), stmt_b3);
    }
}
