#![forbid(unsafe_code)]
//! Unified `noble` CLI E2E tests for `.npkg` Mandatory Proof Gate (`E_NPKG_PROOF_REQUIRED`)
//! and `.unpkg` Unverified Container Format (`UNPK\x01\x00\x00\x00`, `E_UNPKG_NOT_NPKG`,
//! `E_UNPKG_EXECUTION_FORBIDDEN`, `E_UNPKG_CORRUPT`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_tools::workflow_cli::{
    verify_unpkg_structural_bytes, E_NPKG_PROOF_REQUIRED, E_UNPKG_CORRUPT,
    E_UNPKG_EXECUTION_FORBIDDEN, E_UNPKG_NOT_NPKG, UNPKG_MAGIC,
    UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE,
};
use noble_verify_core::npkg_core::{
    NPKG_FLAG_ELF_DYN, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE,
    NPKG_MAGIC, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION,
};
use noble_verify_core::pqc_lms::encode_hex;
use serde_json::Value;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-npkg-unpkg-cli-e2e-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn align_up(v: usize, align: usize) -> usize {
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v + (align - rem)
    }
}

fn make_symtab_entry(name: &str, off: u32, size: u32, stack: u32, isa: &str) -> [u8; 128] {
    let mut e = [0u8; NPKG_SYMTAB_ENTRY_SIZE];
    e[0..name.len()].copy_from_slice(name.as_bytes());
    e[64..68].copy_from_slice(&off.to_le_bytes());
    e[68..72].copy_from_slice(&size.to_le_bytes());
    e[72..76].copy_from_slice(&stack.to_le_bytes());
    e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
    e
}

fn build_legacy_v1_npkg(spec_id: [u8; 32], sym_name: &str, exec_text: &[u8]) -> Vec<u8> {
    let symtab = make_symtab_entry(sym_name, 0, exec_text.len() as u32, 64, "x86_64-baseline");
    let metadata = br#"{"schema":"npkg-metadata/v1","verification_depth":"authenticated_unreplayed"}"#;
    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len() as u64;
    out.extend_from_slice(&symtab);
    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(metadata);
    let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(exec_text);
    let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(payload_off, 0);
    out.extend_from_slice(exec_text);

    let total_len = out.len() as u64;
    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN;
    let contract_id = *blake3::hash(b"npkg-unpkg-gate-contract").as_bytes();
    let abi_id = *blake3::hash(b"npkg-unpkg-gate-abi").as_bytes();
    let payload_b3 = *blake3::hash(exec_text).as_bytes();
    let symtab_b3 = *blake3::hash(&symtab).as_bytes();
    let meta_b3 = *blake3::hash(metadata).as_bytes();
    let exec_b3 = *blake3::hash(exec_text).as_bytes();
    let empty_b3 = *blake3::hash(&[]).as_bytes();

    out[0..8].copy_from_slice(&NPKG_MAGIC);
    out[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&symtab_off.to_le_bytes());
    out[152..156].copy_from_slice(&1u32.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    out[240..248].copy_from_slice(&total_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&meta_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&empty_b3);
    out[416..448].copy_from_slice(&empty_b3);
    let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_b3);
    out
}

const BOUND_SPEC_BASE_NDJSON: &str = concat!(
    "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
    "{\"il\":1,\"succ\":0}\n",
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleSpecTag\"}}\n",
    "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"NobleSpecVerified\"}}\n",
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"NobleSpecProof\"}}\n",
    "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"s\"}}\n",
    "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"e\"}}\n",
    "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
    "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
    "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"NobleSpecId\"}}\n",
    "{\"in\":9,\"str\":{\"pre\":0,\"str\":\"NobleExecText\"}}\n",
    "{\"ie\":0,\"sort\":0}\n",
    "{\"ie\":1,\"sort\":1}\n",
    "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":1,\"value\":0}}\n",
    "{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n",
    "{\"ie\":3,\"bvar\":0}\n",
    "{\"ie\":4,\"bvar\":1}\n",
    "{\"ie\":5,\"forallE\":{\"binderInfo\":\"default\",\"body\":4,\"name\":7,\"type\":3}}\n",
    "{\"ie\":6,\"forallE\":{\"binderInfo\":\"default\",\"body\":5,\"name\":6,\"type\":0}}\n",
    "{\"ie\":7,\"forallE\":{\"binderInfo\":\"default\",\"body\":0,\"name\":5,\"type\":2}}\n",
    "{\"ie\":8,\"forallE\":{\"binderInfo\":\"default\",\"body\":7,\"name\":4,\"type\":2}}\n",
    "{\"ie\":9,\"lam\":{\"binderInfo\":\"default\",\"body\":6,\"name\":5,\"type\":2}}\n",
    "{\"ie\":10,\"lam\":{\"binderInfo\":\"default\",\"body\":9,\"name\":4,\"type\":2}}\n",
    "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":2,\"safety\":\"safe\",\"type\":8,\"value\":10}}\n",
    "{\"ie\":11,\"lam\":{\"binderInfo\":\"default\",\"body\":3,\"name\":7,\"type\":3}}\n",
    "{\"ie\":12,\"lam\":{\"binderInfo\":\"default\",\"body\":11,\"name\":6,\"type\":0}}\n",
    "{\"ie\":13,\"const\":{\"name\":2,\"us\":[]}}\n",
    "{\"ie\":14,\"app\":{\"arg\":4,\"fn\":13}}\n",
    "{\"ie\":15,\"app\":{\"arg\":3,\"fn\":14}}\n",
    "{\"ie\":16,\"forallE\":{\"binderInfo\":\"default\",\"body\":15,\"name\":5,\"type\":2}}\n",
    "{\"ie\":17,\"forallE\":{\"binderInfo\":\"default\",\"body\":16,\"name\":4,\"type\":2}}\n",
    "{\"ie\":18,\"lam\":{\"binderInfo\":\"default\",\"body\":12,\"name\":5,\"type\":2}}\n",
    "{\"ie\":19,\"lam\":{\"binderInfo\":\"default\",\"body\":18,\"name\":4,\"type\":2}}\n",
    "{\"thm\":{\"levelParams\":[],\"name\":3,\"type\":17,\"value\":19}}\n"
);

fn bound_spec_full_ndjson(spec_id_hex: &str, exec_text_hex: &str) -> String {
    format!(
        "{BOUND_SPEC_BASE_NDJSON}\
{{\"in\":10,\"str\":{{\"pre\":8,\"str\":\"{spec_id_hex}\"}}}}\n\
{{\"in\":11,\"str\":{{\"pre\":9,\"str\":\"{exec_text_hex}\"}}}}\n\
{{\"in\":12,\"str\":{{\"pre\":0,\"str\":\"DeltaBoundSpecThm\"}}}}\n\
{{\"def\":{{\"hints\":\"opaque\",\"levelParams\":[],\"name\":10,\"safety\":\"safe\",\"type\":2,\"value\":6}}}}\n\
{{\"def\":{{\"hints\":\"opaque\",\"levelParams\":[],\"name\":11,\"safety\":\"safe\",\"type\":2,\"value\":6}}}}\n\
{{\"ie\":20,\"const\":{{\"name\":10,\"us\":[]}}}}\n\
{{\"ie\":21,\"const\":{{\"name\":11,\"us\":[]}}}}\n\
{{\"ie\":22,\"app\":{{\"arg\":20,\"fn\":13}}}}\n\
{{\"ie\":23,\"app\":{{\"arg\":21,\"fn\":22}}}}\n\
{{\"ie\":24,\"const\":{{\"name\":3,\"us\":[]}}}}\n\
{{\"ie\":25,\"app\":{{\"arg\":20,\"fn\":24}}}}\n\
{{\"ie\":26,\"app\":{{\"arg\":21,\"fn\":25}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":12,\"type\":23,\"value\":26}}}}\n"
    )
}

#[test]
fn noble_cli_enforces_npkg_proof_mandate_and_unpkg_isolation_end_to_end() {
    let dir = TempDirGuard::create("full-gate");
    let spec_id = *blake3::hash(b"npkg-unpkg-gate-spec").as_bytes();
    let spec_id_hex = encode_hex(&spec_id);
    let exec_text = [0x48u8, 0x31, 0xc0, 0xc3];
    let exec_text_hex = encode_hex(blake3::hash(&exec_text).as_bytes());
    let legacy_bytes = build_legacy_v1_npkg(spec_id, "gate_kernel", &exec_text);
    let legacy_path = dir.path().join("legacy_unproved.npkg");
    fs::write(&legacy_path, &legacy_bytes).expect("write legacy v1");

    // 0. `noble --help` lists both `pack-unpkg` and `inspect-unpkg`.
    let help = Command::new(noble_bin())
        .arg("--help")
        .output()
        .expect("run noble --help");
    assert!(help.status.success());
    let help_text = String::from_utf8_lossy(&help.stderr);
    assert!(help_text.contains("pack-unpkg"));
    assert!(help_text.contains("inspect-unpkg"));

    // 1. Packing `.npkg` WITHOUT `--nld1-dir` MUST fail closed (`E_NPKG_PROOF_REQUIRED`).
    let unproved_out = dir.path().join("unproved_out.npkg");
    let pack_denied = Command::new(noble_bin())
        .args(["pack", "--in"])
        .arg(&legacy_path)
        .args(["--out"])
        .arg(&unproved_out)
        .output()
        .expect("run noble pack without proofs");
    assert!(!pack_denied.status.success());
    assert!(
        String::from_utf8_lossy(&pack_denied.stderr).contains(E_NPKG_PROOF_REQUIRED),
        "expected {E_NPKG_PROOF_REQUIRED}, got: {}",
        String::from_utf8_lossy(&pack_denied.stderr)
    );
    assert!(!unproved_out.exists());

    // 2. `noble pack-unpkg --out evil.npkg` MUST fail closed (`E_NPKG_PROOF_REQUIRED`).
    let bad_unpkg_ext = Command::new(noble_bin())
        .args(["pack-unpkg", "--in"])
        .arg(&legacy_path)
        .args(["--out"])
        .arg(dir.path().join("evil.npkg"))
        .output()
        .expect("run pack-unpkg with .npkg output");
    assert!(!bad_unpkg_ext.status.success());
    assert!(
        String::from_utf8_lossy(&bad_unpkg_ext.stderr).contains(E_NPKG_PROOF_REQUIRED)
    );

    // 3. `noble pack-unpkg` AND `noble pack --out *.unpkg` emit canonical `UNPK\x01\x00\x00\x00`!
    let unpkg_path = dir.path().join("demo.unpkg");
    let pack_unpkg = Command::new(noble_bin())
        .args(["pack-unpkg", "--in"])
        .arg(&legacy_path)
        .args(["--out"])
        .arg(&unpkg_path)
        .arg("--json")
        .output()
        .expect("run noble pack-unpkg");
    assert!(
        pack_unpkg.status.success(),
        "noble pack-unpkg failed: {}",
        String::from_utf8_lossy(&pack_unpkg.stderr)
    );
    let j_pu: Value = serde_json::from_slice(&pack_unpkg.stdout).expect("parse pack-unpkg json");
    assert_eq!(j_pu["kind"], "unpkg_unverified");
    assert_eq!(j_pu["proof_present"], false);
    assert_eq!(j_pu["admitted"], false);
    assert_eq!(
        j_pu["evidence_depth"],
        UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE
    );

    let unpkg_bytes = fs::read(&unpkg_path).expect("read demo.unpkg");
    assert_eq!(&unpkg_bytes[0..8], &UNPKG_MAGIC);
    let parsed_u = verify_unpkg_structural_bytes(&unpkg_bytes).expect("verify unpkg bytes");
    assert!(!parsed_u.admitted());
    assert!(!parsed_u.proof_present());
    assert_eq!(
        parsed_u.evidence_depth(),
        UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE
    );

    let unpkg_via_pack = dir.path().join("via_pack.unpkg");
    let pack_to_unpkg = Command::new(noble_bin())
        .args(["pack", "--in"])
        .arg(&legacy_path)
        .args(["--out"])
        .arg(&unpkg_via_pack)
        .arg("--json")
        .output()
        .expect("run noble pack -> .unpkg");
    assert!(pack_to_unpkg.status.success());
    assert_eq!(fs::read(&unpkg_via_pack).expect("read via_pack"), unpkg_bytes);

    // 4. `noble inspect-unpkg` AND `noble inspect` both recognize `.unpkg` cleanly (`admitted: false`),
    //    and 1-bit tamper fails closed with `E_UNPKG_CORRUPT`!
    let insp_u = Command::new(noble_bin())
        .args(["inspect-unpkg", "--unpkg"])
        .arg(&unpkg_path)
        .arg("--json")
        .output()
        .expect("run noble inspect-unpkg");
    assert!(
        insp_u.status.success(),
        "inspect-unpkg failed: {}",
        String::from_utf8_lossy(&insp_u.stderr)
    );
    let j_iu: Value = serde_json::from_slice(&insp_u.stdout).expect("parse inspect-unpkg json");
    assert_eq!(j_iu["kind"], "unpkg_unverified");
    assert_eq!(j_iu["proof_present"], false);
    assert_eq!(j_iu["admitted"], false);
    assert_eq!(j_iu["execution_admitted"], false);
    assert_eq!(
        j_iu["evidence_depth"],
        UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE
    );

    let insp_gen = Command::new(noble_bin())
        .args(["inspect"])
        .arg(&unpkg_path)
        .arg("--json")
        .output()
        .expect("run noble inspect on .unpkg");
    assert!(insp_gen.status.success());
    let j_ig: Value = serde_json::from_slice(&insp_gen.stdout).expect("parse inspect json");
    assert_eq!(j_ig["kind"], "unpkg_unverified");
    assert_eq!(j_ig["proof_present"], false);
    assert_eq!(j_ig["admitted"], false);

    let mut tampered = unpkg_bytes.clone();
    let exec_off = parsed_u.exec_text_off() as usize;
    tampered[exec_off] ^= 0x01;
    let tampered_unpkg = dir.path().join("tampered.unpkg");
    fs::write(&tampered_unpkg, &tampered).expect("write tampered.unpkg");
    let insp_tamp = Command::new(noble_bin())
        .args(["inspect-unpkg", "--unpkg"])
        .arg(&tampered_unpkg)
        .output()
        .expect("run inspect-unpkg on tampered");
    assert!(!insp_tamp.status.success());
    assert!(
        String::from_utf8_lossy(&insp_tamp.stderr).contains(E_UNPKG_CORRUPT),
        "expected {E_UNPKG_CORRUPT}, got: {}",
        String::from_utf8_lossy(&insp_tamp.stderr)
    );

    // 5. Forged `.unpkg` renamed to `forged.npkg` MUST fail closed EVERYWHERE!
    let forged_npkg = dir.path().join("forged.npkg");
    fs::copy(&unpkg_path, &forged_npkg).expect("copy to forged.npkg");

    let insp_forged = Command::new(noble_bin())
        .args(["inspect-npkg", "--npkg"])
        .arg(&forged_npkg)
        .output()
        .expect("inspect-npkg on forged.npkg");
    assert!(!insp_forged.status.success());
    assert!(
        String::from_utf8_lossy(&insp_forged.stderr).contains(E_UNPKG_NOT_NPKG),
        "inspect-npkg on forged.npkg expected {E_UNPKG_NOT_NPKG}, got: {}",
        String::from_utf8_lossy(&insp_forged.stderr)
    );

    let verify_forged = Command::new(noble_bin())
        .args(["verify"])
        .arg(&forged_npkg)
        .output()
        .expect("verify on forged.npkg");
    assert!(!verify_forged.status.success());
    assert!(String::from_utf8_lossy(&verify_forged.stderr).contains(E_UNPKG_NOT_NPKG));

    // `noble run` MUST refuse BOTH `demo.unpkg` AND `forged.npkg` EVEN WITH diagnostic flags!
    for target in [&unpkg_path, &forged_npkg] {
        let run_denied = Command::new(noble_bin())
            .args(["run"])
            .arg(target)
            .args([
                "--allow-unreplayed-auth-only",
                "--unsafe-diagnostic-exec",
                "--json",
            ])
            .output()
            .expect("run unpkg with diagnostic flags");
        assert!(
            !run_denied.status.success(),
            "noble run MUST NEVER execute {} even with diagnostic flags",
            target.display()
        );
        let stderr = String::from_utf8_lossy(&run_denied.stderr);
        assert!(
            stderr.contains(E_UNPKG_EXECUTION_FORBIDDEN),
            "expected {E_UNPKG_EXECUTION_FORBIDDEN} for {}, got: {stderr}",
            target.display()
        );
    }

    // 6. Unproved legacy `.npkg` fails closed in `noble run` with `E_NPKG_PROOF_REQUIRED`!
    let run_legacy = Command::new(noble_bin())
        .args(["run"])
        .arg(&legacy_path)
        .output()
        .expect("run legacy unproved .npkg");
    assert!(!run_legacy.status.success());
    assert!(
        String::from_utf8_lossy(&run_legacy.stderr).contains(E_NPKG_PROOF_REQUIRED),
        "noble run on legacy v1 expected {E_NPKG_PROOF_REQUIRED}, got: {}",
        String::from_utf8_lossy(&run_legacy.stderr)
    );

    // 7. Upgrade `.unpkg` + statement-bound `--nld1-dir` -> real `.npkg` v3. The embedded proof is
    //    `NobleSpecVerified <spec_id> <exec_text_blake3>` with package-defined constants: it
    //    replays, but it is about names, not bytes (audit C1/C2), so `noble run` refuses it.
    let base_path = dir.path().join("base.ndjson");
    let full_path = dir.path().join("full.ndjson");
    let nld1_dir = dir.path().join("proofs");
    fs::create_dir_all(&nld1_dir).expect("mkdir proofs");
    let nld1_path = nld1_dir.join("gate_kernel.nld1");
    fs::write(&base_path, BOUND_SPEC_BASE_NDJSON).expect("write base");
    fs::write(&full_path, bound_spec_full_ndjson(&spec_id_hex, &exec_text_hex))
        .expect("write full");
    let enc = Command::new(noble_bin())
        .args(["delta", "encode", "--base"])
        .arg(&base_path)
        .args(["--full"])
        .arg(&full_path)
        .args(["--out"])
        .arg(&nld1_path)
        .output()
        .expect("delta encode");
    assert!(enc.status.success());

    let proved_npkg = dir.path().join("proved.npkg");
    let pack_v3 = Command::new(noble_bin())
        .args(["pack", "--in"])
        .arg(&unpkg_path)
        .args(["--nld1-dir"])
        .arg(&nld1_dir)
        .args(["--out"])
        .arg(&proved_npkg)
        .arg("--json")
        .output()
        .expect("pack unpkg + nld1-dir -> .npkg v3");
    assert!(
        pack_v3.status.success(),
        "pack v3 failed: {}",
        String::from_utf8_lossy(&pack_v3.stderr)
    );
    let j_v3: Value = serde_json::from_slice(&pack_v3.stdout).expect("parse pack v3 json");
    assert_eq!(j_v3["container_kind"], "npkg/v3-spec-verified");
    assert_eq!(j_v3["proof_present"], true);

    let run_v3 = Command::new(noble_bin())
        .args(["run"])
        .arg(&proved_npkg)
        .args(["--base"])
        .arg(&base_path)
        .arg("--json")
        .output()
        .expect("run name-bound .npkg v3");
    assert!(!run_v3.status.success(), "name-bound .npkg v3 must never run");
    assert!(
        String::from_utf8_lossy(&run_v3.stderr).contains("E_NCLI_UNVERIFIED_EXEC_FORBIDDEN"),
        "expected E_NCLI_UNVERIFIED_EXEC_FORBIDDEN, got: {}",
        String::from_utf8_lossy(&run_v3.stderr)
    );
}
