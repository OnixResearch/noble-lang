#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

use noble_pcc_elf_core::blake3_core::{blake3_hash_256, Blake3CoreHasher};
use noble_pcc_elf_core::npkg_header_core::{
    NPKG_FLAG_HAS_PROOF_TABLE, NPKG_MAGIC_V3, NPKG_PROOF_ALIGN_8, NPKG_PROOF_ENTRY_BYTES,
    NPKG_PROOF_TABLE_HEADER_BYTES, NPKG_PROOF_TABLE_MAGIC, NPKG_V3_DEPTH_SPEC_VERIFIED,
    NPKG_VERSION_V3,
};
use noble_pcc_elf_core::tcb_parsers::bytearray_reflect_core::{
    is_bytearray_ref_ctor_name_bytes, is_bytearray_ref_type_name_bytes,
    parse_bytearray_ref_decimal_u64, parse_bytearray_ref_hex32, verify_bytearray_ref_binding,
    verify_bytearray_ref_binding_from_slice, verify_bytearray_ref_from_literals,
    CoreByteArrayReflectError, ReflectiveCodeLayout, BYTEARRAY_REF_CTOR_NAME,
    BYTEARRAY_REF_CTOR_NAME_BYTES, BYTEARRAY_REF_MAX_CIC_STEPS, BYTEARRAY_REF_MAX_CODE_BYTES,
    BYTEARRAY_REF_TYPE_NAME, BYTEARRAY_REF_TYPE_NAME_BYTES,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3,
    derive_delta_meaning_closure_blake3_reflective,
    verify_binary_delta_export_with_reflective_code_binding, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, DeltaVerifyPolicy, KernelCheckLimits, KernelEvalMode,
    ReflectiveCodeBinding, E_DELTA_CODE_BINDING_MISMATCH, E_DELTA_CODE_NOT_REFERENCED,
    E_DELTA_MEANING_CLOSURE_MISMATCH,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NPKG_FLAG_ELF_DYN, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED,
    NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_SYM_ISA_MAX, NPKG_SYM_NAME_MAX,
};
use noble_verify_core::npkg_v3_core::{
    compute_v3_ext_header_blake3, verify_npkg_v3_and_admit,
    verify_npkg_v3_and_admit_integrity_only, verify_npkg_v3_structural_bytes,
    NpkgV3AdmissionPolicy, NpkgV3Auth, NpkgV3ErrorKind, ProofSemanticsClass,
    ReleaseKeyCustodyProfile, NPKG_V3_HEADER_SIZE_USIZE,
};
use noble_verify_core::option_b_dag::{
    ByteListLayout, OptionBNoStdExprAst, OptionBNoStdLevelAst, E_NOSTD_OPTB_STMT_MISMATCH,
};
use noble_verify_core::ports::NoStdLeanKernel;
use noble_verify_core::pqc_lms::{
    shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_MAX_LEAVES,
    LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
};

const NLD1_PAYLOAD_DOMAIN: &str = "noble-lean-delta-export/v1";

fn repo_proofs_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../verification/gpu-lower/proofs")
        .canonicalize()
        .expect("canonicalize verification/gpu-lower/proofs")
}

fn lower_hex32(d: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in d {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn push_var_u32(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn push_str(out: &mut Vec<u8>, s: &str) {
    push_var_u32(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

fn find_lean_bin_dir() -> Option<String> {
    if let Some(dir) = std::env::var("NOBLE_LEAN_BIN_DIR")
        .ok()
        .filter(|d| !d.trim().is_empty())
    {
        let p = PathBuf::from(&dir);
        if p.join("lean").is_file() && p.join("leanexport").is_file() {
            return Some(dir);
        }
    }
    std::env::var_os("PATH").and_then(|paths| {
        std::env::split_paths(&paths)
            .find(|dir| dir.join("lean").is_file() && dir.join("leanexport").is_file())
            .map(|dir| dir.to_string_lossy().into_owned())
    })
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(tag: &str) -> Self {
        let pid = std::process::id();
        let digest = blake3_hash_256(format!("noble-bref-e2e-{tag}-{pid}").as_bytes());
        let dir = std::env::temp_dir().join(format!(
            "noble-bref-{tag}-{pid}-{}",
            &lower_hex32(&digest)[..12]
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

fn export_real_lean435_from_noble_bytearray_reflect_sem(
    bin: &str,
    tag: &str,
    export_roots: &[&str],
) -> String {
    let tmp = TempDirGuard::create(tag);
    let proofs_dir = repo_proofs_dir();
    let src_path = proofs_dir.join("NobleByteArrayReflectSem.lean");
    assert!(
        src_path.is_file(),
        "real NobleByteArrayReflectSem.lean missing at {}",
        src_path.display()
    );
    let olean_path = tmp.0.join("NobleByteArrayReflectSem.olean");

    let path_env = format!("{bin}:{}", std::env::var("PATH").unwrap_or_default());
    let c_out = Command::new(format!("{bin}/lean"))
        .env("PATH", &path_env)
        .env("LEAN_PATH", &tmp.0)
        .arg("-R")
        .arg(&proofs_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&src_path)
        .output()
        .expect("run lean 4.35 on real NobleByteArrayReflectSem.lean");
    assert!(
        c_out.status.success(),
        "lean 4.35 compile of NobleByteArrayReflectSem.lean failed:\n{}\n{}",
        String::from_utf8_lossy(&c_out.stdout),
        String::from_utf8_lossy(&c_out.stderr)
    );

    let mut cmd = Command::new(format!("{bin}/leanexport"));
    cmd.env("PATH", &path_env)
        .env("LEAN_PATH", &tmp.0)
        .arg("NobleByteArrayReflectSem")
        .arg("--");
    for root in export_roots {
        cmd.arg(root);
    }
    let e_out = cmd.output().expect("run leanexport 4.35");
    assert!(
        e_out.status.success(),
        "leanexport 4.35 failed:\n{}",
        String::from_utf8_lossy(&e_out.stderr)
    );
    String::from_utf8(e_out.stdout).expect("leanexport UTF-8")
}

fn export_real_lean435_bytearray_ref_base(bin: &str) -> String {
    export_real_lean435_from_noble_bytearray_reflect_sem(
        bin,
        "base",
        &[
            "NobleByteArrayReflect.byteArrayRefWireAnchor",
            "NobleByteArrayReflect.byteArrayRefWireAnchor_eq",
        ],
    )
}

/// Build an adversarial NLD1 delta that redeclares `NobleByteArrayReflect.ByteArrayRef`
/// and `NobleByteArrayReflect.ByteArrayRef.mk` inside the untrusted delta (against a base
/// checkpoint containing only `Eq`/`Nat`/`String` without `ByteArrayRef`).
fn build_delta_redeclared_bytearray_ref_nld1(
    cp: &BaseEnvCheckpoint,
    len_str: &str,
    hex_str: &str,
) -> Vec<u8> {
    let mut body: Vec<u8> = Vec::new();
    let strs = [
        "Eq",                    // 0
        "refl",                  // 1
        "Nat",                   // 2
        "String",                // 3
        "NobleByteArrayReflect", // 4
        "ByteArrayRef",          // 5
        "mk",                    // 6
        "NobleReflectTest",      // 7
        "kernelCodeRef",         // 8
        "kernel_bound",          // 9
        "a",                     // 10
        "b",                     // 11
        len_str,                 // 12
        hex_str,                 // 13
    ];
    for s in strs {
        push_str(&mut body, s);
    }

    let name_entries: [(u32, u32); 12] = [
        (0, 0),  // 1: Eq
        (1, 1),  // 2: Eq.refl
        (0, 2),  // 3: Nat
        (0, 3),  // 4: String
        (0, 4),  // 5: NobleByteArrayReflect
        (5, 5),  // 6: NobleByteArrayReflect.ByteArrayRef
        (6, 6),  // 7: NobleByteArrayReflect.ByteArrayRef.mk
        (0, 7),  // 8: NobleReflectTest
        (8, 8),  // 9: NobleReflectTest.kernelCodeRef
        (8, 9),  // 10: NobleReflectTest.kernel_bound
        (0, 10), // 11: a
        (0, 11), // 12: b
    ];
    for (p, si) in name_entries {
        body.push(1u8);
        push_var_u32(&mut body, p);
        push_var_u32(&mut body, si);
    }

    // Levels: 1 = Succ(0)
    body.push(1u8);
    push_var_u32(&mut body, 0);

    // Exprs 0..20
    body.push(1);
    push_var_u32(&mut body, 1); // 0: Type 0 (Sort 1)
    body.push(2);
    push_var_u32(&mut body, 3);
    push_var_u32(&mut body, 0); // 1: Const Nat []
    body.push(2);
    push_var_u32(&mut body, 4);
    push_var_u32(&mut body, 0); // 2: Const String []
    body.push(2);
    push_var_u32(&mut body, 6);
    push_var_u32(&mut body, 0); // 3: Const ByteArrayRef []
    body.push(2);
    push_var_u32(&mut body, 7);
    push_var_u32(&mut body, 0); // 4: Const ByteArrayRef.mk []
    body.push(5);
    push_var_u32(&mut body, 12);
    body.push(0);
    push_var_u32(&mut body, 2);
    push_var_u32(&mut body, 3); // 5: String -> ByteArrayRef
    body.push(5);
    push_var_u32(&mut body, 11);
    body.push(0);
    push_var_u32(&mut body, 1);
    push_var_u32(&mut body, 5); // 6: Nat -> String -> ByteArrayRef
    body.push(7);
    push_var_u32(&mut body, 12); // 7: NatLit(len_str)
    body.push(8);
    push_var_u32(&mut body, 13); // 8: StrLit(hex_str)
    body.push(3);
    push_var_u32(&mut body, 4);
    push_var_u32(&mut body, 7); // 9: ByteArrayRef.mk len
    body.push(3);
    push_var_u32(&mut body, 9);
    push_var_u32(&mut body, 8); // 10: ByteArrayRef.mk len hex
    body.push(2);
    push_var_u32(&mut body, 1);
    push_var_u32(&mut body, 1);
    push_var_u32(&mut body, 1); // 11: Const Eq [1]
    body.push(2);
    push_var_u32(&mut body, 2);
    push_var_u32(&mut body, 1);
    push_var_u32(&mut body, 1); // 12: Const Eq.refl [1]
    body.push(2);
    push_var_u32(&mut body, 9);
    push_var_u32(&mut body, 0); // 13: Const kernelCodeRef []
    body.push(3);
    push_var_u32(&mut body, 11);
    push_var_u32(&mut body, 3); // 14: Eq ByteArrayRef
    body.push(3);
    push_var_u32(&mut body, 14);
    push_var_u32(&mut body, 13); // 15: Eq ByteArrayRef kernelCodeRef
    body.push(3);
    push_var_u32(&mut body, 15);
    push_var_u32(&mut body, 13); // 16: Eq ByteArrayRef kernelCodeRef kernelCodeRef
    body.push(3);
    push_var_u32(&mut body, 12);
    push_var_u32(&mut body, 3); // 17: Eq.refl ByteArrayRef
    body.push(3);
    push_var_u32(&mut body, 17);
    push_var_u32(&mut body, 13); // 18: Eq.refl ByteArrayRef kernelCodeRef

    // Decl 0: Ind NobleByteArrayReflect.ByteArrayRef (forged inside delta!)
    body.push(5);
    push_var_u32(&mut body, 6); // name
    push_var_u32(&mut body, 0); // 0 level params
    push_var_u32(&mut body, 0); // Type 0
    push_var_u32(&mut body, 0); // num_params
    push_var_u32(&mut body, 0); // num_indices
    push_var_u32(&mut body, 1); // all_len = 1
    push_var_u32(&mut body, 6); // all[0] = ByteArrayRef
    push_var_u32(&mut body, 1); // ctors_len = 1
    push_var_u32(&mut body, 7); // ctors[0] = ByteArrayRef.mk
    body.push(0); // is_rec = false
    push_var_u32(&mut body, 0); // num_nested = 0

    // Decl 1: Ctor NobleByteArrayReflect.ByteArrayRef.mk (forged inside delta!)
    body.push(6);
    push_var_u32(&mut body, 7); // name
    push_var_u32(&mut body, 0); // 0 level params
    push_var_u32(&mut body, 6); // Nat -> String -> ByteArrayRef
    push_var_u32(&mut body, 6); // induct = ByteArrayRef
    push_var_u32(&mut body, 0); // cidx = 0
    push_var_u32(&mut body, 0); // num_params = 0
    push_var_u32(&mut body, 2); // num_fields = 2

    // Decl 2: Def NobleReflectTest.kernelCodeRef
    body.push(1);
    push_var_u32(&mut body, 9);
    push_var_u32(&mut body, 0);
    push_var_u32(&mut body, 3);
    push_var_u32(&mut body, 10);
    body.push(1);

    // Decl 3: Thm NobleReflectTest.kernel_bound
    body.push(2);
    push_var_u32(&mut body, 10);
    push_var_u32(&mut body, 0);
    push_var_u32(&mut body, 16);
    push_var_u32(&mut body, 18);

    let mut wire = Vec::with_capacity(96 + body.len());
    wire.extend_from_slice(b"NLD1");
    wire.extend_from_slice(&1u16.to_le_bytes());
    wire.extend_from_slice(&0u16.to_le_bytes());
    wire.extend_from_slice(&cp.closure_blake3());
    wire.extend_from_slice(&(cp.base_decl_count() as u32).to_le_bytes());
    wire.extend_from_slice(&4u32.to_le_bytes());
    wire.extend_from_slice(&(strs.len() as u32).to_le_bytes());
    wire.extend_from_slice(&(name_entries.len() as u32).to_le_bytes());
    wire.extend_from_slice(&1u32.to_le_bytes());
    wire.extend_from_slice(&19u32.to_le_bytes());
    let mut h = Blake3CoreHasher::new();
    h.update(NLD1_PAYLOAD_DOMAIN.as_bytes());
    h.update_byte(0u8);
    h.update(&wire);
    h.update(&body);
    let payload_digest = h.finalize();
    wire.extend_from_slice(&payload_digest);
    wire.extend_from_slice(&body);
    wire
}

/// Encode an O(1) NLD1 delta declaring:
/// - `Def NobleReflectTest.codeSpec (r : ByteArrayRef) : Prop := Eq ByteArrayRef r r`
///   (or sabotaged semantics when `sabotage_sem == true`)
/// - `Def NobleReflectTest.kernelCodeRef : ByteArrayRef := ByteArrayRef.mk <len> "<hex>"`
/// - `Thm NobleReflectTest.kernel_bound : codeSpec kernelCodeRef := Eq.refl ByteArrayRef kernelCodeRef`
///   (or an unreferenced theorem `Eq Nat Nat.zero Nat.zero` when `thm_refs_code == false`).
fn build_bytearray_ref_delta_nld1(
    cp: &BaseEnvCheckpoint,
    len_str: &str,
    hex_str: &str,
    thm_refs_code: bool,
    sabotage_sem: bool,
) -> Vec<u8> {
    let mut body: Vec<u8> = Vec::new();
    let strs = [
        "Eq",                    // 0
        "refl",                  // 1
        "Nat",                   // 2
        "zero",                  // 3
        "NobleByteArrayReflect", // 4
        "ByteArrayRef",          // 5
        "mk",                    // 6
        "NobleReflectTest",      // 7
        "codeSpec",              // 8
        "kernelCodeRef",         // 9
        "kernel_bound",          // 10
        "r",                     // 11
        len_str,                 // 12
        hex_str,                 // 13
    ];
    for s in strs {
        push_str(&mut body, s);
    }

    let name_entries: [(u32, u32); 12] = [
        (0, 0),  // 1: Eq
        (1, 1),  // 2: Eq.refl
        (0, 2),  // 3: Nat
        (3, 3),  // 4: Nat.zero
        (0, 4),  // 5: NobleByteArrayReflect
        (5, 5),  // 6: NobleByteArrayReflect.ByteArrayRef
        (6, 6),  // 7: NobleByteArrayReflect.ByteArrayRef.mk
        (0, 7),  // 8: NobleReflectTest
        (8, 8),  // 9: NobleReflectTest.codeSpec
        (8, 9),  // 10: NobleReflectTest.kernelCodeRef
        (8, 10), // 11: NobleReflectTest.kernel_bound
        (0, 11), // 12: r
    ];
    for (p, si) in name_entries {
        body.push(1u8);
        push_var_u32(&mut body, p);
        push_var_u32(&mut body, si);
    }

    // Levels: 1 = Succ(0)
    body.push(1u8);
    push_var_u32(&mut body, 0);

    // Exprs 0..27
    body.push(1);
    push_var_u32(&mut body, 0); // 0: Prop
    body.push(0);
    push_var_u32(&mut body, 0); // 1: b0
    body.push(2);
    push_var_u32(&mut body, 6);
    push_var_u32(&mut body, 0); // 2: Const ByteArrayRef []
    body.push(2);
    push_var_u32(&mut body, 7);
    push_var_u32(&mut body, 0); // 3: Const ByteArrayRef.mk []
    body.push(2);
    push_var_u32(&mut body, 1);
    push_var_u32(&mut body, 1);
    push_var_u32(&mut body, 1); // 4: Const Eq [1]
    body.push(2);
    push_var_u32(&mut body, 2);
    push_var_u32(&mut body, 1);
    push_var_u32(&mut body, 1); // 5: Const Eq.refl [1]
    body.push(2);
    push_var_u32(&mut body, 3);
    push_var_u32(&mut body, 0); // 6: Const Nat []
    body.push(2);
    push_var_u32(&mut body, 4);
    push_var_u32(&mut body, 0); // 7: Const Nat.zero []
    body.push(5);
    push_var_u32(&mut body, 12);
    body.push(0);
    push_var_u32(&mut body, 2);
    push_var_u32(&mut body, 0); // 8: ByteArrayRef -> Prop
    body.push(3);
    push_var_u32(&mut body, 4);
    push_var_u32(&mut body, 2); // 9: Eq ByteArrayRef
    body.push(3);
    push_var_u32(&mut body, 9);
    push_var_u32(&mut body, 1); // 10: Eq ByteArrayRef b0
    body.push(3);
    push_var_u32(&mut body, 10);
    push_var_u32(&mut body, 1); // 11: Eq ByteArrayRef b0 b0
    body.push(3);
    push_var_u32(&mut body, 4);
    push_var_u32(&mut body, 6); // 12: Eq Nat
    body.push(3);
    push_var_u32(&mut body, 12);
    push_var_u32(&mut body, 7); // 13: Eq Nat 0
    body.push(3);
    push_var_u32(&mut body, 13);
    push_var_u32(&mut body, 7); // 14: Eq Nat 0 0
    body.push(4);
    push_var_u32(&mut body, 12);
    body.push(0);
    push_var_u32(&mut body, 2);
    push_var_u32(&mut body, if sabotage_sem { 14 } else { 11 }); // 15: codeSpec val
    body.push(7);
    push_var_u32(&mut body, 12); // 16: NatLit(len_str)
    body.push(8);
    push_var_u32(&mut body, 13); // 17: StrLit(hex_str)
    body.push(3);
    push_var_u32(&mut body, 3);
    push_var_u32(&mut body, 16); // 18: ByteArrayRef.mk len
    body.push(3);
    push_var_u32(&mut body, 18);
    push_var_u32(&mut body, 17); // 19: ByteArrayRef.mk len hex
    body.push(2);
    push_var_u32(&mut body, 9);
    push_var_u32(&mut body, 0); // 20: Const codeSpec []
    body.push(2);
    push_var_u32(&mut body, 10);
    push_var_u32(&mut body, 0); // 21: Const kernelCodeRef []
    body.push(3);
    push_var_u32(&mut body, 20);
    push_var_u32(&mut body, 21); // 22: codeSpec kernelCodeRef
    body.push(3);
    push_var_u32(&mut body, 5);
    push_var_u32(&mut body, 2); // 23: Eq.refl ByteArrayRef
    body.push(3);
    push_var_u32(&mut body, 23);
    push_var_u32(&mut body, 21); // 24: Eq.refl ByteArrayRef kernelCodeRef
    body.push(3);
    push_var_u32(&mut body, 5);
    push_var_u32(&mut body, 6); // 25: Eq.refl Nat
    body.push(3);
    push_var_u32(&mut body, 25);
    push_var_u32(&mut body, 7); // 26: Eq.refl Nat 0

    // Decl 0: Def NobleReflectTest.codeSpec
    body.push(1);
    push_var_u32(&mut body, 9);
    push_var_u32(&mut body, 0);
    push_var_u32(&mut body, 8);
    push_var_u32(&mut body, 15);
    body.push(1);

    // Decl 1: Def NobleReflectTest.kernelCodeRef
    body.push(1);
    push_var_u32(&mut body, 10);
    push_var_u32(&mut body, 0);
    push_var_u32(&mut body, 2);
    push_var_u32(&mut body, 19);
    body.push(1);

    // Decl 2: Thm NobleReflectTest.kernel_bound
    body.push(2);
    push_var_u32(&mut body, 11);
    push_var_u32(&mut body, 0);
    if thm_refs_code {
        push_var_u32(&mut body, 22);
        push_var_u32(&mut body, if sabotage_sem { 26 } else { 24 });
    } else {
        push_var_u32(&mut body, 14);
        push_var_u32(&mut body, 26);
    }

    let mut wire = Vec::with_capacity(96 + body.len());
    wire.extend_from_slice(b"NLD1");
    wire.extend_from_slice(&1u16.to_le_bytes());
    wire.extend_from_slice(&0u16.to_le_bytes());
    wire.extend_from_slice(&cp.closure_blake3());
    wire.extend_from_slice(&(cp.base_decl_count() as u32).to_le_bytes());
    wire.extend_from_slice(&3u32.to_le_bytes());
    wire.extend_from_slice(&(strs.len() as u32).to_le_bytes());
    wire.extend_from_slice(&(name_entries.len() as u32).to_le_bytes());
    wire.extend_from_slice(&1u32.to_le_bytes());
    wire.extend_from_slice(&27u32.to_le_bytes());
    let mut h = Blake3CoreHasher::new();
    h.update(NLD1_PAYLOAD_DOMAIN.as_bytes());
    h.update_byte(0u8);
    h.update(&wire);
    h.update(&body);
    let payload_digest = h.finalize();
    wire.extend_from_slice(&payload_digest);
    wire.extend_from_slice(&body);
    wire
}

fn expected_stmt_ast() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::App(
        Box::new(OptionBNoStdExprAst::Const(
            "NobleReflectTest.codeSpec".to_string(),
        )),
        Box::new(OptionBNoStdExprAst::Const(
            "NobleReflectTest.kernelCodeRef".to_string(),
        )),
    )
}

fn limits() -> KernelCheckLimits {
    KernelCheckLimits {
        max_steps: 20_000_000,
        max_depth: 512,
        max_expr_nodes: 1_000_000,
        max_decls: 100_000,
    }
}

#[test]
fn verus_bytearray_ref_core_offline_controls_16k_64k_128k() {
    for &size in &[16_384usize, 65_536usize, 131_072usize] {
        let mut code = vec![0u8; size];
        for (i, b) in code.iter_mut().enumerate() {
            *b = ((i * 37 + 13) & 0xff) as u8;
        }
        let digest = blake3_hash_256(&code);
        let hex = lower_hex32(&digest);
        let w =
            verify_bytearray_ref_from_literals(size.to_string().as_bytes(), hex.as_bytes(), &code)
                .expect("valid ByteArrayRef witness");
        assert_eq!(w.code_len(), size as u64);
        assert_eq!(w.blake3_digest(), digest);
        assert!(w.digest_nonzero() && w.length_matched() && w.digest_matched());

        // 1-bit flip rejected
        code[size / 2] ^= 0x40;
        assert_eq!(
            verify_bytearray_ref_binding(size as u64, &digest, &code),
            Err(CoreByteArrayReflectError::DigestMismatch)
        );
        code[size / 2] ^= 0x40;

        // Truncation rejected
        assert_eq!(
            verify_bytearray_ref_binding(size as u64, &digest, &code[..size - 1]),
            Err(CoreByteArrayReflectError::LengthMismatch)
        );
    }

    assert_eq!(
        verify_bytearray_ref_binding_from_slice(16, &[1u8; 31], &[0u8; 16]),
        Err(CoreByteArrayReflectError::InvalidDigestLength)
    );
    assert_eq!(
        verify_bytearray_ref_binding(16, &[0u8; 32], &[0u8; 16]),
        Err(CoreByteArrayReflectError::ZeroDigest)
    );
    assert_eq!(
        verify_bytearray_ref_binding(BYTEARRAY_REF_MAX_CODE_BYTES + 1, &[1u8; 32], &[]),
        Err(CoreByteArrayReflectError::CodeTooLarge)
    );
    assert_eq!(
        parse_bytearray_ref_hex32(&[b'A'; 64]),
        Err(CoreByteArrayReflectError::InvalidHexDigest)
    );
    assert_eq!(
        parse_bytearray_ref_decimal_u64(b"0128"),
        Err(CoreByteArrayReflectError::InvalidDecimalLength)
    );
    assert_eq!(
        ReflectiveCodeLayout::from_legacy_layout(ByteListLayout::FlatU8).wire_tag(),
        0
    );
    assert_eq!(
        ReflectiveCodeLayout::from_legacy_layout(ByteListLayout::FlatU8).to_legacy_layout(),
        ByteListLayout::FlatU8
    );
    assert_eq!(
        ReflectiveCodeLayout::from_legacy_layout(ByteListLayout::ChunkedListU8).wire_tag(),
        1
    );
    assert_eq!(
        ReflectiveCodeLayout::from_legacy_layout(ByteListLayout::ChunkedListU8).to_legacy_layout(),
        ByteListLayout::ChunkedListU8
    );
    assert_eq!(ReflectiveCodeLayout::Blake3ByteArrayRef.wire_tag(), 2);
    assert_eq!(
        ReflectiveCodeLayout::Blake3ByteArrayRef.to_legacy_layout(),
        ByteListLayout::Blake3ByteArrayRef
    );
    assert_eq!(
        ReflectiveCodeLayout::from_legacy_layout(ByteListLayout::Blake3ByteArrayRef),
        ReflectiveCodeLayout::Blake3ByteArrayRef
    );
    assert!(ReflectiveCodeLayout::Blake3ByteArrayRef.is_bytearray_ref());
    assert_eq!(
        ReflectiveCodeLayout::from_wire_tag(ReflectiveCodeLayout::Blake3ByteArrayRef.wire_tag()),
        Some(ReflectiveCodeLayout::Blake3ByteArrayRef)
    );
    assert_eq!(ReflectiveCodeLayout::from_wire_tag(3), None);
    assert_eq!(
        BYTEARRAY_REF_TYPE_NAME.as_bytes(),
        &BYTEARRAY_REF_TYPE_NAME_BYTES
    );
    assert_eq!(
        BYTEARRAY_REF_CTOR_NAME.as_bytes(),
        &BYTEARRAY_REF_CTOR_NAME_BYTES
    );
    assert!(is_bytearray_ref_type_name_bytes(
        BYTEARRAY_REF_TYPE_NAME.as_bytes()
    ));
    assert!(!is_bytearray_ref_type_name_bytes(b"Fake.ByteArrayRef"));
    assert!(is_bytearray_ref_ctor_name_bytes(
        BYTEARRAY_REF_CTOR_NAME.as_bytes()
    ));
    assert!(!is_bytearray_ref_ctor_name_bytes(b"Fake.ByteArrayRef.mk"));
}

#[test]
fn bytearray_ref_breaks_8k_ceiling_sub_ms_at_16k_64k_128k() {
    let Some(bin) = find_lean_bin_dir() else {
        assert!(
            std::env::var("NOBLE_REQUIRE_LEAN").ok().as_deref() != Some("1"),
            "NOBLE_REQUIRE_LEAN=1 set but Lean 4.35 not found"
        );
        eprintln!("SKIP: Lean 4.35 not found in NOBLE_LEAN_BIN_DIR or PATH");
        return;
    };
    let base_ndjson = export_real_lean435_bytearray_ref_base(&bin);
    let cp = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &limits(),
    )
    .expect("checkpoint real Lean 4.35 ByteArrayRef base environment");

    // Consumer derives meaning closure pin ONCE from placeholder spec delta.
    let placeholder_hex = lower_hex32(&[0x11u8; 32]);
    let spec_nld1 = build_bytearray_ref_delta_nld1(&cp, "0", &placeholder_hex, true, false);
    let expected_stmt = expected_stmt_ast();
    let mc_pin = derive_delta_meaning_closure_blake3_reflective(
        &cp,
        &spec_nld1,
        &expected_stmt,
        "NobleReflectTest.kernelCodeRef",
        ReflectiveCodeLayout::Blake3ByteArrayRef,
        limits(),
    )
    .expect("derive consumer meaning_closure_blake3 for ByteArrayRef");

    let kernel = NoStdLeanKernel::default();
    let mut pol = DeltaVerifyPolicy::default_nostd();
    pol.limits = limits();
    pol.target_root = Some("NobleReflectTest.kernel_bound".to_string());
    pol.expected_statement = Some(expected_stmt);

    let mut observed_steps: Vec<u64> = Vec::new();
    for &size in &[16_384usize, 65_536usize, 131_072usize] {
        let mut code = vec![0u8; size];
        for (i, b) in code.iter_mut().enumerate() {
            *b = ((i * 37 + 13) & 0xff) as u8;
        }
        let digest = blake3_hash_256(&code);
        let hex = lower_hex32(&digest);
        let nld1 = build_bytearray_ref_delta_nld1(&cp, &size.to_string(), &hex, true, false);

        let warm = kernel
            .verify_binary_delta_export_with_bytearray_ref(
                &cp,
                &nld1,
                &pol,
                "NobleReflectTest.kernelCodeRef".to_string(),
                mc_pin,
                &code,
            )
            .expect("Blake3ByteArrayRef replay must succeed");
        assert!(
            warm.steps_used() < BYTEARRAY_REF_MAX_CIC_STEPS,
            "expected O(1) CIC steps < {}, got {} for {} bytes",
            BYTEARRAY_REF_MAX_CIC_STEPS,
            warm.steps_used(),
            size
        );
        assert_eq!(warm.meaning_closure_blake3(), Some(mc_pin));
        assert!(warm.target_axioms_used().unwrap_or(&[]).is_empty());
        observed_steps.push(warm.steps_used());

        let t0 = Instant::now();
        let iters = 20u32;
        for _ in 0..iters {
            let rep = kernel
                .verify_binary_delta_export_with_bytearray_ref(
                    &cp,
                    &nld1,
                    &pol,
                    "NobleReflectTest.kernelCodeRef".to_string(),
                    mc_pin,
                    &code,
                )
                .expect("benchmark replay");
            assert_eq!(rep.steps_used(), warm.steps_used());
        }
        let avg_us = t0.elapsed().as_micros() as f64 / (iters as f64);
        eprintln!(
            "BENCH_BYTEARRAY_REF size={}B wire={}B cic_steps={} avg_ms={:.4} ({:.1} us)",
            size,
            nld1.len(),
            warm.steps_used(),
            avg_us / 1000.0,
            avg_us
        );
    }
    assert_eq!(
        observed_steps[0], observed_steps[1],
        "CIC steps must be O(1) invariant between 16K and 64K"
    );
    assert_eq!(
        observed_steps[1], observed_steps[2],
        "CIC steps must be O(1) invariant between 64K and 128K"
    );
}

#[test]
fn bytearray_ref_fail_closed_negative_controls() {
    let Some(bin) = find_lean_bin_dir() else {
        assert!(
            std::env::var("NOBLE_REQUIRE_LEAN").ok().as_deref() != Some("1"),
            "NOBLE_REQUIRE_LEAN=1 set but Lean 4.35 not found"
        );
        eprintln!("SKIP: Lean 4.35 not found in NOBLE_LEAN_BIN_DIR or PATH");
        return;
    };
    let base_ndjson = export_real_lean435_bytearray_ref_base(&bin);
    let cp = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &limits(),
    )
    .expect("checkpoint base");

    let expected_stmt = expected_stmt_ast();
    let spec_nld1 =
        build_bytearray_ref_delta_nld1(&cp, "0", &lower_hex32(&[0x22u8; 32]), true, false);
    let mc_pin = derive_delta_meaning_closure_blake3_reflective(
        &cp,
        &spec_nld1,
        &expected_stmt,
        "NobleReflectTest.kernelCodeRef",
        ReflectiveCodeLayout::Blake3ByteArrayRef,
        limits(),
    )
    .expect("derive mc pin");

    let mut code = vec![0u8; 65_536];
    for (i, b) in code.iter_mut().enumerate() {
        *b = ((i * 53 + 7) & 0xff) as u8;
    }
    let digest = blake3_hash_256(&code);
    let hex = lower_hex32(&digest);
    let valid_nld1 = build_bytearray_ref_delta_nld1(&cp, "65536", &hex, true, false);

    let mut pol = DeltaVerifyPolicy::default_nostd();
    pol.limits = limits();
    pol.target_root = Some("NobleReflectTest.kernel_bound".to_string());
    pol.expected_statement = Some(expected_stmt);

    let binding = ReflectiveCodeBinding {
        code_def: "NobleReflectTest.kernelCodeRef".to_string(),
        code_layout: ReflectiveCodeLayout::Blake3ByteArrayRef,
        meaning_closure_blake3: mc_pin,
    };

    // 1. 1-bit tamper at start, middle, end
    for &idx in &[0usize, 32_768usize, 65_535usize] {
        let mut tampered = code.clone();
        tampered[idx] ^= 0x01;
        let err = verify_binary_delta_export_with_reflective_code_binding(
            &cp,
            &valid_nld1,
            &pol,
            KernelEvalMode::Standard,
            &binding,
            &tampered,
        )
        .expect_err("1-bit tampered binary MUST be rejected");
        assert_eq!(err.code, E_DELTA_CODE_BINDING_MISMATCH);
    }

    // 2. Length truncation and extension
    let err_trunc = verify_binary_delta_export_with_reflective_code_binding(
        &cp,
        &valid_nld1,
        &pol,
        KernelEvalMode::Standard,
        &binding,
        &code[..65_535],
    )
    .expect_err("truncated binary MUST be rejected");
    assert_eq!(err_trunc.code, E_DELTA_CODE_BINDING_MISMATCH);

    let mut extended = code.clone();
    extended.push(0x90);
    let err_ext = verify_binary_delta_export_with_reflective_code_binding(
        &cp,
        &valid_nld1,
        &pol,
        KernelEvalMode::Standard,
        &binding,
        &extended,
    )
    .expect_err("extended binary MUST be rejected");
    assert_eq!(err_ext.code, E_DELTA_CODE_BINDING_MISMATCH);

    // 3. All-zero digest forgery
    let zero_nld1 = build_bytearray_ref_delta_nld1(&cp, "65536", &"0".repeat(64), true, false);
    let err_zero = verify_binary_delta_export_with_reflective_code_binding(
        &cp,
        &zero_nld1,
        &pol,
        KernelEvalMode::Standard,
        &binding,
        &code,
    )
    .expect_err("all-zero digest MUST be rejected");
    assert_eq!(err_zero.code, E_DELTA_CODE_BINDING_MISMATCH);

    // 4. Uppercase hex digest rejected
    let upper_nld1 =
        build_bytearray_ref_delta_nld1(&cp, "65536", &hex.to_ascii_uppercase(), true, false);
    let err_upper = verify_binary_delta_export_with_reflective_code_binding(
        &cp,
        &upper_nld1,
        &pol,
        KernelEvalMode::Standard,
        &binding,
        &code,
    )
    .expect_err("uppercase hex digest MUST be rejected");
    assert_eq!(err_upper.code, E_DELTA_CODE_BINDING_MISMATCH);

    // 5. Target theorem NOT referencing code_def
    let unref_nld1 = build_bytearray_ref_delta_nld1(&cp, "65536", &hex, false, false);
    let mut pol_unref = DeltaVerifyPolicy::default_nostd();
    pol_unref.limits = limits();
    pol_unref.target_root = Some("NobleReflectTest.kernel_bound".to_string());
    let eq_nat = OptionBNoStdExprAst::App(
        Box::new(OptionBNoStdExprAst::ConstLevels(
            "Eq".to_string(),
            vec![OptionBNoStdLevelAst::Succ(Box::new(
                OptionBNoStdLevelAst::Zero,
            ))],
        )),
        Box::new(OptionBNoStdExprAst::Const("Nat".to_string())),
    );
    let eq_nat_0 = OptionBNoStdExprAst::App(
        Box::new(eq_nat),
        Box::new(OptionBNoStdExprAst::Const("Nat.zero".to_string())),
    );
    pol_unref.expected_statement = Some(OptionBNoStdExprAst::App(
        Box::new(eq_nat_0),
        Box::new(OptionBNoStdExprAst::Const("Nat.zero".to_string())),
    ));
    let err_unref = verify_binary_delta_export_with_reflective_code_binding(
        &cp,
        &unref_nld1,
        &pol_unref,
        KernelEvalMode::Standard,
        &binding,
        &code,
    )
    .expect_err("unreferenced code_def MUST be rejected");
    assert_eq!(err_unref.code, E_DELTA_CODE_NOT_REFERENCED);

    // 6. Sabotaged semantics under same name -> meaning_closure mismatch
    let sab_nld1 = build_bytearray_ref_delta_nld1(&cp, "65536", &hex, true, true);
    let err_sab = verify_binary_delta_export_with_reflective_code_binding(
        &cp,
        &sab_nld1,
        &pol,
        KernelEvalMode::Standard,
        &binding,
        &code,
    )
    .expect_err("sabotaged semantics MUST be rejected");
    assert_eq!(err_sab.code, E_DELTA_MEANING_CLOSURE_MISMATCH);

    // 7. Wrong expected statement -> statement mismatch
    let mut pol_bad_stmt = pol.clone();
    pol_bad_stmt.expected_statement = Some(OptionBNoStdExprAst::ConstLevels(
        "Eq".to_string(),
        vec![OptionBNoStdLevelAst::Zero],
    ));
    let err_stmt = verify_binary_delta_export_with_reflective_code_binding(
        &cp,
        &valid_nld1,
        &pol_bad_stmt,
        KernelEvalMode::Standard,
        &binding,
        &code,
    )
    .expect_err("wrong statement MUST be rejected");
    assert_eq!(err_stmt.code, E_NOSTD_OPTB_STMT_MISMATCH);

    // 8. Audit1-HIGH-5: Delta-redeclared `NobleByteArrayReflect.ByteArrayRef` / `.mk`
    // against a base checkpoint lacking `ByteArrayRef` MUST be rejected fail-closed.
    let base_no_bref_ndjson = export_real_lean435_from_noble_bytearray_reflect_sem(
        &bin,
        "base-no-bref",
        &["Eq.refl", "Nat.succ", "String.ofByteArray"],
    );
    let cp_no_bref = checkpoint_base_env(
        base_no_bref_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &limits(),
    )
    .expect("checkpoint base without ByteArrayRef");
    let forged_delta = build_delta_redeclared_bytearray_ref_nld1(&cp_no_bref, "65536", &hex);
    let forged_stmt = OptionBNoStdExprAst::App(
        Box::new(OptionBNoStdExprAst::App(
            Box::new(OptionBNoStdExprAst::App(
                Box::new(OptionBNoStdExprAst::ConstLevels(
                    "Eq".to_string(),
                    vec![OptionBNoStdLevelAst::Succ(Box::new(
                        OptionBNoStdLevelAst::Zero,
                    ))],
                )),
                Box::new(OptionBNoStdExprAst::Const(
                    BYTEARRAY_REF_TYPE_NAME.to_string(),
                )),
            )),
            Box::new(OptionBNoStdExprAst::Const(
                "NobleReflectTest.kernelCodeRef".to_string(),
            )),
        )),
        Box::new(OptionBNoStdExprAst::Const(
            "NobleReflectTest.kernelCodeRef".to_string(),
        )),
    );
    let err_derive_forged = derive_delta_meaning_closure_blake3_reflective(
        &cp_no_bref,
        &forged_delta,
        &forged_stmt,
        "NobleReflectTest.kernelCodeRef",
        ReflectiveCodeLayout::Blake3ByteArrayRef,
        limits(),
    )
    .expect_err("delta-redeclared ByteArrayRef MUST be rejected in derive_mc");
    assert_eq!(err_derive_forged.code, E_DELTA_CODE_BINDING_MISMATCH);

    let mut pol_forged = DeltaVerifyPolicy::default_nostd();
    pol_forged.limits = limits();
    pol_forged.target_root = Some("NobleReflectTest.kernel_bound".to_string());
    pol_forged.expected_statement = Some(forged_stmt);
    let forged_binding = ReflectiveCodeBinding {
        code_def: "NobleReflectTest.kernelCodeRef".to_string(),
        code_layout: ReflectiveCodeLayout::Blake3ByteArrayRef,
        meaning_closure_blake3: [0x33u8; 32],
    };
    let err_verify_forged = verify_binary_delta_export_with_reflective_code_binding(
        &cp_no_bref,
        &forged_delta,
        &pol_forged,
        KernelEvalMode::Standard,
        &forged_binding,
        &code,
    )
    .expect_err("delta-redeclared ByteArrayRef MUST be rejected in verify");
    assert_eq!(err_verify_forged.code, E_DELTA_CODE_BINDING_MISMATCH);
}

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

struct NpkgV3TestSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl NpkgV3TestSigner {
    fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(tmp);
        shake256_32(&buf)
    }

    fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut kc_buf = [0u8; 22 + LMOTS_P * 32];
            kc_buf[0..16].copy_from_slice(&tree_i);
            kc_buf[16..20].copy_from_slice(&q_be);
            kc_buf[20..22].copy_from_slice(&LMS_D_PBLC);
            for i in 0..LMOTS_P {
                let mut tmp = Self::ots_secret(&seed, &tree_i, q, i as u16);
                for j in 0u8..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                let off = 22 + i * 32;
                kc_buf[off..off + 32].copy_from_slice(&tmp);
            }
            let kc = shake256_32(&kc_buf);
            let mut leaf_buf = [0u8; 54];
            leaf_buf[0..16].copy_from_slice(&tree_i);
            leaf_buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
            leaf_buf[20..22].copy_from_slice(&LMS_D_LEAF);
            leaf_buf[22..54].copy_from_slice(&kc);
            nodes[(LMS_MAX_LEAVES + q) as usize] = shake256_32(&leaf_buf);
        }
        for r in (1..LMS_MAX_LEAVES as usize).rev() {
            let mut intr_buf = [0u8; 86];
            intr_buf[0..16].copy_from_slice(&tree_i);
            intr_buf[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            intr_buf[20..22].copy_from_slice(&LMS_D_INTR);
            intr_buf[22..54].copy_from_slice(&nodes[2 * r]);
            intr_buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&intr_buf);
        }
        Self {
            tree_i,
            seed,
            nodes,
        }
    }

    fn pubkey(&self) -> LmsPublicKey {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid test LMS pubkey")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        let q_be = q.to_be_bytes();
        let mut q_buf = Vec::with_capacity(54 + msg.len());
        q_buf.extend_from_slice(&self.tree_i);
        q_buf.extend_from_slice(&q_be);
        q_buf.extend_from_slice(&LMS_D_MESG);
        q_buf.extend_from_slice(&c);
        q_buf.extend_from_slice(msg);
        let q_hash = shake256_32(&q_buf);
        let mut cksum: u16 = 0;
        for &b in &q_hash {
            cksum = cksum.wrapping_add(255u16 - u16::from(b));
        }
        let mut digits = [0u8; LMOTS_P];
        digits[0..32].copy_from_slice(&q_hash);
        digits[32] = (cksum >> 8) as u8;
        digits[33] = (cksum & 0xff) as u8;

        let mut raw = Vec::with_capacity(1292);
        raw.extend_from_slice(&q_be);
        raw.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw.extend_from_slice(&c);
        for (i, &a) in digits.iter().enumerate() {
            let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            raw.extend_from_slice(&tmp);
        }
        raw.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_idx = (LMS_MAX_LEAVES + q) as usize;
        for _ in 0..LMS_TREE_HEIGHT {
            raw.extend_from_slice(&self.nodes[node_idx ^ 1]);
            node_idx /= 2;
        }
        LmsSignature::from_bytes(&raw).expect("valid test LMS signature")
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

fn write_nul_field(dst: &mut [u8], s: &str) {
    let b = s.as_bytes();
    assert!(!b.is_empty() && b.len() < dst.len() && !b.contains(&0u8));
    dst.fill(0);
    dst[0..b.len()].copy_from_slice(b);
}

fn build_minimal_x86_elf64_dyn(code: &[u8]) -> Vec<u8> {
    let mut elf = vec![0u8; 0x1000 + code.len()];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
    elf[64..68].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    elf[68..72].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    elf[72..80].copy_from_slice(&0x1000u64.to_le_bytes()); // p_offset
    elf[80..88].copy_from_slice(&0x1000u64.to_le_bytes()); // p_vaddr
    elf[88..96].copy_from_slice(&0x1000u64.to_le_bytes()); // p_paddr
    elf[96..104].copy_from_slice(&(code.len() as u64).to_le_bytes());
    elf[104..112].copy_from_slice(&(code.len() as u64).to_le_bytes());
    elf[112..120].copy_from_slice(&0x1000u64.to_le_bytes());
    elf[0x1000..0x1000 + code.len()].copy_from_slice(code);
    elf
}

fn build_single_symbol_npkg_v3_bytes(
    sym_name: &str,
    target_root: &str,
    code: &[u8],
    nld1: &[u8],
) -> Vec<u8> {
    let isa = NpkgCoreIsaProfile::X86_64Baseline;
    let payload_bytes = build_minimal_x86_elf64_dyn(code);
    let metadata_bytes = br#"{"schema":"bref-gate17-v3-e2e/v1"}"#;
    let spec_id = blake3_hash_256(b"bref-gate17-spec-id");
    let contract_id = blake3_hash_256(b"bref-gate17-contract-id");
    let abi_id = blake3_hash_256(b"bref-gate17-abi-id");
    let sym_spec_id = blake3_hash_256(b"bref-gate17-sym-spec-id");
    let sym_art_b3 = blake3_hash_256(code);
    let nld1_b3 = blake3_hash_256(nld1);

    let mut symtab = [0u8; NPKG_SYMTAB_ENTRY_SIZE];
    write_nul_field(&mut symtab[0..NPKG_SYM_NAME_MAX], sym_name);
    symtab[64..68].copy_from_slice(&0u32.to_le_bytes());
    symtab[68..72].copy_from_slice(&(code.len() as u32).to_le_bytes());
    symtab[72..76].copy_from_slice(&0u32.to_le_bytes());
    write_nul_field(&mut symtab[80..80 + NPKG_SYM_ISA_MAX], isa.as_str());

    let dir_end = (NPKG_PROOF_TABLE_HEADER_BYTES as usize) + (NPKG_PROOF_ENTRY_BYTES as usize);
    let mut proof_table = vec![0u8; dir_end];
    proof_table[0..8].copy_from_slice(&NPKG_PROOF_TABLE_MAGIC);
    proof_table[8..12].copy_from_slice(&1u32.to_le_bytes());
    let nld1_off = align_up(proof_table.len(), NPKG_PROOF_ALIGN_8 as usize);
    proof_table.resize(nld1_off, 0);
    proof_table.extend_from_slice(nld1);

    let rec_off = NPKG_PROOF_TABLE_HEADER_BYTES as usize;
    let rec = &mut proof_table[rec_off..rec_off + (NPKG_PROOF_ENTRY_BYTES as usize)];
    rec[0..32].copy_from_slice(&sym_spec_id);
    rec[32..64].copy_from_slice(&contract_id);
    rec[64..96].copy_from_slice(&abi_id);
    rec[96..128].copy_from_slice(&sym_art_b3);
    rec[128..160].copy_from_slice(&nld1_b3);
    rec[160..168].copy_from_slice(&(nld1_off as u64).to_le_bytes());
    rec[168..176].copy_from_slice(&(nld1.len() as u64).to_le_bytes());
    rec[176..180].copy_from_slice(&0u32.to_le_bytes());
    rec[180..184].copy_from_slice(&isa.wire_id().to_le_bytes());
    rec[184..188].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
    write_nul_field(&mut rec[192..256], target_root);

    let mut out = vec![0u8; NPKG_V3_HEADER_SIZE_USIZE];
    let symtab_off = align_up(out.len(), 8);
    out.resize(symtab_off, 0);
    out.extend_from_slice(&symtab);

    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(metadata_bytes);

    let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(code);

    let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(payload_off, 0);
    out.extend_from_slice(&payload_bytes);

    let proof_table_off = align_up(out.len(), NPKG_PROOF_ALIGN_8 as usize);
    out.resize(proof_table_off, 0);
    out.extend_from_slice(&proof_table);

    let total_file_len = out.len() as u64;
    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_HAS_PROOF_TABLE | NPKG_FLAG_ELF_DYN;

    let symtab_b3 = blake3_hash_256(&symtab);
    let meta_b3 = blake3_hash_256(metadata_bytes);
    let payload_b3 = blake3_hash_256(&payload_bytes);
    let exec_b3 = blake3_hash_256(code);
    let empty_b3 = blake3_hash_256(&[]);
    let proof_table_b3 = blake3_hash_256(&proof_table);

    let mut ext_hdr = [0u8; 64];
    ext_hdr[0..8].copy_from_slice(&(proof_table_off as u64).to_le_bytes());
    ext_hdr[8..16].copy_from_slice(&(proof_table.len() as u64).to_le_bytes());
    ext_hdr[16..20].copy_from_slice(&1u32.to_le_bytes());
    ext_hdr[20..24].copy_from_slice(&(NPKG_PROOF_ENTRY_BYTES as u32).to_le_bytes());
    ext_hdr[24..28].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
    ext_hdr[32..64].copy_from_slice(&proof_table_b3);
    out[512..576].copy_from_slice(&ext_hdr);
    let ext_hdr_b3 = compute_v3_ext_header_blake3(&ext_hdr);

    out[0..8].copy_from_slice(&NPKG_MAGIC_V3);
    out[8..12].copy_from_slice(&NPKG_VERSION_V3.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
    out[152..156].copy_from_slice(&1u32.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(metadata_bytes.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(payload_bytes.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(code.len() as u64).to_le_bytes());
    out[208..216].copy_from_slice(&0u64.to_le_bytes());
    out[216..224].copy_from_slice(&0u64.to_le_bytes());
    out[224..232].copy_from_slice(&0u64.to_le_bytes());
    out[232..240].copy_from_slice(&0u64.to_le_bytes());
    out[240..248].copy_from_slice(&total_file_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&meta_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&empty_b3);
    out[416..448].copy_from_slice(&empty_b3);
    out[448..480].copy_from_slice(&ext_hdr_b3);
    let hdr_b3 = blake3_hash_256(&out[0..NPKG_HEADER_HASH_COVERED]);
    out[480..512].copy_from_slice(&hdr_b3);

    let _ = verify_npkg_v3_structural_bytes(&out).expect("self-verify minimal .npkg v3");
    out
}

#[test]
fn gate17_verify_npkg_v3_and_admit_native_bytearray_ref_64k_128k() {
    let Some(bin) = find_lean_bin_dir() else {
        assert!(
            std::env::var("NOBLE_REQUIRE_LEAN").ok().as_deref() != Some("1"),
            "NOBLE_REQUIRE_LEAN=1 set but Lean 4.35 not found"
        );
        eprintln!("SKIP: Lean 4.35 not found in NOBLE_LEAN_BIN_DIR or PATH");
        return;
    };
    let base_ndjson = export_real_lean435_bytearray_ref_base(&bin);
    let cp = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &limits(),
    )
    .expect("checkpoint real Lean 4.35 ByteArrayRef base environment");

    let expected_stmt = expected_stmt_ast();
    let spec_nld1 =
        build_bytearray_ref_delta_nld1(&cp, "0", &lower_hex32(&[0x33u8; 32]), true, false);
    let mc_pin = derive_delta_meaning_closure_blake3(
        &cp,
        &spec_nld1,
        &expected_stmt,
        "NobleReflectTest.kernelCodeRef",
        ByteListLayout::Blake3ByteArrayRef,
        limits(),
    )
    .expect(
        "derive consumer meaning_closure_blake3 directly via ByteListLayout::Blake3ByteArrayRef",
    );

    let prod_signer = NpkgV3TestSigner::from_seed([0x51; 16], [0x62; 32]);
    let prod_pk = prod_signer.pubkey();

    let key = (
        NpkgCoreIsaProfile::X86_64Baseline.as_str().to_string(),
        "kernel_fn".to_string(),
    );
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(key.clone(), expected_stmt);
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(
        key,
        DeltaCodeBinding {
            code_def: "NobleReflectTest.kernelCodeRef".to_string(),
            code_layout: ByteListLayout::Blake3ByteArrayRef,
            meaning_closure_blake3: mc_pin,
        },
    );
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &cp,
        expected_symbol_spec_ids: None,
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits: limits(),
    };

    for (idx, &size) in [65_536usize, 131_072usize].iter().enumerate() {
        let mut code = vec![0xccu8; size];
        // Valid x86-64 `xor eax, eax; ret` prefix + deterministic body bytes.
        code[0] = 0x31;
        code[1] = 0xc0;
        code[2] = 0xc3;
        for (i, b) in code.iter_mut().enumerate().skip(3) {
            *b = ((i * 73 + 19) & 0xff) as u8;
        }
        let digest = blake3_hash_256(&code);
        let hex = lower_hex32(&digest);
        let nld1 = build_bytearray_ref_delta_nld1(&cp, &size.to_string(), &hex, true, false);
        let pkg = build_single_symbol_npkg_v3_bytes(
            "kernel_fn",
            "NobleReflectTest.kernel_bound",
            &code,
            &nld1,
        );
        let st = verify_npkg_v3_structural_bytes(&pkg).expect("structural view");
        let sig = prod_signer.sign(
            (idx as u32) * 2,
            [(0x40 + idx) as u8; 32],
            &st.canonical_lms_signing_message_v3(),
        );
        let auth = NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &prod_pk,
            signature: &sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        };

        // 1. FullIsaAdmit (`verify_npkg_v3_and_admit`) MUST reject `Blake3ByteArrayRef` fail-closed
        //    with `IntegrityOnlyNotIsaRefinement` (`E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT`).
        let isa_err = verify_npkg_v3_and_admit(&pkg, &auth, &policy)
            .expect_err("verify_npkg_v3_and_admit MUST refuse Blake3ByteArrayRef fail-closed");
        assert_eq!(isa_err.kind, NpkgV3ErrorKind::IntegrityOnlyNotIsaRefinement);

        // 2. IntegrityOnlyAdmit (`verify_npkg_v3_and_admit_integrity_only`) MUST admit 64 KiB /
        //    128 KiB single-payload `Blake3ByteArrayRef` containers in exact `148` CIC steps!
        let admitted = verify_npkg_v3_and_admit_integrity_only(&pkg, &auth, &policy)
            .expect("Gate 17 integrity-only Blake3ByteArrayRef single-payload admission must succeed");
        assert_eq!(
            admitted.semantics_class(),
            ProofSemanticsClass::IntegrityByteBindingOnly
        );
        assert!(admitted.view().admitted());
        assert!(admitted.view().code_bound());
        assert!(admitted.view().statement_bound());
        assert_eq!(admitted.view().replayed_symbol_count(), 1);
        assert_eq!(admitted.verus_genesis_witness_count(), 1);

        let rep = &admitted.view().replayed_symbols()[0];
        assert_eq!(
            rep.kernel_report().steps_used(),
            148,
            "expected exact 148 CIC steps for native Gate 17 ByteArrayRef admission ({size}B)"
        );
        assert!(rep.kernel_report().steps_used() < BYTEARRAY_REF_MAX_CIC_STEPS);
        assert_eq!(rep.kernel_report().meaning_closure_blake3(), Some(mc_pin));
        assert!(rep
            .kernel_report()
            .target_axioms_used()
            .unwrap_or(&[])
            .is_empty());

        let permit = admitted
            .mint_integrity_seal_permit()
            .expect("mint linear integrity SealPermit");
        assert!(!permit.is_admitted());
        assert!(permit.is_integrity_admitted());
        assert!(permit.matches_staged_bytes(&code));
        eprintln!(
            "GATE17_NATIVE_BYTEARRAY_REF size={}B npkg={}B nld1={}B cic_steps={}",
            size,
            pkg.len(),
            nld1.len(),
            rep.kernel_report().steps_used()
        );

        // Fail-closed negative control A: 1-bit tamper in `.text` re-packed & re-signed with
        // honest NLD1 MUST be rejected by live `cic_soundness_core::verify_cic_bytearray_ref_admission`.
        let mut tampered_code = code.clone();
        tampered_code[size / 2] ^= 0x01;
        let tampered_pkg = build_single_symbol_npkg_v3_bytes(
            "kernel_fn",
            "NobleReflectTest.kernel_bound",
            &tampered_code,
            &nld1,
        );
        let tampered_st =
            verify_npkg_v3_structural_bytes(&tampered_pkg).expect("tampered structural view");
        let tampered_sig = prod_signer.sign(
            (idx as u32) * 2 + 1,
            [(0x60 + idx) as u8; 32],
            &tampered_st.canonical_lms_signing_message_v3(),
        );
        let tampered_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &prod_pk,
            signature: &tampered_sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        };
        let err = verify_npkg_v3_and_admit_integrity_only(&tampered_pkg, &tampered_auth, &policy)
            .expect_err("1-bit tampered .text MUST fail closed");
        assert_eq!(err.kind, NpkgV3ErrorKind::CodeBindingMismatch);

        // Fail-closed negative control B: raw 1-bit tamper inside admitted container `.text`.
        let mut raw_tampered = pkg.clone();
        let exec_off = st.exec_text_off() as usize;
        raw_tampered[exec_off + size / 2] ^= 0x80;
        let raw_err = verify_npkg_v3_and_admit_integrity_only(&raw_tampered, &auth, &policy)
            .expect_err("raw 1-bit container tamper MUST fail closed");
        assert_ne!(raw_err.kind, NpkgV3ErrorKind::Unauthenticated);
    }
}
