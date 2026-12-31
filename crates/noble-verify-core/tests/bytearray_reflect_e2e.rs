#![forbid(unsafe_code)]

use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

use noble_pcc_elf_core::blake3_core::{blake3_hash_256, Blake3CoreHasher};
use noble_pcc_elf_core::tcb_parsers::bytearray_reflect_core::{
    is_bytearray_ref_ctor_name_bytes, is_bytearray_ref_type_name_bytes,
    parse_bytearray_ref_decimal_u64, parse_bytearray_ref_hex32, verify_bytearray_ref_binding,
    verify_bytearray_ref_binding_from_slice, verify_bytearray_ref_from_literals,
    CoreByteArrayReflectError, ReflectiveCodeLayout, BYTEARRAY_REF_CTOR_NAME,
    BYTEARRAY_REF_CTOR_NAME_BYTES, BYTEARRAY_REF_MAX_CIC_STEPS, BYTEARRAY_REF_MAX_CODE_BYTES,
    BYTEARRAY_REF_TYPE_NAME, BYTEARRAY_REF_TYPE_NAME_BYTES,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3_reflective,
    verify_binary_delta_export_with_reflective_code_binding, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaVerifyPolicy, KernelCheckLimits, KernelEvalMode, ReflectiveCodeBinding,
    E_DELTA_CODE_BINDING_MISMATCH, E_DELTA_CODE_NOT_REFERENCED, E_DELTA_MEANING_CLOSURE_MISMATCH,
};
use noble_verify_core::option_b_dag::{
    ByteListLayout, OptionBNoStdExprAst, OptionBNoStdLevelAst, E_NOSTD_OPTB_STMT_MISMATCH,
};
use noble_verify_core::ports::NoStdLeanKernel;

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
        Some(ByteListLayout::FlatU8)
    );
    assert_eq!(
        ReflectiveCodeLayout::from_legacy_layout(ByteListLayout::ChunkedListU8).wire_tag(),
        1
    );
    assert_eq!(
        ReflectiveCodeLayout::from_legacy_layout(ByteListLayout::ChunkedListU8).to_legacy_layout(),
        Some(ByteListLayout::ChunkedListU8)
    );
    assert_eq!(ReflectiveCodeLayout::Blake3ByteArrayRef.wire_tag(), 2);
    assert_eq!(
        ReflectiveCodeLayout::Blake3ByteArrayRef.to_legacy_layout(),
        None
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
