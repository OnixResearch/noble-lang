#![forbid(unsafe_code)]
//! Dev-only, real Lean 4.35 fixtures for code-bound `.npkg` v3 admission tests.
//!
//! `.npkg` v3 admission needs theorems about the exact bytes of each symbol, with every constant
//! the statement relies on pinned by the consumer (audit findings C1/C2). Hand-written
//! `∀ P, P → P` deltas can no longer be admitted, so tests that exercise what happens AFTER
//! admission (RX sealing, hot-swap, stores, markets) use this crate instead.
//!
//! It compiles a small Lean 4.35 development at test time (`NOBLE_LEAN_BIN_DIR`, else the
//! `lean` on `PATH`; the directory must also hold `leanexport`), checkpoints a real `Init` base,
//! and exports:
//! - a consumer specification build (semantics + placeholder code defs, no proofs) from which
//!   the consumer meaning pins are derived;
//! - one honest proof build per x86-64 code variant in [`X86_CODE_VARIANTS`], each also proving
//!   the AArch64 symbol;
//! - one sabotaged build that redefines the x86-64 semantics under the same name (a C1 attack).
//!
//! The semantics are test fixtures, NOT ISA models: `x86ZeroRet` accepts any number of `nop`s
//! followed by one of three sequences that zero the result register and return;
//! `a64ZeroRet` accepts `mov x0, #0; ret`.
//!
//! Never depend on this crate outside `[dev-dependencies]`.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use noble_verify_core::binary_delta_export::encode_delta_from_text_export;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};

/// Target theorem for the x86-64 symbol: `x86ZeroRet x86Code = some 0`.
pub const X86_ROOT: &str = "NobleCodeBind.x86_code_returns_zero";
/// Target theorem for the AArch64 symbol: `a64ZeroRet a64Code = some 0`.
pub const A64_ROOT: &str = "NobleCodeBind.a64_code_returns_zero";
/// Code def holding the x86-64 symbol bytes.
pub const X86_CODE_DEF: &str = "NobleCodeBind.x86Code";
/// Code def holding the AArch64 symbol bytes.
pub const A64_CODE_DEF: &str = "NobleCodeBind.a64Code";

/// The three zero-and-return x86-64 sequences the fixture semantics accepts.
pub const X86_ZERO_RET_FORMS: [&[u8]; 3] = [
    &[0x31, 0xc0, 0xc3],                   // xor eax, eax ; ret
    &[0x48, 0x31, 0xc0, 0xc3],             // xor rax, rax ; ret
    &[0xb8, 0x00, 0x00, 0x00, 0x00, 0xc3], // mov eax, 0 ; ret
];
/// Total lengths of the `nop`-padded `xor eax, eax ; ret` variants with fixture proofs.
pub const X86_NOP_PADDED_LENGTHS: [usize; 9] = [8, 16, 32, 36, 40, 48, 64, 80, 96];
/// AArch64 `mov x0, #0 ; ret`.
pub const A64_ZERO_RET: [u8; 8] = [0x00, 0x00, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6];
/// x86-64 bytes of the sabotaged build: `int3 ; ret`.
pub const SABOTAGED_X86_CODE: [u8; 2] = [0xcc, 0xc3];

const BASE_SRC: &str = r#"
/-- Anchors the `Init` closure the fixtures use (List, UInt8, Option, Nat, `Or`, decidable
    equality, structural recursion on `List`). -/
def codeBindBaseAnchor : List UInt8 → Option Nat
  | [] => none
  | b :: rest =>
    if b :: rest = [0x00] ∨ b :: rest = [0x01] then some 0
    else if b = 0x90 then codeBindBaseAnchor rest else none

theorem code_bind_base_anchor_thm : codeBindBaseAnchor [0x90, 0x00] = some 0 := by decide
"#;

const HONEST_X86_SEMANTICS: &str = "def x86ZeroRet : List UInt8 → Option Nat
  | [] => none
  | b :: rest =>
    if b :: rest = [0x31, 0xC0, 0xC3] ∨ b :: rest = [0x48, 0x31, 0xC0, 0xC3] ∨
        b :: rest = [0xB8, 0x00, 0x00, 0x00, 0x00, 0xC3] then some 0
    else if b = 0x90 then x86ZeroRet rest else none
";

const SABOTAGED_X86_SEMANTICS: &str = "def x86ZeroRet (_code : List UInt8) : Option Nat := some 0
";

const A64_SEMANTICS: &str = "def a64ZeroRet (code : List UInt8) : Option Nat :=
  if code = [0x00, 0x00, 0x80, 0xD2, 0xC0, 0x03, 0x5F, 0xD6] then some 0 else none
";

/// Consumer statements keyed `(isa, symbol)`, as `NpkgV3AdmissionPolicy::expected_statements` takes them.
pub type StatementMap = BTreeMap<(String, String), OptionBNoStdExprAst>;
/// Consumer code bindings keyed `(isa, symbol)`, as `NpkgV3AdmissionPolicy::symbol_bindings` takes them.
pub type BindingMap = BTreeMap<(String, String), DeltaCodeBinding>;

/// One honest proof build: both theorems, with `x86Code` set to one accepted variant.
pub struct CodeBoundProof {
    pub x86_code: Vec<u8>,
    pub nld1: Vec<u8>,
}

/// `len` bytes: `len - 3` `nop`s then `xor eax, eax ; ret`. Panics for `len < 3`.
pub fn x86_nop_padded(len: usize) -> Vec<u8> {
    assert!(len >= 3, "x86 nop-padded fixture code needs at least 3 bytes");
    let mut code = vec![0x90u8; len - 3];
    code.extend_from_slice(X86_ZERO_RET_FORMS[0]);
    code
}

/// Every x86-64 code variant the fixture proves: the three forms, then the `nop`-padded ones.
pub fn x86_code_variants() -> Vec<Vec<u8>> {
    let mut v: Vec<Vec<u8>> = X86_ZERO_RET_FORMS.iter().map(|f| f.to_vec()).collect();
    v.extend(X86_NOP_PADDED_LENGTHS.iter().map(|&n| x86_nop_padded(n)));
    v
}

/// Real Lean 4.35 code-bound fixture (see the crate docs).
pub struct CodeBindFixture {
    /// Lean 4.35 `leanexport` NDJSON of the base environment (`CodeBindBase` closure), for
    /// consumers that checkpoint the base themselves (for example `--base-ndjson`).
    pub base_ndjson: String,
    pub checkpoint: BaseEnvCheckpoint,
    pub limits: KernelCheckLimits,
    /// Consumer specification build: semantics and placeholder (empty) code defs, no proofs.
    pub spec_nld1: Vec<u8>,
    /// One honest proof build per entry of [`x86_code_variants`], in the same order.
    pub proofs: Vec<CodeBoundProof>,
    /// Same names and statements, but `x86ZeroRet _ := some 0` and `x86Code` = `int3; ret`.
    pub sabotaged_nld1: Vec<u8>,
    /// Consumer meaning pin for the x86-64 statement, derived from `spec_nld1`.
    pub x86_pin: [u8; 32],
    /// Consumer meaning pin for the AArch64 statement, derived from `spec_nld1`.
    pub a64_pin: [u8; 32],
}

impl CodeBindFixture {
    /// Build (once per process) and return the shared fixture. Panics with the Lean diagnostics
    /// when the toolchain is missing or a module fails to compile.
    pub fn get() -> &'static CodeBindFixture {
        static FIXTURE: OnceLock<CodeBindFixture> = OnceLock::new();
        FIXTURE.get_or_init(build)
    }

    /// `@Eq (Option Nat) (NobleCodeBind.x86ZeroRet NobleCodeBind.x86Code) (some 0)`.
    pub fn x86_statement() -> OptionBNoStdExprAst {
        returns_zero_statement("NobleCodeBind.x86ZeroRet", X86_CODE_DEF)
    }

    /// `@Eq (Option Nat) (NobleCodeBind.a64ZeroRet NobleCodeBind.a64Code) (some 0)`.
    pub fn a64_statement() -> OptionBNoStdExprAst {
        returns_zero_statement("NobleCodeBind.a64ZeroRet", A64_CODE_DEF)
    }

    /// Consumer binding for the x86-64 symbol.
    pub fn x86_binding(&self) -> DeltaCodeBinding {
        DeltaCodeBinding {
            code_def: X86_CODE_DEF.to_string(),
            code_layout: ByteListLayout::FlatU8,
            meaning_closure_blake3: self.x86_pin,
        }
    }

    /// Consumer binding for the AArch64 symbol.
    pub fn a64_binding(&self) -> DeltaCodeBinding {
        DeltaCodeBinding {
            code_def: A64_CODE_DEF.to_string(),
            code_layout: ByteListLayout::FlatU8,
            meaning_closure_blake3: self.a64_pin,
        }
    }

    /// Honest proof build for an x86-64 code variant (also proves [`A64_ZERO_RET`]).
    pub fn proof_for(&self, x86_code: &[u8]) -> &CodeBoundProof {
        self.proofs
            .iter()
            .find(|p| p.x86_code == x86_code)
            .unwrap_or_else(|| panic!("no fixture proof for x86 bytes {x86_code:02x?}"))
    }

    /// Statement and binding maps for x86-64 symbols keyed `(isa, symbol)`.
    pub fn x86_policy_maps(&self, keys: &[(&str, &str)]) -> (StatementMap, BindingMap) {
        let mut stmts = BTreeMap::new();
        let mut bindings = BTreeMap::new();
        for &(isa, sym) in keys {
            let key = (isa.to_string(), sym.to_string());
            stmts.insert(key.clone(), Self::x86_statement());
            bindings.insert(key, self.x86_binding());
        }
        (stmts, bindings)
    }
}

fn returns_zero_statement(semantics: &str, code_def: &str) -> OptionBNoStdExprAst {
    let c = |n: &str| OptionBNoStdExprAst::Const(n.to_string());
    let zero = OptionBNoStdExprAst::app_chain(
        c("OfNat.ofNat"),
        vec![
            c("Nat"),
            OptionBNoStdExprAst::NatVal("0".to_string()),
            OptionBNoStdExprAst::app(c("instOfNatNat"), OptionBNoStdExprAst::NatVal("0".to_string())),
        ],
    );
    OptionBNoStdExprAst::app_chain(
        c("Eq"),
        vec![
            OptionBNoStdExprAst::app(c("Option"), c("Nat")),
            OptionBNoStdExprAst::app(c(semantics), c(code_def)),
            OptionBNoStdExprAst::app_chain(c("Option.some"), vec![c("Nat"), zero]),
        ],
    )
}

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
        .expect("Lean 4.35 not found: set NOBLE_LEAN_BIN_DIR or put `lean` and `leanexport` on PATH")
}

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn temp_dir() -> TempDirGuard {
    let pid = std::process::id();
    let digest = blake3::hash(format!("noble-code-bind-fixture-{pid}").as_bytes());
    let dir = std::env::temp_dir().join(format!(
        "noble-code-bind-fixture-{pid}-{}",
        &digest.to_hex()[..12]
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create fixture temp dir");
    TempDirGuard(dir)
}

fn path_env(bin: &str) -> String {
    format!("{bin}:{}", std::env::var("PATH").unwrap_or_default())
}

fn compile_module(dir: &Path, module: &str, source: &str) {
    let bin = lean_bin_dir();
    let src = dir.join(format!("{module}.lean"));
    std::fs::write(&src, source).expect("write Lean source");
    let out = Command::new(format!("{bin}/lean"))
        .env("PATH", path_env(&bin))
        .env("LEAN_PATH", dir)
        .arg("-R")
        .arg(dir)
        .arg("-o")
        .arg(dir.join(format!("{module}.olean")))
        .arg(&src)
        .output()
        .unwrap_or_else(|e| panic!("run Lean 4.35 from `{bin}` (set NOBLE_LEAN_BIN_DIR): {e}"));
    assert!(
        out.status.success(),
        "Lean 4.35 compile failed for {module}:\n{}\n{}",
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
    let out = cmd
        .output()
        .unwrap_or_else(|e| panic!("run leanexport from `{bin}`: {e}"));
    assert!(
        out.status.success(),
        "leanexport failed for {module}:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("leanexport output is UTF-8")
}

fn lean_list(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(|b| format!("0x{b:02X}")).collect();
    format!("[{}]", items.join(", "))
}

fn module_src(x86_semantics: &str, x86_code: &str, a64_code: &str, theorems: bool) -> String {
    let mut src = String::from("import CodeBindBase\n\nnamespace NobleCodeBind\n\n");
    src.push_str(x86_semantics);
    src.push('\n');
    src.push_str(A64_SEMANTICS);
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

fn build() -> CodeBindFixture {
    let limits = KernelCheckLimits {
        max_steps: 20_000_000,
        max_depth: 512,
        max_expr_nodes: 1_000_000,
        max_decls: 100_000,
    };
    let tmp = temp_dir();
    let dir = tmp.0.as_path();
    compile_module(dir, "CodeBindBase", BASE_SRC);
    let a64 = lean_list(&A64_ZERO_RET);
    let variants = x86_code_variants();
    let mut modules: Vec<(String, String)> = vec![
        (
            "CodeBindSpec".to_string(),
            module_src(HONEST_X86_SEMANTICS, "[]", "[]", false),
        ),
        (
            "CodeBindSabotaged".to_string(),
            module_src(SABOTAGED_X86_SEMANTICS, &lean_list(&SABOTAGED_X86_CODE), &a64, true),
        ),
    ];
    for (i, code) in variants.iter().enumerate() {
        modules.push((
            format!("CodeBindProof{i}"),
            module_src(HONEST_X86_SEMANTICS, &lean_list(code), &a64, true),
        ));
    }
    // Every module imports only the base, so they compile independently: four at a time.
    for batch in modules.chunks(4) {
        std::thread::scope(|scope| {
            for (name, src) in batch {
                scope.spawn(move || compile_module(dir, name, src));
            }
        });
    }

    let base_ndjson = export_roots(
        dir,
        "CodeBindBase",
        &["codeBindBaseAnchor", "code_bind_base_anchor_thm"],
    );
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &limits,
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
        dir,
        "CodeBindSpec",
        &[
            "NobleCodeBind.x86ZeroRet",
            "NobleCodeBind.a64ZeroRet",
            X86_CODE_DEF,
            A64_CODE_DEF,
        ],
    ));
    let proofs = variants
        .into_iter()
        .enumerate()
        .map(|(i, code)| CodeBoundProof {
            x86_code: code,
            nld1: encode(&export_roots(dir, &format!("CodeBindProof{i}"), &[X86_ROOT, A64_ROOT])),
        })
        .collect();
    let sabotaged_nld1 = encode(&export_roots(dir, "CodeBindSabotaged", &[X86_ROOT, A64_ROOT]));

    let derive = |stmt: &OptionBNoStdExprAst, code_def: &str| {
        derive_delta_meaning_closure_blake3(
            &checkpoint,
            &spec_nld1,
            stmt,
            code_def,
            ByteListLayout::FlatU8,
            limits,
        )
        .unwrap_or_else(|e| panic!("derive meaning pin for `{code_def}`: {e:?}"))
    };
    let x86_pin = derive(&CodeBindFixture::x86_statement(), X86_CODE_DEF);
    let a64_pin = derive(&CodeBindFixture::a64_statement(), A64_CODE_DEF);

    CodeBindFixture {
        base_ndjson,
        checkpoint,
        limits,
        spec_nld1,
        proofs,
        sabotaged_nld1,
        x86_pin,
        a64_pin,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_verify_core::lean_kernel_nostd::{
        verify_binary_delta_export_with_code_binding, DeltaVerifyPolicy, KernelEvalMode,
        E_DELTA_MEANING_CLOSURE_MISMATCH,
    };

    fn policy(root: &str, stmt: OptionBNoStdExprAst, limits: KernelCheckLimits) -> DeltaVerifyPolicy {
        let mut p = DeltaVerifyPolicy::for_target_root(root);
        p.expected_statement = Some(stmt);
        p.limits = limits;
        p
    }

    #[test]
    fn every_honest_form_binds_and_the_sabotaged_semantics_do_not() {
        let fx = CodeBindFixture::get();
        assert_eq!(fx.proofs.len(), X86_ZERO_RET_FORMS.len() + X86_NOP_PADDED_LENGTHS.len());
        let x86 = policy(X86_ROOT, CodeBindFixture::x86_statement(), fx.limits);
        let a64 = policy(A64_ROOT, CodeBindFixture::a64_statement(), fx.limits);
        for proof in &fx.proofs {
            let rep = verify_binary_delta_export_with_code_binding(
                &fx.checkpoint,
                &proof.nld1,
                &x86,
                KernelEvalMode::Standard,
                &fx.x86_binding(),
                &proof.x86_code,
            )
            .expect("honest x86 variant binds");
            assert_eq!(rep.meaning_closure_blake3(), Some(fx.x86_pin));
            verify_binary_delta_export_with_code_binding(
                &fx.checkpoint,
                &proof.nld1,
                &a64,
                KernelEvalMode::Standard,
                &fx.a64_binding(),
                &A64_ZERO_RET,
            )
            .expect("honest a64 code binds");
        }
        let err = verify_binary_delta_export_with_code_binding(
            &fx.checkpoint,
            &fx.sabotaged_nld1,
            &x86,
            KernelEvalMode::Standard,
            &fx.x86_binding(),
            &SABOTAGED_X86_CODE,
        )
        .unwrap_err();
        assert_eq!(err.code, E_DELTA_MEANING_CLOSURE_MISMATCH);
    }
}
