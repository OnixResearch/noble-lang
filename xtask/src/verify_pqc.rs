#![forbid(unsafe_code)]
//! CNSA 2.0 Post-Quantum Cryptography & Proof-Boundary CI Verification Gate.
//!
//! Pure-Rust port of `scripts/verify-pqc-ci.sh` supporting all verification modes:
//! - `--mode hosted`
//! - `--mode lean-triple-kernel`
//! - `--mode proof-boundaries`
//! - `--mode byte-levenshtein`
//! - `--mode blocks-native`
//! - `--mode myers-native`
//! - `--mode regmyers-native`

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use crate::util;

const DEFAULT_LEAN_BIN_DIR: &str =
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";

const PERMITTED_AXIOMS: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];

const NANODA_STACK_BYTES: u64 = 8_388_608;

const HOSTED_KERNELS: &[&str] = &[
    "keccak_f1600",
    "lms_verify",
    "lms_ct_root_eq",
    "mlkem1024_ntt",
    "mlkem1024_poly",
    "mlkem1024_ct_select",
    "ml_dsa87_ntt",
    "ml_dsa87_poly",
    "ml_dsa87_verify_gate",
];

const HOSTED_CHUNK_CHECKS: &[(&str, &str, &str)] = &[
    (
        "verification/gpu-lower/proofs/NoblePqcLmsSem.lean",
        "lmsCtRootEqChunks",
        "lms_ct_root_eq.sw.bin",
    ),
    (
        "verification/gpu-lower/proofs/NobleMlKem1024Sem.lean",
        "mlkemCtSelectChunks",
        "mlkem1024_ct_select.sw.bin",
    ),
    (
        "verification/gpu-lower/proofs/NobleMlDsa87Sem.lean",
        "mlDsa87VerifyGateChunks",
        "ml_dsa87_verify_gate.sw.bin",
    ),
];

const DISTANCE_MODS: &[&str] = &[
    "NobleByteEdit",
    "NobleMyersWord",
    "NobleByteLevenshtein",
    "NoblePackedLevenshtein",
    "NobleBlocksLevenshtein",
];

const PQC_TRIPLE_KERNEL_MODS: &[&str] = &[
    "NoblePqcLmsSem",
    "NobleMlKem1024Sem",
    "NobleMlDsa87Sem",
];

const BLOCKS_NATIVE_MODS: &[&str] = &[
    "X86_64ScalarSuperoptSem",
    "NobleBlocksBytes",
    "NobleBlocksMachine",
    "NobleBlocksRow",
    "NobleBlocksSum",
    "NobleBlocksEffects",
    "NobleBlocksExecution",
    "NobleBlocksCuts",
    "NobleBlocksMemory",
    "NobleBlocksProfiles",
    "NobleBlocksEntry",
    "NobleBlocksBuild",
    "NobleBlocksTiny",
    "NobleBlocksShort",
    "NobleBlocksDouble",
    "NobleBlocksSeed",
    "NobleBlocksInterior",
    "NobleBlocksLong",
    "NobleBlocksFinish",
    "NobleBlocksComplete",
];

const MYERS_NATIVE_MODS: &[&str] = &[
    "X86_64ScalarSuperoptSem",
    "NobleNativeMachine",
    "NobleNativeBlocksBridge",
    "NobleNativeMemory",
    "NobleMyersModel",
    "NobleMyersBytes",
    "NobleMyersSteps",
    "NobleMyersFrame",
    "NobleMyersEdges",
    "NobleMyersClear",
    "NobleMyersSingle",
    "NobleMyersTable",
    "NobleMyersDouble",
    "NobleMyersLong",
    "NobleMyersComplete",
];

const REGMYERS_NATIVE_MODS: &[&str] = &[
    "X86_64ScalarSuperoptSem",
    "NobleNativeMachine",
    "NobleNativeMemory",
    "NobleRegionMachine",
    "NobleNativeSym",
    "NobleNativeRefineSound",
    "NobleNativeRefineMem",
    "NobleNativeRefinePath",
    "NobleNativeRefineWalk",
    "NobleNativeSrc",
    "NobleByteLevRegions",
    "NobleMyersModel",
    "NobleRegMyersBytes",
    "NobleRegMyersSrcBase",
    "NobleRegMyersSrcEdges",
    "NobleRegMyersSrcClear",
    "NobleRegMyersSrcSingle",
    "NobleRegMyersSrcTable",
    "NobleRegMyersSrcDouble",
    "NobleRegMyersSrcLong",
    "NobleRegMyersSrcComplete",
    "NobleRegMyersComplete",
    "NobleSupMyersBytes",
    "NobleSupMyersComplete",
    "NobleLitFindBytes",
    "NobleLitFindSrc",
    "NobleLitFindComplete",
    "NobleMemFillBytes",
    "NobleMemFillComplete",
];

const PROOF_BOUNDARIES_EXTRA_MODS: &[&str] = &[
    "NobleReflectiveParseByteProof",
    "Aarch64Blake3ByteProof",
    "NobleFullParserRefinement",
    "NobleFullParserExecution",
    "NobleWholeProtocolCryptoByteProof",
    "NobleProtocolSuccess",
    "NobleProtocolExecution",
    "NobleProtocolVectors",
    "NobleCtCfgEdge",
    "NobleCtNonCall",
    "NobleCtCallReturn",
    "NobleCtComposition",
    "NobleNttCheckpoints",
    "NobleProtocolPath",
    "NobleTransformCall",
    "NobleKemTransformRuns",
    "NobleDsaTransformRuns",
    "NobleProtocolCoefficients",
    "NobleProtocolComplete",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PqcCiMode {
    Hosted,
    LeanTripleKernel,
    ProofBoundaries,
    ByteLevenshtein,
    BlocksNative,
    MyersNative,
    RegmyersNative,
}

impl PqcCiMode {
    fn parse(s: &str) -> Result<Self, String> {
        match s {
            "hosted" => Ok(Self::Hosted),
            "lean-triple-kernel" => Ok(Self::LeanTripleKernel),
            "proof-boundaries" => Ok(Self::ProofBoundaries),
            "byte-levenshtein" => Ok(Self::ByteLevenshtein),
            "blocks-native" => Ok(Self::BlocksNative),
            "myers-native" => Ok(Self::MyersNative),
            "regmyers-native" => Ok(Self::RegmyersNative),
            other => Err(format!("invalid --mode '{other}'\n{}", usage())),
        }
    }

    const fn as_str(self) -> &'static str {
        match self {
            Self::Hosted => "hosted",
            Self::LeanTripleKernel => "lean-triple-kernel",
            Self::ProofBoundaries => "proof-boundaries",
            Self::ByteLevenshtein => "byte-levenshtein",
            Self::BlocksNative => "blocks-native",
            Self::MyersNative => "myers-native",
            Self::RegmyersNative => "regmyers-native",
        }
    }

    fn lean_modules(self) -> Vec<&'static str> {
        match self {
            Self::Hosted => Vec::new(),
            Self::LeanTripleKernel => PQC_TRIPLE_KERNEL_MODS.to_vec(),
            Self::ByteLevenshtein => DISTANCE_MODS.to_vec(),
            Self::BlocksNative => BLOCKS_NATIVE_MODS.to_vec(),
            Self::MyersNative => MYERS_NATIVE_MODS.to_vec(),
            Self::RegmyersNative => REGMYERS_NATIVE_MODS.to_vec(),
            Self::ProofBoundaries => {
                let mut v = Vec::with_capacity(
                    DISTANCE_MODS.len() + PROOF_BOUNDARIES_EXTRA_MODS.len(),
                );
                v.extend_from_slice(DISTANCE_MODS);
                v.extend_from_slice(PROOF_BOUNDARIES_EXTRA_MODS);
                v
            }
        }
    }
}

fn usage() -> &'static str {
    "Usage: cargo xtask verify-pqc-ci --mode <hosted|lean-triple-kernel|proof-boundaries|byte-levenshtein|blocks-native|myers-native|regmyers-native> [--noble-lower <PATH>] [--lean-bin-dir <DIR>]"
}

struct WorkDirGuard(PathBuf);

impl WorkDirGuard {
    fn new(prefix: &str) -> Result<Self, String> {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let base = match env::var("RUNNER_TEMP") {
            Ok(v) if !v.trim().is_empty() => PathBuf::from(v),
            _ => {
                let var_tmp = PathBuf::from("/var/tmp");
                if var_tmp.is_dir() {
                    var_tmp
                } else {
                    env::temp_dir()
                }
            }
        };
        fs::create_dir_all(&base)
            .map_err(|e| format!("failed to create temp base {}: {e}", base.display()))?;
        let pid = std::process::id();
        for attempt in 0u64..128 {
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let seq = SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = base.join(format!("{prefix}-{pid}-{nanos}-{seq}-{attempt}"));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&dir) {
                Ok(()) => return Ok(Self(dir)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(format!(
                        "failed to create work dir {}: {e}",
                        dir.display()
                    ))
                }
            }
        }
        Err(format!("exhausted retries creating work dir `{prefix}`"))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for WorkDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn is_executable_file(path: &Path) -> bool {
    if !path.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::metadata(path)
            .map(|m| m.permissions().mode() & 0o111 != 0)
            .unwrap_or(false)
    }
    #[cfg(not(unix))]
    {
        true
    }
}

pub fn run(args: &[String]) -> Result<(), String> {
    let root = util::repo_root()?;
    let mut mode: Option<PqcCiMode> = None;
    let mut noble_lower = env::var("NOBLE_LOWER_BIN")
        .ok()
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/release/noble-lower"));
    let mut lean_bin_dir = env::var("NOBLE_LEAN_BIN_DIR")
        .ok()
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(DEFAULT_LEAN_BIN_DIR));

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--mode" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| format!("missing argument for --mode\n{}", usage()))?;
                mode = Some(PqcCiMode::parse(val)?);
                i += 2;
            }
            "--noble-lower" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| format!("missing argument for --noble-lower\n{}", usage()))?;
                noble_lower = PathBuf::from(val);
                i += 2;
            }
            "--lean-bin-dir" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| format!("missing argument for --lean-bin-dir\n{}", usage()))?;
                lean_bin_dir = PathBuf::from(val);
                i += 2;
            }
            "-h" | "--help" => {
                println!("{}", usage());
                return Ok(());
            }
            other => {
                return Err(format!("unknown argument: {other}\n{}", usage()));
            }
        }
    }

    let mode = mode.ok_or_else(|| format!("--mode is required\n{}", usage()))?;
    let work = WorkDirGuard::new(&format!("noble-pqc-ci-{}", mode.as_str()))?;

    match mode {
        PqcCiMode::Hosted => run_hosted(&root, work.path(), &noble_lower),
        PqcCiMode::LeanTripleKernel
        | PqcCiMode::ProofBoundaries
        | PqcCiMode::ByteLevenshtein
        | PqcCiMode::BlocksNative
        | PqcCiMode::MyersNative
        | PqcCiMode::RegmyersNative => {
            run_lean_triple_kernel(&root, work.path(), mode, &lean_bin_dir)
        }
    }
}

fn run_hosted(root: &Path, work_dir: &Path, noble_lower: &Path) -> Result<(), String> {
    if !is_executable_file(noble_lower) {
        return Err(format!(
            "noble-lower binary not executable at: {}",
            noble_lower.display()
        ));
    }

    println!(
        "=== [PQC-CI hosted] Compiling all {} CNSA 2.0 PQC kernels (store-world + regalloc) ===",
        HOSTED_KERNELS.len()
    );

    for &k in HOSTED_KERNELS {
        let ssa = root.join(format!("kernels/crypto/{k}.nssa"));
        if !ssa.is_file() {
            return Err(format!("missing PQC kernel source: {}", ssa.display()));
        }
        let sw_bin = work_dir.join(format!("{k}.sw.bin"));
        let ra_bin = work_dir.join(format!("{k}.ra.bin"));
        let sw_json = work_dir.join(format!("{k}.sw.json"));
        let ra_json = work_dir.join(format!("{k}.ra.json"));

        let sw_out = Command::new(noble_lower)
            .args(["compile-store-world", "--ssa"])
            .arg(&ssa)
            .arg("--out-bin")
            .arg(&sw_bin)
            .output()
            .map_err(|e| format!("failed to run noble-lower compile-store-world for {k}: {e}"))?;
        if !sw_out.status.success() {
            return Err(format!(
                "noble-lower compile-store-world failed for {k}: {}",
                String::from_utf8_lossy(&sw_out.stderr)
            ));
        }
        fs::write(&sw_json, &sw_out.stdout)
            .map_err(|e| format!("failed to write {}: {e}", sw_json.display()))?;

        let ra_out = Command::new(noble_lower)
            .args(["compile-store-world-regalloc", "--ssa"])
            .arg(&ssa)
            .arg("--out-bin")
            .arg(&ra_bin)
            .output()
            .map_err(|e| {
                format!("failed to run noble-lower compile-store-world-regalloc for {k}: {e}")
            })?;
        if !ra_out.status.success() {
            return Err(format!(
                "noble-lower compile-store-world-regalloc failed for {k}: {}",
                String::from_utf8_lossy(&ra_out.stderr)
            ));
        }
        fs::write(&ra_json, &ra_out.stdout)
            .map_err(|e| format!("failed to write {}: {e}", ra_json.display()))?;

        let sw_sz = fs::metadata(&sw_bin)
            .map_err(|e| format!("stat {} failed: {e}", sw_bin.display()))?
            .len();
        let ra_sz = fs::metadata(&ra_bin)
            .map_err(|e| format!("stat {} failed: {e}", ra_bin.display()))?
            .len();
        if sw_sz == 0 || ra_sz == 0 {
            return Err(format!(
                "empty compiled output for {k} (sw={sw_sz}B, ra={ra_sz}B)"
            ));
        }
        println!("  [OK] {k}.nssa -> store-world={sw_sz}B, regalloc={ra_sz}B");
    }

    println!("=== [PQC-CI hosted] Asserting exact byte-for-byte equality with Lean embedded chunks ===");
    for &(rel_lean, def_name, bin_name) in HOSTED_CHUNK_CHECKS {
        let lean_path = root.join(rel_lean);
        let bin_path = work_dir.join(bin_name);
        let lean_src = fs::read_to_string(&lean_path)
            .map_err(|e| format!("failed to read {}: {e}", lean_path.display()))?;
        let lean_bytes = parse_chunks_bytes(&lean_src, &lean_path.display().to_string(), def_name)?;
        let bin_bytes = fs::read(&bin_path)
            .map_err(|e| format!("failed to read {}: {e}", bin_path.display()))?;
        if lean_bytes != bin_bytes {
            let lean_sha = util::sha256_hex(&lean_bytes);
            let bin_sha = util::sha256_hex(&bin_bytes);
            return Err(format!(
                "byte mismatch for {def_name} ({rel_lean}) vs {bin_name}: lean={}B ({}), compiled={}B ({})",
                lean_bytes.len(),
                &lean_sha[..16],
                bin_bytes.len(),
                &bin_sha[..16],
            ));
        }
        let digest = util::sha256_hex(&bin_bytes);
        println!(
            "  [OK] {def_name} == {bin_name} ({}B exact match, sha256={}...)",
            bin_bytes.len(),
            &digest[..16]
        );
    }

    println!(
        "PASS: PQC-CI hosted mode (9/9 store-world + 9/9 regalloc + 3/3 exact Lean byte equality)"
    );
    Ok(())
}

/// Strip Lean `/- ... -/` block comments and `-- ...` line comments.
pub(crate) fn strip_lean_comments(src: &str, preserve_newlines: bool) -> String {
    crate::util::strip_lean_comments(src, preserve_newlines)
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn parse_int_auto_radix(tok: &str) -> Result<u8, String> {
    let s = tok.trim();
    let val = if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16)
    } else if let Some(bin) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
        u64::from_str_radix(bin, 2)
    } else if let Some(oct) = s.strip_prefix("0o").or_else(|| s.strip_prefix("0O")) {
        u64::from_str_radix(oct, 8)
    } else {
        s.parse::<u64>()
    }
    .map_err(|e| format!("invalid UInt8 literal `{tok}`: {e}"))?;
    u8::try_from(val).map_err(|_| format!("out-of-range UInt8 literal `{tok}`"))
}

/// Parse `def <def_name> : List (List UInt8) := [[...], ...]` directly from Lean source.
pub(crate) fn parse_chunks_bytes(
    src: &str,
    lean_label: &str,
    def_name: &str,
) -> Result<Vec<u8>, String> {
    let cleaned = strip_lean_comments(src, false);
    let bytes = cleaned.as_bytes();
    let mut search_pos = 0usize;
    let mut def_end: Option<usize> = None;

    while let Some(rel) = cleaned[search_pos..].find("def") {
        let pos = search_pos + rel;
        let prev_ok = pos == 0 || !is_ident_char(bytes[pos - 1]);
        let after_def = pos + 3;
        let next_ws = after_def < bytes.len() && bytes[after_def].is_ascii_whitespace();
        if prev_ok && next_ws {
            let mut j = after_def;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if cleaned[j..].starts_with(def_name) {
                let after_name = j + def_name.len();
                let name_boundary =
                    after_name == bytes.len() || !is_ident_char(bytes[after_name]);
                if name_boundary {
                    if let Some(after_assign) = match_list_list_u8_assign(&cleaned, after_name) {
                        def_end = Some(after_assign);
                        break;
                    }
                }
            }
        }
        search_pos = after_def;
    }

    let mut i = def_end.ok_or_else(|| {
        format!("failed to find `def {def_name} : List (List UInt8) :=` in {lean_label}")
    })?;
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if i >= bytes.len() || bytes[i] != b'[' {
        return Err(format!(
            "expected '[' after `def {def_name}` in {lean_label}"
        ));
    }

    let start = i;
    let mut depth = 0i32;
    let mut end: Option<usize> = None;
    while i < bytes.len() {
        if bytes[i] == b'[' {
            depth += 1;
        } else if bytes[i] == b']' {
            depth -= 1;
            if depth == 0 {
                end = Some(i + 1);
                break;
            }
        }
        i += 1;
    }
    let end = end.ok_or_else(|| {
        format!("unterminated bracket literal for `{def_name}` in {lean_label}")
    })?;

    let block = &cleaned[start..end];
    let bbytes = block.as_bytes();
    let mut inner_lists: Vec<&str> = Vec::new();
    let mut k = 0;
    while k < bbytes.len() {
        if bbytes[k] == b'[' {
            let mut m = k + 1;
            let mut has_nested = false;
            while m < bbytes.len() && bbytes[m] != b']' {
                if bbytes[m] == b'[' {
                    has_nested = true;
                    break;
                }
                m += 1;
            }
            if !has_nested && m < bbytes.len() && bbytes[m] == b']' {
                inner_lists.push(&block[k + 1..m]);
                k = m + 1;
                continue;
            }
        }
        k += 1;
    }

    if inner_lists.is_empty() {
        return Err(format!(
            "`{def_name}` in {lean_label} contains no byte chunks"
        ));
    }

    let mut out = Vec::new();
    for chunk in inner_lists {
        let chunk_s = chunk.trim();
        if chunk_s.is_empty() {
            continue;
        }
        for tok in chunk_s.split(',') {
            let t = tok.trim();
            if t.is_empty() {
                continue;
            }
            out.push(parse_int_auto_radix(t)?);
        }
    }
    if out.is_empty() {
        return Err(format!("parsed 0 bytes for `{def_name}` in {lean_label}"));
    }
    Ok(out)
}

fn skip_ws(s: &str, mut i: usize) -> usize {
    let b = s.as_bytes();
    while i < b.len() && b[i].is_ascii_whitespace() {
        i += 1;
    }
    i
}

fn expect_lit(s: &str, i: usize, lit: &str) -> Option<usize> {
    let j = skip_ws(s, i);
    if s[j..].starts_with(lit) {
        Some(j + lit.len())
    } else {
        None
    }
}

fn match_list_list_u8_assign(s: &str, pos: usize) -> Option<usize> {
    let p = expect_lit(s, pos, ":")?;
    let p = expect_lit(s, p, "List")?;
    let p = expect_lit(s, p, "(")?;
    let p = expect_lit(s, p, "List")?;
    let p = expect_lit(s, p, "UInt8")?;
    let p = expect_lit(s, p, ")")?;
    expect_lit(s, p, ":=")
}

fn discover_compile_order(proofs_dir: &Path, roots: &[&str]) -> Result<Vec<String>, String> {
    let mut visited = BTreeSet::new();
    let mut visiting = BTreeSet::new();
    let mut order = Vec::new();

    fn visit(
        proofs_dir: &Path,
        module: &str,
        visited: &mut BTreeSet<String>,
        visiting: &mut BTreeSet<String>,
        order: &mut Vec<String>,
    ) -> Result<(), String> {
        if visited.contains(module) {
            return Ok(());
        }
        if visiting.contains(module) {
            return Err(format!("cyclic Lean import involving {module}"));
        }
        let path = proofs_dir.join(format!("{module}.lean"));
        if !path.is_file() {
            return Ok(());
        }
        visiting.insert(module.to_string());
        let src = fs::read_to_string(&path)
            .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        let cleaned = strip_lean_comments(&src, true);
        for line in cleaned.lines() {
            let trimmed = line.trim_start();
            if let Some(rest) = trimmed.strip_prefix("import") {
                if rest.starts_with(char::is_whitespace) {
                    let imp_tok = rest.trim_start();
                    let imp: String = imp_tok
                        .chars()
                        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.')
                        .collect();
                    if !imp.is_empty() {
                        visit(proofs_dir, &imp, visited, visiting, order)?;
                    }
                }
            }
        }
        visiting.remove(module);
        visited.insert(module.to_string());
        order.push(module.to_string());
        Ok(())
    }

    for &r in roots {
        let path = proofs_dir.join(format!("{r}.lean"));
        if !path.is_file() {
            return Err(format!("missing PQC Lean module: {}", path.display()));
        }
        visit(proofs_dir, r, &mut visited, &mut visiting, &mut order)?;
    }
    Ok(order)
}

fn required_theorems_for_module(module_file: &str) -> Option<(&'static str, &'static [&'static str])> {
    match module_file {
        "X86_64ScalarSuperoptSem.lean" => Some((
            "X86_64ScalarSuperoptSem",
            &["scaled_sib_rejected", "negative_rel8"],
        )),
        "NobleBlocksBytes.lean" => Some(("NobleByteLev.Blocks.Native", &["decoded_image"])),
        "NobleBlocksMachine.lean" => Some((
            "NobleByteLev.Blocks.Native",
            &[
                "compact_preserves",
                "advance_eq",
                "seek_sound",
                "reaches_return",
            ],
        )),
        "NobleBlocksRow.lean" => Some((
            "NobleByteLev.Blocks.Native",
            &["first_ok", "lower_lane_congr"],
        )),
        "NobleBlocksSum.lean" => Some(("NobleByteLev.Blocks.Native", &["swar_ok"])),
        "NobleBlocksEffects.lean" => Some((
            "NobleByteLev.Blocks.Native",
            &[
                "site_effect",
                "native_update",
                "native_edge",
                "reduce_effect",
                "finish_effect",
            ],
        )),
        "NobleBlocksExecution.lean" => Some((
            "NobleByteLev.Blocks.Native",
            &[
                "rows_sound",
                "execute_sound",
                "check_sound",
                "checked_run",
                "empty_accepted",
                "tiny_accepted",
                "compact_accepted",
                "truncated_refused",
                "carry_sensitive",
            ],
        )),
        "NobleBlocksCuts.lean" => Some((
            "NobleByteLev.Blocks.Native",
            &[
                "Has.val",
                "geom",
                "column_len",
                "lookup_write",
                "stored_write",
                "span_write",
                "finish_one",
                "double_finish",
                "profile_init",
                "markBodyCompact",
                "markBodyFull",
            ],
        )),
        "NobleBlocksMemory.lean" => Some(("NobleByteLev.Blocks.Native", &["memoryRules"])),
        "NobleBlocksProfiles.lean" => Some(("NobleByteLev.Blocks.Native", &["profileRules"])),
        "NobleBlocksEntry.lean" => Some((
            "NobleByteLev.Blocks.Native",
            &["enter", "exitLaw", "empty_complete"],
        )),
        "NobleBlocksBuild.lean" => Some(("NobleByteLev.Blocks.Native", &["buildTables"])),
        "NobleBlocksTiny.lean" => Some(("NobleByteLev.Blocks.Native", &["tinyRows"])),
        "NobleBlocksShort.lean" => Some(("NobleByteLev.Blocks.Native", &["shortRows"])),
        "NobleBlocksDouble.lean" => Some(("NobleByteLev.Blocks.Native", &["doubleRows"])),
        "NobleBlocksSeed.lean" => Some(("NobleByteLev.Blocks.Native", &["seedRows"])),
        "NobleBlocksInterior.lean" => Some(("NobleByteLev.Blocks.Native", &["longLine"])),
        "NobleBlocksLong.lean" => Some(("NobleByteLev.Blocks.Native", &["longRows"])),
        "NobleBlocksFinish.lean" => Some(("NobleByteLev.Blocks.Native", &["totalComplete"])),
        "NobleBlocksComplete.lean" => Some((
            "NobleByteLev.Blocks.Native",
            &["batch_complete", "trail_bound", "check_complete", "valid_run"],
        )),
        "NobleNativeMachine.lean" => Some((
            "NobleByteLev.Native",
            &[
                "compact_preserves",
                "advance_some",
                "advance_eq",
                "path_run",
                "run_done",
            ],
        )),
        "NobleNativeBlocksBridge.lean" => Some((
            "NobleByteLev.Native",
            &[
                "valid_eq",
                "entry_eq",
                "step_eq",
                "compact_eq",
                "atPC_eq",
                "tick_eq",
                "runMachine_eq",
            ],
        )),
        "NobleNativeMemory.lean" => Some((
            "NobleByteLev.Native",
            &[
                "roundtrip8",
                "preserve",
                "readX",
                "readY",
                "readScratch",
                "storeScratch",
            ],
        )),
        "NobleRegionMachine.lean" => Some((
            "NobleNative",
            &[
                "compact_preserves",
                "path_run",
                "run_done",
                "locate_sub",
                "locate_inj",
                "locate_fit",
            ],
        )),
        "NobleNativeSym.lean" => Some((
            "NobleNative.Sym",
            &[
                "symStep_sound",
                "symFrag_sound",
                "symRun_sound",
                "run_sound",
            ],
        )),
        "NobleMyersModel.lean" => Some((
            "NobleByteLev.Myers",
            &[
                "mask_snoc",
                "score_step",
                "tab_step",
                "tab_step1",
                "model_row",
                "model2",
                "planes_step",
                "model_end",
            ],
        )),
        "NobleMyersBytes.lean" => Some(("NobleByteLev.Myers.Native", &["decoded_image"])),
        "NobleMyersSteps.lean" => Some((
            "NobleByteLev.Myers.Native",
            &["at000", "tick000", "tick58c", "tick76a"],
        )),
        "NobleMyersFrame.lean" => Some((
            "NobleByteLev.Myers.Native",
            &["Frame.carry", "Frame.compact", "step1", "done_run"],
        )),
        "NobleMyersEdges.lean" => Some((
            "NobleByteLev.Myers.Native",
            &["entry_zero", "entry_one", "entry_setup", "exit_run"],
        )),
        "NobleMyersClear.lean" => Some(("NobleByteLev.Myers.Native", &["clear_run"])),
        "NobleMyersSingle.lean" => Some(("NobleByteLev.Myers.Native", &["single_run"])),
        "NobleMyersTable.lean" => Some(("NobleByteLev.Myers.Native", &["multi_setup"])),
        "NobleMyersDouble.lean" => Some(("NobleByteLev.Myers.Native", &["double_run"])),
        "NobleMyersLong.lean" => Some(("NobleByteLev.Myers.Native", &["long_run"])),
        "NobleMyersComplete.lean" => Some(("NobleByteLev.Myers.Native", &["valid_run"])),
        "NobleRegMyersBytes.lean" => Some(("NobleByteLev.Myers.Reg", &["decoded_image"])),
        "NobleNativeRefineSound.lean" => Some(("NobleNative.Refine", &["evalG_agree"])),
        "NobleNativeRefineMem.lean" => Some((
            "NobleNative.Refine",
            &["memOf_callMem", "loadAt_src", "storeAt_src", "MemRel.store"],
        )),
        "NobleNativeRefinePath.lean" => Some((
            "NobleNative.Refine",
            &[
                "discover_spec",
                "runTo_spec",
                "pushes_spec",
                "pops_spec",
                "pro_facts",
                "epi_ops",
            ],
        )),
        "NobleNativeRefineWalk.lean" => Some((
            "NobleNative.Refine",
            &["evalG_ok", "walk_loop_sound", "validate_sound", "validate_run"],
        )),
        "NobleNativeSrc.lean" => Some((
            "NobleNative.Refine",
            &[
                "el_pair",
                "iter_inv",
                "iter_brk",
                "el_then",
                "loop_inv",
                "loop_brk",
                "el_loop_inv",
                "el_loop_out",
                "step_of_body",
            ],
        )),
        "NobleByteLevRegions.lean" => Some((
            "NobleByteLev.Native",
            &["LevMem.frame", "toCall_valid", "memOf_lev"],
        )),
        "NobleRegMyersSrcBase.lean" => Some((
            "NobleByteLev.Myers.Reg",
            &["view_load", "view_store", "ld_step", "st_step"],
        )),
        "NobleRegMyersSrcEdges.lean" => Some(("NobleByteLev.Myers.Reg", &["branch2_run"])),
        "NobleRegMyersSrcClear.lean" => {
            Some(("NobleByteLev.Myers.Reg", &["branch4_run", "branch5_run"]))
        }
        "NobleRegMyersSrcSingle.lean" => Some(("NobleByteLev.Myers.Reg", &["branch6_run"])),
        "NobleRegMyersSrcTable.lean" => Some(("NobleByteLev.Myers.Reg", &["table_run"])),
        "NobleRegMyersSrcDouble.lean" => {
            Some(("NobleByteLev.Myers.Reg", &["dbl_step", "branch8_run"]))
        }
        "NobleRegMyersSrcLong.lean" => Some((
            "NobleByteLev.Myers.Reg",
            &["inn_step", "lng_step", "branch9_run"],
        )),
        "NobleRegMyersSrcComplete.lean" => {
            Some(("NobleByteLev.Myers.Reg", &["branch3_spec", "source_spec"]))
        }
        "NobleRegMyersComplete.lean" => Some((
            "NobleByteLev.Myers.Reg",
            &["validated", "distance_run", "valid_run"],
        )),
        "NobleSupMyersBytes.lean" => Some(("NobleByteLev.Myers.Sup", &["decoded_image"])),
        "NobleSupMyersComplete.lean" => Some((
            "NobleByteLev.Myers.Sup",
            &["validated", "same_source", "valid_run"],
        )),
        "NobleLitFindBytes.lean" => Some(("NobleSearch.LiteralFind", &["decoded_image"])),
        "NobleLitFindSrc.lean" => Some((
            "NobleSearch.LiteralFind",
            &["fits_ctx", "fits_hay", "loop0_run", "loop3_run", "safe"],
        )),
        "NobleLitFindComplete.lean" => Some((
            "NobleSearch.LiteralFind",
            &["validated", "refines", "find_run"],
        )),
        "NobleFullParserExecution.lean" => Some((
            "NobleFullParserExecution",
            &[
                "http_accept",
                "http_reject",
                "dns_accept",
                "dns_reject",
                "check_sound",
            ],
        )),
        "NobleProtocolVectors.lean" => {
            Some(("NobleProtocolExecution", &["seal_sample", "open_sample"]))
        }
        "NobleProtocolComplete.lean" => Some((
            "NobleProtocolExecution.Checkpoints",
            &["kem_sample", "dsa_sample"],
        )),
        "NobleCtComposition.lean" => Some((
            "NobleWholeProtocolCryptoByteProof",
            &[
                "checkCtCfg_sound",
                "placed_protocol_checked",
                "differing_child_trace_refuses_composition",
            ],
        )),
        "NobleByteLevenshtein.lean" => Some((
            "NobleByteLev",
            &[
                "myers_optimal",
                "scalar_optimal",
                "all_pairs",
                "pair_count",
                "bounded_cell",
                "scratch_budget",
            ],
        )),
        "NoblePackedLevenshtein.lean" => Some((
            "NobleByteLev.Packed",
            &[
                "seed_lanes",
                "carry_bit",
                "word_cell",
                "distance_eq",
                "optimal",
                "all_pairs",
            ],
        )),
        "NobleBlocksLevenshtein.lean" => Some((
            "NobleByteLev.Blocks",
            &[
                "carry_bit",
                "word_cell",
                "distance_eq",
                "optimal",
                "all_pairs",
            ],
        )),
        "NoblePqcLmsSem.lean" => Some((
            "NoblePqcLmsSem",
            &[
                "lmsCtRootEqProg_validated",
                "lmsCtRootEqProg_safe",
                "lmsCtRootEqProg_static_stack_bound",
                "lmsCtRootEq_x86_bytes_sound",
                "lmsCtRootEq_non_vacuous",
                "lms_sign_then_verify_ok",
            ],
        )),
        "NobleMlKem1024Sem.lean" => Some((
            "NobleMlKem1024Sem",
            &[
                "mlkemCtSelectProg_validated",
                "mlkemCtSelectProg_safe",
                "mlkemCtSelectProg_static_stack_bound",
                "mlkemCtSelect_x86_bytes_sound",
                "mlkemCtSelect_non_vacuous",
                "fo_decaps_tamper_returns_implicit_reject",
            ],
        )),
        "NobleMlDsa87Sem.lean" => Some((
            "NobleMlDsa87Sem",
            &[
                "mlDsa87VerifyGateProg_validated",
                "mlDsa87VerifyGateProg_safe",
                "mlDsa87VerifyGateProg_static_stack_bound",
                "mlDsa87VerifyGate_x86_bytes_sound",
                "mlDsa87VerifyGate_non_vacuous",
                "verifyGate_accept_iff",
                "verifyGate_rejects_norm_or_hint_or_ctilde_tamper",
            ],
        )),
        _ => None,
    }
}

pub(crate) fn parse_lean_name_token(raw: &str) -> Result<Option<(String, &str)>, String> {
    let mut rest = raw.trim_start();
    let mut out = String::new();
    loop {
        if rest.starts_with('«') {
            let Some(end) = rest.find('»') else {
                return Err("unterminated guillemet identifier".to_string());
            };
            let token_end = end + '»'.len_utf8();
            out.push_str(&rest[..token_end]);
            rest = &rest[token_end..];
        } else {
            let Some(first) = rest.chars().next() else {
                break;
            };
            if !(first.is_alphabetic() || first == '_') {
                break;
            }
            let mut consumed = first.len_utf8();
            out.push(first);
            for ch in rest[consumed..].chars() {
                if ch.is_alphanumeric() || matches!(ch, '_' | '\'' | '!' | '?') {
                    out.push(ch);
                    consumed += ch.len_utf8();
                } else {
                    break;
                }
            }
            rest = &rest[consumed..];
        }
        if let Some(after_dot) = rest.strip_prefix('.') {
            let next_ok = after_dot.starts_with('«')
                || after_dot
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_alphabetic() || c == '_');
            if next_ok {
                out.push('.');
                rest = after_dot;
                continue;
            }
        }
        break;
    }
    if out.is_empty() {
        Ok(None)
    } else {
        Ok(Some((out, rest)))
    }
}

/// Extract exported (non-private) fully-qualified theorem names from a Lean source file.
pub(crate) fn extract_exported_theorems(src: &str, lean_label: &str) -> Result<Vec<String>, String> {
    let cleaned = strip_lean_comments(src, true);
    let mut ns_stack: Vec<String> = Vec::new();
    let mut thms: Vec<String> = Vec::new();

    for raw_line in cleaned.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if let Some(rest) = line.strip_prefix("namespace") {
            if rest.starts_with(char::is_whitespace) {
                let (ns_tok, _) = parse_lean_name_token(rest.trim_start())?
                    .ok_or_else(|| format!("failed to parse namespace name in {lean_label}"))?;
                for part in ns_tok.split('.') {
                    if !part.is_empty() {
                        ns_stack.push(part.to_string());
                    }
                }
                continue;
            }
        }
        if let Some(rest) = line.strip_prefix("end") {
            if rest.starts_with(char::is_whitespace) {
                if let Some((end_tok, _)) = parse_lean_name_token(rest.trim_start())? {
                    let parts: Vec<&str> = end_tok.split('.').collect();
                    for part in parts.into_iter().rev() {
                        if ns_stack.last().map(String::as_str) == Some(part) {
                            ns_stack.pop();
                        }
                    }
                    continue;
                }
            }
        }
        // Skip leading `@[...]` attribute blocks
        let mut cursor = line;
        loop {
            cursor = cursor.trim_start();
            if let Some(after_at) = cursor.strip_prefix("@[") {
                if let Some(close) = after_at.find(']') {
                    cursor = &after_at[close + 1..];
                    continue;
                }
            }
            break;
        }
        cursor = cursor.trim_start();
        let mut skip_private = false;
        loop {
            if let Some(after_priv) = cursor.strip_prefix("private") {
                if after_priv.starts_with(char::is_whitespace) {
                    skip_private = true;
                    cursor = after_priv.trim_start();
                    continue;
                }
            }
            if let Some(after_prot) = cursor.strip_prefix("protected") {
                if after_prot.starts_with(char::is_whitespace) {
                    cursor = after_prot.trim_start();
                    continue;
                }
            }
            break;
        }
        if skip_private {
            continue;
        }
        for kw in ["theorem", "lemma"] {
            if let Some(after_kw) = cursor.strip_prefix(kw) {
                if after_kw.starts_with(char::is_whitespace) {
                    let (name, _) = parse_lean_name_token(after_kw.trim_start())?.ok_or_else(|| {
                        format!(
                            "E_LEAN_DECL_PARSE: failed to parse {kw} name in {lean_label}: `{line}`"
                        )
                    })?;
                    let fq = if ns_stack.is_empty() {
                        name
                    } else {
                        format!("{}.{name}", ns_stack.join("."))
                    };
                    thms.push(fq);
                    break;
                }
            }
        }
    }

    if thms.is_empty() {
        return Err(format!("found 0 exported theorems in {lean_label}"));
    }

    let module_file = Path::new(lean_label)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(lean_label);
    if let Some((namespace, names)) = required_theorems_for_module(module_file) {
        let thm_set: BTreeSet<&str> = thms.iter().map(String::as_str).collect();
        for &name in names {
            let root = format!("{namespace}.{name}");
            if !thm_set.contains(root.as_str()) {
                return Err(format!("missing required theorem in {module_file}: {root}"));
            }
        }
    }

    Ok(thms)
}

fn conclusion_check_snippet(module: &str) -> Option<&'static str> {
    match module {
        "NobleProtocolComplete" => Some(
            "\
open NobleProtocolExecution NobleProtocolExecution.Checkpoints
example : Complete kemZero 4669 := kem_sample
example : Complete dsaZero 3896 := dsa_sample
",
        ),
        "NobleProtocolVectors" => Some(
            "\
open NobleProtocolExecution
example : Complete (aeadVector false false) 1123 := seal_sample
example : Complete (aeadVector true false) 1141 := open_sample
",
        ),
        "NobleFullParserExecution" => Some(
            "\
open NobleFullParserExecution NobleFullParserRefinement
example : ExampleRun .http http1NoHeaderBytes := http_accept
example : ExampleRun .http http1BadVersionBytes := http_reject
example : ExampleRun .dns dnsHeaderOnlyPkt := dns_accept
example : ExampleRun .dns NobleParseFastByteProof.dnsSelfLoopPkt := dns_reject
",
        ),
        "NobleCtComposition" => Some(
            "\
open NobleWholeProtocolCryptoByteProof
example {c : CtSite} {bit h g a b x y tr ur n m}
    (checked : c.Checked) (contracts : c.Contracts)
    (sa : c.Safe bit h a) (sb : c.Safe bit g b)
    (aa : a.pc = c.base) (bb : b.pc = c.base)
    (la : a.halted = false) (lb : b.halted = false) (ag : CtTaintAgree c.entry a b)
    (ra : c.Run h n a x tr) (rb : c.Run g m b y ur)
    (hx : x.halted = true) (hy : y.halted = true) : n = m ∧ tr = ur :=
  checkCtCfg_sound checked contracts sa sb aa bb la lb ag ra rb hx hy
",
        ),
        "NobleByteLevenshtein" => Some(
            "\
open NobleByteLev
example (x y : List UInt8) : Align x y (myers x y) ∧ ∀ c, Align x y c → myers x y ≤ c := myers_optimal x y
example (x y : List UInt8) : Align x y (scalar x y) ∧ ∀ c, Align x y c → scalar x y ≤ c := scalar_optimal x y
example (xs : List (List UInt8)) : pairs (shorterFirst myers) xs = pairs D xs ∧
    pairs (shorterFirst scalar) xs = pairs D xs := all_pairs xs
example (xs : List (List UInt8)) : (pairs D xs).length = xs.length * (xs.length - 1) / 2 := pair_count D xs
",
        ),
        "NoblePackedLevenshtein" => Some(
            "\
open NobleByteLev
example (x y : List UInt8) : Packed.distance x y = D x y := Packed.distance_eq x y
example (x y : List UInt8) : Align x y (Packed.distance x y) ∧
    ∀ c, Align x y c → Packed.distance x y ≤ c := Packed.optimal x y
example (xs : List (List UInt8)) : pairs (shorterFirst Packed.distance) xs = pairs D xs := Packed.all_pairs xs
example (j : Fin 64) : Packed.Encodes 0 (j.val+1) (Packed.lane Packed.initial j.val) := Packed.seed_lanes j
",
        ),
        "NobleBlocksBytes" => Some(
            "example : X86_64ScalarSuperoptSem.checkLayout NobleByteLev.Blocks.Native.image = some (3660, 978) := NobleByteLev.Blocks.Native.decoded_image\n",
        ),
        "NobleMyersBytes" => Some(
            "example : X86_64ScalarSuperoptSem.checkLayout NobleByteLev.Myers.Native.image = some (1917, 561) := NobleByteLev.Myers.Native.decoded_image\n",
        ),
        "NobleRegMyersBytes" => Some(
            "example : X86_64ScalarSuperoptSem.checkLayout NobleByteLev.Myers.Reg.image = some (2195, 613) := NobleByteLev.Myers.Reg.decoded_image\n",
        ),
        "NobleLitFindBytes" => Some(
            "example : X86_64ScalarSuperoptSem.checkLayout NobleSearch.LiteralFind.image = some (1026, 263) := NobleSearch.LiteralFind.decoded_image\n",
        ),
        "NobleSupMyersBytes" => Some(
            "example : X86_64ScalarSuperoptSem.checkLayout NobleByteLev.Myers.Sup.image = some (1917, 561) := NobleByteLev.Myers.Sup.decoded_image\n",
        ),
        "NobleNativeSym" => Some(
            "\
open NobleNative NobleNative.Sym
example {L : Layout} {a : Call} {c : Ctx} {codes : List Code} {known : List Nat}
    {loads stores : List (E × Nat)} {n : Nat} {dec : List Bool} {S : St}
    (env : Env L a c known loads stores) (hprog : program L = codes)
    (hok : c.s.ok = true) (hlive : c.s.returned = none)
    (hrun : symRun L codes known loads stores n (start c.s.pc dec) = .ok S)
    (hO : ∀ o ∈ S.obls, o.Holds c) : ∃ t, Path L a n c.s t ∧ Rel L a c S t :=
  run_sound env hprog hok hlive hrun hO
",
        ),
        "NobleNativeBlocksBridge" => Some(
            "\
open NobleByteLev.Native
example : blocksLayout = ⟨NobleByteLev.Blocks.Native.image, 224, fun m => 8 * (m + 1)⟩ := rfl
example (a : NobleByteLev.Blocks.Native.Call) : valid blocksLayout (callOf a) = a.valid := valid_eq a
example (a : NobleByteLev.Blocks.Native.Call) (f : Nat) (s : NobleByteLev.Blocks.Native.Cpu) :
    runMachine blocksLayout (callOf a) f (cpuOf s) =
      (NobleByteLev.Blocks.Native.runMachine a f s).map cpuOf := runMachine_eq a f s
",
        ),
        "NobleMyersComplete" => Some(
            "\
open X86_64RegAllocSem NobleByteLev NobleByteLev.Native NobleByteLev.Myers NobleByteLev.Myers.Native
example : layout = ⟨image, 112, fun m => 2048 + 40 * m⟩ := rfl
example (a : Call) : words a = (a.m + 63) / 64 := rfl
example (a : Call) : fragmentBound a =
    (3 * a.n + 8) + 4 + (4 * (a.m + a.n) + 320 * words a + 16) + (4 * a.m + 6 * a.n + 16) +
      (4 * a.m + 5 * words a + 16) + (14 * a.n + 8) + ((10 * words a + 10) * a.n + 8) + 2 := rfl
example (a : Call) (t : Cpu) : restored a t =
    (t.ok && t.pc == 1917 && t.returned == some (readMem64Le a.stackMem0 a.sp) &&
      t.r .rsp == a.sp + 8 && t.r .rbx == a.regs .rbx && t.r .rbp == a.regs .rbp &&
      t.r .r12 == a.regs .r12 && t.r .r13 == a.regs .r13 && t.r .r14 == a.regs .r14 &&
      t.r .r15 == a.regs .r15) := rfl
example (a : Call) (hv : valid layout a = true) :
    ∃ t, (∀ f, fragmentBound a ≤ f → runMachine layout a f (entry layout a) = some t) ∧
      restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat :=
  valid_run hv
",
        ),
        "NobleRegMyersComplete" => Some(
            "\
open X86_64RegAllocSem NobleByteLev NobleByteLev.Native NobleByteLev.Myers NobleByteLev.Myers.Reg
example : layout = ⟨image, [.rbx, .r12, .r13, .r14, .r15], 128⟩ := rfl
example : contract = ⟨[], 0, fun m => 2048 + 40 * m⟩ := rfl
example : frameContract = ⟨[], 128, fun m => 2048 + 40 * m⟩ := rfl
example (a : Call) : (toCall (contract.space a.m) a).regions =
    [⟨a.ctx, 16, false⟩, ⟨a.base, 2048 + 40 * a.m, true⟩, ⟨a.io, a.input.size, false⟩] := rfl
example (a : Call) (t : NobleNative.Cpu) : restored a t =
    (t.ok && t.returned == some (readMem64Le a.stackMem0 a.sp) &&
      t.r .rsp == a.sp + 8 && t.r .rbx == a.regs .rbx && t.r .rbp == a.regs .rbp &&
      t.r .r12 == a.regs .r12 && t.r .r13 == a.regs .r13 && t.r .r14 == a.regs .r14 &&
      t.r .r15 == a.regs .r15) := rfl
example (a : Call) (hv : valid frameContract a = true) :
    let rc := toCall (contract.space a.m) a
    let Smax := myersSourceBound a.m a.n
    NobleNative.ImageBound layout (NobleNative.imageBytes layout.image) = true ∧
    ∃ t insns,
      (∀ f, NobleNative.fragBound layout Smax ≤ f →
        NobleNative.execRegionInsns layout rc f (NobleNative.entry rc) = some (t, insns)) ∧
      (∀ f, NobleNative.fragBound layout Smax ≤ f →
        NobleNative.runMachine layout rc f (NobleNative.entry rc) = some t) ∧
      insns ≤ NobleNative.insnBound layout Smax ∧
      restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat ∧
      (∀ p o, NobleNative.locate rc.regions 0 p.toNat 1 = some (o, false) →
        NobleNative.callerVisibleMem rc t.heap p = NobleNative.callerVisibleMem rc rc.heap0 p) :=
  valid_run hv
",
        ),
        "NobleLitFindComplete" => Some(
            "\
open X86_64RegAllocSem NobleNative NobleNative.Refine NobleSearch.LiteralFind
example : layout = ⟨image, [.rbx, .r12, .r13, .r14, .r15], 96⟩ := rfl
example {a : Call} (hv : valid layout a = true)
    (hok : (evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.2.ok = true) :
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    let res := NobleBoundedBreakSem.evalSWBreakProg source [] (a.regs .rdi) (a.regs .rsi)
      (a.regs .rdx) (a.regs .rcx) (memOf a)
    let init := (evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.2.init
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      (∀ f, fragBound layout S ≤ f → runMachine layout a f (entry a) = some u) ∧
      insns ≤ insnBound layout S ∧
      Returned a res.1 (memOf a) res.2 init u :=
  refines hv hok
example (regs : RegFile) (stk : Mem) (ctx hay : Array UInt8) :
    call regs stk ctx hay = ⟨regs, stk, [⟨regs .rdi, ctx.size, false⟩, ⟨regs .rsi, hay.size, false⟩],
      ctx.map some ++ hay.map some⟩ := rfl
example {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    (hrcx : (regs .rcx).toNat = hay.size) :
    let a := call regs stk ctx hay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    let res := NobleBoundedBreakSem.evalSWBreakProg source [] (a.regs .rdi) (a.regs .rsi)
      (a.regs .rdx) (a.regs .rcx) (memOf a)
    let init := (evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.2.init
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      (∀ f, fragBound layout S ≤ f → runMachine layout a f (entry a) = some u) ∧
      insns ≤ insnBound layout S ∧
      Returned a res.1 (memOf a) res.2 init u :=
  find_run hv hctx hrcx
",
        ),
        "NobleSupMyersComplete" => Some(
            "\
open X86_64RegAllocSem NobleByteLev NobleByteLev.Native NobleByteLev.Myers NobleByteLev.Myers.Sup
example : layout = ⟨image, [.rbx, .r12, .r13, .r14, .r15], 112⟩ := rfl
example : frameContract = ⟨[], 112, fun m => 2048 + 40 * m⟩ := rfl
example (a : Call) (hv : valid frameContract a = true) :
    let rc := toCall (Reg.contract.space a.m) a
    let Smax := Reg.myersSourceBound a.m a.n
    NobleNative.ImageBound layout (NobleNative.imageBytes layout.image) = true ∧
    ∃ t insns,
      (∀ f, NobleNative.fragBound layout Smax ≤ f →
        NobleNative.execRegionInsns layout rc f (NobleNative.entry rc) = some (t, insns)) ∧
      (∀ f, NobleNative.fragBound layout Smax ≤ f →
        NobleNative.runMachine layout rc f (NobleNative.entry rc) = some t) ∧
      insns ≤ NobleNative.insnBound layout Smax ∧
      Reg.restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat ∧
      (∀ p o, NobleNative.locate rc.regions 0 p.toNat 1 = some (o, false) →
        NobleNative.callerVisibleMem rc t.heap p = NobleNative.callerVisibleMem rc rc.heap0 p) :=
  valid_run hv
",
        ),
        "NobleMemFillComplete" => Some(
            "\
open X86_64RegAllocSem NobleNative NobleNative.Refine NoblePilot.MemFill
example : layout = ⟨image, [], 0⟩ := rfl
example : layoutConstants layout = ⟨5, 6, 5, 13, 30, 6⟩ := layout_constants_eq
example {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid layout (memFillCall regs stk ro out0) = true)
    (hlen : (regs .rdx).toNat ≤ out0.size) :
    let a := memFillCall regs stk ro out0
    let len := (regs .rdx).toNat
    let fillByte : UInt8 := (regs .rcx &&& 0xff#64).toNat.toUInt8
    let Smax := memFillSourceBound len
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound layout Smax ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      (∀ f, fragBound layout Smax ≤ f → runMachine layout a f (entry a) = some u) ∧
      insns ≤ insnBound layout Smax ∧
      u.ok = true ∧
      u.returned = some (readMem64Le stk (regs .rsp)) ∧
      u.r .rax = regs .rdx ∧
      u.r .rsp = regs .rsp + 8 ∧
      memFillSpec a (regs .rdi) (regs .rsi) ro.size out0.size len fillByte u.heap :=
  mem_fill_run hv hlen
",
        ),
        "NobleBlocksSum" => Some(
            "\
open NobleByteLev NobleByteLev.Blocks NobleByteLev.Blocks.Native
example (z u : Word) : (swar z u).toNat = sumWord ⟨z,u⟩ 64 := swar_ok z u
",
        ),
        "NobleBlocksEffects" => Some(
            "\
open NobleByteLev NobleByteLev.Blocks NobleByteLev.Blocks.Native
example (a : Call) (s : Cpu) (site : Site) (c : Packed.Cell)
    (h : ((operands s site).edge, (operands s site).carry) = bits c) :
    result (tick a site.pc s) site = emit (scan (operands s site).prev (operands s site).mask c.hi) c.lo :=
  native_update a s site c h
example (a : Call) (s : Cpu) (site : Site) (c : Packed.Cell)
    (h : ((operands s site).edge, (operands s site).carry) = bits c)
    (e : Word × Word) (out : outgoing (tick a site.pc s) site = some e) :
    e = bits (Packed.lane (scan (operands s site).prev (operands s site).mask c.hi).r 63) :=
  native_edge a s site c h e out
example (a : Call) (s : Cpu) : (tick a 0xd2e s).r .rsi = s.r .rsi + swar (s.r .r10) (s.r .r11) :=
  reduce_effect a s
",
        ),
        "NobleBlocksExecution" => Some(
            "\
open NobleByteLev NobleByteLev.Blocks.Native
example (a : Call) (f : Nat) (t : Cpu) (h : check a f = some t) :
    a.valid = true ∧ Reaches a (entry a) t ∧ restored a t = true ∧
    (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat := check_sound h
example (a : Call) (f : Nat) (t : Cpu) (h : check a f = some t) :
    (∃ k, ∀ n, runMachine a (k+n) (entry a) = some t) ∧
    restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat :=
  checked_run h
example : (check (exampleCall [] [255]) 16).isSome = true := empty_accepted
example : (check (exampleCall [0] [255]) 16).isSome = true := tiny_accepted
example : (check (exampleCall [255,0,255,1] [255,1,255,0,1]) 64).isSome = true := compact_accepted
example : (check (exampleCall [0] [255]) 1).isSome = false := truncated_refused
example : carryProbe b6ef = some 1 ∧
    carryProbe {b6ef with bytes := b6ef.bytes.set 23 0xe8} = some 0 := carry_sensitive
",
        ),
        "NobleBlocksComplete" => Some(
            "\
open NobleByteLev NobleByteLev.Blocks.Native
example (a : Call) : fragmentBound a =
    (if a.m = 0 then 4 else
      let b := (a.m - 1) / 64 + 1
      3 + 128 * (a.m+1) + 2 + 128 * (a.n+1) * (b+1) + 16 * (b+1)) := rfl
example (a : Call) (hv : a.valid = true) (f : Nat) (hf : fragmentBound a ≤ f) :
    ∃ t, check a f = some t ∧ runMachine a f (entry a) = some t := check_complete hv hf
example (a : Call) (hv : a.valid = true) :
    ∃ t, (∀ f, fragmentBound a ≤ f → runMachine a f (entry a) = some t) ∧
      restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat :=
  valid_run hv
",
        ),
        "NobleBlocksLevenshtein" => Some(
            "\
open NobleByteLev
example (x y : List UInt8) : Blocks.distance x y = D x y := Blocks.distance_eq x y
example (x y : List UInt8) : Align x y (Blocks.distance x y) ∧
    ∀ c, Align x y c → Blocks.distance x y ≤ c := Blocks.optimal x y
example (xs : List (List UInt8)) : pairs Blocks.distance xs = pairs D xs := Blocks.all_pairs xs
",
        ),
        _ => None,
    }
}

/// Strictly parse Lean `#print axioms` output across multiline wrapped lists.
pub(crate) fn verify_print_axioms_output(text: &str, expected: &[String]) -> Result<(), String> {
    let expected_set: BTreeSet<&str> = expected.iter().map(String::as_str).collect();
    let allowed_set: BTreeSet<&str> = PERMITTED_AXIOMS.iter().copied().collect();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut pos = 0usize;

    while pos < text.len() {
        let rest = &text[pos..];
        let trimmed_len = rest.len() - rest.trim_start().len();
        pos += trimmed_len;
        if pos >= text.len() {
            break;
        }
        let cur = &text[pos..];
        if !cur.starts_with('\'') {
            return Err(format!("unexpected axiom output: {cur}"));
        }
        let after_q = &cur[1..];
        let Some(end_q) = after_q.find('\'') else {
            return Err(format!("unexpected axiom output: {cur}"));
        };
        let thm = &after_q[..end_q];
        if thm.contains('\n') {
            return Err(format!("unexpected multiline theorem name: {cur}"));
        }
        let after_thm = &after_q[end_q + 1..];
        let (record_len, axioms_opt) =
            if let Some(rem) = after_thm.strip_prefix(" does not depend on any axioms") {
                (cur.len() - rem.len(), None)
            } else if let Some(rem) = after_thm.strip_prefix(" depends on axioms:") {
                let rem_ws = rem.trim_start();
                let Some(after_open) = rem_ws.strip_prefix('[') else {
                    return Err(format!("unexpected axiom list format: {cur}"));
                };
                let Some(close_idx) = after_open.find(']') else {
                    return Err(format!("unterminated axiom list: {cur}"));
                };
                let names_str = &after_open[..close_idx];
                let rem_after = &after_open[close_idx + 1..];
                (cur.len() - rem_after.len(), Some(names_str))
            } else {
                return Err(format!("unexpected axiom record: {cur}"));
            };

        if seen.contains(thm) || !expected_set.contains(thm) {
            return Err(format!(
                "unexpected or duplicate axiom record: {}",
                &cur[..record_len]
            ));
        }
        seen.insert(thm.to_string());
        if let Some(names_str) = axioms_opt {
            let mut bad: Vec<String> = Vec::new();
            for raw in names_str.split(',') {
                let ax = raw.trim();
                if !ax.is_empty() && !allowed_set.contains(ax) {
                    bad.push(ax.to_string());
                }
            }
            bad.sort();
            bad.dedup();
            if !bad.is_empty() {
                return Err(format!(
                    "theorem `{thm}` uses forbidden axiom(s): {bad:?}"
                ));
            }
        }
        pos += record_len;
    }

    let missing: Vec<&str> = expected_set
        .iter()
        .copied()
        .filter(|t| !seen.contains(*t))
        .collect();
    if !missing.is_empty() {
        return Err(format!(
            "missing `#print axioms` output for theorem(s): {missing:?}\n--- output ---\n{text}"
        ));
    }
    Ok(())
}

fn prepend_path(bin_dir: &Path) -> String {
    match env::var("PATH") {
        Ok(old) if !old.is_empty() => format!("{}:{old}", bin_dir.display()),
        _ => bin_dir.display().to_string(),
    }
}

fn is_nanoda_positive_line(line: &str) -> bool {
    let Some(pos) = line.find("Checked ") else {
        return false;
    };
    let rest = &line[pos + "Checked ".len()..];
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    if digits.is_empty() || digits.starts_with('0') {
        return false;
    }
    rest[digits.len()..].starts_with(" declarations with no errors")
}

fn is_con_ron_hoist_line(line: &str) -> bool {
    let Some(rest) = line.strip_prefix("con-ron: ") else {
        return false;
    };
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    if digits.is_empty() || digits.starts_with('0') {
        return false;
    }
    let after = &rest[digits.len()..];
    after.starts_with(" declaration hoisted ahead of the pinned Nat operations they ground: ")
        || after.starts_with(" declarations hoisted ahead of the pinned Nat operations they ground: ")
}

fn is_con_ron_accepted_line(line: &str) -> bool {
    let Some(rest) = line.strip_prefix("con-ron: accepted ") else {
        return false;
    };
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    if digits.is_empty() || digits.starts_with('0') {
        return false;
    }
    &rest[digits.len()..] == " declarations (--verified)"
}

fn assert_files_byte_identical(a: &Path, b: &Path) -> Result<(), String> {
    let ba = fs::read(a).map_err(|e| format!("failed to read {}: {e}", a.display()))?;
    let bb = fs::read(b).map_err(|e| format!("failed to read {}: {e}", b.display()))?;
    if ba != bb {
        return Err(format!(
            "byte mismatch between {} ({}B) and {} ({}B)",
            a.display(),
            ba.len(),
            b.display(),
            bb.len()
        ));
    }
    Ok(())
}

fn run_lean_triple_kernel(
    root: &Path,
    work_dir: &Path,
    mode: PqcCiMode,
    lean_bin_dir: &Path,
) -> Result<(), String> {
    let lean_bin = lean_bin_dir.join("lean");
    let leanexport_bin = lean_bin_dir.join("leanexport");
    let nanoda_bin = lean_bin_dir.join("nanoda_bin");
    let con_ron_bin = lean_bin_dir.join("con-ron");
    let paranoid_bin = lean_bin_dir.join("leanchecker-paranoid");

    for tool in [
        &lean_bin,
        &leanexport_bin,
        &nanoda_bin,
        &con_ron_bin,
        &paranoid_bin,
    ] {
        if !is_executable_file(tool) {
            return Err(format!(
                "required pinned Lean/kernel tool not executable: {}",
                tool.display()
            ));
        }
    }

    let prlimit_bin = util::find_in_path("prlimit").ok_or_else(|| {
        "required `prlimit` binary not found in PATH for strict 8 MiB nanoda_bin stack enforcement"
            .to_string()
    })?;

    let proofs_dir = root.join("verification/gpu-lower/proofs");
    let olean_dir = work_dir.join("oleans");
    fs::create_dir_all(&olean_dir)
        .map_err(|e| format!("failed to create {}: {e}", olean_dir.display()))?;

    let pqc_mods = mode.lean_modules();
    let compile_order = discover_compile_order(&proofs_dir, &pqc_mods)?;

    let mut lean_env = BTreeMap::new();
    lean_env.insert("PATH".to_string(), prepend_path(lean_bin_dir));
    lean_env.insert("LEAN_PATH".to_string(), olean_dir.display().to_string());

    println!(
        "=== [PQC-CI lean-triple-kernel] Compiling {} Lean modules into out-of-tree temp dir ===",
        compile_order.len()
    );
    for module in &compile_order {
        println!("  [lean] compiling {module}.lean");
        let olean_out = olean_dir.join(format!("{module}.olean"));
        let lean_src = proofs_dir.join(format!("{module}.lean"));
        let status = Command::new(&lean_bin)
            .args(["-j", "4", "-s", "65536", "-R"])
            .arg(&proofs_dir)
            .arg("-o")
            .arg(&olean_out)
            .arg(&lean_src)
            .envs(&lean_env)
            .stdin(Stdio::null())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit())
            .status()
            .map_err(|e| format!("failed to spawn lean for {module}: {e}"))?;
        if !status.success() {
            return Err(format!("lean compilation failed for {module}.lean"));
        }
    }

    for &module in &pqc_mods {
        println!("=== [PQC-CI lean-triple-kernel] Auditing & triple-kernel verifying {module} ===");

        // 1. Extract exported theorems and verify required endpoints.
        let mod_path = proofs_dir.join(format!("{module}.lean"));
        let mod_src = fs::read_to_string(&mod_path)
            .map_err(|e| format!("failed to read {}: {e}", mod_path.display()))?;
        let fq_thms = extract_exported_theorems(&mod_src, &mod_path.display().to_string())?;
        println!("  [theorems] {module}: {} exported theorems", fq_thms.len());

        // 2. Verify `#print axioms` + conclusion typechecking.
        let ax_lean = work_dir.join(format!("CheckAxioms_{module}.lean"));
        let mut ax_src = format!("import {module}\n");
        if let Some(snippet) = conclusion_check_snippet(module) {
            ax_src.push_str(snippet);
        }
        for thm in &fq_thms {
            ax_src.push_str(&format!("#print axioms {thm}\n"));
        }
        fs::write(&ax_lean, &ax_src)
            .map_err(|e| format!("failed to write {}: {e}", ax_lean.display()))?;

        let ax_out = Command::new(&lean_bin)
            .arg("-R")
            .arg(work_dir)
            .arg(&ax_lean)
            .envs(&lean_env)
            .output()
            .map_err(|e| format!("failed to spawn lean axiom check for {module}: {e}"))?;
        let ax_combined = format!(
            "{}{}",
            String::from_utf8_lossy(&ax_out.stdout),
            String::from_utf8_lossy(&ax_out.stderr)
        );
        if !ax_out.status.success() {
            return Err(format!(
                "axiom/conclusion check failed for {module}:\n{ax_combined}"
            ));
        }
        verify_print_axioms_output(&ax_combined, &fq_thms)?;
        println!(
            "  [axioms OK] all {} exported theorems strictly ⊆ {:?}",
            fq_thms.len(),
            PERMITTED_AXIOMS
        );

        // 3. Export ONLY exported theorems via `leanexport <Mod> -- <thms>`.
        let export_file = work_dir.join(format!("{module}.export.ndjson"));
        let mut exp_cmd = Command::new(&leanexport_bin);
        exp_cmd.arg(module).arg("--");
        for thm in &fq_thms {
            exp_cmd.arg(thm);
        }
        let exp_out = exp_cmd
            .envs(&lean_env)
            .output()
            .map_err(|e| format!("failed to spawn leanexport for {module}: {e}"))?;
        if !exp_out.status.success() {
            return Err(format!(
                "leanexport failed for {module}: {}",
                String::from_utf8_lossy(&exp_out.stderr)
            ));
        }
        if exp_out.stdout.is_empty() {
            return Err(format!("leanexport produced empty output for {module}"));
        }
        fs::write(&export_file, &exp_out.stdout)
            .map_err(|e| format!("failed to write {}: {e}", export_file.display()))?;

        // 4. Kernel 1: `nanoda_bin` under strict 8 MiB stack (`prlimit --stack=8388608`).
        let nanoda_cfg = work_dir.join(format!("{module}.nanoda.json"));
        let cfg_json = serde_json::json!({
            "export_file_path": export_file.display().to_string(),
            "use_stdin": false,
            "num_threads": 1,
            "stack_size_bytes": NANODA_STACK_BYTES,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": true,
            "unsafe_permit_all_axioms": false,
            "nat_extension": true,
            "string_extension": true,
            "print_success_message": true,
            "pp_to_stdout": true
        });
        let cfg_text = serde_json::to_string_pretty(&cfg_json)
            .map_err(|e| format!("failed to serialize nanoda config: {e}"))?;
        fs::write(&nanoda_cfg, cfg_text)
            .map_err(|e| format!("failed to write {}: {e}", nanoda_cfg.display()))?;

        let nanoda_out = Command::new(&prlimit_bin)
            .arg(format!("--stack={NANODA_STACK_BYTES}"))
            .arg("--")
            .arg(&nanoda_bin)
            .arg(&nanoda_cfg)
            .output()
            .map_err(|e| format!("failed to spawn nanoda_bin for {module}: {e}"))?;
        let nanoda_combined = format!(
            "{}{}",
            String::from_utf8_lossy(&nanoda_out.stdout),
            String::from_utf8_lossy(&nanoda_out.stderr)
        );
        if !nanoda_out.status.success() {
            return Err(format!(
                "nanoda_bin (8 MiB stack) failed for {module}:\n{nanoda_combined}"
            ));
        }
        let pos_line = nanoda_combined
            .lines()
            .rev()
            .find(|l| is_nanoda_positive_line(l))
            .ok_or_else(|| {
                format!(
                    "nanoda_bin (8 MiB stack) did not report positive declaration check for {module}:\n{nanoda_combined}"
                )
            })?;
        println!("  [nanoda_bin 8 MiB OK] {pos_line}");

        // 5. Kernel 2: `con-ron --verified --jobs=1`.
        let cr_out = Command::new(&con_ron_bin)
            .args(["--verified", "--jobs=1"])
            .arg(&export_file)
            .output()
            .map_err(|e| format!("failed to spawn con-ron for {module}: {e}"))?;
        let cr_stderr = String::from_utf8_lossy(&cr_out.stderr);
        let cr_stdout = String::from_utf8_lossy(&cr_out.stdout);
        if !cr_out.status.success() {
            return Err(format!(
                "con-ron --verified failed for {module}:\n{cr_stderr}"
            ));
        }
        for err_line in cr_stderr.lines().filter(|l| !l.trim().is_empty()) {
            if !is_con_ron_hoist_line(err_line) {
                return Err(format!(
                    "con-ron --verified emitted unexpected stderr for {module}:\n{cr_stderr}"
                ));
            }
        }
        let stdout_lines: Vec<&str> = cr_stdout.lines().collect();
        if stdout_lines.len() != 1 || !is_con_ron_accepted_line(stdout_lines[0]) {
            return Err(format!(
                "unexpected con-ron --verified verdict for {module}: {}",
                cr_stdout.trim()
            ));
        }
        println!("  [con-ron --verified OK] {}", stdout_lines[0]);

        // 6. Kernel 3: `leanchecker-paranoid --fresh --verbose <Mod>`.
        let par_out = Command::new(&paranoid_bin)
            .args(["--fresh", "--verbose", module])
            .envs(&lean_env)
            .output()
            .map_err(|e| format!("failed to spawn leanchecker-paranoid for {module}: {e}"))?;
        let par_combined = format!(
            "{}{}",
            String::from_utf8_lossy(&par_out.stdout),
            String::from_utf8_lossy(&par_out.stderr)
        );
        if !par_out.status.success() {
            return Err(format!(
                "leanchecker-paranoid --fresh failed for {module}:\n{par_combined}"
            ));
        }
        let expected_sentinel = format!("replaying {module} with --fresh");
        if !par_combined.contains(&expected_sentinel) {
            return Err(format!(
                "leanchecker-paranoid missing expected replay sentinel for {module}:\n{par_combined}"
            ));
        }
        let par_lower = par_combined.to_ascii_lowercase();
        for forbidden in [
            "rejects the solution",
            "(kernel)",
            "unknown constant",
            "uncaught exception",
            "error:",
        ] {
            if par_lower.contains(forbidden) {
                return Err(format!(
                    "leanchecker-paranoid emitted forbidden diagnostic `{forbidden}` for {module}:\n{par_combined}"
                ));
            }
        }
        println!("  [leanchecker-paranoid --fresh OK] {module} verified");

        // 7. Module-specific interpreter/regeneration/corpus checks.
        run_module_post_checks(root, work_dir, &proofs_dir, &lean_bin, &lean_env, module)?;
    }

    // Ensure ZERO `.olean` files touched the repo.
    let mut all_proof_files = Vec::new();
    util::walk_files(&proofs_dir, &mut all_proof_files)?;
    let stray: Vec<String> = all_proof_files
        .into_iter()
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("olean"))
        .map(|p| p.display().to_string())
        .collect();
    if !stray.is_empty() {
        return Err(format!(
            "stray .olean files detected in {}: {}",
            proofs_dir.display(),
            stray.join(", ")
        ));
    }

    println!(
        "PASS: PQC-CI {} mode ({}/{} modules verified by Lean 4.35 + nanoda_bin 8 MiB + con-ron --verified + leanchecker-paranoid --fresh; 0 stray .olean)",
        mode.as_str(),
        pqc_mods.len(),
        pqc_mods.len()
    );
    Ok(())
}

fn run_lean_script(
    lean_bin: &Path,
    lean_env: &BTreeMap<String, String>,
    stack_arg: bool,
    script: &Path,
    extra_args: &[&str],
) -> Result<Vec<u8>, String> {
    let mut cmd = Command::new(lean_bin);
    if stack_arg {
        cmd.args(["-s", "65536"]);
    }
    cmd.arg("--run").arg(script).args(extra_args).envs(lean_env);
    let out = cmd
        .output()
        .map_err(|e| format!("failed to run {}: {e}", script.display()))?;
    if !out.status.success() {
        return Err(format!(
            "lean --run {} failed:\n{}{}",
            script.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(out.stdout)
}

fn run_module_post_checks(
    root: &Path,
    work_dir: &Path,
    proofs_dir: &Path,
    lean_bin: &Path,
    lean_env: &BTreeMap<String, String>,
    module: &str,
) -> Result<(), String> {
    match module {
        "NobleBlocksComplete" => {
            let image_path = match env::var("NOBLE_BLOCKS_OUT") {
                Ok(v) if !v.is_empty() => PathBuf::from(format!("{v}.lean/model.bin")),
                _ => work_dir.join("model.bin"),
            };
            let img_s = image_path.display().to_string();
            let stdout = run_lean_script(
                lean_bin,
                lean_env,
                true,
                &root.join("verification/levenshtein/check-blocks.lean"),
                &[&img_s],
            )?;
            print!("{}", String::from_utf8_lossy(&stdout));
        }
        "NobleMyersComplete" => {
            let myers_image = match env::var("NOBLE_MYERS_OUT") {
                Ok(v) if !v.is_empty() => PathBuf::from(format!("{v}.lean/model.bin")),
                _ => work_dir.join("model.bin"),
            };
            let img_s = myers_image.display().to_string();
            let stdout = run_lean_script(
                lean_bin,
                lean_env,
                true,
                &root.join("verification/levenshtein/check-myers.lean"),
                &[&img_s],
            )?;
            print!("{}", String::from_utf8_lossy(&stdout));
            let generated = work_dir.join("generated");
            fs::create_dir_all(&generated)
                .map_err(|e| format!("mkdir {} failed: {e}", generated.display()))?;
            let gen_s = generated.display().to_string();
            run_lean_script(
                lean_bin,
                lean_env,
                false,
                &root.join("verification/superopt/Generate.lean"),
                &[
                    &img_s,
                    "NobleMyers",
                    "NobleByteLev.Myers.Native",
                    "112",
                    "2048 + 40 * m",
                    "16",
                    &gen_s,
                ],
            )?;
            assert_files_byte_identical(
                &generated.join("NobleMyersBytes.lean"),
                &proofs_dir.join("NobleMyersBytes.lean"),
            )?;
            assert_files_byte_identical(
                &generated.join("NobleMyersSteps.lean"),
                &proofs_dir.join("NobleMyersSteps.lean"),
            )?;
            println!("  [generator] NobleMyersBytes.lean and NobleMyersSteps.lean regenerate byte-identically");
        }
        "NobleRegMyersComplete" => {
            let regmyers_image = match env::var("NOBLE_REGMYERS_OUT") {
                Ok(v) if !v.is_empty() => PathBuf::from(format!("{v}.lean/model.bin")),
                _ => work_dir.join("regmodel.bin"),
            };
            let img_s = regmyers_image.display().to_string();
            let stdout = run_lean_script(
                lean_bin,
                lean_env,
                true,
                &root.join("verification/levenshtein/check-regmyers.lean"),
                &[&img_s],
            )?;
            print!("{}", String::from_utf8_lossy(&stdout));
            let reggenerated = work_dir.join("reggenerated");
            fs::create_dir_all(&reggenerated)
                .map_err(|e| format!("mkdir {} failed: {e}", reggenerated.display()))?;
            let gen_s = reggenerated.display().to_string();
            let loc_s = root
                .join("verification/levenshtein/regmyers.locations.json")
                .display()
                .to_string();
            run_lean_script(
                lean_bin,
                lean_env,
                false,
                &root.join("verification/superopt/Generate.lean"),
                &[
                    &img_s,
                    "NobleRegMyers",
                    "NobleByteLev.Myers.Reg",
                    "16",
                    &gen_s,
                    &loc_s,
                ],
            )?;
            assert_files_byte_identical(
                &reggenerated.join("NobleRegMyersBytes.lean"),
                &proofs_dir.join("NobleRegMyersBytes.lean"),
            )?;
            assert_files_byte_identical(
                &reggenerated.join("NobleRegMyersSource.lean"),
                &proofs_dir.join("NobleRegMyersSource.lean"),
            )?;
            println!("  [generator] NobleRegMyersBytes and NobleRegMyersSource regenerate byte-identically");
        }
        "NobleLitFindComplete" => {
            let litfind_image = match env::var("NOBLE_REGMYERS_OUT") {
                Ok(v) if !v.is_empty() => PathBuf::from(format!("{v}.lean/litfind.bin")),
                _ => work_dir.join("litfind.bin"),
            };
            let img_s = litfind_image.display().to_string();
            run_lean_script(
                lean_bin,
                lean_env,
                false,
                &root.join("verification/superopt/write-image.lean"),
                &["litfind", &img_s],
            )?;
            let litgenerated = work_dir.join("litgenerated");
            fs::create_dir_all(&litgenerated)
                .map_err(|e| format!("mkdir {} failed: {e}", litgenerated.display()))?;
            let gen_s = litgenerated.display().to_string();
            let loc_s = root
                .join("verification/search/literal_find.locations.json")
                .display()
                .to_string();
            run_lean_script(
                lean_bin,
                lean_env,
                false,
                &root.join("verification/superopt/Generate.lean"),
                &[
                    &img_s,
                    "NobleLitFind",
                    "NobleSearch.LiteralFind",
                    "16",
                    &gen_s,
                    &loc_s,
                ],
            )?;
            assert_files_byte_identical(
                &litgenerated.join("NobleLitFindBytes.lean"),
                &proofs_dir.join("NobleLitFindBytes.lean"),
            )?;
            assert_files_byte_identical(
                &litgenerated.join("NobleLitFindSource.lean"),
                &proofs_dir.join("NobleLitFindSource.lean"),
            )?;
            println!("  [generator] NobleLitFindBytes and NobleLitFindSource regenerate byte-identically");
        }
        "NobleSupMyersComplete" => {
            let supmyers_image = match env::var("NOBLE_REGMYERS_OUT") {
                Ok(v) if !v.is_empty() => PathBuf::from(format!("{v}.lean/supmyers.bin")),
                _ => work_dir.join("supmyers.bin"),
            };
            let img_s = supmyers_image.display().to_string();
            run_lean_script(
                lean_bin,
                lean_env,
                false,
                &root.join("verification/superopt/write-image.lean"),
                &["supmyers", &img_s],
            )?;
            let supgenerated = work_dir.join("supgenerated");
            fs::create_dir_all(&supgenerated)
                .map_err(|e| format!("mkdir {} failed: {e}", supgenerated.display()))?;
            let gen_s = supgenerated.display().to_string();
            let loc_s = root
                .join("verification/levenshtein/supmyers.locations.json")
                .display()
                .to_string();
            run_lean_script(
                lean_bin,
                lean_env,
                false,
                &root.join("verification/superopt/Generate.lean"),
                &[
                    &img_s,
                    "NobleSupMyers",
                    "NobleByteLev.Myers.Sup",
                    "16",
                    &gen_s,
                    &loc_s,
                ],
            )?;
            assert_files_byte_identical(
                &supgenerated.join("NobleSupMyersBytes.lean"),
                &proofs_dir.join("NobleSupMyersBytes.lean"),
            )?;
            assert_files_byte_identical(
                &supgenerated.join("NobleSupMyersSource.lean"),
                &proofs_dir.join("NobleSupMyersSource.lean"),
            )?;
            println!("  [generator] NobleSupMyersBytes and NobleSupMyersSource regenerate byte-identically");
        }
        "NobleBlocksLevenshtein" => {
            let bench = root.join("verification/levenshtein");
            let stdout = run_lean_script(
                lean_bin,
                lean_env,
                false,
                &bench.join("corpus.lean"),
                &[],
            )?;
            let corpus_out = work_dir.join("corpus.h");
            fs::write(&corpus_out, &stdout)
                .map_err(|e| format!("failed to write {}: {e}", corpus_out.display()))?;
            assert_files_byte_identical(&corpus_out, &bench.join("corpus.h"))?;
            println!(
                "  [distance] native fixture agrees with scalar, Myers, Pipeline and Blocks Lean models"
            );
        }
        _ => {}
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_chunks_bytes_handles_comments_and_hex() {
        let src = r#"
/- block comment with def foo : List (List UInt8) := [[0x99]] -/
-- line comment
def lmsCtRootEqChunks : List (List UInt8) := [
  [0x48, 0x89, 255], -- trailing comment
  [0x00, 0xC3]
]
"#;
        let bytes = parse_chunks_bytes(src, "Test.lean", "lmsCtRootEqChunks")
            .expect("parse valid chunks");
        assert_eq!(bytes, vec![0x48, 0x89, 255, 0x00, 0xC3]);
    }

    #[test]
    fn parse_chunks_bytes_rejects_out_of_range() {
        let src = "def badChunks : List (List UInt8) := [[0x100]]";
        let err = parse_chunks_bytes(src, "Bad.lean", "badChunks").unwrap_err();
        assert!(err.contains("out-of-range"));
    }

    #[test]
    fn extract_exported_theorems_tracks_namespaces_and_skips_private() {
        let src = r#"
namespace A.B
private theorem helper : True := trivial
@[simp] protected theorem foo : True := trivial
theorem bar' : True := trivial
end B
theorem baz : True := trivial
end A
"#;
        let thms = extract_exported_theorems(src, "Custom.lean").expect("extract");
        assert_eq!(thms, vec!["A.B.foo", "A.B.bar'", "A.baz"]);
    }

    #[test]
    fn verify_print_axioms_accepts_permitted_and_multiline_and_rejects_sorry() {
        let expected = vec!["Mod.a".to_string(), "Mod.b".to_string()];
        let ok_out = "'Mod.a' does not depend on any axioms\n'Mod.b' depends on axioms: [propext,\n  Classical.choice, Quot.sound]\n";
        verify_print_axioms_output(ok_out, &expected).expect("valid axiom output");

        let bad_out = "'Mod.a' depends on axioms: [propext, sorryAx]\n'Mod.b' does not depend on any axioms\n";
        let err = verify_print_axioms_output(bad_out, &expected).unwrap_err();
        assert!(err.contains("sorryAx"));
    }

    #[test]
    fn kernel_verdict_matchers_are_fail_closed() {
        assert!(is_nanoda_positive_line("Checked 42 declarations with no errors"));
        assert!(!is_nanoda_positive_line("Checked 0 declarations with no errors"));
        assert!(is_con_ron_accepted_line(
            "con-ron: accepted 123 declarations (--verified)"
        ));
        assert!(!is_con_ron_accepted_line(
            "con-ron: accepted 0 declarations (--verified)"
        ));
        assert!(is_con_ron_hoist_line(
            "con-ron: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.add"
        ));
        assert!(!is_con_ron_hoist_line("con-ron: warning: bad something"));
    }
}
