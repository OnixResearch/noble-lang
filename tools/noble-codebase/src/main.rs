#![forbid(unsafe_code)]

mod effects;
mod evidence;
mod gpu_cache;
mod identity;
mod impact;
mod mobility;
mod recipe_bin;
mod search;
mod store;
mod tcb;
mod tier_corpus;

use std::path::{Path, PathBuf};

use effects::{run_effect_test, run_watches, EffectTestSpec};
use evidence::verify_cached;
use gpu_cache::{get_and_verify_gpu_bundle, load_gpu_cache, put_gpu_bundle, GpuCachePutSpec};
use identity::scan_workspace;
use impact::analyze_impact;
use mobility::{admit_bundle, bundle_closure, AspenClosureBundle};
use recipe_bin::{decode_recipe_bin, encode_recipe_bin};
use search::find_by_pattern;
use store::{open_store, AspenSnapshot};
use tcb::TcbManifest;
use tier_corpus::{
    admit_tier2_quarantine, graduate_quarantine_to_tier0, init_sgm_ledger, load_corpus,
    load_eq_pointers, load_sgm_ledger, promote_tier0, promote_tier1_sgm, upgrade_eq_pointer,
};

fn arg_val(args: &[String], flag: &str) -> Option<String> {
    args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone())
}

fn has_flag(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

fn run_cli(args: &[String]) -> Result<serde_json::Value, String> {
    let backend = arg_val(args, "--backend").unwrap_or_else(|| "redb".to_string());
    let db_path = arg_val(args, "--db").map(PathBuf::from);
    let checker_pin =
        arg_val(args, "--checker-pin").unwrap_or_else(|| "lean4.35.0-noble-mc1-v1".to_string());

    // Find first positional subcommand (skipping global --backend/--db/--checker-pin flags)
    let mut cmd_idx = 1usize;
    while cmd_idx < args.len() {
        let a = args[cmd_idx].as_str();
        if matches!(a, "--backend" | "--db" | "--checker-pin") {
            cmd_idx += 2;
        } else {
            break;
        }
    }
    let sub = args
        .get(cmd_idx)
        .map(String::as_str)
        .ok_or_else(|| "missing subcommand: index | export-files | verify-cached | impact | find | bundle | admit | snapshot-export | snapshot-import | effects-test | watch".to_string())?;
    let rest = &args[cmd_idx + 1..];

    match sub {
        "index" => {
            let dir = PathBuf::from(rest.first().ok_or("index requires <DIR_OR_FILE>")?);
            let db = db_path.ok_or("index requires --db <PATH>")?;
            let mut st = open_store(&backend, &db)?;
            let decls = scan_workspace(&dir)?;
            for d in &decls {
                st.put_decl(d)?;
            }
            st.append_log(&format!("index:{}:{}", dir.display(), decls.len()))?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "indexed_count": decls.len(),
                "declarations": decls,
            }))
        }
        "export-files" => {
            let out_dir =
                PathBuf::from(arg_val(rest, "--out").ok_or("export-files requires --out <DIR>")?);
            let db = db_path.ok_or("export-files requires --db <PATH>")?;
            let st = open_store(&backend, &db)?;
            let files = st.export_files(&out_dir)?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "exported_files": files,
            }))
        }
        "verify-cached" => {
            let contract = PathBuf::from(rest.first().ok_or("verify-cached requires <CONTRACT>")?);
            let db = db_path.ok_or("verify-cached requires --db <PATH>")?;
            let noble_bin = PathBuf::from(
                arg_val(rest, "--noble-bin")
                    .or_else(|| std::env::var("NOBLE_BIN").ok())
                    .unwrap_or_else(|| "noble".to_string()),
            );
            let use_egglog = has_flag(rest, "--egglog");
            let proof_path = arg_val(rest, "--proof").map(PathBuf::from);
            let mut st = open_store(&backend, &db)?;
            let out = verify_cached(
                st.as_mut(),
                &noble_bin,
                &contract,
                use_egglog,
                proof_path.as_deref(),
                &checker_pin,
            )?;
            serde_json::to_value(out).map_err(|e| e.to_string())
        }
        "impact" => {
            let dir = PathBuf::from(rest.first().ok_or("impact requires <WORKSPACE_DIR>")?);
            let db = db_path.ok_or("impact requires --db <PATH>")?;
            let auto_prove = if has_flag(rest, "--auto-prove") {
                Some(PathBuf::from(
                    arg_val(rest, "--noble-bin")
                        .or_else(|| std::env::var("NOBLE_BIN").ok())
                        .unwrap_or_else(|| "noble".to_string()),
                ))
            } else {
                None
            };
            let mut st = open_store(&backend, &db)?;
            let rep = analyze_impact(st.as_mut(), &dir, &checker_pin, auto_prove.as_deref())?;
            serde_json::to_value(rep).map_err(|e| e.to_string())
        }
        "find" => {
            let query = arg_val(rest, "--query").ok_or("find requires --query <PATTERN>")?;
            let db = db_path.ok_or("find requires --db <PATH>")?;
            let st = open_store(&backend, &db)?;
            let hits = find_by_pattern(st.as_ref(), &query)?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "query": query,
                "hits": hits,
            }))
        }
        "bundle" => {
            let fq = rest.first().ok_or("bundle requires <MODULE@VER.NAME>")?;
            let out_path =
                PathBuf::from(arg_val(rest, "--out").ok_or("bundle requires --out <FILE>")?);
            let db = db_path.ok_or("bundle requires --db <PATH>")?;
            let st = open_store(&backend, &db)?;
            let b = bundle_closure(st.as_ref(), fq)?;
            let text = serde_json::to_string_pretty(&b).map_err(|e| e.to_string())?;
            std::fs::write(&out_path, text).map_err(|e| format!("failed writing bundle: {e}"))?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "root_fq_name": b.root_fq_name,
                "root_closure_hash": b.root_closure_hash,
                "bundle_blake3": b.bundle_blake3,
                "definitions_count": b.definitions.len(),
                "chunks_count": b.chunks_hex.len(),
            }))
        }
        "admit" => {
            let bundle_path = PathBuf::from(rest.first().ok_or("admit requires <BUNDLE_JSON>")?);
            let db = db_path.ok_or("admit requires --db <PATH>")?;
            let text = std::fs::read_to_string(&bundle_path)
                .map_err(|e| format!("failed reading bundle: {e}"))?;
            let b: AspenClosureBundle =
                serde_json::from_str(&text).map_err(|e| format!("malformed bundle JSON: {e}"))?;
            let mut st = open_store(&backend, &db)?;
            let out = admit_bundle(st.as_mut(), &b)?;
            serde_json::to_value(out).map_err(|e| e.to_string())
        }
        "snapshot-export" => {
            let out_path = PathBuf::from(
                arg_val(rest, "--out").ok_or("snapshot-export requires --out <FILE>")?,
            );
            let db = db_path.ok_or("snapshot-export requires --db <PATH>")?;
            let st = open_store(&backend, &db)?;
            let snap = st.export_snapshot()?;
            let text = serde_json::to_string_pretty(&snap).map_err(|e| e.to_string())?;
            std::fs::write(&out_path, text).map_err(|e| format!("failed writing snapshot: {e}"))?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "schema": snap.schema,
                "root_blake3": snap.root_blake3,
                "definitions": snap.definitions.len(),
                "evidence": snap.evidence.len(),
                "chunks": snap.chunks_hex.len(),
            }))
        }
        "snapshot-import" => {
            let snap_path = PathBuf::from(
                rest.first()
                    .ok_or("snapshot-import requires <SNAPSHOT_JSON>")?,
            );
            let db = db_path.ok_or("snapshot-import requires --db <PATH>")?;
            let text = std::fs::read_to_string(&snap_path)
                .map_err(|e| format!("failed reading snapshot: {e}"))?;
            let snap: AspenSnapshot =
                serde_json::from_str(&text).map_err(|e| format!("malformed snapshot JSON: {e}"))?;
            let mut st = open_store(&backend, &db)?;
            st.import_snapshot(&snap)?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "root_blake3": snap.root_blake3,
                "definitions_imported": snap.definitions.len(),
                "evidence_imported": snap.evidence.len(),
            }))
        }
        "effects-test" => {
            let spec_path = PathBuf::from(rest.first().ok_or("effects-test requires <SPEC_JSON>")?);
            let text = std::fs::read_to_string(&spec_path)
                .map_err(|e| format!("failed reading effect spec: {e}"))?;
            let spec: EffectTestSpec =
                serde_json::from_str(&text).map_err(|e| format!("malformed effect spec: {e}"))?;
            let out = run_effect_test(&spec)?;
            serde_json::to_value(out).map_err(|e| e.to_string())
        }
        "watch" => {
            let file = Path::new(rest.first().ok_or("watch requires <FILE.noble>")?);
            let res = run_watches(file)?;
            let all_passed = res.iter().all(|r| r.passed);
            Ok(serde_json::json!({
                "status": if all_passed { "ok" } else { "failed" },
                "watches": res,
            }))
        }
        "recipe-bin-encode" => {
            let fq = rest
                .first()
                .ok_or("recipe-bin-encode requires <MODULE@VER.NAME>")?;
            let out_path = PathBuf::from(
                arg_val(rest, "--out").ok_or("recipe-bin-encode requires --out <FILE>")?,
            );
            let reflect_escapes = has_flag(rest, "--reflect-escapes");
            let db = db_path.ok_or("recipe-bin-encode requires --db <PATH>")?;
            let st = open_store(&backend, &db)?;
            let hash = st
                .get_hash_by_name(fq)?
                .ok_or_else(|| format!("declaration `{fq}` not found in store"))?;
            let decl = st
                .get_decl_by_hash(&hash)?
                .ok_or_else(|| format!("closure hash `{hash}` missing"))?;
            let (bytes, rec) = encode_recipe_bin(&decl, reflect_escapes);
            std::fs::write(&out_path, &bytes)
                .map_err(|e| format!("failed writing binary recipe: {e}"))?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "bytes_written": bytes.len(),
                "recipe": rec,
            }))
        }
        "recipe-bin-decode" => {
            let in_path = PathBuf::from(rest.first().ok_or("recipe-bin-decode requires <FILE>")?);
            let bytes = std::fs::read(&in_path)
                .map_err(|e| format!("failed reading binary recipe: {e}"))?;
            let rec = decode_recipe_bin(&bytes)?;
            Ok(serde_json::json!({
                "status": "ok",
                "recipe": rec,
            }))
        }
        "tcb-manifest" => {
            let root =
                PathBuf::from(arg_val(rest, "--workspace").unwrap_or_else(|| ".".to_string()));
            let lean_ver = arg_val(rest, "--lean-version").unwrap_or_else(|| "4.35.0".to_string());
            let egg_ver = arg_val(rest, "--egglog-version")
                .unwrap_or_else(|| "0.1.0 (egglog 3.0.0)".to_string());
            let host_abi = arg_val(rest, "--host-leaf-abi")
                .unwrap_or_else(|| "noble-rwkv-host-leaf-abi/v1".to_string());
            let m = TcbManifest::compute_from_workspace(&root, &lean_ver, &egg_ver, &host_abi)?;
            m.verify()?;
            Ok(serde_json::json!({
                "status": "ok",
                "manifest": m,
            }))
        }
        "eq-upgrade" => {
            let fq = rest.first().ok_or("eq-upgrade requires <FQ_NAME>")?;
            let syntax_hash =
                arg_val(rest, "--syntax-hash").ok_or("eq-upgrade requires --syntax-hash")?;
            let eq_hash = arg_val(rest, "--eq-hash").ok_or("eq-upgrade requires --eq-hash")?;
            let proof_b3 =
                arg_val(rest, "--proof-blake3").ok_or("eq-upgrade requires --proof-blake3")?;
            let reflect_escapes = has_flag(rest, "--reflect-escapes");
            let db = db_path.ok_or("eq-upgrade requires --db <PATH>")?;
            let mut st = open_store(&backend, &db)?;
            let ptr = upgrade_eq_pointer(
                st.as_mut(),
                fq,
                &syntax_hash,
                &eq_hash,
                reflect_escapes,
                &proof_b3,
            )?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "pointer": ptr,
            }))
        }
        "sgm-init" => {
            let total_alpha: f64 = arg_val(rest, "--alpha")
                .unwrap_or_else(|| "0.05".to_string())
                .parse()
                .map_err(|e| format!("invalid --alpha: {e}"))?;
            let frozen_root = arg_val(rest, "--frozen-eval-root")
                .ok_or("sgm-init requires --frozen-eval-root <BLAKE3>")?;
            let db = db_path.ok_or("sgm-init requires --db <PATH>")?;
            let mut st = open_store(&backend, &db)?;
            let state = init_sgm_ledger(st.as_mut(), total_alpha, &frozen_root)?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "ledger": state,
            }))
        }
        "corpus-promote-tier0" => {
            let name = rest.first().ok_or("corpus-promote-tier0 requires <NAME>")?;
            let closure_hash = arg_val(rest, "--closure-hash")
                .ok_or("corpus-promote-tier0 requires --closure-hash")?;
            let tcb_b3 = arg_val(rest, "--tcb-blake3")
                .ok_or("corpus-promote-tier0 requires --tcb-blake3")?;
            let proof_file = PathBuf::from(
                arg_val(rest, "--proof-file")
                    .ok_or("corpus-promote-tier0 requires --proof-file")?,
            );
            let proof_b3 = arg_val(rest, "--proof-blake3")
                .ok_or("corpus-promote-tier0 requires --proof-blake3")?;
            let independent_recheck = has_flag(rest, "--independent-recheck");
            let proof_lean = std::fs::read_to_string(&proof_file)
                .map_err(|e| format!("failed reading proof file: {e}"))?;
            let db = db_path.ok_or("corpus-promote-tier0 requires --db <PATH>")?;
            let mut st = open_store(&backend, &db)?;
            let entry = promote_tier0(
                st.as_mut(),
                name,
                &closure_hash,
                &tcb_b3,
                &proof_lean,
                &proof_b3,
                independent_recheck,
                None,
            )?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "entry": entry,
            }))
        }
        "corpus-promote-tier1" => {
            let name = rest.first().ok_or("corpus-promote-tier1 requires <NAME>")?;
            let closure_hash = arg_val(rest, "--closure-hash")
                .ok_or("corpus-promote-tier1 requires --closure-hash")?;
            let eval_root =
                arg_val(rest, "--eval-root").ok_or("corpus-promote-tier1 requires --eval-root")?;
            let alpha_cost: f64 = arg_val(rest, "--alpha-cost")
                .ok_or("corpus-promote-tier1 requires --alpha-cost")?
                .parse()
                .map_err(|e| format!("invalid --alpha-cost: {e}"))?;
            let e_value: f64 = arg_val(rest, "--e-value")
                .ok_or("corpus-promote-tier1 requires --e-value")?
                .parse()
                .map_err(|e| format!("invalid --e-value: {e}"))?;
            let safety_ok = has_flag(rest, "--safety-verified");
            let tcb_b3 = arg_val(rest, "--tcb-blake3")
                .ok_or("corpus-promote-tier1 requires --tcb-blake3")?;
            let db = db_path.ok_or("corpus-promote-tier1 requires --db <PATH>")?;
            let mut st = open_store(&backend, &db)?;
            let outcome = promote_tier1_sgm(
                st.as_mut(),
                name,
                &closure_hash,
                &eval_root,
                alpha_cost,
                e_value,
                safety_ok,
                &tcb_b3,
            )?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "outcome": outcome,
            }))
        }
        "corpus-admit-tier2" => {
            let name = rest.first().ok_or("corpus-admit-tier2 requires <NAME>")?;
            let closure_hash = arg_val(rest, "--closure-hash")
                .ok_or("corpus-admit-tier2 requires --closure-hash")?;
            let tcb_b3 =
                arg_val(rest, "--tcb-blake3").ok_or("corpus-admit-tier2 requires --tcb-blake3")?;
            let static_ok = has_flag(rest, "--static-stack-ok");
            let db = db_path.ok_or("corpus-admit-tier2 requires --db <PATH>")?;
            let mut st = open_store(&backend, &db)?;
            let entry =
                admit_tier2_quarantine(st.as_mut(), name, &closure_hash, &tcb_b3, static_ok)?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "entry": entry,
            }))
        }
        "corpus-graduate" => {
            let q_name = rest
                .first()
                .ok_or("corpus-graduate requires <QUARANTINE_NAME>")?;
            let target_name =
                arg_val(rest, "--target").ok_or("corpus-graduate requires --target <NAME>")?;
            let proof_file = PathBuf::from(
                arg_val(rest, "--proof-file").ok_or("corpus-graduate requires --proof-file")?,
            );
            let proof_b3 =
                arg_val(rest, "--proof-blake3").ok_or("corpus-graduate requires --proof-blake3")?;
            let tcb_b3 =
                arg_val(rest, "--tcb-blake3").ok_or("corpus-graduate requires --tcb-blake3")?;
            let proof_lean = std::fs::read_to_string(&proof_file)
                .map_err(|e| format!("failed reading proof file: {e}"))?;
            let db = db_path.ok_or("corpus-graduate requires --db <PATH>")?;
            let mut st = open_store(&backend, &db)?;
            let entry = graduate_quarantine_to_tier0(
                st.as_mut(),
                q_name,
                &target_name,
                &proof_lean,
                &proof_b3,
                &tcb_b3,
            )?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "entry": entry,
            }))
        }
        "corpus-status" => {
            let db = db_path.ok_or("corpus-status requires --db <PATH>")?;
            let st = open_store(&backend, &db)?;
            let corpus = load_corpus(st.as_ref())?;
            let ledger = load_sgm_ledger(st.as_ref())?;
            let eq_pointers = load_eq_pointers(st.as_ref())?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "corpus": corpus,
                "sgm_ledger": ledger,
                "eq_pointers": eq_pointers,
            }))
        }
        "gpu-cache-put" => {
            let kernel = rest.first().ok_or("gpu-cache-put requires <KERNEL_NAME>")?;
            let spec_path = PathBuf::from(
                arg_val(rest, "--spec").ok_or("gpu-cache-put requires --spec <SPEC_JSON>")?,
            );
            let db = db_path.ok_or("gpu-cache-put requires --db <PATH>")?;
            let text = std::fs::read_to_string(&spec_path)
                .map_err(|e| format!("failed reading gpu-cache spec: {e}"))?;
            let spec: GpuCachePutSpec = serde_json::from_str(&text)
                .map_err(|e| format!("malformed gpu-cache spec: {e}"))?;
            let mut st = open_store(&backend, &db)?;
            let bundle = put_gpu_bundle(st.as_mut(), kernel, &spec)?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "bundle": bundle,
            }))
        }
        "gpu-cache-get" => {
            let kernel = rest.first().ok_or("gpu-cache-get requires <KERNEL_NAME>")?;
            let export_dir = arg_val(rest, "--export-dir").map(PathBuf::from);
            let db = db_path.ok_or("gpu-cache-get requires --db <PATH>")?;
            let st = open_store(&backend, &db)?;
            let report = get_and_verify_gpu_bundle(st.as_ref(), kernel, export_dir.as_deref())?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "verified": true,
                "report": report,
            }))
        }
        "gpu-cache-list" => {
            let db = db_path.ok_or("gpu-cache-list requires --db <PATH>")?;
            let st = open_store(&backend, &db)?;
            let bundles = load_gpu_cache(st.as_ref())?;
            Ok(serde_json::json!({
                "status": "ok",
                "backend": st.backend_name(),
                "count": bundles.len(),
                "bundles": bundles,
            }))
        }
        other => Err(format!("unknown subcommand `{other}`")),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match run_cli(&args) {
        Ok(val) => {
            println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default());
        }
        Err(err) => {
            let obj = serde_json::json!({
                "status": "error",
                "error": err,
            });
            println!("{}", serde_json::to_string_pretty(&obj).unwrap_or_default());
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::identity::{parse_contract_file, parse_module_file};
    use crate::store::{CodebaseStore, RedbStore, SqliteStore};

    #[test]
    fn ucb_case_01_dual_identity_invariants() {
        let mod_src = r#"
module domain@1 [
  opaque UserId [ I64 ]
  opaque OrderId [ I64 ]
  def one-plus-one [ 1 1 + ]
  def two [ 2 ]
]
"#;
        let decls = parse_module_file(Path::new("domain.noble"), mod_src);
        let user_id = decls.iter().find(|d| d.name == "UserId").unwrap();
        let order_id = decls.iter().find(|d| d.name == "OrderId").unwrap();
        assert_eq!(user_id.structural_hash, order_id.structural_hash);
        assert_ne!(user_id.nominal_hash, order_id.nominal_hash);
        assert_ne!(user_id.closure_hash, order_id.closure_hash);

        let r1 = decls.iter().find(|d| d.name == "one-plus-one").unwrap();
        let r2 = decls.iter().find(|d| d.name == "two").unwrap();
        assert_ne!(r1.syntax_hash, r2.syntax_hash);

        // Alpha-equivalent contracts differing only in parameter/contract names MUST share structural & closure hashes!
        let c1 = parse_contract_file(
            Path::new("a.noble-contract"),
            "(contract 1 inc-a (input (x I64)) (output (y I64)) (program [ 1 + ]) (requires true) (ensures (eq (out y) (add (in x) 1))))",
        )
        .unwrap();
        let c2 = parse_contract_file(
            Path::new("b.noble-contract"),
            "(contract 1 inc-b (input (val I64)) (output (res I64)) (program [ 1 + ]) (requires true) (ensures (eq (out res) (add (in val) 1))))",
        )
        .unwrap();
        assert_eq!(c1.structural_hash, c2.structural_hash);
        assert_eq!(c1.closure_hash, c2.closure_hash);
        assert_ne!(c1.syntax_hash, c2.syntax_hash);
    }

    #[test]
    fn ucb_case_02_redb_sqlite_aspen_snapshot_roundtrip_and_tamper() {
        let tmp = std::env::temp_dir().join(format!("ucb-test-snap-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();

        let mut redb = RedbStore::open(&tmp.join("code.redb")).unwrap();
        let decls = parse_module_file(
            Path::new("math.noble"),
            "module math@1 [ def double [ dup + ] def quad [ double double ] ]",
        );
        for d in &decls {
            redb.put_decl(d).unwrap();
        }
        let snap = redb.export_snapshot().unwrap();
        assert!(snap.verify().is_ok());
        let first_chunk = snap.chunks_hex.keys().next().unwrap().clone();
        assert!(redb.get_chunk(&first_chunk).unwrap().is_some());

        let mut sqlite = SqliteStore::open(&tmp.join("code.sqlite")).unwrap();
        sqlite.import_snapshot(&snap).unwrap();
        assert!(sqlite.get_chunk(&first_chunk).unwrap().is_some());
        assert_eq!(
            sqlite.list_decls().unwrap().len(),
            redb.list_decls().unwrap().len()
        );
        assert_eq!(
            sqlite.get_hash_by_name("math@1.quad").unwrap(),
            redb.get_hash_by_name("math@1.quad").unwrap()
        );

        // Tamper 1 byte in a chunk -> MUST fail closed!
        let mut bad = snap.clone();
        let first_key = bad.chunks_hex.keys().next().unwrap().clone();
        bad.chunks_hex.insert(first_key, "deadbeef".to_string());
        assert!(bad.verify().is_err());

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn ucb_snapshot_import_rejects_unauthenticated_evidence_and_bad_bindings() {
        use crate::store::EvidenceRecord;
        let tmp = std::env::temp_dir().join(format!("ucb-test-ev-snap-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();

        let mut redb = RedbStore::open(&tmp.join("code.redb")).unwrap();
        let decls = parse_module_file(
            Path::new("math.noble"),
            "module math@1 [ def double [ dup + ] ]",
        );
        for d in &decls {
            redb.put_decl(d).unwrap();
        }
        let decl = decls.first().unwrap();
        let pin = "lean4.35.0-noble-mc1-v1";
        let key = crate::store::compute_evidence_key(&decl.closure_hash, pin);
        let proof_lean = "theorem forged : True := trivial\n".to_string();
        let ev = EvidenceRecord {
            evidence_key: key.clone(),
            closure_hash: decl.closure_hash.clone(),
            checker_pin: pin.to_string(),
            outcome: "proved".to_string(),
            independent_recheck: true,
            producer: "manual".to_string(),
            proof_blake3: crate::identity::blake3_hex(
                "noble-proof/v1",
                proof_lean.as_bytes(),
            ),
            proof_lean,
        };
        redb.put_evidence(&ev).unwrap();
        let snap = redb.export_snapshot().unwrap();
        assert!(snap.verify().is_ok(), "locally exported snapshot self-consistent");

        // Snapshot import MUST refuse unauthenticated self-asserted evidence.
        let mut sqlite = SqliteStore::open(&tmp.join("code.sqlite")).unwrap();
        let err = sqlite.import_snapshot(&snap).unwrap_err();
        assert!(err.contains("unauthenticated snapshot evidence"), "{err}");
        assert!(sqlite.get_evidence(&key).unwrap().is_none());

        // Key must bind closure_hash + checker_pin.
        let mut bad_key = snap.clone();
        bad_key.evidence.get_mut(&key).unwrap().evidence_key = "0".repeat(64);
        bad_key.root_blake3 = bad_key.compute_root();
        assert!(bad_key.verify().is_err());

        // Closure hash must be backed by a definition in the snapshot.
        let mut bad_defs = snap.clone();
        bad_defs.definitions.clear();
        bad_defs.root_blake3 = bad_defs.compute_root();
        assert!(bad_defs.verify().is_err());

        // put_evidence rejects record whose key does not match its binding.
        let mut wrong = ev.clone();
        wrong.closure_hash = "f".repeat(64);
        assert!(redb.put_evidence(&wrong).is_err());

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn ucb_case_06_and_07_mobility_and_one_shot_effects() {
        let tmp = std::env::temp_dir().join(format!("ucb-test-mob-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();

        let mut src_store = RedbStore::open(&tmp.join("src.redb")).unwrap();
        let decls = parse_module_file(
            Path::new("mob.noble"),
            "module mob@1 [ def inc [ 1 + ] def inc2 [ inc inc ] def bad-res [ resource.new ] ]",
        );
        for d in &decls {
            src_store.put_decl(d).unwrap();
        }
        // Pure Data closure succeeds & admits into sqlite receiver
        let bundle = bundle_closure(&src_store, "mob@1.inc2").unwrap();
        assert_eq!(bundle.definitions.len(), 2);
        let mut dst_store = SqliteStore::open(&tmp.join("dst.sqlite")).unwrap();
        let adm = admit_bundle(&mut dst_store, &bundle).unwrap();
        assert!(adm.admitted && !adm.already_cached);
        let adm2 = admit_bundle(&mut dst_store, &bundle).unwrap();
        assert!(adm2.already_cached);

        // Non-Data resource capture MUST be refused
        assert!(bundle_closure(&src_store, "mob@1.bad-res").is_err());

        // One-shot effect handler succeeds; multi-shot MUST be refused!
        let ok_spec = EffectTestSpec {
            declared_effects: vec!["Clock".into(), "Store".into(), "Log".into()],
            handlers: vec![
                effects::HandlerSpec {
                    effect: "Clock".into(),
                    resume_multiplicity: 1,
                    fixed_clock: Some(100),
                    initial_store: Default::default(),
                },
                effects::HandlerSpec {
                    effect: "Store".into(),
                    resume_multiplicity: 1,
                    fixed_clock: None,
                    initial_store: [("k".to_string(), 42)].into_iter().collect(),
                },
                effects::HandlerSpec {
                    effect: "Log".into(),
                    resume_multiplicity: 1,
                    fixed_clock: None,
                    initial_store: Default::default(),
                },
            ],
            operations: vec![
                effects::EffectOp::ClockNow { bind: "t".into() },
                effects::EffectOp::StoreGet {
                    key: "k".into(),
                    bind: "v".into(),
                },
                effects::EffectOp::AddVars {
                    left: "t".into(),
                    right: "v".into(),
                    bind: "sum".into(),
                },
                effects::EffectOp::LogEmit {
                    message: "done".into(),
                },
            ],
        };
        let eff_res = run_effect_test(&ok_spec).unwrap();
        assert_eq!(eff_res.bindings.get("sum"), Some(&142));

        let mut bad_spec = ok_spec;
        bad_spec.handlers[0].resume_multiplicity = 2;
        assert!(run_effect_test(&bad_spec).is_err());

        let _ = std::fs::remove_dir_all(&tmp);
    }
}
