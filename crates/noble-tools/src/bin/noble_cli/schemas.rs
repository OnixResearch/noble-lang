use noble_verify_core::npkg_core::{
    verify_npkg_structural_bytes, NpkgContainerFormat, NpkgCoreIsaProfile,
    NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN,
    NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE,
    NPKG_MAGIC, NPKG_MAGIC_V2, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION_V2,
};
use noble_verify_core::option_b_dag::{decode_hex32_strict, ExportDag, ExportDeclDetail};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::witness_envelope::{
    AllocationWitness, CalleeDependencyEntry, DependencyWitness, FragmentLayoutEntry,
    LayoutWitness, RewriteSite, RewriteWitness, SlotLocationKind, SlotWitnessEntry,
    WitnessEnvelopeV1,
};
use noble_verify_ext::npkg_recipe::{
    NpkgCompactWitnessKind, NpkgCompactWitnessTrustRole, NpkgCompactWitnessV1,
    NpkgRecipeProvenanceV1, NpkgSliceRecipeEntry, E_NPKG_RECIPE_DIGEST_MISMATCH,
    E_NPKG_WITNESS_DIGEST_MISMATCH, MANTLE_CASTORE_ROOT_PREFIX,
};
use noble_verify_ext::recipe::{
    alpha_rename_nssa_ident, compute_alpha_canonical_ssa_blake3, evaluate_semantic_early_cutoff,
    NobleRecipeV1, NobleRecipeV1Params, RecipeTransformKind, SemanticCutoffDecision,
    E_RECIPE_DIGEST_MISMATCH,
};
use serde::Deserialize;
use serde_json::{json, Value};

use super::common::*;
use super::inspect::parse_pinned_spec_manifest_v2_strict;

#[derive(Clone, Debug)]
struct SchemaValidationEntry {
    schema: &'static str,
    category: &'static str,
    owner: &'static str,
    golden_digest_blake3: String,
    fixture_status: &'static str,
    notes: &'static str,
}

pub(crate) fn cmd_schemas(args: &[String]) -> Result<(), CliError> {
    let format = parse_format_only(args, "schemas")?;
    let entries = validate_all_frozen_schemas()?;

    match format {
        OutputFormat::Json => {
            let schema_rows: Vec<Value> = entries
                .iter()
                .map(|entry| {
                    let SchemaValidationEntry {
                        schema,
                        category,
                        owner,
                        golden_digest_blake3,
                        fixture_status,
                        notes,
                    } = entry;
                    json!({
                        "schema": schema,
                        "category": category,
                        "owner": owner,
                        "golden_digest_blake3": golden_digest_blake3,
                        "fixture_status": fixture_status,
                        "notes": notes,
                    })
                })
                .collect();
            let out = json!({
                "tool": "noble",
                "version": NOBLE_VERSION,
                "all_golden_fixtures_valid": true,
                "schema_count": schema_rows.len(),
                "schemas": schema_rows,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!(
                "Noble Frozen Wire & Container Schemas ({} validated fail-closed):",
                entries.len()
            );
            for entry in &entries {
                let SchemaValidationEntry {
                    schema,
                    category,
                    owner,
                    golden_digest_blake3,
                    fixture_status,
                    notes,
                } = entry;
                println!(
                    "  - {schema:<34} [{category:<9}] status={fixture_status} owner={owner}\n      golden_blake3={golden_digest_blake3}\n      {notes}"
                );
            }
        }
    }
    Ok(())
}

fn validate_all_frozen_schemas() -> Result<Vec<SchemaValidationEntry>, CliError> {
    let npkg_digest = validate_golden_npkg_v2()?;
    let envelope_digest = validate_golden_witness_envelope_v1()?;
    let manifest_digest = validate_golden_pinned_spec_manifest_v2()?;
    let nested_detail_digest = validate_golden_lean435_nested_detail_v1()?;
    let mantle_state_digest = validate_golden_mantle_store_state_v2()?;
    let mantle_pathinfo_digest = validate_golden_mantle_output_pathinfo_v1()?;
    let recipe_digest = validate_golden_noble_recipe_v1()?;
    let npkg_provenance_digest = validate_golden_npkg_recipe_provenance_v1()?;
    let npkg_compact_witness_digest = validate_golden_npkg_compact_witness_v1()?;

    Ok(vec![
        SchemaValidationEntry {
            schema: SCHEMA_NPKG_V2,
            category: "container",
            owner: "noble-verify-core::npkg_core",
            golden_digest_blake3: npkg_digest,
            fixture_status: "PASS",
            notes: "512-byte BLAKE3-sealed header, 4096-byte aligned sections, flat 128-byte symtab, NFAT multi-ISA directory",
        },
        SchemaValidationEntry {
            schema: SCHEMA_WITNESS_ENVELOPE_V1,
            category: "wire-json",
            owner: "noble-verify-core::witness_envelope",
            golden_digest_blake3: envelope_digest,
            fixture_status: "PASS",
            notes: "Strict data-only untrusted compiler hints (allocation/rewrite/dependency/layout); zero verification claims",
        },
        SchemaValidationEntry {
            schema: SCHEMA_PINNED_SPEC_MANIFEST_V2,
            category: "policy",
            owner: "noble-witness-check::npkg::pinned",
            golden_digest_blake3: manifest_digest,
            fixture_status: "PASS",
            notes: "Per-symbol spec_id + artifact_blake3 + exec_offset keyless pins; spec-only v1 manifests rejected fail-closed",
        },
        SchemaValidationEntry {
            schema: SCHEMA_LEAN435_NESTED_DETAIL_V1,
            category: "proof-pin",
            owner: "noble-verify-core::option_b_dag",
            golden_digest_blake3: nested_detail_digest,
            fixture_status: "PASS",
            notes: "Full ExportDeclDetail (Ind/Ctor/Rec + Rec.rules RHS) BLAKE3 pin domain for Lean 4.35 Init nested inductives",
        },
        SchemaValidationEntry {
            schema: SCHEMA_MANTLE_STORE_STATE_V2,
            category: "store",
            owner: "noble-store-core::mantle_compat",
            golden_digest_blake3: mantle_state_digest,
            fixture_status: "PASS",
            notes: "Mantle Snix/Casita store identity record with explicit backend capability profile and no-clobber preflight",
        },
        SchemaValidationEntry {
            schema: SCHEMA_MANTLE_OUTPUT_PATHINFO_V1,
            category: "store",
            owner: "noble-store-core::mantle_compat",
            golden_digest_blake3: mantle_pathinfo_digest,
            fixture_status: "PASS",
            notes: "Content-bound Mantle output pathinfo (digest20_hex + content_size + content_blake3 + signer_name)",
        },
        SchemaValidationEntry {
            schema: SCHEMA_NOBLE_RECIPE_V1,
            category: "wire-json",
            owner: "noble-verify-core::recipe",
            golden_digest_blake3: recipe_digest,
            fixture_status: "PASS",
            notes: "Proof-carrying derivation recipe (4-layer identities, pinned toolchain, proved rule_hashes, BLAKE3 self-digest; zero execution admission)",
        },
        SchemaValidationEntry {
            schema: SCHEMA_NPKG_RECIPE_PROVENANCE_V1,
            category: "wire-json",
            owner: "noble-verify-core::npkg_recipe",
            golden_digest_blake3: npkg_provenance_digest,
            fixture_status: "PASS",
            notes: "Embedded .npkg metadata recipe provenance binding package_recipe + per-ISA slice_recipes with domain-separated BLAKE3 self-digest",
        },
        SchemaValidationEntry {
            schema: SCHEMA_NPKG_COMPACT_WITNESS_V1,
            category: "wire-json",
            owner: "noble-verify-core::npkg_recipe",
            golden_digest_blake3: npkg_compact_witness_digest,
            fixture_status: "PASS",
            notes: "Compact .npkg witness transport pointer (ChunkedCastoreManifestRef) or proved rewrite trace (ProvedRewriteTraceWitness); NEVER standalone admission",
        },
    ])
}

pub(crate) fn align_up(v: usize, align: usize) -> usize {
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v.saturating_add(align.saturating_sub(rem))
    }
}

fn make_golden_symtab_entry(name: &str, off: u32, size: u32, stack: u32, isa: &str) -> [u8; 128] {
    let mut e = [0u8; 128];
    e[..name.len()].copy_from_slice(name.as_bytes());
    e[64..68].copy_from_slice(&off.to_le_bytes());
    e[68..72].copy_from_slice(&size.to_le_bytes());
    e[72..76].copy_from_slice(&stack.to_le_bytes());
    e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
    e
}

fn build_golden_nfat_payload(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(profile, bytes)) in slices.iter().enumerate() {
        let off = align_up(out.len(), 16);
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        let b3 = *blake3::hash(bytes).as_bytes();
        out[rec + 32..rec + 64].copy_from_slice(&b3);
    }
    out
}

fn validate_golden_npkg_v2() -> Result<String, CliError> {
    let spec_id = *blake3::hash(b"noble-schema-freeze/npkg-v2/spec").as_bytes();
    let contract_id = *blake3::hash(b"noble-schema-freeze/npkg-v2/contract").as_bytes();
    let abi_id = *blake3::hash(b"noble-schema-freeze/npkg-v2/abi").as_bytes();

    let x86_slice = b"\x7fELF-noble-golden-x86-64-avx512vl";
    let arm_slice = b"\x7fELF-noble-golden-aarch64-neon";
    let nfat = build_golden_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Avx512Vl, x86_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, arm_slice),
    ]);

    let mut exec_text = vec![0u8; 4096 + 8];
    exec_text[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xc3]);
    exec_text[4096..4104].copy_from_slice(&[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]);

    let mut symtab = Vec::new();
    symtab.extend_from_slice(&make_golden_symtab_entry(
        "noble_blake3_compress",
        0,
        4,
        8,
        "x86_64-avx512vl",
    ));
    symtab.extend_from_slice(&make_golden_symtab_entry(
        "noble_blake3_compress",
        4096,
        8,
        8,
        "aarch64-neon",
    ));
    let meta = br#"{"schema":"npkg-fat-metadata/v1"}"#;

    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len() as u64;
    out.extend_from_slice(&symtab);
    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(meta);
    let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(&exec_text);
    let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(payload_off, 0);
    out.extend_from_slice(&nfat);

    let total_len = out.len() as u64;
    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | NPKG_FLAG_FAT_MULTI_ISA;
    let payload_b3 = *blake3::hash(&nfat).as_bytes();
    let symtab_b3 = *blake3::hash(&symtab).as_bytes();
    let meta_b3 = *blake3::hash(meta).as_bytes();
    let exec_b3 = *blake3::hash(&exec_text).as_bytes();
    let empty_b3 = *blake3::hash(&[]).as_bytes();

    out[0..8].copy_from_slice(&NPKG_MAGIC_V2);
    out[8..12].copy_from_slice(&NPKG_VERSION_V2.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&symtab_off.to_le_bytes());
    out[152..156].copy_from_slice(&2u32.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(meta.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(nfat.len() as u64).to_le_bytes());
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

    let view = verify_npkg_structural_bytes(&out).map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_NPKG_INVALID",
            format!("golden npkg/v2 fixture failed structural check: {e}"),
        )
    })?;
    if view.format() != NpkgContainerFormat::FatMultiIsaV2
        || view.version() != NPKG_VERSION_V2
        || view.fat_slices().len() != 2
    {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_NPKG_INVALID",
            "golden npkg/v2 fixture did not decode as 2-slice FatMultiIsaV2",
        ));
    }
    // Verify negative control: v1 magic with v2 version must fail closed.
    let mut bad = out.clone();
    bad[0..8].copy_from_slice(&NPKG_MAGIC);
    if verify_npkg_structural_bytes(&bad).is_ok() {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_NPKG_INVALID",
            "negative control failed: mismatched magic/version accepted",
        ));
    }
    Ok(encode_hex(view.header_blake3()))
}

fn validate_golden_witness_envelope_v1() -> Result<String, CliError> {
    let env = WitnessEnvelopeV1::new(
        Some(AllocationWitness {
            frame_bytes: 64,
            saved_callee_regs: vec!["rbx".to_string(), "r12".to_string()],
            slots: vec![
                SlotWitnessEntry {
                    slot: 0,
                    location: SlotLocationKind::Reg("rdi".to_string()),
                },
                SlotWitnessEntry {
                    slot: 1,
                    location: SlotLocationKind::Stack { rbp_offset: 8 },
                },
                SlotWitnessEntry {
                    slot: 2,
                    location: SlotLocationKind::Const(42),
                },
                SlotWitnessEntry {
                    slot: 3,
                    location: SlotLocationKind::Folded,
                },
                SlotWitnessEntry {
                    slot: 4,
                    location: SlotLocationKind::Dead,
                },
            ],
        }),
        Some(RewriteWitness {
            pass_name: "superopt_peephole".to_string(),
            rewritten_sites: vec![RewriteSite {
                offset: 16,
                original_len: 4,
                rewritten_len: 3,
                rule_id: "shift_by_one".to_string(),
            }],
        }),
        Some(DependencyWitness {
            callees: vec![CalleeDependencyEntry {
                symbol: "noble_blake3_compress".to_string(),
                artifact_blake3_hex: "aa".repeat(32),
                call_offset: 32,
            }],
        }),
        Some(LayoutWitness {
            text_bytes: 64,
            epilogue_offset: 56,
            fragments: vec![FragmentLayoutEntry {
                offset: 0,
                len: 56,
                jump_targets: vec![56],
            }],
        }),
    );
    let canonical = env.to_canonical_json();
    let reparsed = WitnessEnvelopeV1::from_strict_json(&canonical).map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_ENVELOPE_INVALID",
            format!("golden witness envelope failed strict parse: {e}"),
        )
    })?;
    if reparsed != env {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_ENVELOPE_INVALID",
            "golden witness envelope roundtrip mismatch",
        ));
    }
    let digest = reparsed.digest_blake3().map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_ENVELOPE_INVALID",
            format!("golden witness envelope digest failed: {e}"),
        )
    })?;
    Ok(encode_hex(&digest))
}

fn validate_golden_pinned_spec_manifest_v2() -> Result<String, CliError> {
    let golden = r#"{"schema":"noble-pinned-spec-manifest/v2","witness":"symbol_receipts","symbol_receipts_blake3":"1111111111111111111111111111111111111111111111111111111111111111","abi_id":"2222222222222222222222222222222222222222222222222222222222222222","contract_id":"3333333333333333333333333333333333333333333333333333333333333333","symbols":{"noble_blake3_compress":{"spec_id":"4444444444444444444444444444444444444444444444444444444444444444","artifact_blake3":"5555555555555555555555555555555555555555555555555555555555555555","exec_offset":0}}}"#;
    let parsed = parse_pinned_spec_manifest_v2_strict(golden)?;
    // Negative control: v1 must fail closed with E_NPKG_PINNED_SPEC_V1_REJECTED.
    let v1 = r#"{"schema":"noble-pinned-spec-manifest/v1","symbols":{"noble_blake3_compress":"4444444444444444444444444444444444444444444444444444444444444444"}}"#;
    match parse_pinned_spec_manifest_v2_strict(v1) {
        Err(err) if err.code == "E_NPKG_PINNED_SPEC_V1_REJECTED" => {}
        _ => {
            return Err(CliError::fail(
                "E_SCHEMA_GOLDEN_MANIFEST_INVALID",
                "negative control failed: v1 manifest was not rejected with E_NPKG_PINNED_SPEC_V1_REJECTED",
            ));
        }
    }
    Ok(parsed.manifest_blake3_hex)
}

fn validate_golden_lean435_nested_detail_v1() -> Result<String, CliError> {
    let ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.0.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"FreezeUnit\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"mk\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"rec\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":1}\n",
        "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[2],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":2,\"levelParams\":[],\"type\":1,\"induct\":1,\"cidx\":0,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false}],\"recs\":[{\"name\":3,\"levelParams\":[],\"type\":0,\"all\":[1],\"numParams\":0,\"numIndices\":0,\"numMotives\":1,\"numMinors\":1,\"rules\":[{\"ctor\":2,\"nfields\":0,\"rhs\":1}],\"k\":true,\"isUnsafe\":false}]}}\n"
    );
    let dag = ExportDag::parse_ndjson(ndjson.as_bytes(), 65_536).map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_NESTED_DETAIL_INVALID",
            format!("golden leanexport DAG failed parse: {e}"),
        )
    })?;
    let rec_decl = dag.get_decl_by_str("FreezeUnit.rec").ok_or_else(|| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_NESTED_DETAIL_INVALID",
            "golden leanexport DAG missing FreezeUnit.rec",
        )
    })?;
    let mut h = blake3::Hasher::new();
    h.update(SCHEMA_LEAN435_NESTED_DETAIL_V1.as_bytes());
    h.update(&[0u8]);
    let decl_digest = dag
        .compute_transitive_decl_digest("FreezeUnit.rec")
        .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NESTED_DETAIL_INVALID", e.to_string()))?;
    h.update(&decl_digest);
    match &rec_decl.detail {
        ExportDeclDetail::Rec {
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
        } => {
            h.update(&num_params.to_le_bytes());
            h.update(&num_indices.to_le_bytes());
            h.update(&num_motives.to_le_bytes());
            h.update(&num_minors.to_le_bytes());
            h.update(&[u8::from(*k)]);
            h.update(&(all.len() as u64).to_le_bytes());
            h.update(&(rules.len() as u64).to_le_bytes());
            for rule in rules {
                let rhs_digest = dag.expr_merkle_digest(rule.rhs).map_err(|e| {
                    CliError::fail("E_SCHEMA_GOLDEN_NESTED_DETAIL_INVALID", e.to_string())
                })?;
                h.update(&rule.nfields.to_le_bytes());
                h.update(&rhs_digest);
            }
        }
        ExportDeclDetail::Axiom
        | ExportDeclDetail::Def { hints: _ }
        | ExportDeclDetail::Thm
        | ExportDeclDetail::Opaque
        | ExportDeclDetail::Quot { quot_kind: _ }
        | ExportDeclDetail::Ind {
            num_params: _,
            num_indices: _,
            all: _,
            ctors: _,
            is_rec: _,
            is_reflexive: _,
            num_nested: _,
        }
        | ExportDeclDetail::Ctor {
            induct: _,
            cidx: _,
            num_params: _,
            num_fields: _,
        } => {
            return Err(CliError::fail(
                "E_SCHEMA_GOLDEN_NESTED_DETAIL_INVALID",
                "FreezeUnit.rec did not decode as ExportDeclDetail::Rec",
            ));
        }
    }
    Ok(encode_hex(h.finalize().as_bytes()))
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct GoldenMantleStoreStateV2 {
    schema: String,
    store_id: String,
    backend: String,
    overlay_composition: bool,
    unsigned_admission: bool,
    max_root_changes: Option<u32>,
}

fn validate_golden_mantle_store_state_v2() -> Result<String, CliError> {
    let golden = r#"{"schema":"mantle-store-state-v2","store_id":"noble-mantle-golden-casita","backend":"casita","overlay_composition":false,"unsigned_admission":false,"max_root_changes":1024}"#;
    reject_duplicate_json_keys(golden)?;
    let parsed: GoldenMantleStoreStateV2 = serde_json::from_str(golden).map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_MANTLE_STATE_INVALID",
            format!("golden mantle-store-state-v2 parse failed: {e}"),
        )
    })?;
    let GoldenMantleStoreStateV2 {
        schema,
        store_id,
        backend,
        overlay_composition,
        unsigned_admission,
        max_root_changes,
    } = parsed;
    if schema != SCHEMA_MANTLE_STORE_STATE_V2
        || store_id.is_empty()
        || backend != "casita"
        || overlay_composition
        || unsigned_admission
        || max_root_changes != Some(1024)
    {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_MANTLE_STATE_INVALID",
            "golden mantle-store-state-v2 invariant mismatch",
        ));
    }
    Ok(encode_hex(blake3::hash(golden.as_bytes()).as_bytes()))
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct GoldenMantleOutputPathInfoV1 {
    schema: String,
    digest20_hex: String,
    content_size: u64,
    content_blake3: String,
    signer_name: String,
}

fn validate_golden_mantle_output_pathinfo_v1() -> Result<String, CliError> {
    let payload = b"noble-mantle-golden-output-bytes";
    let content_b3 = encode_hex(blake3::hash(payload).as_bytes());
    let digest20_hex = content_b3[0..40].to_string();
    let golden = format!(
        r#"{{"schema":"{SCHEMA_MANTLE_OUTPUT_PATHINFO_V1}","digest20_hex":"{digest20_hex}","content_size":{},"content_blake3":"{content_b3}","signer_name":"noble-casita-golden"}}"#,
        payload.len()
    );
    reject_duplicate_json_keys(&golden)?;
    let parsed: GoldenMantleOutputPathInfoV1 = serde_json::from_str(&golden).map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_MANTLE_PATHINFO_INVALID",
            format!("golden noble-mantle-output-pathinfo/v1 parse failed: {e}"),
        )
    })?;
    let GoldenMantleOutputPathInfoV1 {
        schema,
        digest20_hex: parsed_d20,
        content_size,
        content_blake3: parsed_b3,
        signer_name,
    } = parsed;
    let decoded_b3 = decode_hex32_strict(&parsed_b3).map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_MANTLE_PATHINFO_INVALID",
            format!("invalid content_blake3 hex: {e}"),
        )
    })?;
    if schema != SCHEMA_MANTLE_OUTPUT_PATHINFO_V1
        || parsed_d20.len() != 40
        || !parsed_d20
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        || content_size != payload.len() as u64
        || &decoded_b3 != blake3::hash(payload).as_bytes()
        || signer_name.is_empty()
    {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_MANTLE_PATHINFO_INVALID",
            "golden noble-mantle-output-pathinfo/v1 invariant mismatch",
        ));
    }
    Ok(encode_hex(blake3::hash(golden.as_bytes()).as_bytes()))
}

fn validate_golden_noble_recipe_v1() -> Result<String, CliError> {
    let parent_src =
        "fn add_golden(%a: u64, %b: u64) -> u64 {\n  %tmp = i64.add %a, %b\n  ret %tmp\n}\n";
    let renamed = alpha_rename_nssa_ident(parent_src, "%tmp", "%sum").map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_RECIPE_INVALID",
            format!("golden alpha_rename_nssa_ident failed: {e}"),
        )
    })?;
    let parent_canon = compute_alpha_canonical_ssa_blake3(parent_src);
    let renamed_canon = compute_alpha_canonical_ssa_blake3(&renamed);
    if parent_canon != renamed_canon {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_RECIPE_INVALID",
            "golden alpha-rename did not preserve alpha-canonical SSA digest",
        ));
    }
    let toolchain = encode_hex(blake3::hash(b"noble-schema-freeze/recipe-v1/toolchain").as_bytes());
    let contract_id =
        encode_hex(blake3::hash(b"noble-schema-freeze/recipe-v1/contract").as_bytes());
    let abi_id = encode_hex(blake3::hash(b"noble-schema-freeze/recipe-v1/abi").as_bytes());
    let recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: encode_hex(blake3::hash(parent_src.as_bytes()).as_bytes()),
        parent_canonical_ssa_blake3: parent_canon.clone(),
        parent_contract_id: contract_id.clone(),
        parent_abi_id: abi_id.clone(),
        pinned_toolchain_blake3: toolchain.clone(),
        transform: RecipeTransformKind::AstAlphaRefactor,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"from":"%tmp","to":"%sum"}"#.to_string(),
        expected_output_blake3: encode_hex(blake3::hash(renamed.as_bytes()).as_bytes()),
        expected_canonical_ssa_blake3: renamed_canon,
        expected_contract_id: contract_id,
        expected_abi_id: abi_id,
    })
    .map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_RECIPE_INVALID",
            format!("golden noble-recipe/v1 build failed: {e}"),
        )
    })?;

    let canonical = recipe.to_canonical_json();
    let parsed = NobleRecipeV1::from_json_bytes(canonical.as_bytes()).map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_RECIPE_INVALID",
            format!("golden noble-recipe/v1 parse failed: {e}"),
        )
    })?;
    if parsed != recipe {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_RECIPE_INVALID",
            "golden noble-recipe/v1 roundtrip mismatch",
        ));
    }
    parsed
        .verify_replayed_output(renamed.as_bytes(), &toolchain)
        .map_err(|e| {
            CliError::fail(
                "E_SCHEMA_GOLDEN_RECIPE_INVALID",
                format!("golden noble-recipe/v1 replay verification failed: {e}"),
            )
        })?;
    let cutoff = evaluate_semantic_early_cutoff(
        &parsed.parent_layer_identity(),
        &parsed.expected_layer_identity(),
    )
    .map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_RECIPE_INVALID",
            format!("golden noble-recipe/v1 cutoff failed: {e}"),
        )
    })?;
    match cutoff {
        SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
            canonical_ssa_blake3,
        } if canonical_ssa_blake3 == parent_canon => {}
        _ => {
            return Err(CliError::fail(
                "E_SCHEMA_GOLDEN_RECIPE_INVALID",
                "golden noble-recipe/v1 did not yield AstAlphaIdenticalSkipAll",
            ));
        }
    }

    // Negative control: 1-char tampered recipe_blake3 MUST fail closed with E_RECIPE_DIGEST_MISMATCH.
    ensure_golden_tamper_rejected(
        &canonical,
        &parsed.recipe_blake3,
        |b| NobleRecipeV1::from_json_bytes(b).err().map(|e| e.code),
        E_RECIPE_DIGEST_MISMATCH,
        "E_SCHEMA_GOLDEN_RECIPE_INVALID",
        "recipe_blake3",
    )?;
    Ok(parsed.recipe_blake3)
}

fn validate_golden_npkg_recipe_provenance_v1() -> Result<String, CliError> {
    let ssa = encode_hex(blake3::hash(b"noble-schema-freeze/npkg-prov/ssa").as_bytes());
    let contract = encode_hex(blake3::hash(b"noble-schema-freeze/npkg-prov/contract").as_bytes());
    let abi_pkg = encode_hex(blake3::hash(b"noble-schema-freeze/npkg-prov/abi-fat").as_bytes());
    let abi_x86 = encode_hex(blake3::hash(b"noble-schema-freeze/npkg-prov/abi-x86").as_bytes());
    let abi_arm = encode_hex(blake3::hash(b"noble-schema-freeze/npkg-prov/abi-arm").as_bytes());
    let tc = encode_hex(blake3::hash(b"noble-schema-freeze/npkg-prov/toolchain").as_bytes());
    let x86_b3 = encode_hex(blake3::hash(b"\x7fELF-golden-x86-slice").as_bytes());
    let arm_b3 = encode_hex(blake3::hash(b"\x7fELF-golden-arm-slice").as_bytes());
    let nfat_b3 = encode_hex(blake3::hash(b"NFAT-golden-payload").as_bytes());

    let pkg_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: ssa.clone(),
        parent_canonical_ssa_blake3: ssa.clone(),
        parent_contract_id: contract.clone(),
        parent_abi_id: abi_pkg.clone(),
        pinned_toolchain_blake3: tc.clone(),
        transform: RecipeTransformKind::PackFatNpkgV2,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"symbol":"noble_golden"}"#.to_string(),
        expected_output_blake3: nfat_b3,
        expected_canonical_ssa_blake3: ssa.clone(),
        expected_contract_id: contract.clone(),
        expected_abi_id: abi_pkg,
    })
    .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;

    let x86_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: ssa.clone(),
        parent_canonical_ssa_blake3: ssa.clone(),
        parent_contract_id: contract.clone(),
        parent_abi_id: abi_x86.clone(),
        pinned_toolchain_blake3: tc.clone(),
        transform: RecipeTransformKind::LowerX86Regalloc,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"kernel":"x86_64_cap_attenuate"}"#.to_string(),
        expected_output_blake3: x86_b3.clone(),
        expected_canonical_ssa_blake3: ssa.clone(),
        expected_contract_id: contract.clone(),
        expected_abi_id: abi_x86,
    })
    .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;

    let arm_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: ssa.clone(),
        parent_canonical_ssa_blake3: ssa.clone(),
        parent_contract_id: contract.clone(),
        parent_abi_id: abi_arm.clone(),
        pinned_toolchain_blake3: tc,
        transform: RecipeTransformKind::LowerAarch64Lap,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"kernel":"a64_cap_attenuate"}"#.to_string(),
        expected_output_blake3: arm_b3.clone(),
        expected_canonical_ssa_blake3: ssa,
        expected_contract_id: contract,
        expected_abi_id: abi_arm,
    })
    .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;

    let s_x86 = NpkgSliceRecipeEntry::new("x86_64-baseline", x86_b3, 21, x86_recipe)
        .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;
    let s_arm = NpkgSliceRecipeEntry::new("aarch64-neon", arm_b3, 21, arm_recipe)
        .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;

    let prov = NpkgRecipeProvenanceV1::build(pkg_recipe, vec![s_x86, s_arm])
        .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;
    let canonical = prov.to_canonical_json();
    let parsed = NpkgRecipeProvenanceV1::from_json_bytes(canonical.as_bytes())
        .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;
    if parsed != prov {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_NPKG_PROV_INVALID",
            "golden npkg-recipe-provenance/v1 roundtrip mismatch",
        ));
    }

    let wrapped = format!(r#"{{"schema":"npkg-fat-metadata/v1","recipe_provenance":{canonical}}}"#);
    let extracted = NpkgRecipeProvenanceV1::extract_from_npkg_metadata(wrapped.as_bytes())
        .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;
    if extracted.as_ref() != Some(&prov) {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_NPKG_PROV_INVALID",
            "golden npkg-recipe-provenance/v1 metadata extraction mismatch",
        ));
    }

    // Negative control: 1-char tampered provenance_blake3 MUST fail closed.
    ensure_golden_tamper_rejected(
        &canonical,
        &prov.provenance_blake3,
        |b| {
            NpkgRecipeProvenanceV1::from_json_bytes(b)
                .err()
                .map(|e| e.code)
        },
        E_NPKG_RECIPE_DIGEST_MISMATCH,
        "E_SCHEMA_GOLDEN_NPKG_PROV_INVALID",
        "provenance_blake3",
    )?;

    Ok(prov.provenance_blake3)
}

fn validate_golden_npkg_compact_witness_v1() -> Result<String, CliError> {
    let castore_root = format!(
        "{MANTLE_CASTORE_ROOT_PREFIX}{}",
        encode_hex(blake3::hash(b"noble-schema-freeze/compact-witness/castore").as_bytes())
    );
    let chunked = NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
        full_proof_blake3: encode_hex(
            blake3::hash(b"noble-schema-freeze/compact-witness/full-proof").as_bytes(),
        ),
        manifest_castore_root: castore_root,
        chunk_count: 16,
        total_logical_bytes: 2_097_152,
        shared_base_chunks: 14,
    })
    .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_COMPACT_WITNESS_INVALID", e.to_string()))?;

    let opt_slice_b3 =
        encode_hex(blake3::hash(b"noble-schema-freeze/compact-witness/opt-slice").as_bytes());
    let trace = NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
        base_slice_blake3: encode_hex(
            blake3::hash(b"noble-schema-freeze/compact-witness/base-slice").as_bytes(),
        ),
        optimized_slice_blake3: opt_slice_b3.clone(),
        base_receipt_blake3: encode_hex(
            blake3::hash(b"noble-schema-freeze/compact-witness/base-receipt").as_bytes(),
        ),
        rule_hashes: vec![encode_hex(
            blake3::hash(b"noble-rewrite-rule/v1:NobleRewriteTrace.ruleShiftByOneCompact")
                .as_bytes(),
        )],
        rule_offsets: vec![0u32],
        ct_checked_final_program: true,
        step_bound_non_increasing: true,
        byte_len_before: 64,
        byte_len_after: 60,
    })
    .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_COMPACT_WITNESS_INVALID", e.to_string()))?;

    for w in [&chunked, &trace] {
        if w.trust_role() != NpkgCompactWitnessTrustRole::TransportPointerOrTraceOnly {
            return Err(CliError::fail(
                "E_SCHEMA_GOLDEN_COMPACT_WITNESS_INVALID",
                "compact witness trust role invariant violated",
            ));
        }
        let canon = w.to_canonical_json();
        let reparsed = NpkgCompactWitnessV1::from_json_bytes(canon.as_bytes()).map_err(|e| {
            CliError::fail("E_SCHEMA_GOLDEN_COMPACT_WITNESS_INVALID", e.to_string())
        })?;
        if &reparsed != w {
            return Err(CliError::fail(
                "E_SCHEMA_GOLDEN_COMPACT_WITNESS_INVALID",
                "compact witness roundtrip mismatch",
            ));
        }
    }
    trace
        .verify_against_slice_digest(&opt_slice_b3)
        .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_COMPACT_WITNESS_INVALID", e.to_string()))?;

    // Negative control: 1-char tampered witness_blake3 MUST fail closed.
    let trace_json = trace.to_canonical_json();
    ensure_golden_tamper_rejected(
        &trace_json,
        &trace.witness_blake3,
        |b| {
            NpkgCompactWitnessV1::from_json_bytes(b)
                .err()
                .map(|e| e.code)
        },
        E_NPKG_WITNESS_DIGEST_MISMATCH,
        "E_SCHEMA_GOLDEN_COMPACT_WITNESS_INVALID",
        "witness_blake3",
    )?;

    let mut h = blake3::Hasher::new();
    h.update(SCHEMA_NPKG_COMPACT_WITNESS_V1.as_bytes());
    h.update(&[0u8]);
    h.update(chunked.witness_blake3.as_bytes());
    h.update(&[0u8]);
    h.update(trace.witness_blake3.as_bytes());
    Ok(encode_hex(h.finalize().as_bytes()))
}
