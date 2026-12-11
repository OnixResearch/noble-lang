#![forbid(unsafe_code)]
//! Merkle-Sealed Base-Export Prefix Checkpoint for Option B (`delta_export.rs`).
//!
//! Authenticates a deterministic `leanexport` NDJSON base-closure prefix via streaming BLAKE3
//! against a triple-kernel-verified base export (`nanoda_bin` 8 MiB + `con-ron --verified` +
//! `leanchecker-paranoid --fresh --from-export`), forks the immutable base `OptionBExportDag`
//! without copying `expr.slab`/`expr.aux`, and parses/audits ONLY the delta slice with exact
//! bit-for-bit parity against full `verify_option_b_export_file`.
//!
//! NEVER bypasses triple-kernel replay for candidate release receipts.

use std::io::{self, Read};

use super::custody::{
    PinnedToolchain, ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL,
};
use super::option_b_sandbox::{
    audit_parsed_dag_with_authority, encode_hex32, preverify_base_dag,
    replay_sealed_export_triple_kernel_raw, ConRonJobs, FrozenBaseExportDag, OptionBExportDag,
    OptionBExprAst, OptionBPinnedBaseClosure, OptionBReplayVerdict, OptionBStatementAuthority,
    OptionBTargetBinding, PreverifiedBaseAudit, SealedExportFile, VerifiedOptionBExport,
};

pub const E_OPTB_DELTA_PREFIX_MISMATCH: &str = "E_OPTB_DELTA_PREFIX_MISMATCH";
pub const E_OPTB_DELTA_CLOSURE_MISMATCH: &str = "E_OPTB_DELTA_CLOSURE_MISMATCH";
pub const E_OPTB_DELTA_CHECKPOINT_UNVERIFIED: &str = "E_OPTB_DELTA_CHECKPOINT_UNVERIFIED";

struct HashingReader<R> { inner: R, hasher: blake3::Hasher, bytes_read: u64 }

impl<R> HashingReader<R> {
    fn new(inner: R) -> Self { Self { inner, hasher: blake3::Hasher::new(), bytes_read: 0 } }
    fn finish(self) -> ([u8; 32], u64) { (*self.hasher.finalize().as_bytes(), self.bytes_read) }
}

impl<R: Read> Read for HashingReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(buf)?;
        if n > 0 { self.hasher.update(&buf[..n]); self.bytes_read = self.bytes_read.saturating_add(n as u64); }
        Ok(n)
    }
}

/// Private-constructor, zero-`Deserialize` Merkle-sealed checkpoint of a triple-kernel-verified
/// Option B base-closure NDJSON export prefix.
pub struct VerifiedBaseExportCheckpoint {
    prefix_byte_len: u64,
    prefix_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
    base_decl_count: usize,
    base_top_level_decl_count: usize,
    frozen_dag: FrozenBaseExportDag,
    preverified: PreverifiedBaseAudit,
}

/// Private-constructor, zero-`Deserialize` delta audit witness + structured telemetry returned by
/// [`VerifiedBaseExportCheckpoint::verify_candidate_export_file_with_authority`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaExportAudit {
    verified: VerifiedOptionBExport,
    base_decl_count: usize,
    delta_decl_count: usize,
    base_top_level_decl_count: usize,
    delta_top_level_decl_count: usize,
    prefix_byte_len: u64,
    delta_byte_len: u64,
    prefix_blake3: [u8; 32],
    delta_blake3: [u8; 32],
    prefix_auth_us: u64,
    delta_audit_us: u64,
}

impl DeltaExportAudit {
    pub fn verified(&self) -> &VerifiedOptionBExport { &self.verified }
    pub fn into_verified(self) -> VerifiedOptionBExport { self.verified }
    pub const fn base_decl_count(&self) -> usize { self.base_decl_count }
    pub const fn delta_decl_count(&self) -> usize { self.delta_decl_count }
    pub const fn base_top_level_decl_count(&self) -> usize { self.base_top_level_decl_count }
    pub const fn delta_top_level_decl_count(&self) -> usize { self.delta_top_level_decl_count }
    pub const fn prefix_byte_len(&self) -> u64 { self.prefix_byte_len }
    pub const fn delta_byte_len(&self) -> u64 { self.delta_byte_len }
    pub const fn prefix_blake3(&self) -> [u8; 32] { self.prefix_blake3 }
    pub const fn delta_blake3(&self) -> [u8; 32] { self.delta_blake3 }
    pub const fn prefix_auth_us(&self) -> u64 { self.prefix_auth_us }
    pub const fn delta_audit_us(&self) -> u64 { self.delta_audit_us }
}

fn stream_hash_exact_prefix<R: Read>(reader: &mut R, prefix_len: u64) -> Result<[u8; 32], ReleaseDenial> {
    let mut hasher = blake3::Hasher::new();
    let mut remaining = prefix_len;
    let mut buf = [0u8; 64 * 1024];
    while remaining > 0 {
        let want = (buf.len() as u64).min(remaining) as usize;
        let n = reader.read(&mut buf[..want]).map_err(|e| ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, format!("failed reading candidate export prefix: {e}")))?;
        if n == 0 {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, format!("candidate export ended prematurely ({remaining} prefix bytes short)")));
        }
        hasher.update(&buf[..n]);
        remaining = remaining.saturating_sub(n as u64);
    }
    Ok(*hasher.finalize().as_bytes())
}

impl VerifiedBaseExportCheckpoint {
    pub const fn prefix_byte_len(&self) -> u64 { self.prefix_byte_len }
    pub const fn prefix_blake3(&self) -> [u8; 32] { self.prefix_blake3 }
    pub const fn base_closure_blake3(&self) -> [u8; 32] { self.base_closure_blake3 }
    pub const fn base_decl_count(&self) -> usize { self.base_decl_count }
    pub const fn base_top_level_decl_count(&self) -> usize { self.base_top_level_decl_count }
    pub const fn base_line_count(&self) -> usize { self.frozen_dag.line_count }

    /// Mint a checkpoint from a base `SealedExportFile` that has ALREADY passed full triple-kernel
    /// replay (`OptionBReplayVerdict`).
    pub fn from_triple_kernel_verified_base(
        base_sealed: &SealedExportFile, base_verdict: &OptionBReplayVerdict, pinned_base: &OptionBPinnedBaseClosure,
    ) -> Result<Self, ReleaseDenial> {
        let (dag, line_count) = OptionBExportDag::parse_sealed_with_lines(base_sealed)?;
        let (base_decl_count, base_top_level_decl_count) = (dag.decl_count(), dag.top_level_decl_count);
        if base_verdict.export_blake3() != base_sealed.export_blake3()
            || base_verdict.trust_model() != RELEASE_TRUST_MODEL
            || !base_verdict.leanchecker_paranoid_passed()
            || base_verdict.nanoda_stack_size_bytes() != RELEASE_NANODA_STACK_BYTES
            || base_verdict.nanoda_declarations_checked() != base_decl_count
            || base_verdict.con_ron_declarations_checked() != base_top_level_decl_count
        {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_CHECKPOINT_UNVERIFIED, "VerifiedBaseExportCheckpoint requires a matching triple-kernel OptionBReplayVerdict"));
        }
        Self::seal_from_parsed(base_sealed, dag, line_count, pinned_base)
    }

    /// Parse a base-closure `SealedExportFile`, pre-audit it against `pinned_base`, verify it live
    /// through ALL THREE pinned independent kernels, and seal a [`VerifiedBaseExportCheckpoint`].
    pub fn build_and_verify_base(
        base_sealed: &SealedExportFile, pinned_base: &OptionBPinnedBaseClosure,
        toolchain: &PinnedToolchain, timeout_ms: u64, con_ron_jobs: ConRonJobs,
    ) -> Result<Self, ReleaseDenial> {
        let (dag, line_count) = OptionBExportDag::parse_sealed_with_lines(base_sealed)?;
        let preverified = preverify_base_dag(&dag, pinned_base)?;
        let (base_decl_count, base_top_level_decl_count) = (dag.decl_count(), dag.top_level_decl_count);
        let (nan_checked, cr_checked) = replay_sealed_export_triple_kernel_raw(
            base_sealed, pinned_base.closure_id(), base_decl_count, base_top_level_decl_count, toolchain, timeout_ms, con_ron_jobs,
        )?;
        if nan_checked != base_decl_count || cr_checked != base_top_level_decl_count {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_CHECKPOINT_UNVERIFIED, "base export triple-kernel declaration count mismatch"));
        }
        let frozen_dag = dag.into_frozen_base(line_count)?;
        Ok(Self {
            prefix_byte_len: base_sealed.byte_len(), prefix_blake3: base_sealed.export_blake3(),
            base_closure_blake3: preverified.closure_blake3, base_decl_count, base_top_level_decl_count, frozen_dag, preverified,
        })
    }

    fn seal_from_parsed(base_sealed: &SealedExportFile, dag: OptionBExportDag, line_count: usize, pinned_base: &OptionBPinnedBaseClosure) -> Result<Self, ReleaseDenial> {
        let preverified = preverify_base_dag(&dag, pinned_base)?;
        let (base_decl_count, base_top_level_decl_count) = (dag.decl_count(), dag.top_level_decl_count);
        let frozen_dag = dag.into_frozen_base(line_count)?;
        Ok(Self {
            prefix_byte_len: base_sealed.byte_len(), prefix_blake3: base_sealed.export_blake3(),
            base_closure_blake3: preverified.closure_blake3, base_decl_count, base_top_level_decl_count, frozen_dag, preverified,
        })
    }

    /// Authenticate the candidate export's base prefix in streaming BLAKE3, parse ONLY the delta
    /// slice onto a zero-copy fork of the base DAG, and run the complete consumer AST/C1/H1 audit
    /// using an explicitly injected monotonic microsecond clock (FCIS: zero ambient clock reads).
    pub fn verify_candidate_export_file_with_clock(
        &self, candidate_sealed: &SealedExportFile, binding: &OptionBTargetBinding,
        expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure,
        authority: OptionBStatementAuthority, now_us: &dyn Fn() -> u64,
    ) -> Result<DeltaExportAudit, ReleaseDenial> {
        let actual_closure = pinned_base.closure_blake3();
        if actual_closure != self.base_closure_blake3 {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_CLOSURE_MISMATCH, format!("checkpoint base closure `{}` disagrees with requested `{}`", encode_hex32(&self.base_closure_blake3), encode_hex32(&actual_closure))));
        }
        let total_len = candidate_sealed.byte_len();
        if total_len < self.prefix_byte_len {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, format!("candidate export ({total_len} B) is shorter than checkpoint base prefix ({} B)", self.prefix_byte_len)));
        }
        let t_prefix = now_us();
        let mut file = candidate_sealed.open_verified()?;
        let actual_prefix = stream_hash_exact_prefix(&mut file, self.prefix_byte_len)?;
        if actual_prefix != self.prefix_blake3 {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, format!("candidate export base prefix BLAKE3 `{}` disagrees with checkpoint `{}`", encode_hex32(&actual_prefix), encode_hex32(&self.prefix_blake3))));
        }
        let prefix_auth_us = now_us().saturating_sub(t_prefix);

        let t_delta = now_us();
        let mut dag = OptionBExportDag::fork_from_frozen(&self.frozen_dag);
        let mut hashing_reader = HashingReader::new(file);
        let (_, _) = dag.parse_ndjson_lines_into(&mut hashing_reader, self.frozen_dag.line_count)?;
        let (delta_blake3, delta_byte_len) = hashing_reader.finish();
        let expected_delta_len = total_len.saturating_sub(self.prefix_byte_len);
        if delta_byte_len != expected_delta_len {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, format!("candidate delta byte count {delta_byte_len} != expected {expected_delta_len}")));
        }
        let verified = audit_parsed_dag_with_authority(&dag, candidate_sealed, binding, expected_prop, pinned_base, authority, Some(&self.preverified))?;
        let delta_audit_us = now_us().saturating_sub(t_delta);
        let delta_decl_count = verified.dag_decl_count().saturating_sub(self.base_decl_count);
        let delta_top_level_decl_count = verified.dag_top_level_decl_count().saturating_sub(self.base_top_level_decl_count);
        Ok(DeltaExportAudit {
            verified, base_decl_count: self.base_decl_count, delta_decl_count,
            base_top_level_decl_count: self.base_top_level_decl_count, delta_top_level_decl_count,
            prefix_byte_len: self.prefix_byte_len, delta_byte_len, prefix_blake3: self.prefix_blake3,
            delta_blake3, prefix_auth_us, delta_audit_us,
        })
    }

    pub fn verify_candidate_export_file_with_authority(
        &self, candidate_sealed: &SealedExportFile, binding: &OptionBTargetBinding,
        expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure, authority: OptionBStatementAuthority,
    ) -> Result<DeltaExportAudit, ReleaseDenial> {
        self.verify_candidate_export_file_with_clock(candidate_sealed, binding, expected_prop, pinned_base, authority, &|| 0)
    }

    pub fn verify_candidate_export_file(
        &self, candidate_sealed: &SealedExportFile, binding: &OptionBTargetBinding,
        expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure,
    ) -> Result<DeltaExportAudit, ReleaseDenial> {
        self.verify_candidate_export_file_with_authority(candidate_sealed, binding, expected_prop, pinned_base, OptionBStatementAuthority::LegacyCallerSupplied)
    }

    pub fn verify_candidate_export_bytes(
        &self, raw_ndjson: &[u8], binding: &OptionBTargetBinding,
        expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure,
    ) -> Result<DeltaExportAudit, ReleaseDenial> {
        let sealed = SealedExportFile::from_reader(io::Cursor::new(raw_ndjson), raw_ndjson.len().max(1))?;
        self.verify_candidate_export_file(&sealed, binding, expected_prop, pinned_base)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    use super::super::option_b_sandbox::{
        compute_pinned_base_decl_digest, verify_option_b_export_file, OptionBExpectedDef,
        OptionBExpectedDefValue, OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT,
        OPTB_BINDING_DEF_CANDIDATE_SSA, OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
    };
    use std::collections::BTreeMap;

    fn synthetic_base_and_delta() -> (Vec<u8>, Vec<u8>, OptionBTargetBinding, OptionBExprAst) {
        let spec_id = *blake3::hash(b"delta-unit-spec").as_bytes();
        let contract_id = *blake3::hash(b"delta-unit-contract").as_bytes();
        let abi_id = *blake3::hash(b"delta-unit-abi").as_bytes();
        let candidate_ssa_blake3 = *blake3::hash(b"delta-unit-ssa").as_bytes();
        let artifact_bytes: [u8; 1] = [0x90];
        let artifact_blake3 = *blake3::hash(&artifact_bytes).as_bytes();

        let base = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseUnit\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"List\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"nil\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":2,\"str\":\"cons\"}}\n",
            "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"UInt8\"}}\n",
            "{\"in\":6,\"str\":{\"pre\":5,\"str\":\"ofNat\"}}\n",
            "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"String\"}}\n",
            "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"True\"}}\n",
            "{\"in\":9,\"str\":{\"pre\":8,\"str\":\"intro\"}}\n",
            "{\"il\":1,\"succ\":0}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"sort\":1}\n",
            "{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n",
            "{\"ie\":3,\"const\":{\"name\":5,\"us\":[]}}\n",
            "{\"ie\":4,\"app\":{\"fn\":2,\"arg\":3}}\n",
            "{\"ie\":5,\"const\":{\"name\":7,\"us\":[]}}\n",
            "{\"ie\":6,\"const\":{\"name\":8,\"us\":[]}}\n",
            "{\"ie\":7,\"const\":{\"name\":9,\"us\":[]}}\n",
            "{\"ie\":8,\"const\":{\"name\":3,\"us\":[]}}\n",
            "{\"ie\":9,\"app\":{\"fn\":8,\"arg\":3}}\n",
            "{\"ie\":10,\"const\":{\"name\":4,\"us\":[]}}\n",
            "{\"ie\":11,\"app\":{\"fn\":10,\"arg\":3}}\n",
            "{\"ie\":12,\"const\":{\"name\":6,\"us\":[]}}\n",
            "{\"ie\":13,\"natVal\":\"144\"}\n",
            "{\"ie\":14,\"app\":{\"fn\":12,\"arg\":13}}\n",
            "{\"ie\":15,\"app\":{\"fn\":11,\"arg\":14}}\n",
            "{\"ie\":16,\"app\":{\"fn\":15,\"arg\":9}}\n",
            "{\"def\":{\"name\":1,\"type\":0,\"value\":0,\"levelParams\":[],\"safety\":\"safe\"}}\n",
            "{\"inductive\":{\"types\":[{\"name\":2,\"type\":1,\"levelParams\":[]}],\"ctors\":[{\"name\":3,\"type\":2,\"levelParams\":[]},{\"name\":4,\"type\":2,\"levelParams\":[]}],\"recs\":[]}}\n",
            "{\"inductive\":{\"types\":[{\"name\":5,\"type\":1,\"levelParams\":[]}],\"ctors\":[],\"recs\":[]}}\n",
            "{\"def\":{\"name\":6,\"type\":3,\"value\":3,\"levelParams\":[],\"safety\":\"safe\"}}\n",
            "{\"inductive\":{\"types\":[{\"name\":8,\"type\":0,\"levelParams\":[]}],\"ctors\":[{\"name\":9,\"type\":6,\"levelParams\":[]}],\"recs\":[]}}\n",
        );

        let delta = format!(
            concat!(
                "{{\"in\":20,\"str\":{{\"pre\":0,\"str\":\"{spec_def}\"}}}}\n",
                "{{\"in\":21,\"str\":{{\"pre\":0,\"str\":\"{contract_def}\"}}}}\n",
                "{{\"in\":22,\"str\":{{\"pre\":0,\"str\":\"{abi_def}\"}}}}\n",
                "{{\"in\":23,\"str\":{{\"pre\":0,\"str\":\"{ssa_def}\"}}}}\n",
                "{{\"in\":24,\"str\":{{\"pre\":0,\"str\":\"{art_def}\"}}}}\n",
                "{{\"in\":25,\"str\":{{\"pre\":0,\"str\":\"candCode\"}}}}\n",
                "{{\"in\":26,\"str\":{{\"pre\":0,\"str\":\"candThm\"}}}}\n",
                "{{\"ie\":20,\"strVal\":\"{spec_hex}\"}}\n",
                "{{\"ie\":21,\"strVal\":\"{contract_hex}\"}}\n",
                "{{\"ie\":22,\"strVal\":\"{abi_hex}\"}}\n",
                "{{\"ie\":23,\"strVal\":\"{ssa_hex}\"}}\n",
                "{{\"ie\":24,\"strVal\":\"{art_hex}\"}}\n",
                "{{\"def\":{{\"name\":20,\"type\":5,\"value\":20,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
                "{{\"def\":{{\"name\":21,\"type\":5,\"value\":21,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
                "{{\"def\":{{\"name\":22,\"type\":5,\"value\":22,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
                "{{\"def\":{{\"name\":23,\"type\":5,\"value\":23,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
                "{{\"def\":{{\"name\":24,\"type\":5,\"value\":24,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
                "{{\"def\":{{\"name\":25,\"type\":4,\"value\":16,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
                "{{\"thm\":{{\"name\":26,\"type\":6,\"value\":7,\"levelParams\":[]}}}}\n",
            ),
            spec_def = OPTB_BINDING_DEF_SPEC_ID,
            contract_def = OPTB_BINDING_DEF_CONTRACT_ID,
            abi_def = OPTB_BINDING_DEF_ABI_ID,
            ssa_def = OPTB_BINDING_DEF_CANDIDATE_SSA,
            art_def = OPTB_BINDING_DEF_ARTIFACT,
            spec_hex = encode_hex32(&spec_id),
            contract_hex = encode_hex32(&contract_id),
            abi_hex = encode_hex32(&abi_id),
            ssa_hex = encode_hex32(&candidate_ssa_blake3),
            art_hex = encode_hex32(&artifact_blake3),
        );

        let binding = OptionBTargetBinding {
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3,
            artifact_blake3,
            theorem_name: "candThm".to_string(),
            expected_defs: vec![OptionBExpectedDef {
                name: "candCode".to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: false,
                    expected_blake3: artifact_blake3,
                    expected_len: artifact_bytes.len(),
                },
            }],
        };
        (base.as_bytes().to_vec(), delta.into_bytes(), binding, OptionBExprAst::Const("True".to_string()))
    }

    #[test]
    fn delta_checkpoint_parity_and_tamper_negative_controls() {
        let (base_bytes, delta_bytes, binding, expected_prop) = synthetic_base_and_delta();
        let base_sealed = SealedExportFile::from_reader(Cursor::new(&base_bytes), base_bytes.len().max(1))
            .expect("seal base export");
        let (base_dag, base_lines) = OptionBExportDag::parse_sealed_with_lines(&base_sealed).expect("parse base");
        let mut allowed = BTreeMap::new();
        for name in ["List", "UInt8", "UInt8.ofNat", "True"] {
            allowed.insert(
                name.to_string(),
                compute_pinned_base_decl_digest(&base_bytes, name).expect("base decl digest"),
            );
        }
        let pinned = OptionBPinnedBaseClosure::for_test_custom(
            BTreeMap::new(),
            allowed,
            vec!["ProtectedBase".to_string()],
        );
        let checkpoint = VerifiedBaseExportCheckpoint::seal_from_parsed(&base_sealed, base_dag, base_lines, &pinned)
            .expect("seal checkpoint");
        assert_eq!(checkpoint.base_decl_count(), 8);
        assert_eq!(checkpoint.prefix_byte_len(), base_bytes.len() as u64);

        let mut cand_bytes = base_bytes.clone();
        cand_bytes.extend_from_slice(&delta_bytes);
        let cand_sealed = SealedExportFile::from_reader(Cursor::new(&cand_bytes), cand_bytes.len().max(1))
            .expect("seal candidate");

        // 1. Exact bit-for-bit parity with full audit on valid export!
        let full = verify_option_b_export_file(&cand_sealed, &binding, &expected_prop, &pinned)
            .expect("full audit passes");
        let delta = checkpoint
            .verify_candidate_export_file(&cand_sealed, &binding, &expected_prop, &pinned)
            .expect("delta audit passes");
        assert_eq!(delta.verified(), &full);
        assert_eq!(delta.base_decl_count(), 8);
        assert_eq!(delta.delta_decl_count(), 7);
        assert_eq!(delta.prefix_blake3(), base_sealed.export_blake3());
        assert_eq!(delta.delta_blake3(), *blake3::hash(&delta_bytes).as_bytes());
        assert_eq!(delta.delta_byte_len(), delta_bytes.len() as u64);

        // 2. 1-bit flip in base prefix MUST fail closed with E_OPTB_DELTA_PREFIX_MISMATCH!
        let mut tampered_prefix = cand_bytes.clone();
        tampered_prefix[12] ^= 0x01;
        let tp_sealed = SealedExportFile::from_reader(Cursor::new(&tampered_prefix), tampered_prefix.len())
            .expect("seal tampered prefix");
        let err = checkpoint
            .verify_candidate_export_file(&tp_sealed, &binding, &expected_prop, &pinned)
            .expect_err("tampered prefix MUST fail closed");
        assert_eq!(err.code, E_OPTB_DELTA_PREFIX_MISMATCH);

        // 3. Truncated prefix MUST fail closed with E_OPTB_DELTA_PREFIX_MISMATCH!
        let trunc = &cand_bytes[..base_bytes.len() - 1];
        let trunc_sealed = SealedExportFile::from_reader(Cursor::new(trunc), trunc.len()).expect("seal trunc");
        let err = checkpoint
            .verify_candidate_export_file(&trunc_sealed, &binding, &expected_prop, &pinned)
            .expect_err("truncated prefix MUST fail closed");
        assert_eq!(err.code, E_OPTB_DELTA_PREFIX_MISMATCH);

        // 4. Forbidden axiom injected in delta slice MUST fail closed identically to full audit!
        let mut evil_delta = cand_bytes.clone();
        evil_delta.extend_from_slice(
            b"{\"in\":99,\"str\":{\"pre\":0,\"str\":\"evilAx\"}}\n{\"axiom\":{\"name\":99,\"type\":0,\"levelParams\":[]}}\n",
        );
        let evil_sealed = SealedExportFile::from_reader(Cursor::new(&evil_delta), evil_delta.len()).expect("seal evil");
        let full_err = verify_option_b_export_file(&evil_sealed, &binding, &expected_prop, &pinned)
            .expect_err("full audit rejects evil axiom");
        let delta_err = checkpoint
            .verify_candidate_export_file(&evil_sealed, &binding, &expected_prop, &pinned)
            .expect_err("delta audit rejects evil axiom");
        assert_eq!(delta_err.code, "E_OPTB_FORBIDDEN_AXIOM");
        assert_eq!(delta_err.code, full_err.code);

        // 5. Mismatched OptionBPinnedBaseClosure MUST fail closed with E_OPTB_DELTA_CLOSURE_MISMATCH!
        let other_base = OptionBPinnedBaseClosure::compiled_in_store_world();
        let err = checkpoint
            .verify_candidate_export_file(&cand_sealed, &binding, &expected_prop, &other_base)
            .expect_err("mismatched base closure MUST fail closed");
        assert_eq!(err.code, E_OPTB_DELTA_CLOSURE_MISMATCH);
    }
}
