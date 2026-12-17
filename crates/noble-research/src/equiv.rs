use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use noble_ssa::ir::{blake3_domain, EggExpr, GraphProfile, NGraph, NodeOp};

/// Explicit input representation relation required by `NGRAPH-ERR-01`.
/// Omitting this field MUST be refused fail-closed.
#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum InputRelation {
    /// Real inputs equal the exact dyadic values of supplied binary32 inputs (initial error = 0).
    ExactDyadic,
    /// Real inputs differ from supplied binary32 inputs by at most `max_input_abs_error`.
    BoundedInputError { max_input_abs_error: f64 },
}

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
pub struct F32InputBound {
    pub slot: usize,
    pub min_val: f64,
    pub max_val: f64,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct F32ErrorCertificate {
    pub schema: String,
    pub graph_name: String,
    pub source_blake3: String,
    pub input_relation: InputRelation,
    pub input_bounds: Vec<F32InputBound>,
    pub max_output_magnitude: f64,
    pub max_output_magnitude_f64_hex: String,
    pub max_abs_rounding_error: f64,
    pub max_abs_rounding_error_f64_hex: String,
    pub certificate_blake3: String,
}

fn canonical_f64(v: f64) -> f64 {
    if v == 0.0 {
        0.0
    } else {
        v
    }
}

fn canonical_f64_bits(v: f64) -> u64 {
    canonical_f64(v).to_bits()
}

/// Validates and canonicalizes input bounds (sorted by `slot`, `-0.0` normalized to `+0.0`,
/// rejecting non-finite, inverted, or duplicate slot bounds).
pub fn canonicalize_f32_input_bounds(
    bounds: &[F32InputBound],
) -> Result<Vec<F32InputBound>, String> {
    let mut by_slot: BTreeMap<usize, F32InputBound> = BTreeMap::new();
    for b in bounds {
        if !b.min_val.is_finite() || !b.max_val.is_finite() || b.min_val > b.max_val {
            return Err(format!(
                "NGRAPH-ERR-01 refusal: invalid bound on input {}",
                b.slot
            ));
        }
        let canon = F32InputBound {
            slot: b.slot,
            min_val: canonical_f64(b.min_val),
            max_val: canonical_f64(b.max_val),
        };
        if by_slot.insert(b.slot, canon).is_some() {
            return Err(format!(
                "NGRAPH-ERR-01 refusal: duplicate bound for input {}",
                b.slot
            ));
        }
    }
    Ok(by_slot.into_values().collect())
}

fn encode_input_relation_canonical(rel: &InputRelation) -> Result<String, String> {
    match *rel {
        InputRelation::ExactDyadic => Ok("exact-dyadic".to_string()),
        InputRelation::BoundedInputError {
            max_input_abs_error,
        } => {
            if !(max_input_abs_error >= 0.0 && max_input_abs_error.is_finite()) {
                return Err("NGRAPH-ERR-01 refusal: invalid max_input_abs_error".to_string());
            }
            Ok(format!(
                "bounded-input-error:{:016x}",
                canonical_f64_bits(max_input_abs_error)
            ))
        }
    }
}

fn encode_bounds_canonical(bounds: &[F32InputBound]) -> String {
    bounds
        .iter()
        .map(|b| {
            format!(
                "{}:{:016x}:{:016x}",
                b.slot,
                canonical_f64_bits(b.min_val),
                canonical_f64_bits(b.max_val)
            )
        })
        .collect::<Vec<_>>()
        .join(",")
}

/// Computes a canonical domain digest over `(input_relation, input_bounds)` using exact IEEE-754
/// bit patterns (after normalizing `-0.0` to `+0.0`).
pub fn f32_domain_blake3(
    input_relation: &InputRelation,
    input_bounds: &[F32InputBound],
) -> Result<String, String> {
    let rel_enc = encode_input_relation_canonical(input_relation)?;
    let canon_bounds = canonicalize_f32_input_bounds(input_bounds)?;
    let payload = format!(
        "f32-domain/v1|{}|{}",
        rel_enc,
        encode_bounds_canonical(&canon_bounds)
    );
    Ok(blake3_domain("noble-f32-domain/v1", payload.as_bytes()))
}

pub fn compute_f32_certificate_blake3(
    graph_name: &str,
    source_blake3: &str,
    input_relation: &InputRelation,
    canonical_bounds: &[F32InputBound],
    max_output_magnitude_f64_hex: &str,
    max_abs_rounding_error_f64_hex: &str,
) -> Result<String, String> {
    let rel_enc = encode_input_relation_canonical(input_relation)?;
    let bounds_enc = encode_bounds_canonical(canonical_bounds);
    let payload = format!(
        "ngraph-err-01|{}|{}|{}|{}|{}|{}",
        graph_name,
        source_blake3,
        rel_enc,
        bounds_enc,
        max_output_magnitude_f64_hex,
        max_abs_rounding_error_f64_hex
    );
    Ok(blake3_domain("noble-ngraph-err01/v1", payload.as_bytes()))
}

fn verify_f64_matches_hex_bits(label: &str, val: f64, hex: &str) -> Result<(), String> {
    if !val.is_finite() {
        return Err(format!("E_NONFINITE_CERT: non-finite {label}"));
    }
    if hex.len() != 16 {
        return Err(format!("malformed {label}_f64_hex `{hex}`"));
    }
    let exact_bits = u64::from_str_radix(hex, 16)
        .map_err(|_| format!("invalid hex in {label}_f64_hex `{hex}`"))?;
    let exact_val = f64::from_bits(exact_bits);
    if !exact_val.is_finite() {
        return Err(format!("E_NONFINITE_CERT: non-finite {label}_f64_hex"));
    }
    let val_bits = canonical_f64_bits(val);
    let canon_exact_bits = canonical_f64_bits(exact_val);
    // The hex field is part of the certificate digest; the JSON f64 must be bit-identical
    // (after canonicalizing -0.0) so consumers cannot observe a value different from the hash.
    if (val.is_sign_negative() != exact_val.is_sign_negative() && val != 0.0)
        || val_bits != canon_exact_bits
    {
        return Err(format!(
            "{label} tampered: json={val:e} ({val_bits:016x}) vs hex={exact_val:e} ({hex})"
        ));
    }
    Ok(())
}

impl F32ErrorCertificate {
    /// Verifies that this certificate has finite bounds, canonical `input_bounds`, and a matching
    /// `certificate_blake3` covering `input_relation` and `input_bounds`.
    pub fn verify_integrity(&self) -> Result<(), String> {
        if self.schema != "noble-ngraph-err01-cert/v1" {
            return Err(format!("unsupported f32 cert schema `{}`", self.schema));
        }
        verify_f64_matches_hex_bits(
            "max_output_magnitude",
            self.max_output_magnitude,
            &self.max_output_magnitude_f64_hex,
        )?;
        if self.max_output_magnitude < 0.0 {
            return Err("E_NEGATIVE_CERT_BOUND: max_output_magnitude must be non-negative".to_string());
        }
        verify_f64_matches_hex_bits(
            "max_abs_rounding_error",
            self.max_abs_rounding_error,
            &self.max_abs_rounding_error_f64_hex,
        )?;
        if self.max_abs_rounding_error < 0.0 {
            return Err("E_NEGATIVE_CERT_BOUND: max_abs_rounding_error must be non-negative".to_string());
        }
        let canon_bounds = canonicalize_f32_input_bounds(&self.input_bounds)?;
        if canon_bounds != self.input_bounds {
            return Err("non-canonical input_bounds in f32 error certificate".to_string());
        }
        let expected = compute_f32_certificate_blake3(
            &self.graph_name,
            &self.source_blake3,
            &self.input_relation,
            &canon_bounds,
            &self.max_output_magnitude_f64_hex,
            &self.max_abs_rounding_error_f64_hex,
        )?;
        if expected != self.certificate_blake3 {
            return Err(format!(
                "f32 certificate_blake3 mismatch: expected {expected}, got {}",
                self.certificate_blake3
            ));
        }
        Ok(())
    }
}

/// Checks `NGRAPH-ERR-01` numerical error-bound admissibility for a finite acyclic `ngraph-f32/0`
/// graph over `input`, `const`, `add`, `sub`, `mul` ONLY:
/// - Refuses missing `input_relation` (never silently omits initial representation error).
/// - Refuses `f32.div`, `f32.relu` (piecewise), and `f32.fold` (affine fold) as unsupported.
/// - Refuses non-finite / overflow intervals.
pub fn certify_f32_error_bound(
    graph: &NGraph,
    input_relation: Option<InputRelation>,
    input_bounds: &[F32InputBound],
) -> Result<F32ErrorCertificate, String> {
    if graph.profile != GraphProfile::NgraphF32 {
        return Err("NGRAPH-ERR-01 requires ngraph-f32/0 profile".to_string());
    }
    let rel = input_relation.ok_or_else(|| {
        "NGRAPH-ERR-01 refusal: input_relation omitted (initial representation error MUST be stated explicitly)"
            .to_string()
    })?;
    let init_err = match rel {
        InputRelation::ExactDyadic => 0.0f64,
        InputRelation::BoundedInputError {
            max_input_abs_error,
        } => {
            if !(max_input_abs_error >= 0.0 && max_input_abs_error.is_finite()) {
                return Err("NGRAPH-ERR-01 refusal: invalid max_input_abs_error".to_string());
            }
            max_input_abs_error
        }
    };
    let canonical_bounds = canonicalize_f32_input_bounds(input_bounds)?;

    // Binary32 unit roundoff u = 2^-24 (~5.960464477539063e-8), subnormal half-ulp eta = 2^-150
    const U_F32: f64 = 5.960464477539063e-8;
    const ETA_F32: f64 = 7.006492321624085e-46;
    const MAX_FINITE_F32: f64 = 3.4028234e38;

    let mut mag: Vec<f64> = Vec::with_capacity(graph.nodes.len());
    let mut err: Vec<f64> = Vec::with_capacity(graph.nodes.len());

    for (id, op) in graph.nodes.iter().enumerate() {
        let (m, e) = match *op {
            NodeOp::Input { slot } => {
                let b = canonical_bounds
                    .iter()
                    .find(|x| x.slot == slot)
                    .ok_or_else(|| {
                        format!("NGRAPH-ERR-01 refusal: missing finite bound for input {slot}")
                    })?;
                let bound_mag = b.min_val.abs().max(b.max_val.abs());
                (bound_mag, init_err)
            }
            NodeOp::ConstF32 { value } => {
                if !value.is_finite() {
                    return Err(format!("NGRAPH-ERR-01 refusal: non-finite const at %{id}"));
                }
                (f64::from(value).abs(), 0.0)
            }
            NodeOp::F32Add { a, b } | NodeOp::F32Sub { a, b } => {
                let exact_mag = mag[a] + mag[b];
                let prop_err = err[a] + err[b];
                let round_err = U_F32 * (exact_mag + prop_err) + ETA_F32;
                (exact_mag + prop_err + round_err, prop_err + round_err)
            }
            NodeOp::F32Mul { a, b } => {
                let exact_mag = mag[a] * mag[b];
                let prop_err = mag[a] * err[b] + mag[b] * err[a] + err[a] * err[b];
                let round_err = U_F32 * (exact_mag + prop_err) + ETA_F32;
                (exact_mag + prop_err + round_err, prop_err + round_err)
            }
            NodeOp::F32Div { .. } => {
                return Err(format!(
                    "NGRAPH-ERR-01 refusal: unsupported op f32.div at %{id}"
                ))
            }
            NodeOp::F32Relu { .. } => {
                return Err(format!(
                    "NGRAPH-ERR-01 refusal: unsupported piecewise op f32.relu at %{id}"
                ))
            }
            NodeOp::AffineFold { .. } => {
                return Err(format!(
                    "NGRAPH-ERR-01 refusal: unsupported ordered affine fold at %{id}"
                ))
            }
            _ => return Err(format!("NGRAPH-ERR-01 refusal: non-f32 op at %{id}")),
        };
        if !m.is_finite() || !e.is_finite() || m > MAX_FINITE_F32 {
            return Err(format!(
                "NGRAPH-ERR-01 refusal: potential f32 overflow at %{id} (mag={m})"
            ));
        }
        mag.push(m);
        err.push(e);
    }

    let mut max_out_mag = 0.0f64;
    let mut max_out_err = 0.0f64;
    for &out_id in &graph.outputs {
        if !mag[out_id].is_finite() || !err[out_id].is_finite() {
            return Err(format!(
                "E_NONFINITE_CERT: NGRAPH-ERR-01 non-finite output bound at %{out_id}"
            ));
        }
        if mag[out_id] > max_out_mag {
            max_out_mag = mag[out_id];
        }
        if err[out_id] > max_out_err {
            max_out_err = err[out_id];
        }
    }
    if !max_out_mag.is_finite() || !max_out_err.is_finite() {
        return Err("E_NONFINITE_CERT: NGRAPH-ERR-01 non-finite final certificate".to_string());
    }

    let max_out_mag_hex = format!("{:016x}", canonical_f64_bits(max_out_mag));
    let max_out_err_hex = format!("{:016x}", canonical_f64_bits(max_out_err));
    let certificate_blake3 = compute_f32_certificate_blake3(
        &graph.name,
        &graph.source_blake3,
        &rel,
        &canonical_bounds,
        &max_out_mag_hex,
        &max_out_err_hex,
    )?;
    Ok(F32ErrorCertificate {
        schema: "noble-ngraph-err01-cert/v1".to_string(),
        graph_name: graph.name.clone(),
        source_blake3: graph.source_blake3.clone(),
        input_relation: rel,
        input_bounds: canonical_bounds,
        max_output_magnitude: max_out_mag,
        max_output_magnitude_f64_hex: max_out_mag_hex,
        max_abs_rounding_error: max_out_err,
        max_abs_rounding_error_f64_hex: max_out_err_hex,
        certificate_blake3,
    })
}

/// Generates 128 deterministic `compiler-lab`-style 64-bit boundary test vectors
/// covering integer limits, powers of two, Wave S2 batch/layer bounds, and pseudo-random mixes.
pub fn generate_compiler_lab_128_vectors(num_inputs: usize, seed: u64) -> Vec<Vec<i64>> {
    let corners: [i64; 16] = [
        0,
        1,
        -1,
        2,
        -2,
        25,
        26,
        256,
        2047,
        2048,
        65536,
        i32::MAX as i64,
        i32::MIN as i64,
        i64::MAX,
        i64::MIN,
        0x1234_5678_9abc_def0_u64 as i64,
    ];
    let mut state = seed ^ 0x9e37_79b9_7f4a_7c15;
    let mut next_u64 = || {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };

    let mut rows = Vec::with_capacity(128);
    for idx in 0..128usize {
        let mut row = Vec::with_capacity(num_inputs);
        for slot in 0..num_inputs {
            let v = if idx < 32 {
                corners[(idx + slot * 3) % corners.len()]
            } else {
                next_u64() as i64
            };
            row.push(v);
        }
        rows.push(row);
    }
    rows
}

/// Computes exact `compiler-lab`-style step-folded 64-bit FNV-1a checksum over all 128 vectors.
pub fn compute_reference_checksum_i64(graph: &NGraph, vectors: &[Vec<i64>]) -> Result<u64, String> {
    let mut checksum: u64 = 0xcbf29ce484222325;
    for row in vectors {
        let outs = graph.eval_i64(row)?;
        for v in outs {
            checksum ^= v as u64;
            checksum = checksum.wrapping_mul(0x100000001b3);
        }
    }
    Ok(checksum)
}

/// Builds a Tier 0 `noble-egglog-worker` `egg-p1` request to formally prove
/// `ngraph_expr == lowered_backend_expr` in `egglog 3.0.0` + pinned Lean 4.35!
pub fn build_tier0_egg_p1_request(
    num_inputs: usize,
    lhs: EggExpr,
    rhs: EggExpr,
) -> serde_json::Value {
    let vars: Vec<String> = (0..num_inputs).map(|i| format!("in_{i}")).collect();
    serde_json::json!({
        "mode": "egg-p1",
        "target": "mc1",
        "vars": vars,
        "goal": {
            "kind": "eq",
            "lhs": lhs,
            "rhs": rhs,
        },
        "hypotheses": [],
    })
}

/// `compiler-lab`-compatible differential replay bundle envelope (`noble-compiler-lab-case/v1`).
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CompilerLabCaseBundle {
    pub schema: String,
    pub graph_name: String,
    pub source_blake3: String,
    pub seed: u64,
    pub vector_count: usize,
    pub num_inputs: usize,
    pub reference_checksum_u64: u64,
    /// Lossless decimal string encoding for 64-bit checksums in IEEE-754 JSON consumers.
    pub reference_checksum_str: String,
    pub vectors: Vec<Vec<i64>>,
    /// Lossless decimal string encoding for 64-bit boundary vectors.
    pub vectors_str: Vec<Vec<String>>,
    pub artifact_digests: serde_json::Value,
    pub bundle_blake3: String,
}

/// Deterministic 128-vector `ngraph-f32/0` hardware differential & `NGRAPH-ERR-01` validation bundle.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct F32HardwareCaseBundle {
    pub schema: String,
    pub graph_name: String,
    pub source_blake3: String,
    pub seed: u64,
    pub vector_count: usize,
    pub num_inputs: usize,
    /// Exact IEEE-754 binary32 input bit patterns (zero decimal-formatting drift across C/GPU/MLX).
    pub vectors_u32_bits: Vec<Vec<u32>>,
    /// Exact IEEE-754 binary32 reference output bit patterns.
    pub ref_f32_bits: Vec<u32>,
    /// Exact double-precision oracle values over the exact dyadic binary32 inputs.
    pub exact_f64_outputs: Vec<f64>,
    /// FNV-1a 64-bit checksum over canonical `ref_f32_bits` (with `-0.0` canonicalized to `+0.0`).
    pub ref_bits_checksum_str: String,
    pub ref_max_abs_err_vs_f64: f64,
}

pub fn generate_f32_128_vectors(
    num_inputs: usize,
    bounds: &[F32InputBound],
    seed: u64,
) -> Vec<Vec<f32>> {
    let mut state = seed ^ 0x243f_6a88_85a3_08d3;
    let mut next_unit = || -> f64 {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        let u = (z ^ (z >> 31)) >> 11;
        (u as f64) / ((1u64 << 53) as f64)
    };

    let mut rows = Vec::with_capacity(128);
    for idx in 0..128usize {
        let mut row = Vec::with_capacity(num_inputs);
        for slot in 0..num_inputs {
            let (lo, hi) = bounds
                .iter()
                .find(|b| b.slot == slot)
                .map(|b| (b.min_val, b.max_val))
                .unwrap_or((-4.0, 4.0));
            let val_f64 = match idx {
                0 => lo,
                1 => hi,
                2 => 0.0_f64.clamp(lo, hi),
                3 => 0.5 * (lo + hi),
                4 => lo + 0.25 * (hi - lo),
                5 => lo + 0.75 * (hi - lo),
                _ => lo + next_unit() * (hi - lo),
            };
            // Cast to f32 once so the binary32 value is an exact dyadic input.
            let mut v = val_f64 as f32;
            if f64::from(v) < lo {
                v = lo as f32;
            }
            if f64::from(v) > hi {
                v = hi as f32;
            }
            row.push(v);
        }
        rows.push(row);
    }
    rows
}

fn canonical_f32_bits(v: f32) -> u32 {
    if v == 0.0 {
        0
    } else {
        v.to_bits()
    }
}

pub fn build_f32_hardware_case(
    graph: &NGraph,
    bounds: &[F32InputBound],
    seed: u64,
) -> Result<F32HardwareCaseBundle, String> {
    if graph.profile != GraphProfile::NgraphF32 {
        return Err("build_f32_hardware_case requires ngraph-f32/0".to_string());
    }
    if graph.outputs.len() != 1 {
        return Err("build_f32_hardware_case requires single scalar output".to_string());
    }
    let vectors = generate_f32_128_vectors(graph.num_inputs, bounds, seed);
    let mut vectors_u32_bits = Vec::with_capacity(vectors.len());
    let mut ref_f32_bits = Vec::with_capacity(vectors.len());
    let mut exact_f64_outputs = Vec::with_capacity(vectors.len());
    let mut checksum: u64 = 0xcbf29ce484222325;
    let mut max_err: f64 = 0.0;

    for row in &vectors {
        vectors_u32_bits.push(row.iter().map(|v| v.to_bits()).collect());
        let out_f32 = graph.eval_f32(row)?[0];
        let out_f64 = graph.eval_f64_exact(row)?[0];
        let err = (f64::from(out_f32) - out_f64).abs();
        if !out_f32.is_finite() || !out_f64.is_finite() || !err.is_finite() {
            return Err(format!(
                "E_NONFINITE_OUTPUT: non-finite f32/f64 output in hardware case (got={out_f32}, ref={out_f64}, err={err})"
            ));
        }
        let bits = canonical_f32_bits(out_f32);
        ref_f32_bits.push(bits);
        exact_f64_outputs.push(out_f64);
        checksum ^= u64::from(bits);
        checksum = checksum.wrapping_mul(0x100000001b3);
        if err > max_err {
            max_err = err;
        }
    }
    if !max_err.is_finite() {
        return Err("E_NONFINITE_OUTPUT: non-finite max_err in hardware case".to_string());
    }

    Ok(F32HardwareCaseBundle {
        schema: "noble-f32-hw-case/v1".to_string(),
        graph_name: graph.name.clone(),
        source_blake3: graph.source_blake3.clone(),
        seed,
        vector_count: vectors.len(),
        num_inputs: graph.num_inputs,
        vectors_u32_bits,
        ref_f32_bits,
        exact_f64_outputs,
        ref_bits_checksum_str: checksum.to_string(),
        ref_max_abs_err_vs_f64: max_err,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_ssa::ir::parse_ngraph;

    #[test]
    fn f32_cert_carries_input_bounds_and_hashes_domain() {
        let g = parse_ngraph(
            "ngraph-ir/0 ngraph-f32/0\nsubject authored-name sq\nslot input f32\n%0 = input 0\n%1 = f32.mul %0 %0\nout %1\n",
        )
        .unwrap();
        let b1 = vec![F32InputBound {
            slot: 0,
            min_val: -1.0,
            max_val: 1.0,
        }];
        let b2 = vec![F32InputBound {
            slot: 0,
            min_val: -2.0,
            max_val: 2.0,
        }];
        let b_overflow = vec![F32InputBound {
            slot: 0,
            min_val: -1e30,
            max_val: 1e30,
        }];

        let c1 = certify_f32_error_bound(&g, Some(InputRelation::ExactDyadic), &b1).unwrap();
        let c2 = certify_f32_error_bound(&g, Some(InputRelation::ExactDyadic), &b2).unwrap();
        let c1_rel = certify_f32_error_bound(
            &g,
            Some(InputRelation::BoundedInputError {
                max_input_abs_error: 1e-6,
            }),
            &b1,
        )
        .unwrap();

        assert_eq!(c1.input_bounds, b1);
        assert_eq!(c2.input_bounds, b2);
        assert_ne!(c1.certificate_blake3, c2.certificate_blake3);
        assert_ne!(c1.certificate_blake3, c1_rel.certificate_blake3);
        c1.verify_integrity().unwrap();
        c2.verify_integrity().unwrap();

        let mut tampered = c1.clone();
        tampered.input_bounds[0].max_val = 2.0;
        assert!(tampered.verify_integrity().is_err());

        assert!(
            certify_f32_error_bound(&g, Some(InputRelation::ExactDyadic), &b_overflow).is_err()
        );
    }

    #[test]
    fn build_f32_hardware_case_rejects_nan_and_inf() {
        let g_div = parse_ngraph(
            "ngraph-ir/0 ngraph-f32/0\nsubject authored-name zero_div\nslot input f32\n%0 = input 0\n%1 = f32.div %0 %0\nout %1\n",
        )
        .unwrap();
        let bounds = vec![F32InputBound {
            slot: 0,
            min_val: -1.0,
            max_val: 1.0,
        }];
        let err = build_f32_hardware_case(&g_div, &bounds, 1).unwrap_err();
        assert!(err.contains("E_NONFINITE_OUTPUT"), "got: {err}");
    }
}
