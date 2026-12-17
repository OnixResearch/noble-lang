#![forbid(unsafe_code)]
//! Declarative `.nssa` Contract Validator & Micromega Integer-Cut LIA Certificate Engine.
//!
//! Ports `tools/noble-hints/hints-engine.mjs`:
//! - Enforces Red-Line (Fable §4) rejection of embedded `lemma {`, `proof {`, `tactic`, `by {`,
//!   `assert_by`, `calc {` syntax (`E_LEMMA_SYNTAX_FORBIDDEN`).
//! - Implements exact mirror of Lean 4.35 `NobleHintCutSem.checkIntCutCert`
//!   (`farkas`, `farkasFalse`, `divCut`, `parityCut`, `caseSplit`) + certificate synthesizer.

use std::fs;

use serde::{Deserialize, Serialize};
use serde_json::json;

use crate::common::{blake3_hex, ParsedArgs};

pub const E_LEMMA_SYNTAX_FORBIDDEN: &str = "E_LEMMA_SYNTAX_FORBIDDEN";

const FORBIDDEN_LEMMA_MARKERS: &[(&str, &str)] = &[
    ("lemma {", "lemma { ... }"),
    ("lemma{", "lemma { ... }"),
    ("proof {", "proof { ... }"),
    ("proof{", "proof { ... }"),
    ("tactic", "tactic"),
    ("by {", "by { ... }"),
    ("by{", "by { ... }"),
    ("assert_by", "assert_by"),
    ("calc {", "calc { ... }"),
    ("calc{", "calc { ... }"),
];

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LinExpr {
    pub coeffs: Vec<i64>,
    #[serde(rename = "const")]
    pub constant: i64,
}

impl LinExpr {
    pub fn zero(num_vars: usize) -> Self {
        Self {
            coeffs: vec![0; num_vars],
            constant: 0,
        }
    }

    pub fn constant(c: i64, num_vars: usize) -> Self {
        Self {
            coeffs: vec![0; num_vars],
            constant: c,
        }
    }

    pub fn var(idx: usize, num_vars: usize) -> Self {
        let mut coeffs = vec![0; num_vars.max(idx + 1)];
        coeffs[idx] = 1;
        Self {
            coeffs,
            constant: 0,
        }
    }

    pub fn checked_add(&self, other: &Self) -> Option<Self> {
        let n = self.coeffs.len().max(other.coeffs.len());
        let mut coeffs = Vec::with_capacity(n);
        for i in 0..n {
            let a = self.coeffs.get(i).copied().unwrap_or(0);
            let b = other.coeffs.get(i).copied().unwrap_or(0);
            coeffs.push(a.checked_add(b)?);
        }
        Some(Self {
            coeffs,
            constant: self.constant.checked_add(other.constant)?,
        })
    }

    pub fn checked_scale(&self, k: i64) -> Option<Self> {
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for &c in &self.coeffs {
            coeffs.push(c.checked_mul(k)?);
        }
        Some(Self {
            coeffs,
            constant: self.constant.checked_mul(k)?,
        })
    }

    pub fn checked_sub(&self, other: &Self) -> Option<Self> {
        self.checked_add(&other.checked_scale(-1)?)
    }

    pub fn all_zero_coeffs(&self) -> bool {
        self.coeffs.iter().all(|&c| c == 0)
    }

    pub fn all_divisible_coeffs(&self, k: i64) -> bool {
        k > 0 && self.coeffs.iter().all(|&c| c.rem_euclid(k) == 0)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind")]
pub enum IntCutCert {
    #[serde(rename = "farkas")]
    Farkas { weights: Vec<u64> },
    #[serde(rename = "farkasFalse")]
    FarkasFalse { weights: Vec<u64> },
    #[serde(rename = "divCut")]
    DivCut {
        weights: Vec<u64>,
        k: i64,
        next: Box<IntCutCert>,
    },
    #[serde(rename = "parityCut")]
    ParityCut {
        #[serde(rename = "weightsLo")]
        weights_lo: Vec<u64>,
        #[serde(rename = "weightsHi")]
        weights_hi: Vec<u64>,
    },
    #[serde(rename = "caseSplit")]
    CaseSplit {
        expr: LinExpr,
        k: i64,
        #[serde(rename = "leBranch")]
        le_branch: Box<IntCutCert>,
        #[serde(rename = "geBranch")]
        ge_branch: Box<IntCutCert>,
    },
}

fn lin_comb(weights: &[u64], hyps: &[LinExpr]) -> Option<LinExpr> {
    let mut acc = LinExpr::zero(0);
    for (&w, h) in weights.iter().zip(hyps.iter()) {
        if w != 0 {
            let w_i64 = i64::try_from(w).ok()?;
            let scaled = h.checked_scale(w_i64)?;
            acc = acc.checked_add(&scaled)?;
        }
    }
    Some(acc)
}

fn checked_div_cut(comb: &LinExpr, k: i64) -> Option<LinExpr> {
    if k <= 0 {
        return None;
    }
    let mut coeffs = Vec::with_capacity(comb.coeffs.len());
    for &c in &comb.coeffs {
        coeffs.push(c.div_euclid(k));
    }
    let neg_const = comb.constant.checked_neg()?;
    let constant = neg_const.div_euclid(k).checked_neg()?;
    Some(LinExpr { coeffs, constant })
}

pub fn check_pure_farkas(hyps: &[LinExpr], target: &LinExpr, weights: &[u64]) -> bool {
    let Some(comb) = lin_comb(weights, hyps) else {
        return false;
    };
    let Some(diff) = target.checked_sub(&comb) else {
        return false;
    };
    diff.all_zero_coeffs() && diff.constant <= 0
}

pub fn check_int_cut_cert(hyps: &[LinExpr], target: &LinExpr, cert: &IntCutCert) -> bool {
    match cert {
        IntCutCert::Farkas { weights } => check_pure_farkas(hyps, target, weights),
        IntCutCert::FarkasFalse { weights } => {
            let Some(comb) = lin_comb(weights, hyps) else {
                return false;
            };
            comb.all_zero_coeffs() && comb.constant > 0
        }
        IntCutCert::DivCut { weights, k, next } => {
            if *k <= 0 {
                return false;
            }
            let Some(comb) = lin_comb(weights, hyps) else {
                return false;
            };
            if !comb.all_divisible_coeffs(*k) {
                return false;
            }
            let Some(cut) = checked_div_cut(&comb, *k) else {
                return false;
            };
            let mut ext = hyps.to_vec();
            ext.push(cut);
            check_int_cut_cert(&ext, target, next)
        }
        IntCutCert::ParityCut {
            weights_lo,
            weights_hi,
        } => {
            let Some(c1) = lin_comb(weights_lo, hyps) else {
                return false;
            };
            let Some(c2) = lin_comb(weights_hi, hyps) else {
                return false;
            };
            let Some(sum) = c1.checked_add(&c2) else {
                return false;
            };
            sum.all_zero_coeffs()
                && sum.constant == 0
                && c1.all_divisible_coeffs(2)
                && c1.constant.rem_euclid(2) == 1
        }
        IntCutCert::CaseSplit {
            expr,
            k,
            le_branch,
            ge_branch,
        } => {
            let Some(le_hyp) = expr.checked_sub(&LinExpr::constant(*k, expr.coeffs.len())) else {
                return false;
            };
            let Some(k_plus_1) = k.checked_add(1) else {
                return false;
            };
            let Some(ge_hyp) = LinExpr::constant(k_plus_1, expr.coeffs.len()).checked_sub(expr)
            else {
                return false;
            };
            let mut ext_le = hyps.to_vec();
            ext_le.push(le_hyp);
            let mut ext_ge = hyps.to_vec();
            ext_ge.push(ge_hyp);
            check_int_cut_cert(&ext_le, target, le_branch)
                && check_int_cut_cert(&ext_ge, target, ge_branch)
        }
    }
}

fn gcd_i64(a: i64, b: i64) -> i64 {
    let mut x = a.unsigned_abs();
    let mut y = b.unsigned_abs();
    while y != 0 {
        let t = x % y;
        x = y;
        y = t;
    }
    i64::try_from(x).unwrap_or(1)
}

fn find_pure_farkas_weights(hyps: &[LinExpr], target: &LinExpr) -> Option<Vec<u64>> {
    let m = hyps.len();
    let zeros = vec![0u64; m];
    if check_pure_farkas(hyps, target, &zeros) {
        return Some(zeros);
    }
    for i in 0..m {
        for w in 1..=4u64 {
            let mut ws = vec![0u64; m];
            ws[i] = w;
            if check_pure_farkas(hyps, target, &ws) {
                return Some(ws);
            }
        }
    }
    for i in 0..m {
        for j in (i + 1)..m {
            for wi in 1..=3u64 {
                for wj in 1..=3u64 {
                    let mut ws = vec![0u64; m];
                    ws[i] = wi;
                    ws[j] = wj;
                    if check_pure_farkas(hyps, target, &ws) {
                        return Some(ws);
                    }
                }
            }
        }
    }
    None
}

fn find_farkas_false_weights(hyps: &[LinExpr]) -> Option<Vec<u64>> {
    let m = hyps.len();
    let zero = LinExpr::zero(0);
    for i in 0..m {
        let mut ws = vec![0u64; m];
        ws[i] = 1;
        if check_int_cut_cert(hyps, &zero, &IntCutCert::FarkasFalse { weights: ws.clone() }) {
            return Some(ws);
        }
    }
    for i in 0..m {
        for j in (i + 1)..m {
            for wi in 1..=3u64 {
                for wj in 1..=3u64 {
                    let mut ws = vec![0u64; m];
                    ws[i] = wi;
                    ws[j] = wj;
                    if check_int_cut_cert(
                        hyps,
                        &zero,
                        &IntCutCert::FarkasFalse { weights: ws.clone() },
                    ) {
                        return Some(ws);
                    }
                }
            }
        }
    }
    None
}

pub fn synthesize_int_cut_cert(
    hyps: &[LinExpr],
    target: &LinExpr,
    max_depth: usize,
) -> Option<IntCutCert> {
    if let Some(weights) = find_pure_farkas_weights(hyps, target) {
        return Some(IntCutCert::Farkas { weights });
    }
    if let Some(weights) = find_farkas_false_weights(hyps) {
        return Some(IntCutCert::FarkasFalse { weights });
    }
    if max_depth == 0 {
        return None;
    }
    let m = hyps.len();
    for i in 0..m {
        for j in (i + 1)..m {
            let mut w_lo = vec![0u64; m];
            let mut w_hi = vec![0u64; m];
            w_lo[i] = 1;
            w_hi[j] = 1;
            let cert = IntCutCert::ParityCut {
                weights_lo: w_lo,
                weights_hi: w_hi,
            };
            if check_int_cut_cert(hyps, target, &cert) {
                return Some(cert);
            }
        }
    }
    for (i, h) in hyps.iter().enumerate() {
        let g = h.coeffs.iter().copied().fold(0i64, gcd_i64);
        if g > 1 {
            let Some(cut) = checked_div_cut(h, g) else {
                continue;
            };
            let mut ext = hyps.to_vec();
            ext.push(cut);
            if let Some(next) = synthesize_int_cut_cert(&ext, target, max_depth - 1) {
                let mut ws = vec![0u64; m];
                ws[i] = 1;
                return Some(IntCutCert::DivCut {
                    weights: ws,
                    k: g,
                    next: Box::new(next),
                });
            }
        }
    }
    None
}

fn contains_word_token(clean: &str, needle: &str) -> bool {
    if needle.contains('{') {
        return clean.contains(needle);
    }
    let bytes = clean.as_bytes();
    let nbytes = needle.as_bytes();
    let mut start = 0usize;
    while let Some(pos) = clean[start..].find(needle) {
        let abs = start + pos;
        let left_ok = abs == 0 || !(bytes[abs - 1].is_ascii_alphanumeric() || bytes[abs - 1] == b'_');
        let right_idx = abs + nbytes.len();
        let right_ok = right_idx == bytes.len()
            || !(bytes[right_idx].is_ascii_alphanumeric() || bytes[right_idx] == b'_');
        if left_ok && right_ok {
            return true;
        }
        start = abs + 1;
    }
    false
}

/// Validate declarative `.nssa` contract source strictly against Fable §4 Red-Line.
pub fn check_declarative_nssa_no_lemmas(source: &str) -> Result<String, String> {
    let clean: String = source
        .lines()
        .map(|l| l.split("//").next().unwrap_or(""))
        .collect::<Vec<_>>()
        .join("\n");
    for &(marker, label) in FORBIDDEN_LEMMA_MARKERS {
        if contains_word_token(&clean, marker) {
            return Err(format!(
                "{E_LEMMA_SYNTAX_FORBIDDEN}: forbidden proof-term/tactic construct '{label}' found in Noble source"
            ));
        }
    }
    Ok(blake3_hex(clean.as_bytes()))
}

#[derive(Deserialize)]
struct CutCheckInput {
    hyps: Vec<LinExpr>,
    target: LinExpr,
    cert: Option<IntCutCert>,
}

pub fn run_hints_cli(args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err(
            "Usage: noble-workflow-tools hints <check-source --in FILE | check-cut --in FILE.json | synthesize-cut --in FILE.json>"
                .to_string(),
        );
    }
    let parsed = ParsedArgs::parse(&args[1..])?;
    let in_path = parsed
        .get("in")
        .or_else(|| parsed.positionals.first().map(String::as_str))
        .ok_or_else(|| "hints requires --in <file>".to_string())?;
    let raw = fs::read_to_string(in_path).map_err(|e| format!("Failed reading {in_path}: {e}"))?;
    match args[0].as_str() {
        "check-source" => {
            let digest = check_declarative_nssa_no_lemmas(&raw)?;
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({
                    "ok": true,
                    "clean_blake3": digest,
                }))
                .map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        "check-cut" => {
            let input: CutCheckInput =
                serde_json::from_str(&raw).map_err(|e| format!("Invalid cut JSON: {e}"))?;
            let cert = input
                .cert
                .ok_or_else(|| "check-cut input JSON requires 'cert' field".to_string())?;
            let valid = check_int_cut_cert(&input.hyps, &input.target, &cert);
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({ "ok": valid }))
                    .map_err(|e| format!("JSON error: {e}"))?
            );
            if !valid {
                return Err("E_CERT_INVALID: Micromega integer-cut certificate rejected".to_string());
            }
            Ok(())
        }
        "synthesize-cut" => {
            let input: CutCheckInput =
                serde_json::from_str(&raw).map_err(|e| format!("Invalid cut JSON: {e}"))?;
            let cert = synthesize_int_cut_cert(&input.hyps, &input.target, 2);
            let found = cert.is_some();
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({
                    "ok": found,
                    "cert": cert,
                }))
                .map_err(|e| format!("JSON error: {e}"))?
            );
            if !found {
                return Err("E_SYNTH_FAILED: no Micromega cut certificate found".to_string());
            }
            Ok(())
        }
        other => Err(format!(
            "Unknown hints subcommand '{other}' (expected check-source, check-cut, or synthesize-cut)"
        )),
    }
}
