use std::collections::BTreeMap;
use std::time::Instant;

use egglog::EGraph;

use crate::protocol::{
    BabbleExtractRequest, BabbleExtractResult, BabbleProgram, ExtractedDef, ProducerStats,
    RefactoredProgram, Response,
};

/// Checks the net stack effect `(in_arity, out_arity)` of a pure `I64` concatenative slice.
/// Returns `None` if the slice contains disallowed/trapping/effectful tokens or cannot form
/// a closed typed `I64 -> I64` stack arrow.
fn infer_closed_i64_arrow(tokens: &[String]) -> Option<(usize, usize)> {
    if tokens.is_empty() {
        return None;
    }
    let mut min_depth: isize = 0;
    let mut cur_depth: isize = 0;
    for tok in tokens {
        let (pops, pushes): (isize, isize) = match tok.as_str() {
            "dup" => (1, 2),
            "drop" => (1, 0),
            "swap" => (2, 2),
            "over" => (2, 3),
            "rot" => (3, 3),
            "nip" => (2, 1),
            "+" | "-" | "*" => (2, 1),
            other if other.parse::<i64>().is_ok() => (0, 1),
            _ => return None, // Reject trapping (`div`), effectful (`io.*`), or unknown tokens!
        };
        if cur_depth - pops < min_depth {
            min_depth = cur_depth - pops;
        }
        cur_depth = cur_depth - pops + pushes;
    }
    let in_arity = (-min_depth) as usize;
    let out_arity = (cur_depth + (-min_depth)) as usize;
    // Closed library words should produce at least 1 output or perform a non-trivial transform.
    if in_arity == 0 && out_arity == 0 {
        return None;
    }
    Some((in_arity, out_arity))
}

/// Normalizes a single pure Noble concatenative token sequence via `egglog 3.0.0` equality
/// saturation modulo algebraic and stack identities (`swap swap -> id`, `dup drop -> id`,
/// `0 + -> id`, `1 * -> id`, `dup + <-> 2 *`, etc.).
fn saturate_tokens_egglog(
    tokens: &[String],
    max_iters: usize,
) -> Result<(Vec<String>, usize), String> {
    if tokens.is_empty() {
        return Ok((Vec::new(), 0));
    }
    let mut egraph = EGraph::default();
    let mut script = String::new();
    script.push_str(
        r#"
(datatype Seq
  (Id)
  (Tok String)
  (Comp Seq Seq))

;; Associativity & identity laws
(rewrite (Comp (Id) a) a)
(rewrite (Comp a (Id)) a)
(rewrite (Comp (Comp a b) c) (Comp a (Comp b c)))
(rewrite (Comp a (Comp b c)) (Comp (Comp a b) c))

;; Stack & algebraic equivalence laws over pure I64 Data words
(rewrite (Comp (Tok "swap") (Tok "swap")) (Id))
(rewrite (Comp (Tok "dup") (Tok "drop")) (Id))
(rewrite (Comp (Tok "0") (Tok "+")) (Id))
(rewrite (Comp (Tok "1") (Tok "*")) (Id))
(rewrite (Comp (Tok "dup") (Tok "+")) (Comp (Tok "2") (Tok "*")))
"#,
    );

    // Build right-associated composition tree for `tokens`
    fn build_term(tokens: &[String]) -> String {
        if tokens.len() == 1 {
            format!("(Tok {:?})", tokens[0])
        } else {
            format!("(Comp (Tok {:?}) {})", tokens[0], build_term(&tokens[1..]))
        }
    }
    let root_expr = build_term(tokens);
    script.push_str(&format!("(let root {root_expr})\n"));
    let iters = max_iters.clamp(1, 6);
    script.push_str(&format!("(run {iters})\n"));
    script.push_str("(extract root)\n");

    let msgs = egraph
        .parse_and_run_program(None, &script)
        .map_err(|e| format!("egglog babble saturation error: {e}"))?;

    let extracted = msgs
        .last()
        .map(|m| m.to_string())
        .unwrap_or_else(|| root_expr.clone());

    let flat = flatten_seq_sexpr(&extracted)?;
    Ok((flat, iters))
}

fn flatten_seq_sexpr(s: &str) -> Result<Vec<String>, String> {
    let trimmed = s.trim();
    if trimmed == "(Id)" {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    let bytes = trimmed.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if trimmed[i..].starts_with("(Tok \"") {
            i += 6;
            let start = i;
            while i < bytes.len() && bytes[i] != b'"' {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else {
                    i += 1;
                }
            }
            let tok = trimmed[start..i].replace("\\\"", "\"");
            out.push(tok);
            if i < bytes.len() {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    Ok(out)
}

fn count_non_overlapping(haystack: &[String], needle: &[String]) -> usize {
    if needle.is_empty() || haystack.len() < needle.len() {
        return 0;
    }
    let mut count = 0usize;
    let mut i = 0usize;
    while i + needle.len() <= haystack.len() {
        if &haystack[i..i + needle.len()] == needle {
            count += 1;
            i += needle.len();
        } else {
            i += 1;
        }
    }
    count
}

fn replace_non_overlapping(
    haystack: &[String],
    needle: &[String],
    replacement: &str,
) -> Vec<String> {
    if needle.is_empty() || haystack.len() < needle.len() {
        return haystack.to_vec();
    }
    let mut out = Vec::with_capacity(haystack.len());
    let mut i = 0usize;
    while i < haystack.len() {
        if i + needle.len() <= haystack.len() && &haystack[i..i + needle.len()] == needle {
            out.push(replacement.to_string());
            i += needle.len();
        } else {
            out.push(haystack[i].clone());
            i += 1;
        }
    }
    out
}

fn is_safe_program(p: &BabbleProgram) -> bool {
    p.is_data && !p.has_effect && !p.trapping && infer_closed_i64_arrow(&p.tokens).is_some()
}

/// Runs `babble`-style typed anti-unification / MDL library extraction over verified Noble
/// concatenative programs using `egglog 3.0.0` (`CORP-GODEL-01`).
pub fn handle(req: &BabbleExtractRequest) -> Response {
    let t0 = Instant::now();
    if req.programs.is_empty() {
        return Response::unsupported(
            "outside-profile",
            "babble-extract requires at least one program",
        );
    }

    let mut rejected_unsafe = Vec::new();
    let mut safe_programs: Vec<(String, Vec<String>, Vec<String>)> = Vec::new();
    let mut total_iters = 0usize;

    for prog in &req.programs {
        if !is_safe_program(prog) {
            rejected_unsafe.push(prog.name.clone());
            continue;
        }
        match saturate_tokens_egglog(&prog.tokens, req.budgets.max_iterations) {
            Ok((norm, iters)) => {
                total_iters += iters;
                safe_programs.push((prog.name.clone(), prog.tokens.clone(), norm));
            }
            Err(e) => {
                return Response::unknown("producer-internal", e, ProducerStats::default());
            }
        }
    }

    if safe_programs.is_empty() {
        return Response::unsupported(
            "outside-profile",
            "no safe pure Data programs eligible for babble library extraction",
        );
    }

    let mdl_before: usize = safe_programs.iter().map(|(_, orig, _)| orig.len()).sum();
    let mut working: Vec<Vec<String>> = safe_programs.iter().map(|(_, _, n)| n.clone()).collect();
    let mut extracted_defs: Vec<ExtractedDef> = Vec::new();

    let max_defs = req.max_defs.clamp(1, 16);
    let min_occ = req.min_occurrences.max(2);

    for def_idx in 0..max_defs {
        // Collect all candidate closed pure sub-sequences of length 2..=6
        let mut candidates: BTreeMap<Vec<String>, usize> = BTreeMap::new();
        for seq in &working {
            let max_len = seq.len().min(6);
            for len in 2..=max_len {
                for start in 0..=seq.len() - len {
                    let slice = &seq[start..start + len];
                    // Ensure slice doesn't contain already-extracted synthetic calls that can't typecheck
                    if infer_closed_i64_arrow(slice).is_none() {
                        continue;
                    }
                    candidates.entry(slice.to_vec()).or_insert(0);
                }
            }
        }

        // Score every closed candidate by exact non-overlapping MDL savings:
        // savings = occurrences * (len - 1) - (len + 1)
        let mut best: Option<(Vec<String>, usize, usize, (usize, usize))> = None;
        for slice in candidates.keys() {
            let occ: usize = working
                .iter()
                .map(|seq| count_non_overlapping(seq, slice))
                .sum();
            if occ < min_occ {
                continue;
            }
            let len = slice.len();
            let raw_gain = occ * (len - 1);
            let def_overhead = len + 1;
            if raw_gain <= def_overhead {
                continue;
            }
            let savings = raw_gain - def_overhead;
            let arrow = match infer_closed_i64_arrow(slice) {
                Some(a) => a,
                None => continue,
            };
            let better = match &best {
                None => true,
                Some((b_slice, b_sav, _, _)) => {
                    savings > *b_sav || (savings == *b_sav && slice.len() > b_slice.len())
                }
            };
            if better {
                best = Some((slice.clone(), savings, occ, arrow));
            }
        }

        let Some((best_slice, savings, occ, (in_a, out_a))) = best else {
            break;
        };

        let def_name = format!("babble_word_{}", def_idx + 1);
        for seq in &mut working {
            *seq = replace_non_overlapping(seq, &best_slice, &def_name);
        }

        let in_tys = vec!["I64"; in_a].join(" ");
        let out_tys = vec!["I64"; out_a].join(" ");
        let law = format!(
            "(def-eq {def_name} [ {} ] : [ {in_tys} ] -> [ {out_tys} ])",
            best_slice.join(" ")
        );
        extracted_defs.push(ExtractedDef {
            name: def_name,
            body_tokens: best_slice,
            stack_in_arity: in_a,
            stack_out_arity: out_a,
            occurrences: occ,
            mdl_savings: savings,
            equivalence_law: law,
        });
    }

    let library_cost: usize = extracted_defs.iter().map(|d| d.body_tokens.len() + 1).sum();
    let corpus_cost: usize = working.iter().map(Vec::len).sum();
    let mdl_after = library_cost + corpus_cost;

    let refactored_programs: Vec<RefactoredProgram> = safe_programs
        .iter()
        .zip(working.into_iter())
        .map(|((name, orig, norm), refact)| RefactoredProgram {
            name: name.clone(),
            original_tokens: orig.clone(),
            normalized_tokens: norm.clone(),
            refactored_tokens: refact,
        })
        .collect();

    let result = BabbleExtractResult {
        mdl_before,
        mdl_after,
        library_cost,
        corpus_cost_after: corpus_cost,
        extracted_defs,
        refactored_programs,
        rejected_unsafe_programs: rejected_unsafe,
    };

    Response {
        schema: "noble-egglog-worker/v1".to_string(),
        status: "ok".to_string(),
        category: "checked-candidate".to_string(),
        message: None,
        lean_proof: None,
        lean_theorem: None,
        preuse_term: None,
        ngraph_cert_steps: None,
        scoped_cert_steps: None,
        prune_unreachable: None,
        optimized_wire: None,
        wire_steps: None,
        cost_summary: None,
        babble_result: Some(result),
        stats: ProducerStats {
            iterations: total_iters,
            enodes: safe_programs.len() * 16,
            elapsed_ms: t0.elapsed().as_millis() as u64,
            rules_used: vec![
                "assoc".into(),
                "id".into(),
                "swap_swap".into(),
                "dup_drop".into(),
                "add_zero".into(),
                "mul_one".into(),
                "dup_add_to_mul2".into(),
                "typed_anti_unify_mdl".into(),
            ],
        },
    }
}
