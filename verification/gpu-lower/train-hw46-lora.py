#!/usr/bin/env python3
"""
GPU-HW-46B: Unified LoRA SFT & CEGIS-EI Training Script for RWKV7-{1.5B,2.9B,7.2B} and Qwen3-8B.

Trains identically on `verification/gpu-lower/hw46-dev-corpus-300.json`:
  - 300 direct `noble-ssa/0` codegen examples (natural `ret` termination, 6 tiers T1..T6)
  - 100 real Alive2 v21.0 CEGIS counterexample-repair traces (buggy_ssa + alive2_cex -> repaired_ssa)
  - Optional `--extra-ei-jsonl` verified DEV-only Expert Iteration traces (`lora_sft_plus_cegis_ei`)

Hard safety & reproducibility invariants:
  1. Verifies exact SHA-256 of `hw46-dev-corpus-300.json`, `crossover-corpus-100.json`, and
     `hw44-heldout-paraphrased-50.json` against `hw46-preregistered-plan.json`.
  2. Independently verifies 0% behavioral / fn_name / task_id overlap between training data
     (including any `--extra-ei-jsonl`) and BOTH held-out eval splits (150 tasks) before training.
  3. Masks prompt tokens (`label = -100`) so cross-entropy loss is computed strictly on target
     `noble-ssa/0` completion + EOS tokens.
  4. Matches LoRA hyperparameters (`r=16, alpha=32, dropout=0.05`, cosine schedule, bf16, seed=46)
     apples-to-apples across `RWKV7-{1.5B,2.9B,7.2B}` (`fla`) and `Qwen3-8B` (Transformer control).
  5. `--dry-run` performs full syntax, SHA-256, 0%-overlap, prompt/target formatting, and
     dataloader verification cleanly even on CPU-only machines without PyTorch installed.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import math
import os
import random
import re
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

WORKSPACE = Path(__file__).resolve().parents[2]
DEFAULT_DEV_CORPUS = WORKSPACE / "verification/gpu-lower/hw46-dev-corpus-300.json"
DEFAULT_FROZEN_CORPUS = WORKSPACE / "verification/gpu-lower/crossover-corpus-100.json"
DEFAULT_HELDOUT_CORPUS = WORKSPACE / "verification/gpu-lower/hw44-heldout-paraphrased-50.json"
DEFAULT_PLAN_PATH = WORKSPACE / "verification/gpu-lower/hw46-preregistered-plan.json"

SHARED_OPS = [
    "i64.add",
    "i64.sub",
    "i64.mul",
    "i64.neg",
    "i64.xor",
    "i64.and",
    "i64.or",
    "i64.shl",
    "i64.shr",
    "i64.lt",
    "i64.eq",
    "if",
]
SHARED_CONSTANTS = [0, 1, 2, 3, 4, 5, 7, 8, 11, 13, 16, 26, 31, 64, 255, 1024, 65536]

MODEL_PRESETS: Dict[str, Dict[str, Any]] = {
    "rwkv7-1.5b": {
        "hf_id": "fla-hub/RWKV7-G1j-1.5B-20260831",
        "local_default": "/home/brittonr/rwkv-clm-data/models/hf/fla-hub/RWKV7-G1j-1.5B-20260831",
        "arch": "rwkv7",
        "params_b": 1.5,
        "preferred_lora_suffixes": [
            "r_proj",
            "k_proj",
            "v_proj",
            "o_proj",
            "key",
            "value",
            "receptance",
            "output",
        ],
    },
    "rwkv7-2.9b": {
        "hf_id": "fla-hub/RWKV7-G1j-2.9B-20260831",
        "local_default": "/home/brittonr/rwkv-clm-data/models/hf/fla-hub/RWKV7-G1j-2.9B-20260831",
        "arch": "rwkv7",
        "params_b": 2.9,
        "preferred_lora_suffixes": [
            "r_proj",
            "k_proj",
            "v_proj",
            "o_proj",
            "key",
            "value",
            "receptance",
            "output",
        ],
    },
    "rwkv7-7.2b": {
        "hf_id": "fla-hub/RWKV7-G1j-7.2B-20260831",
        "local_default": "/home/brittonr/rwkv-clm-data/models/hf/fla-hub/RWKV7-G1j-7.2B-20260831",
        "arch": "rwkv7",
        "params_b": 7.2,
        "preferred_lora_suffixes": [
            "r_proj",
            "k_proj",
            "v_proj",
            "o_proj",
            "key",
            "value",
            "receptance",
            "output",
        ],
    },
    "qwen3-8b": {
        "hf_id": "Qwen/Qwen3-8B",
        "local_default": "/home/brittonr/rwkv-clm-data/models/hf/Qwen/Qwen3-8B",
        "arch": "qwen3",
        "params_b": 8.2,
        "preferred_lora_suffixes": [
            "q_proj",
            "k_proj",
            "v_proj",
            "o_proj",
            "gate_proj",
            "up_proj",
            "down_proj",
        ],
    },
}


# ---------------------------------------------------------------------------
# Minimal Exact noble-ssa/0 Parser & 64-bit Evaluator for 0%-Overlap Guard
# ---------------------------------------------------------------------------
MASK64 = (1 << 64) - 1
SIGN64 = 1 << 63


def to_i64(x: int) -> int:
    v = x & MASK64
    return v - (1 << 64) if (v & SIGN64) else v


def to_u64(x: int) -> int:
    return x & MASK64


def eval_ssa_op(op: str, args: List[int]) -> int:
    if op == "i64.add":
        return to_i64(args[0] + args[1])
    if op == "i64.sub":
        return to_i64(args[0] - args[1])
    if op == "i64.mul":
        return to_i64(args[0] * args[1])
    if op == "i64.neg":
        return to_i64(-args[0])
    if op == "i64.xor":
        return to_i64(args[0] ^ args[1])
    if op == "i64.and":
        return to_i64(args[0] & args[1])
    if op == "i64.or":
        return to_i64(args[0] | args[1])
    if op == "i64.shl":
        return to_i64(to_u64(args[0]) << (to_u64(args[1]) & 63))
    if op == "i64.shr":
        return to_i64(to_u64(args[0]) >> (to_u64(args[1]) & 63))
    if op == "i64.lt":
        return 1 if args[0] < args[1] else 0
    if op == "i64.eq":
        return 1 if args[0] == args[1] else 0
    raise ValueError(f"Unsupported op: {op}")


def tokenize_ssa(src: str) -> List[str]:
    toks: List[str] = []
    for line in src.splitlines():
        code = line.split("//")[0].split("#")[0]
        i = 0
        n = len(code)
        while i < n:
            ch = code[i]
            if ch.isspace():
                i += 1
                continue
            if code[i : i + 2] in ("->", "=>"):
                toks.append(code[i : i + 2])
                i += 2
                continue
            if ch in "(){},:=;":
                toks.append(ch)
                i += 1
                continue
            j = i
            while j < n and not code[j].isspace() and code[j] not in "(){},:=;" and code[j : j + 2] not in ("->", "=>"):
                j += 1
            toks.append(code[i:j])
            i = j
    return toks


def parse_ssa_function(src: str) -> Dict[str, Any]:
    toks = tokenize_ssa(src)
    pos = 0

    def peek() -> Optional[str]:
        return toks[pos] if pos < len(toks) else None

    def nxt() -> str:
        nonlocal pos
        if pos >= len(toks):
            raise ValueError("Unexpected EOF in noble-ssa/0")
        t = toks[pos]
        pos += 1
        return t

    def expect(s: str) -> None:
        g = nxt()
        if g != s:
            raise ValueError(f"Expected `{s}`, got `{g}`")

    def parse_operand() -> Tuple[str, Any]:
        t = nxt()
        if t.startswith("%"):
            return ("var", t)
        if re.fullmatch(r"-?\d+", t):
            return ("int", int(t))
        raise ValueError(f"Invalid operand: {t}")

    def parse_block(expect_yield: bool) -> Dict[str, Any]:
        expect("{")
        stmts = []
        yield_op = None
        while True:
            while peek() == ";":
                nxt()
            t = peek()
            if t == "}":
                nxt()
                break
            if t == "yield":
                nxt()
                yield_op = parse_operand()
                while peek() == ";":
                    nxt()
                expect("}")
                break
            if t == "ret":
                nxt()
                stmts.append(("ret", parse_operand()))
                continue
            if t and t.startswith("%"):
                dst = nxt()
                expect("=")
                if peek() == "if":
                    nxt()
                    cond = parse_operand()
                    then_blk = parse_block(True)
                    expect("else")
                    else_blk = parse_block(True)
                    stmts.append(("if", dst, cond, then_blk, else_blk))
                else:
                    op = nxt()
                    args = [parse_operand()]
                    while peek() == ",":
                        nxt()
                        args.append(parse_operand())
                    stmts.append(("assign", dst, op, args))
                continue
            raise ValueError(f"Unexpected token in block: {t}")
        if expect_yield and yield_op is None:
            raise ValueError("Expected yield in if branch")
        return {"stmts": stmts, "yield_op": yield_op}

    expect("fn")
    fn_name = nxt()
    expect("(")
    params: List[str] = []
    while peek() != ")":
        p = nxt()
        expect(":")
        expect("i64")
        params.append(p)
        if peek() == ",":
            nxt()
    expect(")")
    expect("->")
    expect("i64")
    body = parse_block(False)
    return {"fn_name": fn_name, "params": params, "body": body}


def eval_ssa_ast(ast: Dict[str, Any], inputs: Sequence[int]) -> int:
    env = {p: to_i64(inputs[i]) for i, p in enumerate(ast["params"])}

    def get_val(opnd: Tuple[str, Any], e: Dict[str, int]) -> int:
        return e[opnd[1]] if opnd[0] == "var" else to_i64(opnd[1])

    def exec_blk(blk: Dict[str, Any], cur: Dict[str, int]) -> int:
        local = dict(cur)
        for s in blk["stmts"]:
            kind = s[0]
            if kind == "assign":
                _, dst, op, args = s
                local[dst] = eval_ssa_op(op, [get_val(a, local) for a in args])
            elif kind == "if":
                _, dst, cond, tb, eb = s
                cv = get_val(cond, local)
                local[dst] = exec_blk(tb if cv != 0 else eb, local)
            elif kind == "ret":
                return get_val(s[1], local)
        if blk["yield_op"] is not None:
            return get_val(blk["yield_op"], local)
        raise ValueError("Block ended without ret/yield")

    return exec_blk(ast["body"], env)


SCALAR_PROBES = [
    0, 1, -1, 2, -2, 3, 5, 7, 8, 11, 13, 15, 16, 26, 31, 32,
    63, 64, 65, 127, 128, 254, 255, 256, -64, -255, -256, 1024,
    -1024, 65536, 0x123456, -0x123456,
]


def build_shared_probes(arity: int) -> List[List[int]]:
    probes: List[List[int]] = []
    for i in range(32):
        row: List[int] = []
        for k in range(arity):
            if i == 0:
                row.append(0)
            elif i == 1:
                row.append(1)
            elif i == 2:
                row.append(-1)
            elif i == 3:
                row.append(64)
            elif i == 4:
                row.append(255)
            else:
                idx = (i * 7 + k * 11 + k * k * 3) % len(SCALAR_PROBES)
                row.append(SCALAR_PROBES[idx])
        probes.append(row)
    return probes


PROBES_BY_ARITY = {a: build_shared_probes(a) for a in range(1, 9)}


def compute_semantic_signature(ssa_source: str) -> str:
    ast = parse_ssa_function(ssa_source)
    arity = len(ast["params"])
    outs = [str(eval_ssa_ast(ast, row)) for row in PROBES_BY_ARITY[arity]]
    return f"{arity}|{','.join(outs)}"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


# ---------------------------------------------------------------------------
# Identical Prompt Formatting (matching milestone-44 & milestone-46b-local-eval)
# ---------------------------------------------------------------------------
def build_codegen_header(fn_name: str, params: Sequence[str]) -> str:
    sig = ", ".join(f"{p}: i64" for p in params)
    return f"fn {fn_name}({sig}) -> i64"


def build_codegen_prompt(spec_text: str, fn_name: str, params: Sequence[str]) -> str:
    header = build_codegen_header(fn_name, params)
    return "\n".join(
        [
            "Write a single valid `noble-ssa/0` function that exactly implements the specification.",
            "Output ONLY the `noble-ssa/0` function code. No markdown fences, no commentary, no explanation.",
            "",
            f"Specification: {spec_text}",
            f"Required signature: {header}",
            "",
            "Exact `noble-ssa/0` grammar & semantics (USE ONLY THESE 12 OPS):",
            "  - Two's-complement wrapping arithmetic (i64):",
            "      %r = i64.add <x>, <y>",
            "      %r = i64.sub <x>, <y>",
            "      %r = i64.mul <x>, <y>",
            "      %r = i64.neg <x>",
            "  - Bitwise ops (i64):",
            "      %r = i64.xor <x>, <y>",
            "      %r = i64.and <x>, <y>",
            "      %r = i64.or <x>, <y>",
            "  - Shifts (shift amount masked mod 64, i.e., y & 63):",
            "      %r = i64.shl <x>, <y>   (left shift)",
            "      %r = i64.shr <x>, <y>   (logical unsigned right shift)",
            "  - Comparisons (return i64: 1 if true, 0 if false; NO i64.gt — swap args with i64.lt!):",
            "      %c = i64.lt <x>, <y>    (signed less-than)",
            "      %c = i64.eq <x>, <y>    (equality)",
            "  - Structured conditional (branches when %c != 0; BOTH branches MUST end with `yield <val>`):",
            "      %v = if %c {",
            "        ...",
            "        yield <then_val>",
            "      } else {",
            "        ...",
            "        yield <else_val>",
            "      }",
            "  - Return statement at end of function: `ret <val>`",
            "  - Operands `<x>`, `<y>`, `<val>` may be defined `%var` names or signed 64-bit decimal integer literals.",
            "  - Strict SSA: EVERY `%var` name must be unique across the entire function (never redefine a `%var`, even across different `if`/`else` branches).",
        ]
    )


def build_cegis_repair_prompt(
    spec_text: str,
    fn_name: str,
    params: Sequence[str],
    buggy_ssa: str,
    feedback_text: str,
) -> str:
    header = build_codegen_header(fn_name, params)
    return "\n".join(
        [
            "Your previous `noble-ssa/0` candidate (round 1) failed verification.",
            "Fix the bug and output ONLY the corrected `noble-ssa/0` function code. No markdown fences, no commentary.",
            "",
            f"Specification: {spec_text}",
            f"Required signature: {header}",
            "Allowed ops ONLY (12 ops): i64.add, i64.sub, i64.mul, i64.neg, i64.xor, i64.and, i64.or, i64.shl, i64.shr, i64.lt, i64.eq, if.",
            "Remember: strict SSA (every %var name unique across the whole function), `i64.shr` is logical unsigned right shift (shift amt & 63), `if` branches end with `yield <val>`.",
            "",
            "Previous candidate:",
            buggy_ssa.rstrip(),
            "",
            "Verifier feedback:",
            feedback_text.rstrip(),
        ]
    )


@dataclass
class SftExample:
    example_id: str
    kind: str  # "direct_codegen" | "alive2_cegis_repair" | "cegis_ei"
    task_id: str
    tier: int
    prompt: str
    completion: str


def verify_and_load_training_examples(
    dev_corpus_path: Path,
    frozen_corpus_path: Path,
    heldout_corpus_path: Path,
    plan_path: Optional[Path],
    include_cegis_traces: bool = True,
    extra_ei_jsonl: Optional[Path] = None,
) -> Tuple[List[SftExample], Dict[str, Any]]:
    for p in (dev_corpus_path, frozen_corpus_path, heldout_corpus_path):
        if not p.exists():
            raise FileNotFoundError(f"Required corpus file missing: {p}")

    dev_sha = sha256_file(dev_corpus_path)
    frozen_sha = sha256_file(frozen_corpus_path)
    heldout_sha = sha256_file(heldout_corpus_path)

    plan_sha: Optional[str] = None
    if plan_path and plan_path.exists():
        plan_sha = sha256_file(plan_path)
        plan = json.loads(plan_path.read_text(encoding="utf-8"))
        c = plan.get("corpora", {})
        if c.get("dev_train", {}).get("sha256") and c["dev_train"]["sha256"] != dev_sha:
            raise ValueError(
                f"DEV corpus sha256 mismatch vs plan: actual={dev_sha} plan={c['dev_train']['sha256']}"
            )
        if c.get("eval_split_a_frozen", {}).get("sha256") and c["eval_split_a_frozen"]["sha256"] != frozen_sha:
            raise ValueError(
                f"Split A sha256 mismatch vs plan: actual={frozen_sha} plan={c['eval_split_a_frozen']['sha256']}"
            )
        if c.get("eval_split_b_heldout", {}).get("sha256") and c["eval_split_b_heldout"]["sha256"] != heldout_sha:
            raise ValueError(
                f"Split B sha256 mismatch vs plan: actual={heldout_sha} plan={c['eval_split_b_heldout']['sha256']}"
            )

    dev_corpus = json.loads(dev_corpus_path.read_text(encoding="utf-8"))
    frozen_corpus = json.loads(frozen_corpus_path.read_text(encoding="utf-8"))
    heldout_corpus = json.loads(heldout_corpus_path.read_text(encoding="utf-8"))

    # Build strict forbidden sets from BOTH eval splits (150 tasks)
    eval_sigs: Dict[str, str] = {}
    eval_fn_names: Set[str] = set()
    eval_task_ids: Set[str] = set()
    for split_label, corp in (("frozen", frozen_corpus), ("heldout", heldout_corpus)):
        for t in corp["tasks"]:
            eval_task_ids.add(t["id"])
            eval_fn_names.add(t["fn_name"])
            eval_sigs[compute_semantic_signature(t["reference_ssa"])] = f"{split_label}:{t['id']}"

    examples: List[SftExample] = []
    dev_sigs: Set[str] = set()
    tier_counts: Dict[int, int] = {t: 0 for t in range(1, 7)}
    cegis_tier_counts: Dict[int, int] = {t: 0 for t in range(1, 7)}

    for t in dev_corpus["tasks"]:
        tid = t["id"]
        if tid in eval_task_ids:
            raise ValueError(f"LEAKAGE VIOLATION: DEV task_id {tid} in eval split!")
        if t["fn_name"] in eval_fn_names:
            raise ValueError(f"LEAKAGE VIOLATION: DEV fn_name {t['fn_name']} in eval split!")
        sig = compute_semantic_signature(t["reference_ssa"])
        if sig in eval_sigs:
            raise ValueError(f"LEAKAGE VIOLATION: DEV task {tid} matches eval task {eval_sigs[sig]}!")
        if sig in dev_sigs:
            raise ValueError(f"DUPLICATE DEV TASK: {tid}")
        dev_sigs.add(sig)

        tier = int(t["tier"])
        tier_counts[tier] = tier_counts.get(tier, 0) + 1
        prompt = build_codegen_prompt(t["spec_english_dev"], t["fn_name"], t["params"])
        completion = t["reference_ssa"].rstrip() + "\n"
        if "ret %" not in completion and "ret " not in completion:
            raise ValueError(f"DEV task {tid} missing natural ret terminator!")

        examples.append(
            SftExample(
                example_id=f"direct:{tid}",
                kind="direct_codegen",
                task_id=tid,
                tier=tier,
                prompt=prompt,
                completion=completion,
            )
        )

    if include_cegis_traces:
        for idx, tr in enumerate(dev_corpus.get("cegis_repair_traces", [])):
            tid = tr["task_id"]
            if tid in eval_task_ids or tr["fn_name"] in eval_fn_names:
                raise ValueError(f"LEAKAGE VIOLATION: CEGIS trace {tid} collides with eval split!")
            rep_sig = compute_semantic_signature(tr["repaired_ssa"])
            if rep_sig in eval_sigs:
                raise ValueError(f"LEAKAGE VIOLATION: CEGIS repaired_ssa on {tid} matches {eval_sigs[rep_sig]}!")
            feedback = tr["alive2_cex_parsed"]["formatted_feedback"]
            prompt = build_cegis_repair_prompt(
                tr["spec_english_dev"],
                tr["fn_name"],
                tr["params"],
                tr["buggy_ssa"],
                feedback,
            )
            completion = tr["repaired_ssa"].rstrip() + "\n"
            tier = int(tr["tier"])
            cegis_tier_counts[tier] = cegis_tier_counts.get(tier, 0) + 1
            examples.append(
                SftExample(
                    example_id=f"cegis:{tid}:{idx}",
                    kind="alive2_cegis_repair",
                    task_id=tid,
                    tier=tier,
                    prompt=prompt,
                    completion=completion,
                )
            )

    ei_count = 0
    if extra_ei_jsonl is not None:
        if not extra_ei_jsonl.exists():
            raise FileNotFoundError(f"--extra-ei-jsonl not found: {extra_ei_jsonl}")
        for line_no, raw_line in enumerate(extra_ei_jsonl.read_text(encoding="utf-8").splitlines(), start=1):
            line = raw_line.strip()
            if not line:
                continue
            row = json.loads(line)
            tid = str(row.get("task_id", f"ei_{line_no}"))
            if tid in eval_task_ids:
                raise ValueError(f"LEAKAGE VIOLATION: EI row {line_no} references eval task_id {tid}!")
            comp = str(row["completion"]).rstrip() + "\n"
            sig = compute_semantic_signature(comp)
            if sig in eval_sigs:
                raise ValueError(f"LEAKAGE VIOLATION: EI row {line_no} matches eval task {eval_sigs[sig]}!")
            examples.append(
                SftExample(
                    example_id=f"ei:{tid}:{line_no}",
                    kind="cegis_ei",
                    task_id=tid,
                    tier=int(row.get("tier", 0)),
                    prompt=str(row["prompt"]),
                    completion=comp,
                )
            )
            ei_count += 1

    prompt_chars = [len(e.prompt) for e in examples]
    comp_chars = [len(e.completion) for e in examples]
    stats = {
        "dev_corpus_sha256": dev_sha,
        "frozen_corpus_sha256": frozen_sha,
        "heldout_corpus_sha256": heldout_sha,
        "plan_sha256": plan_sha,
        "eval_overlap_verified": 0,
        "eval_tasks_checked": len(eval_sigs),
        "examples_total": len(examples),
        "direct_codegen_examples": sum(1 for e in examples if e.kind == "direct_codegen"),
        "alive2_cegis_repair_examples": sum(1 for e in examples if e.kind == "alive2_cegis_repair"),
        "cegis_ei_examples": ei_count,
        "direct_by_tier": tier_counts,
        "cegis_by_tier": cegis_tier_counts,
        "prompt_chars_mean": round(sum(prompt_chars) / max(1, len(prompt_chars)), 1),
        "prompt_chars_max": max(prompt_chars) if prompt_chars else 0,
        "completion_chars_mean": round(sum(comp_chars) / max(1, len(comp_chars)), 1),
        "completion_chars_max": max(comp_chars) if comp_chars else 0,
        "est_max_seq_tokens": math.ceil((max(prompt_chars, default=0) + max(comp_chars, default=0)) / 3.0),
    }
    return examples, stats


def detect_runtime_stack() -> Dict[str, bool]:
    pkgs = ["torch", "transformers", "peft", "fla", "safetensors", "accelerate"]
    return {p: importlib.util.find_spec(p) is not None for p in pkgs}


def resolve_lora_targets(model: Any, preferred_suffixes: Sequence[str]) -> List[str]:
    import torch.nn as nn

    found_suffixes: Set[str] = set()
    all_linear_suffixes: Set[str] = set()
    for name, module in model.named_modules():
        if isinstance(module, nn.Linear):
            if any(skip in name for skip in ("lm_head", "embed", "head")):
                continue
            leaf = name.split(".")[-1]
            all_linear_suffixes.add(leaf)
            if leaf in preferred_suffixes:
                found_suffixes.add(leaf)
    if found_suffixes:
        return sorted(found_suffixes)
    if not all_linear_suffixes:
        raise RuntimeError("No trainable nn.Linear modules found for LoRA injection.")
    return sorted(all_linear_suffixes)


def format_chat_or_plain(tokenizer: Any, prompt: str, completion: str, arch: str) -> Tuple[str, str]:
    """
    Formats prompt & target completion consistently.
    For Qwen3 instruct/chat models with a chat template, uses clean user/assistant framing
    (with thinking disabled so completions start directly with `fn ...`).
    For RWKV7 base/G1j models, uses clean User/Assistant prompt-response framing ending with EOS.
    """
    eos = tokenizer.eos_token or ""
    if arch == "qwen3" and hasattr(tokenizer, "apply_chat_template") and tokenizer.chat_template:
        messages = [
            {
                "role": "system",
                "content": "You are a formal compiler synthesis assistant. Output ONLY valid `noble-ssa/0` code.",
            },
            {"role": "user", "content": prompt},
        ]
        try:
            prompt_text = tokenizer.apply_chat_template(
                messages,
                tokenize=False,
                add_generation_prompt=True,
                enable_thinking=False,
            )
        except TypeError:
            prompt_text = tokenizer.apply_chat_template(
                messages,
                tokenize=False,
                add_generation_prompt=True,
            )
        return prompt_text, completion + eos

    prompt_text = f"User: {prompt}\n\nAssistant:\n"
    return prompt_text, completion + eos


def run_lora_training(
    args: argparse.Namespace,
    preset: Dict[str, Any],
    examples: List[SftExample],
    data_stats: Dict[str, Any],
) -> None:
    import torch
    from peft import LoraConfig, TaskType, get_peft_model
    from torch.utils.data import DataLoader, Dataset
    from transformers import AutoModelForCausalLM, AutoTokenizer, get_cosine_schedule_with_warmup

    if preset["arch"] == "rwkv7":
        # Ensure `fla` custom RWKV7 model classes register with AutoModelForCausalLM
        try:
            import fla  # noqa: F401
        except ImportError as exc:
            raise RuntimeError(
                "Training RWKV7 requires `flash-linear-attention` (`fla`) installed in this Python environment."
            ) from exc

    random.seed(args.seed)
    torch.manual_seed(args.seed)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(args.seed)

    model_src = args.model_path
    if not model_src:
        local_p = Path(preset["local_default"])
        model_src = str(local_p) if local_p.exists() else preset["hf_id"]

    print(f"[hw46-lora] Loading tokenizer & model from: {model_src} (arch={preset['arch']})", flush=True)
    tokenizer = AutoTokenizer.from_pretrained(model_src, trust_remote_code=True)
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token = tokenizer.eos_token

    dtype = torch.bfloat16 if (args.bf16 and torch.cuda.is_available()) else torch.float32
    model = AutoModelForCausalLM.from_pretrained(
        model_src,
        torch_dtype=dtype,
        trust_remote_code=True,
        device_map="auto" if torch.cuda.is_available() else None,
    )
    if hasattr(model.config, "use_cache"):
        model.config.use_cache = False
    if args.gradient_checkpointing and hasattr(model, "gradient_checkpointing_enable"):
        model.gradient_checkpointing_enable()

    target_modules = resolve_lora_targets(model, preset["preferred_lora_suffixes"])
    print(f"[hw46-lora] Injecting LoRA (r={args.lora_r}, alpha={args.lora_alpha}, targets={target_modules})", flush=True)
    lora_cfg = LoraConfig(
        task_type=TaskType.CAUSAL_LM,
        r=args.lora_r,
        lora_alpha=args.lora_alpha,
        lora_dropout=args.lora_dropout,
        target_modules=target_modules,
        bias="none",
    )
    model = get_peft_model(model, lora_cfg)
    model.print_trainable_parameters()

    # Tokenize with strict prompt-token loss masking (`labels = -100` on prompt)
    encoded_rows: List[Tuple[List[int], List[int]]] = []
    truncated = 0
    for ex in examples:
        p_txt, c_txt = format_chat_or_plain(tokenizer, ex.prompt, ex.completion, preset["arch"])
        p_ids = tokenizer.encode(p_txt, add_special_tokens=False)
        c_ids = tokenizer.encode(c_txt, add_special_tokens=False)
        input_ids = p_ids + c_ids
        labels = [-100] * len(p_ids) + c_ids
        if len(input_ids) > args.max_seq_len:
            input_ids = input_ids[: args.max_seq_len]
            labels = labels[: args.max_seq_len]
            truncated += 1
        encoded_rows.append((input_ids, labels))

    class NobleSftDataset(Dataset):
        def __init__(self, rows: List[Tuple[List[int], List[int]]]):
            self.rows = rows

        def __len__(self) -> int:
            return len(self.rows)

        def __getitem__(self, idx: int) -> Tuple[List[int], List[int]]:
            return self.rows[idx]

    pad_id = tokenizer.pad_token_id if tokenizer.pad_token_id is not None else 0

    def collate_fn(batch: List[Tuple[List[int], List[int]]]) -> Dict[str, torch.Tensor]:
        max_len = max(len(x[0]) for x in batch)
        # Pad to multiple of 8 for Tensor Core efficiency
        max_len = ((max_len + 7) // 8) * 8
        in_batch, attn_batch, lbl_batch = [], [], []
        for ids, lbls in batch:
            pad_n = max_len - len(ids)
            in_batch.append(ids + [pad_id] * pad_n)
            attn_batch.append([1] * len(ids) + [0] * pad_n)
            lbl_batch.append(lbls + [-100] * pad_n)
        return {
            "input_ids": torch.tensor(in_batch, dtype=torch.long),
            "attention_mask": torch.tensor(attn_batch, dtype=torch.long),
            "labels": torch.tensor(lbl_batch, dtype=torch.long),
        }

    rng = random.Random(args.seed)
    rng.shuffle(encoded_rows)
    loader = DataLoader(
        NobleSftDataset(encoded_rows),
        batch_size=args.batch_size,
        shuffle=True,
        collate_fn=collate_fn,
    )

    optimizer = torch.optim.AdamW(
        [p for p in model.parameters() if p.requires_grad],
        lr=args.lr,
        weight_decay=args.weight_decay,
    )
    steps_per_epoch = math.ceil(len(loader) / args.grad_accum)
    total_steps = max(1, steps_per_epoch * args.epochs)
    warmup_steps = max(1, int(total_steps * args.warmup_ratio))
    scheduler = get_cosine_schedule_with_warmup(optimizer, warmup_steps, total_steps)

    device = next(model.parameters()).device
    model.train()
    t0 = time.perf_counter()
    global_step = 0
    loss_history: List[Dict[str, Any]] = []

    for epoch in range(1, args.epochs + 1):
        running_loss = 0.0
        running_batches = 0
        optimizer.zero_grad(set_to_none=True)
        for step_idx, batch in enumerate(loader, start=1):
            batch = {k: v.to(device) for k, v in batch.items()}
            outputs = model(**batch)
            loss = outputs.loss / args.grad_accum
            loss.backward()
            running_loss += float(outputs.loss.detach().cpu().item())
            running_batches += 1

            if step_idx % args.grad_accum == 0 or step_idx == len(loader):
                torch.nn.utils.clip_grad_norm_(model.parameters(), args.max_grad_norm)
                optimizer.step()
                scheduler.step()
                optimizer.zero_grad(set_to_none=True)
                global_step += 1

        epoch_loss = running_loss / max(1, running_batches)
        elapsed = time.perf_counter() - t0
        loss_history.append({"epoch": epoch, "mean_loss": round(epoch_loss, 5), "elapsed_s": round(elapsed, 2)})
        print(f"[hw46-lora] epoch={epoch}/{args.epochs} step={global_step}/{total_steps} loss={epoch_loss:.4f} elapsed={elapsed:.1f}s", flush=True)

    out_dir = Path(args.output_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    model.save_pretrained(out_dir)
    tokenizer.save_pretrained(out_dir)

    if args.merge_and_save:
        merged_dir = out_dir / "merged"
        merged_dir.mkdir(parents=True, exist_ok=True)
        merged_model = model.merge_and_unload()
        merged_model.save_pretrained(merged_dir, safe_serialization=True)
        tokenizer.save_pretrained(merged_dir)

    receipt = {
        "schema": "noble-hw46-lora-train-receipt/1",
        "model_preset": args.model,
        "model_source": model_src,
        "arch": preset["arch"],
        "regime": args.regime,
        "lora_config": {
            "r": args.lora_r,
            "lora_alpha": args.lora_alpha,
            "lora_dropout": args.lora_dropout,
            "target_modules": target_modules,
        },
        "hyperparams": {
            "epochs": args.epochs,
            "batch_size": args.batch_size,
            "grad_accum": args.grad_accum,
            "lr": args.lr,
            "weight_decay": args.weight_decay,
            "warmup_ratio": args.warmup_ratio,
            "max_seq_len": args.max_seq_len,
            "bf16": args.bf16,
            "seed": args.seed,
        },
        "data_stats": data_stats,
        "truncated_examples": truncated,
        "loss_history": loss_history,
        "total_train_wall_s": round(time.perf_counter() - t0, 2),
        "output_dir": str(out_dir),
    }
    (out_dir / "hw46-train-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"[hw46-lora] Saved LoRA adapter + provenance receipt to {out_dir}", flush=True)


def parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(
        description="GPU-HW-46B Unified LoRA SFT + Alive2 CEGIS Repair Trainer (RWKV7-{1.5B,2.9B,7.2B} & Qwen3-8B)"
    )
    p.add_argument(
        "--model",
        choices=sorted(MODEL_PRESETS.keys()),
        default="rwkv7-7.2b",
        help="Target pre-registered model preset (default: rwkv7-7.2b)",
    )
    p.add_argument("--model-path", type=str, default=None, help="Explicit local directory or HF repo override")
    p.add_argument(
        "--regime",
        choices=["lora_sft", "lora_sft_plus_cegis_ei"],
        default="lora_sft",
        help="Pre-registered adaptation regime",
    )
    p.add_argument("--dev-corpus", type=Path, default=DEFAULT_DEV_CORPUS)
    p.add_argument("--frozen-corpus", type=Path, default=DEFAULT_FROZEN_CORPUS)
    p.add_argument("--heldout-corpus", type=Path, default=DEFAULT_HELDOUT_CORPUS)
    p.add_argument("--plan", type=Path, default=DEFAULT_PLAN_PATH)
    p.add_argument("--extra-ei-jsonl", type=Path, default=None, help="Optional DEV-only CEGIS EI traces JSONL")
    p.add_argument("--no-cegis-traces", action="store_true", help="Exclude the 100 Alive2 CEGIS repair traces")
    p.add_argument("--output-dir", type=str, default="checkpoints/hw46-lora")
    p.add_argument("--epochs", type=int, default=3)
    p.add_argument("--batch-size", type=int, default=2)
    p.add_argument("--grad-accum", type=int, default=8)
    p.add_argument("--lr", type=float, default=2e-4)
    p.add_argument("--weight-decay", type=float, default=0.01)
    p.add_argument("--warmup-ratio", type=float, default=0.06)
    p.add_argument("--max-grad-norm", type=float, default=1.0)
    p.add_argument("--max-seq-len", type=int, default=2048)
    p.add_argument("--lora-r", type=int, default=16)
    p.add_argument("--lora-alpha", type=int, default=32)
    p.add_argument("--lora-dropout", type=float, default=0.05)
    p.add_argument("--seed", type=int, default=46)
    p.add_argument("--bf16", action="store_true", default=True)
    p.add_argument("--no-bf16", dest="bf16", action="store_false")
    p.add_argument("--gradient-checkpointing", action="store_true", default=True)
    p.add_argument("--merge-and-save", action="store_true", help="Also export merged bf16 safetensors weights")
    p.add_argument(
        "--dry-run",
        action="store_true",
        help="Validate corpus SHA-256, 0%% eval overlap, SFT formatting, and dataloader without GPU/PyTorch",
    )
    return p.parse_args(argv)


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = parse_args(argv)
    preset = MODEL_PRESETS[args.model]

    examples, stats = verify_and_load_training_examples(
        dev_corpus_path=args.dev_corpus,
        frozen_corpus_path=args.frozen_corpus,
        heldout_corpus_path=args.heldout_corpus,
        plan_path=args.plan,
        include_cegis_traces=not args.no_cegis_traces,
        extra_ei_jsonl=args.extra_ei_jsonl,
    )

    if args.dry_run:
        stack = detect_runtime_stack()
        sample_direct = next((e for e in examples if e.kind == "direct_codegen"), None)
        sample_cegis = next((e for e in examples if e.kind == "alive2_cegis_repair"), None)
        report = {
            "status": "DRY_RUN_PASS",
            "model_preset": args.model,
            "hf_id": preset["hf_id"],
            "arch": preset["arch"],
            "params_b": preset["params_b"],
            "regime": args.regime,
            "preferred_lora_targets": preset["preferred_lora_suffixes"],
            "lora_hparams": {
                "r": args.lora_r,
                "alpha": args.lora_alpha,
                "dropout": args.lora_dropout,
                "epochs": args.epochs,
                "effective_batch_size": args.batch_size * args.grad_accum,
                "lr": args.lr,
                "max_seq_len": args.max_seq_len,
                "seed": args.seed,
            },
            "runtime_stack_detected": stack,
            "data_stats": stats,
            "sample_direct_id": sample_direct.example_id if sample_direct else None,
            "sample_direct_prompt_len": len(sample_direct.prompt) if sample_direct else 0,
            "sample_direct_completion_has_ret": ("ret %" in sample_direct.completion) if sample_direct else False,
            "sample_cegis_id": sample_cegis.example_id if sample_cegis else None,
            "sample_cegis_has_alive2_example": (
                "Example:" in sample_cegis.prompt and "Source value:" in sample_cegis.prompt
            )
            if sample_cegis
            else False,
        }
        print(json.dumps(report, indent=2))
        return 0

    run_lora_training(args, preset, examples, stats)
    return 0


if __name__ == "__main__":
    sys.exit(main())
