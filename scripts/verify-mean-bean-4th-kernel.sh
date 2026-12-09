#!/usr/bin/env bash
# Fail-closed wrapper for OCaml `bean` / `mean` (`paul-snively/mean-bean`) as a
# 4th polyglot independent Lean 4 kernel verifier over `lean4export` NDJSON.
#
# Trust boundary:
#   - `bean` / `mean` is strictly an ADDITIONAL polyglot type-checking veto.
#   - It NEVER replaces Noble's consumer-owned `ExportDag` Merkle axiom pins,
#     `#print axioms`, `nanoda_bin` (strict 8 MiB stack, hard axiom errors),
#     `con-ron --verified --jobs=1`, or `leanchecker-paranoid --fresh`.
#   - Any missing binary, SHA-256 pin mismatch, malformed NDJSON, decline
#     (exit 2), rejection (exit 1), OOM/crash (>=3), or timeout fails closed
#     with `passed: false` and non-zero exit status.
set -euo pipefail

SCHEMA="noble-mean-bean-4th-kernel/v1"
NDJSON_PATH=""
BEAN_BIN="${NOBLE_BEAN_BIN:-${NOBLE_MEAN_BIN:-}}"
EXPECTED_SHA256=""
TIMEOUT_SECS="120"
MAX_VMEM_KB="4194304"
KERNEL_NAME=""

json_escape() {
  local s="$1"
  s="${s//\\/\\\\}"
  s="${s//\"/\\\"}"
  s="${s//$'\n'/\\n}"
  s="${s//$'\r'/\\r}"
  s="${s//$'\t'/\\t}"
  printf '%s' "$s"
}

now_ms() {
  date +%s%3N 2>/dev/null || printf '%s000' "$(date +%s)"
}

emit_json() {
  local kernel="$1"
  local passed="$2"
  local exit_code="$3"
  local verdict="$4"
  local bin_sha="$5"
  local elapsed="$6"
  local ndjson_b3="$7"
  local reason="$8"

  printf '{"schema":"%s","kernel":"%s","passed":%s,"exit_code":%s,"verdict":"%s","binary_sha256":"%s","elapsed_ms":%s,"ndjson_blake3":"%s","reason":"%s"}\n' \
    "$(json_escape "$SCHEMA")" \
    "$(json_escape "$kernel")" \
    "$passed" \
    "$exit_code" \
    "$(json_escape "$verdict")" \
    "$(json_escape "$bin_sha")" \
    "$elapsed" \
    "$(json_escape "$ndjson_b3")" \
    "$(json_escape "$reason")"
}

fail_closed() {
  local wrapper_rc="$1"
  local kernel_rc="$2"
  local verdict="$3"
  local reason="$4"
  local end_ms elapsed
  end_ms="$(now_ms)"
  elapsed=$(( end_ms - START_MS ))
  if [ "$elapsed" -lt 0 ]; then
    elapsed=0
  fi
  emit_json "$RESOLVED_KERNEL" "false" "$kernel_rc" "$verdict" "$ACTUAL_SHA256" "$elapsed" "$NDJSON_BLAKE3" "$reason"
  exit "$wrapper_rc"
}

START_MS="$(now_ms)"
ACTUAL_SHA256=""
NDJSON_BLAKE3=""
RESOLVED_KERNEL="ocaml-bean"

while [ "$#" -gt 0 ]; do
  case "$1" in
    --ndjson)
      if [ "$#" -lt 2 ]; then
        fail_closed 1 1 "usage_error" "missing argument for --ndjson"
      fi
      NDJSON_PATH="$2"
      shift 2
      ;;
    --bean-bin)
      if [ "$#" -lt 2 ]; then
        fail_closed 1 1 "usage_error" "missing argument for --bean-bin"
      fi
      BEAN_BIN="$2"
      shift 2
      ;;
    --expected-sha256)
      if [ "$#" -lt 2 ]; then
        fail_closed 1 1 "usage_error" "missing argument for --expected-sha256"
      fi
      EXPECTED_SHA256="$2"
      shift 2
      ;;
    --timeout-secs)
      if [ "$#" -lt 2 ]; then
        fail_closed 1 1 "usage_error" "missing argument for --timeout-secs"
      fi
      TIMEOUT_SECS="$2"
      shift 2
      ;;
    --max-vmem-kb)
      if [ "$#" -lt 2 ]; then
        fail_closed 1 1 "usage_error" "missing argument for --max-vmem-kb"
      fi
      MAX_VMEM_KB="$2"
      shift 2
      ;;
    --kernel-name)
      if [ "$#" -lt 2 ]; then
        fail_closed 1 1 "usage_error" "missing argument for --kernel-name"
      fi
      KERNEL_NAME="$2"
      shift 2
      ;;
    -h|--help)
      cat >&2 <<'USAGE'
Usage: verify-mean-bean-4th-kernel.sh --ndjson <path> [--bean-bin <path>]
                                      [--expected-sha256 <64-hex>]
                                      [--timeout-secs <N>] [--max-vmem-kb <N>]
                                      [--kernel-name <ocaml-bean|ocaml-mean>]

Env fallback: NOBLE_BEAN_BIN, then NOBLE_MEAN_BIN.
Emits a single JSON object (schema noble-mean-bean-4th-kernel/v1) on stdout.
Exits 0 ONLY when passed=true; fails closed non-zero on any error/rejection/decline.
USAGE
      exit 2
      ;;
    *)
      fail_closed 1 1 "usage_error" "unrecognized argument: $1"
      ;;
  esac
done

# Resolve kernel label cleanly
if [ -n "$KERNEL_NAME" ]; then
  RESOLVED_KERNEL="$KERNEL_NAME"
elif [ -n "$BEAN_BIN" ]; then
  base_name="$(basename -- "$BEAN_BIN")"
  case "$base_name" in
    mean|mean.exe) RESOLVED_KERNEL="ocaml-mean" ;;
    *) RESOLVED_KERNEL="ocaml-bean" ;;
  esac
fi

# Reject leading '-' paths to prevent option-injection on external tools
if [[ "$NDJSON_PATH" == -* ]]; then
  fail_closed 1 1 "usage_error" "refusing leading '-' in --ndjson path"
fi
if [[ "$BEAN_BIN" == -* ]]; then
  fail_closed 1 1 "usage_error" "refusing leading '-' in --bean-bin path"
fi

# Validate positive integer resource caps
if ! [[ "$TIMEOUT_SECS" =~ ^[1-9][0-9]*$ ]]; then
  fail_closed 1 1 "usage_error" "invalid --timeout-secs (must be positive integer)"
fi
if ! [[ "$MAX_VMEM_KB" =~ ^[1-9][0-9]*$ ]]; then
  fail_closed 1 1 "usage_error" "invalid --max-vmem-kb (must be positive integer)"
fi

# Validate NDJSON path and compute BLAKE3 before checking binary so digest is reported when available
if [ -z "$NDJSON_PATH" ]; then
  fail_closed 1 1 "usage_error" "missing required --ndjson <path>"
fi
if [ ! -f "$NDJSON_PATH" ] || [ ! -r "$NDJSON_PATH" ]; then
  fail_closed 1 1 "missing_ndjson" "NDJSON export file missing or unreadable"
fi
if [ ! -s "$NDJSON_PATH" ]; then
  fail_closed 1 1 "malformed_ndjson" "NDJSON export file is empty"
fi

if command -v b3sum >/dev/null 2>&1; then
  NDJSON_BLAKE3="$(b3sum --no-names -- "$NDJSON_PATH" | tr -d '[:space:]')"
else
  fail_closed 1 1 "missing_dependency" "required b3sum binary not found in PATH"
fi

# Validate binary presence, executability, and optional SHA-256 pin
if [ -z "$BEAN_BIN" ]; then
  fail_closed 1 1 "missing_binary" "missing --bean-bin (and neither NOBLE_BEAN_BIN nor NOBLE_MEAN_BIN is set)"
fi
if [ ! -f "$BEAN_BIN" ] || [ ! -x "$BEAN_BIN" ]; then
  fail_closed 1 1 "missing_binary" "bean/mean binary missing or not executable"
fi

if command -v sha256sum >/dev/null 2>&1; then
  ACTUAL_SHA256="$(sha256sum -- "$BEAN_BIN" | awk '{print tolower($1)}')"
else
  fail_closed 1 1 "missing_dependency" "required sha256sum binary not found in PATH"
fi

if [ -n "$EXPECTED_SHA256" ]; then
  if ! [[ "$EXPECTED_SHA256" =~ ^[0-9a-fA-F]{64}$ ]]; then
    fail_closed 1 1 "invalid_sha256_pin" "--expected-sha256 must be exactly 64 hex characters"
  fi
  expected_lower="$(printf '%s' "$EXPECTED_SHA256" | tr '[:upper:]' '[:lower:]')"
  if [ "$ACTUAL_SHA256" != "$expected_lower" ]; then
    fail_closed 1 1 "sha256_mismatch" "binary SHA-256 mismatch (actual=${ACTUAL_SHA256}, expected=${expected_lower})"
  fi
fi

# Fail-closed syntactic NDJSON preflight: every non-empty line MUST be a valid JSON object
if command -v python3 >/dev/null 2>&1; then
  ndjson_err=""
  if ! ndjson_err="$(python3 - "$NDJSON_PATH" <<'PY' 2>&1
import json, sys

path = sys.argv[1]
count = 0
try:
    with open(path, "r", encoding="utf-8") as fh:
        for lineno, raw in enumerate(fh, 1):
            line = raw.strip()
            if not line:
                continue
            obj = json.loads(line)
            if not isinstance(obj, dict):
                sys.stderr.write(f"NDJSON line {lineno} is not a JSON object")
                sys.exit(1)
            count += 1
except UnicodeDecodeError as exc:
    sys.stderr.write(f"NDJSON is not valid UTF-8: {exc}")
    sys.exit(1)
except json.JSONDecodeError as exc:
    sys.stderr.write(f"malformed NDJSON at line {lineno}: {exc.msg}")
    sys.exit(1)

if count == 0:
    sys.stderr.write("NDJSON contains zero non-empty records")
    sys.exit(1)
PY
  )"; then
    fail_closed 1 1 "malformed_ndjson" "${ndjson_err:0:256}"
  fi
elif command -v jq >/dev/null 2>&1; then
  if ! jq -e 'type == "object"' -- "$NDJSON_PATH" >/dev/null 2>&1; then
    fail_closed 1 1 "malformed_ndjson" "NDJSON failed jq object validation"
  fi
else
  fail_closed 1 1 "missing_dependency" "neither python3 nor jq available for NDJSON structural preflight"
fi

if ! command -v timeout >/dev/null 2>&1; then
  fail_closed 1 1 "missing_dependency" "required timeout binary not found in PATH"
fi

# Execute OCaml bean/mean under strict virtual memory cap (ulimit -v), clean env (-i), and wall-clock timeout
err_capture=""
rc=0
set +e
err_capture="$(
  timeout --kill-after=5 "$TIMEOUT_SECS" \
    bash -c 'ulimit -v "$1" && exec env -i -- "$2" "$3"' _ "$MAX_VMEM_KB" "$BEAN_BIN" "$NDJSON_PATH" \
    2>&1 >/dev/null
)"
rc=$?
set -e

err_summary="$(printf '%s' "$err_capture" | tr '\n' ' ' | cut -c1-320)"
END_MS="$(now_ms)"
ELAPSED_MS=$(( END_MS - START_MS ))
if [ "$ELAPSED_MS" -lt 0 ]; then
  ELAPSED_MS=0
fi

case "$rc" in
  0)
    emit_json "$RESOLVED_KERNEL" "true" "0" "accepted" "$ACTUAL_SHA256" "$ELAPSED_MS" "$NDJSON_BLAKE3" ""
    exit 0
    ;;
  1)
    emit_json "$RESOLVED_KERNEL" "false" "1" "rejected" "$ACTUAL_SHA256" "$ELAPSED_MS" "$NDJSON_BLAKE3" "$err_summary"
    exit 1
    ;;
  2)
    emit_json "$RESOLVED_KERNEL" "false" "2" "declined" "$ACTUAL_SHA256" "$ELAPSED_MS" "$NDJSON_BLAKE3" "$err_summary"
    exit 2
    ;;
  124|137)
    emit_json "$RESOLVED_KERNEL" "false" "$rc" "timeout_or_limit" "$ACTUAL_SHA256" "$ELAPSED_MS" "$NDJSON_BLAKE3" "exceeded timeout (${TIMEOUT_SECS}s) or memory cap (${MAX_VMEM_KB} KiB): ${err_summary}"
    exit 1
    ;;
  *)
    emit_json "$RESOLVED_KERNEL" "false" "$rc" "checker_error" "$ACTUAL_SHA256" "$ELAPSED_MS" "$NDJSON_BLAKE3" "$err_summary"
    exit 1
    ;;
esac
