#!/usr/bin/env bash
set -euo pipefail

# CNSA 2.0 Post-Quantum Cryptography CI Verification Helper
# Modes:
#   --compile-and-byte-eq   Compile all 9 PQC .nssa kernels (both compile-store-world and
#                           compile-store-world-regalloc) and assert exact byte-for-byte
#                           equality between emitted machine code and embedded Lean chunks.
#   --lean-triple-kernel    Compile and triple-kernel verify (lean, leanexport, nanoda_bin
#                           strict 8 MiB stack, con-ron --verified --jobs=1,
#                           leanchecker-paranoid --fresh) NoblePqcLmsSem, NobleMlKem1024Sem,
#                           and NobleMlDsa87Sem in a temporary build directory (0 stray .oleans).

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$REPO_ROOT"

MODE="${1:-}"
if [ -z "$MODE" ]; then
  echo "Usage: $0 [--compile-and-byte-eq | --lean-triple-kernel]" >&2
  exit 2
fi

TMP_BASE="${RUNNER_TEMP:-/var/tmp}"
WORK_DIR="$(mktemp -d "${TMP_BASE%/}/noble-pqc-ci.XXXXXX")"
trap 'rm -rf "$WORK_DIR"' EXIT

case "$MODE" in
  --compile-and-byte-eq)
    NOBLE_LOWER_BIN="${NOBLE_LOWER_BIN:-$REPO_ROOT/target/release/noble-lower}"
    if [ ! -x "$NOBLE_LOWER_BIN" ]; then
      echo "ERROR: noble-lower binary not found or not executable at $NOBLE_LOWER_BIN" >&2
      exit 1
    fi

    PQC_KERNELS=(
      keccak_f1600
      lms_verify
      lms_ct_root_eq
      mlkem1024_ntt
      mlkem1024_poly
      mlkem1024_ct_select
      ml_dsa87_ntt
      ml_dsa87_poly
      ml_dsa87_verify_gate
    )

    for k in "${PQC_KERNELS[@]}"; do
      ssa="kernels/crypto/${k}.nssa"
      if [ ! -f "$ssa" ]; then
        echo "ERROR: missing PQC kernel $ssa" >&2
        exit 1
      fi
      "$NOBLE_LOWER_BIN" compile-store-world \
        --ssa "$ssa" \
        --out-bin "$WORK_DIR/${k}.sw.bin" >/dev/null
      "$NOBLE_LOWER_BIN" compile-store-world-regalloc \
        --ssa "$ssa" \
        --out-bin "$WORK_DIR/${k}.regalloc.bin" >/dev/null
      test -s "$WORK_DIR/${k}.sw.bin"
      test -s "$WORK_DIR/${k}.regalloc.bin"
      echo "PASS: compiled $ssa (sw=$(wc -c < "$WORK_DIR/${k}.sw.bin") B, regalloc=$(wc -c < "$WORK_DIR/${k}.regalloc.bin") B)"
    done

    python3 - "$WORK_DIR" <<'PY'
import pathlib, re, sys

work_dir = pathlib.Path(sys.argv[1])

checks = [
    (
        "verification/gpu-lower/proofs/NoblePqcLmsSem.lean",
        "lmsCtRootEqChunks",
        work_dir / "lms_ct_root_eq.sw.bin",
    ),
    (
        "verification/gpu-lower/proofs/NobleMlKem1024Sem.lean",
        "mlkemCtSelectChunks",
        work_dir / "mlkem1024_ct_select.sw.bin",
    ),
    (
        "verification/gpu-lower/proofs/NobleMlDsa87Sem.lean",
        "mlDsa87VerifyGateChunks",
        work_dir / "ml_dsa87_verify_gate.sw.bin",
    ),
]

def extract_lean_chunks_bytes(lean_path: pathlib.Path, def_name: str) -> bytes:
    text = lean_path.read_text(encoding="utf-8")
    m = re.search(rf"def\s+{re.escape(def_name)}\s*:\s*List\s*\(\s*List\s+UInt8\s*\)\s*:=", text)
    if not m:
        raise RuntimeError(f"could not locate `def {def_name} : List (List UInt8) :=` in {lean_path}")
    start = text.find("[", m.end())
    if start < 0:
        raise RuntimeError(f"missing opening '[' for {def_name} in {lean_path}")
    depth = 0
    end = -1
    for i in range(start, len(text)):
        ch = text[i]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                end = i + 1
                break
    if end < 0:
        raise RuntimeError(f"unterminated list literal for {def_name} in {lean_path}")
    body = text[start:end]
    hex_bytes = re.findall(r"0x([0-9a-fA-F]{1,2})\b", body)
    if not hex_bytes:
        raise RuntimeError(f"no byte literals parsed for {def_name} in {lean_path}")
    return bytes(int(h, 16) for h in hex_bytes)

for lean_rel, def_name, bin_path in checks:
    lean_bytes = extract_lean_chunks_bytes(pathlib.Path(lean_rel), def_name)
    emitted_bytes = bin_path.read_bytes()
    if lean_bytes != emitted_bytes:
        raise SystemExit(
            f"ERROR: byte mismatch for {def_name} ({lean_rel}) vs {bin_path.name}: "
            f"lean={len(lean_bytes)} B, emitted={len(emitted_bytes)} B"
        )
    print(f"PASS: exact byte-for-byte equality {def_name} == {bin_path.name} ({len(emitted_bytes)} bytes)")
PY
    ;;

  --lean-triple-kernel)
    LEAN_BIN_DIR="${NOBLE_LEAN_BIN_DIR:-/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin}"
    export PATH="${LEAN_BIN_DIR}:${PATH}"
    for tool in lean leanexport nanoda_bin con-ron leanchecker-paranoid; do
      if ! command -v "$tool" >/dev/null 2>&1; then
        echo "ERROR: required pinned Lean tool `$tool` not found in PATH ($LEAN_BIN_DIR)" >&2
        exit 1
      fi
    done

    PROOF_DIR="$REPO_ROOT/verification/gpu-lower/proofs"
    OLEAN_DIR="$WORK_DIR/oleans"
    mkdir -p "$OLEAN_DIR"

    # Resolve topological import closure of the 3 CNSA 2.0 PQC Lean modules dynamically.
    readarray -t MOD_ORDER < <(python3 - "$PROOF_DIR" <<'PY'
import pathlib, re, sys

root = pathlib.Path(sys.argv[1])
seen = []

def visit(mod: str):
    if mod in seen:
        return
    p = root / f"{mod}.lean"
    if not p.exists():
        return
    for line in p.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^import\s+([A-Za-z0-9_.]+)", line)
        if m:
            visit(m.group(1))
    seen.append(mod)

for target in ("NoblePqcLmsSem", "NobleMlKem1024Sem", "NobleMlDsa87Sem"):
    visit(target)

for m in seen:
    print(m)
PY
    )

    for mod in "${MOD_ORDER[@]}"; do
      echo "=== [LEAN 4.35] compiling ${mod}.lean ==="
      LEAN_PATH="$OLEAN_DIR" lean -R "$PROOF_DIR" -o "$OLEAN_DIR/${mod}.olean" "$PROOF_DIR/${mod}.lean"
    done

    PQC_MODS=(NoblePqcLmsSem NobleMlKem1024Sem NobleMlDsa87Sem)
    for mod in "${PQC_MODS[@]}"; do
      readarray -t THMS < <(python3 - "$PROOF_DIR/${mod}.lean" "$mod" <<'PY'
import pathlib, re, sys

text = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
ns = sys.argv[2]
thms = []
for line in text.splitlines():
    if re.match(r"^\s*private\s+theorem\b", line):
        continue
    m = re.match(r"^theorem\s+([A-Za-z0-9_']+)", line)
    if m:
        thms.append(f"{ns}.{m.group(1)}")
if not thms:
    raise SystemExit(f"ERROR: no exported theorems found in {sys.argv[1]}")
for t in thms:
    print(t)
PY
      )

      EXPORT_FILE="$WORK_DIR/${mod}.ndjson"
      echo "=== [LEANEXPORT] ${mod} (${#THMS[@]} exported theorems) ==="
      LEAN_PATH="$OLEAN_DIR" leanexport "$mod" -- "${THMS[@]}" > "$EXPORT_FILE"
      test -s "$EXPORT_FILE"

      NANODA_CFG="$WORK_DIR/${mod}.nanoda.json"
      cat > "$NANODA_CFG" <<EOF
{
  "export_file_path": "${EXPORT_FILE}",
  "use_stdin": false,
  "num_threads": 1,
  "stack_size_bytes": 8388608,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "unsafe_permit_all_axioms": false,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true
}
EOF

      echo "=== [NANODA_BIN 8 MiB] ${mod} ==="
      (
        ulimit -s 8192
        nanoda_bin "$NANODA_CFG"
      )

      echo "=== [CON-RON --verified --jobs=1] ${mod} ==="
      con-ron --verified --jobs=1 "$EXPORT_FILE"

      echo "=== [LEANCHECKER-PARANOID --fresh] ${mod} ==="
      LEAN_PATH="$OLEAN_DIR" leanchecker-paranoid --fresh "$mod"

      echo "PASS: triple-kernel verified ${mod} (${#THMS[@]} theorems)"
    done
    ;;

  *)
    echo "ERROR: unknown mode '$MODE' (expected --compile-and-byte-eq or --lean-triple-kernel)" >&2
    exit 2
    ;;
esac
