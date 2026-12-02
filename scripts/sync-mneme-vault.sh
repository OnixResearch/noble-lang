#!/usr/bin/env bash
set -euo pipefail

# Noble Mneme Vault Sync & Hygiene Gate
#
# Validates all source-first AsciiDoc notes under `docs/vault/*.adoc` against
# Noble's repository hygiene invariants (zero host-local paths, valid AsciiDoc
# title, `:scope: noble` document header), then idempotently imports them into
# the target Mneme workspace under logical path `noble/<basename>` using a
# deterministic content-addressed idempotency key:
#   noble-vault:<stem>:<sha256_16>

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

WORKSPACE="${MNEME_WORKSPACE:-${HOME}/.local/share/mneme}"
SCOPE="project:noble"
ACTOR="noble-vault-sync"
VAULT_DIR="${REPO_ROOT}/docs/vault"
MNEME_BIN="${MNEME_BIN:-}"
DRY_RUN=0
CHECK_HYGIENE_ONLY=0

usage() {
  cat <<'EOF'
Usage:
  scripts/sync-mneme-vault.sh [OPTIONS]

Options:
  --workspace <dir>      Target Mneme workspace root
                         (default: ${MNEME_WORKSPACE:-$HOME/.local/share/mneme})
  --scope <scope>        Mneme scope (default: project:noble)
  --actor <actor>        Mneme actor label (default: noble-vault-sync)
  --vault-dir <dir>      Source AsciiDoc vault directory
                         (default: <repo_root>/docs/vault)
  --mneme-bin <path>     Explicit path to `mneme` binary (default: auto-detect)
  --dry-run              Run `mneme document import --dry-run` with 0 vault writes
  --check-hygiene-only   Run built-in hygiene checks only without invoking `mneme`
  -h, --help             Show this help text
EOF
}

die() {
  echo "error: $*" >&2
  exit 2
}

require_arg() {
  local opt="$1"
  local count="$2"
  if [[ "$count" -lt 2 ]]; then
    die "Option '${opt}' requires a value"
  fi
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --workspace)
      require_arg "$1" "$#"
      WORKSPACE="$2"
      shift 2
      ;;
    --scope)
      require_arg "$1" "$#"
      SCOPE="$2"
      shift 2
      ;;
    --actor)
      require_arg "$1" "$#"
      ACTOR="$2"
      shift 2
      ;;
    --vault-dir)
      require_arg "$1" "$#"
      VAULT_DIR="$2"
      shift 2
      ;;
    --mneme-bin)
      require_arg "$1" "$#"
      MNEME_BIN="$2"
      shift 2
      ;;
    --dry-run)
      DRY_RUN=1
      shift
      ;;
    --check-hygiene-only)
      CHECK_HYGIENE_ONLY=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      die "Unknown option: $1 (use --help for usage)"
      ;;
  esac
done

[[ -d "$VAULT_DIR" ]] || die "Vault directory not found: $VAULT_DIR"
VAULT_DIR="$(cd "$VAULT_DIR" && pwd)"

if [[ "$CHECK_HYGIENE_ONLY" -eq 0 ]]; then
  if [[ -z "$MNEME_BIN" ]]; then
    if command -v mneme >/dev/null 2>&1; then
      MNEME_BIN="$(command -v mneme)"
    elif [[ -x "${HOME}/.nix-profile/bin/mneme" ]]; then
      MNEME_BIN="${HOME}/.nix-profile/bin/mneme"
    elif [[ -x "/run/current-system/sw/bin/mneme" ]]; then
      MNEME_BIN="/run/current-system/sw/bin/mneme"
    fi
  fi
  [[ -n "$MNEME_BIN" && -x "$MNEME_BIN" ]] || die "mneme binary not found (install mneme or pass --mneme-bin <path>)"
  [[ -d "$WORKSPACE" && -f "${WORKSPACE}/ledger.sqlite3" ]] || die "Mneme workspace not initialized at: ${WORKSPACE} (run 'mneme workspace init <dir>')"
  WORKSPACE="$(cd "$WORKSPACE" && pwd)"
fi

command -v python3 >/dev/null 2>&1 || die "python3 is required"

python3 - \
  "$VAULT_DIR" \
  "$WORKSPACE" \
  "$SCOPE" \
  "$ACTOR" \
  "$MNEME_BIN" \
  "$DRY_RUN" \
  "$CHECK_HYGIENE_ONLY" <<'PY'
import glob
import hashlib
import json
import os
import re
import subprocess
import sys

(
    vault_dir,
    workspace,
    scope,
    actor,
    mneme_bin,
    dry_run_s,
    check_hygiene_only_s,
) = sys.argv[1:8]

dry_run = dry_run_s == "1"
check_hygiene_only = check_hygiene_only_s == "1"

FORBIDDEN_PATHS = ("/home/", "/Users/", "/tmp/")
TITLE_RE = re.compile(r"^= \S")
SCOPE_HEADER_RE = re.compile(r"^:scope:[ \t]+noble[ \t]*$")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_hygiene(path: str) -> tuple[list[str], bytes]:
    errors: list[str] = []
    with open(path, "rb") as fh:
        raw = fh.read()
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        return [f"not valid UTF-8: {exc}"], raw

    lines = text.splitlines()
    first_non_empty = None
    for idx, line in enumerate(lines):
        if line.strip():
            first_non_empty = idx
            break

    if first_non_empty is None:
        errors.append("file is empty")
    else:
        if not TITLE_RE.match(lines[first_non_empty]):
            errors.append(
                f"line {first_non_empty + 1}: missing valid AsciiDoc title ('= <Title>')"
            )
        has_scope_header = False
        for line in lines[first_non_empty + 1 :]:
            if not line.strip():
                break
            if line.startswith("//"):
                continue
            if SCOPE_HEADER_RE.match(line):
                has_scope_header = True
                break
        if not has_scope_header:
            errors.append("missing ':scope: noble' attribute in AsciiDoc document header")

    for line_no, line in enumerate(lines, start=1):
        for forbidden in FORBIDDEN_PATHS:
            if forbidden in line:
                errors.append(
                    f"line {line_no}: forbidden host-local path '{forbidden}'"
                )

    return errors, raw


def mneme_status() -> dict:
    proc = subprocess.run(
        [mneme_bin, "workspace", "status", workspace],
        capture_output=True,
        text=True,
        timeout=30,
    )
    if proc.returncode != 0:
        sys.stderr.write(
            f"error: 'mneme workspace status' failed (rc={proc.returncode}): {proc.stderr.strip()}\n"
        )
        sys.exit(1)
    try:
        return json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        sys.stderr.write(f"error: invalid JSON from 'mneme workspace status': {exc}\n")
        sys.exit(1)


adoc_files = sorted(glob.glob(os.path.join(vault_dir, "*.adoc")))
if not adoc_files:
    sys.stderr.write(f"error: no *.adoc files found in vault directory: {vault_dir}\n")
    sys.exit(1)

# Phase 1: Built-in Hygiene Gate (fail closed before touching Mneme workspace)
records = []
hygiene_failures = []
for fpath in adoc_files:
    basename = os.path.basename(fpath)
    stem = os.path.splitext(basename)[0]
    errs, raw = check_hygiene(fpath)
    digest16 = sha256_bytes(raw)[:16]
    idem_key = f"noble-vault:{stem}:{digest16}"
    if errs:
        hygiene_failures.append((basename, errs))
    records.append(
        {
            "path": fpath,
            "basename": basename,
            "stem": stem,
            "raw": raw,
            "sha256_16": digest16,
            "idem_key": idem_key,
            "status": "hygiene-fail" if errs else "hygiene-ok",
            "doc_id": "-",
            "seq": "-",
        }
    )

if hygiene_failures:
    sys.stderr.write("HYGIENE GATE FAILED (fail-closed; zero Mneme imports executed):\n")
    for basename, errs in hygiene_failures:
        for err in errs:
            sys.stderr.write(f"  - {basename}: {err}\n")
    sys.exit(1)


def print_table(rows: list[dict]) -> None:
    headers = ("FILE", "SHA256(16)", "IDEMPOTENCY KEY", "STATUS", "DOC_ID", "SEQ")
    table_rows = [
        (
            r["basename"],
            r["sha256_16"],
            r["idem_key"],
            r["status"],
            str(r["doc_id"]),
            str(r["seq"]),
        )
        for r in rows
    ]
    widths = [
        max(len(headers[i]), *(len(row[i]) for row in table_rows))
        for i in range(len(headers))
    ]
    fmt = "  ".join(f"{{:<{w}}}" for w in widths)
    sep = "  ".join("-" * w for w in widths)
    print(fmt.format(*headers))
    print(sep)
    for row in table_rows:
        print(fmt.format(*row))


if check_hygiene_only:
    print_table(records)
    print()
    print(
        f"Summary: checked={len(records)} hygiene_passed={len(records)} "
        f"mode=check-hygiene-only"
    )
    sys.exit(0)

# Phase 2: Idempotent Mneme Import Loop
before_status = mneme_status()
prev_seq = int(before_status.get("sequence", 0))
working_noble_dir = os.path.join(workspace, "working", "noble")

imported_count = 0
replayed_count = 0
validated_count = 0

for rec in records:
    basename = rec["basename"]
    logical_path = f"noble/{basename}"
    staged_path = os.path.join(working_noble_dir, basename)

    dir_existed_before = os.path.isdir(working_noble_dir)
    file_existed_before = os.path.exists(staged_path)
    original_bytes = None
    wrote_staged = False

    if dry_run:
        if file_existed_before:
            with open(staged_path, "rb") as fh:
                original_bytes = fh.read()
        if (not file_existed_before) or (original_bytes != rec["raw"]):
            os.makedirs(working_noble_dir, exist_ok=True)
            with open(staged_path, "wb") as fh:
                fh.write(rec["raw"])
            wrote_staged = True
    else:
        os.makedirs(working_noble_dir, exist_ok=True)
        needs_write = True
        if file_existed_before:
            with open(staged_path, "rb") as fh:
                if fh.read() == rec["raw"]:
                    needs_write = False
        if needs_write:
            with open(staged_path, "wb") as fh:
                fh.write(rec["raw"])

    cmd = [
        mneme_bin,
        "document",
        "import",
        "--scope",
        scope,
        "--actor",
        actor,
        "--idempotency-key",
        rec["idem_key"],
    ]
    if dry_run:
        cmd.append("--dry-run")
    cmd.extend([workspace, logical_path])

    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    finally:
        if dry_run and wrote_staged:
            try:
                if file_existed_before and original_bytes is not None:
                    with open(staged_path, "wb") as fh:
                        fh.write(original_bytes)
                elif os.path.exists(staged_path):
                    os.remove(staged_path)
                if not dir_existed_before and os.path.isdir(working_noble_dir):
                    try:
                        os.rmdir(working_noble_dir)
                    except OSError:
                        pass
            except OSError as exc:
                sys.stderr.write(
                    f"warning: failed to restore dry-run staged file {staged_path}: {exc}\n"
                )

    if proc.returncode != 0:
        sys.stderr.write(
            f"error: mneme document import failed for {basename} (rc={proc.returncode}): "
            f"{proc.stderr.strip() or proc.stdout.strip()}\n"
        )
        sys.exit(1)

    try:
        res = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        sys.stderr.write(
            f"error: invalid JSON from mneme document import for {basename}: {exc}\n"
        )
        sys.exit(1)

    if dry_run:
        diags = res.get("diagnostics") or []
        if res.get("valid") is not True or diags:
            sys.stderr.write(
                f"error: mneme dry-run validation failed for {basename}: "
                f"valid={res.get('valid')} diagnostics={diags}\n"
            )
            sys.exit(1)
        rec["status"] = "dry-run-ok"
        rec["doc_id"] = res.get("documentId") or "-"
        rec["seq"] = "-"
        validated_count += 1
    else:
        seq = int(res.get("sequence", 0))
        if seq > prev_seq:
            rec["status"] = "imported"
            prev_seq = seq
            imported_count += 1
        else:
            rec["status"] = "replayed"
            replayed_count += 1
        rec["doc_id"] = res.get("documentId") or "-"
        rec["seq"] = seq

after_status = mneme_status()

if dry_run:
    if (
        after_status.get("revision") != before_status.get("revision")
        or after_status.get("sequence") != before_status.get("sequence")
    ):
        sys.stderr.write(
            "error: dry-run unexpectedly mutated workspace revision or sequence\n"
        )
        sys.exit(1)

print_table(records)
print()
mode = "dry-run" if dry_run else "import"
print(
    f"Summary: mode={mode} files_checked={len(records)} "
    f"imported={imported_count} replayed={replayed_count} validated={validated_count}"
)
print(
    f"Workspace: scope={scope} actor={actor} "
    f"revision={after_status.get('revision')} "
    f"sequence={after_status.get('sequence')} "
    f"records={after_status.get('recordCount')} "
    f"blobs={after_status.get('blobCount')}"
)
PY
