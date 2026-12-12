#!/usr/bin/env python3
"""Pin and check the reviewed Verus properties of `noble-pcc-core`.

`scripts/verify-verus.sh` proves the crate, but a proof of a *weakened*
contract still passes the aggregate gate.  This helper independently pins the
reviewed contract surface (signature, attributes carrying `verus_spec`, and
inline `requires`/`ensures`/`decreases`/`invariant`/`recommends` clauses) for
every named production obligation.  Any source drift is a review event:

    python3 scripts/verus-reviewed-properties.py check \
        --pins scripts/verus-reviewed-properties.json \
        --require lib::elf64_loader::parse_elf64_header ...

Exit codes: 0 match, 2 usage/IO, 10 roster incomplete, 11 roster unexpected,
12 property drift, 13 unextractable source.
"""

import argparse
import json
import os
import re
import sys

SCHEMA = "noble-verus-reviewed-properties/v1"
CLAUSE_KEYWORDS = ("requires", "ensures", "decreases", "invariant", "recommends")
E_ROSTER_INCOMPLETE = 10
E_ROSTER_UNEXPECTED = 11
E_PROPERTY_DRIFT = 12
E_UNEXTRACTABLE = 13


class ExtractionError(Exception):
    pass


def strip_comments_and_strings(text):
    """Blank comments/string bodies so bracket counting sees code only."""
    out = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if ch == "/" and nxt == "/":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "*":
            out.append("  ")
            i += 2
            while i < n and not (text[i] == "*" and i + 1 < n and text[i + 1] == "/"):
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            if i < n:
                out.append("  ")
                i += 2
            continue
        if ch in ('"', "'"):
            quote = ch
            out.append(" ")
            i += 1
            while i < n:
                if text[i] == "\\":
                    out.append("  ")
                    i += 2
                    continue
                if text[i] == quote:
                    out.append(" ")
                    i += 1
                    break
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def strip_comments(text):
    """Blank comments but preserve string literals (contract text is data)."""
    out = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if ch == "/" and nxt == "/":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "*":
            out.append("  ")
            i += 2
            while i < n and not (text[i] == "*" and i + 1 < n and text[i + 1] == "/"):
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            if i < n:
                out.append("  ")
                i += 2
            continue
        if ch in ('"', "'"):
            quote = ch
            out.append(ch)
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    out.append(text[i : i + 2])
                    i += 2
                    continue
                out.append(text[i])
                if text[i] == quote:
                    i += 1
                    break
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def canon(text):
    return re.sub(r"\s+", " ", strip_comments(text)).strip()


_ATTR_START = re.compile(r"^\s*#!?\[")


def collect_preceding_attributes(lines, fn_index):
    """Contiguous outer attributes immediately preceding the fn line."""
    attributes = []
    i = fn_index - 1
    while i >= 0:
        stripped = lines[i].strip()
        if stripped.startswith("///") or stripped.startswith("//!"):
            i -= 1
            continue
        if stripped == "":
            break
        if not _ATTR_START.match(lines[i]) and not stripped.endswith("]"):
            break
        # Walk up to the line that opens this (possibly multi-line) attribute.
        balance = 0
        j = i
        start = None
        while j >= 0:
            code = strip_comments_and_strings(lines[j])
            balance += code.count("]") - code.count("[")
            if balance == 0 and _ATTR_START.match(lines[j]):
                start = j
                break
            j -= 1
        if start is None:
            raise ExtractionError("unbalanced attribute block preceding fn")
        attributes.append("\n".join(lines[start : i + 1]))
        i = start - 1
    attributes.reverse()
    return attributes


def find_param_close(source, fn_start):
    open_index = source.find("(", fn_start)
    if open_index < 0:
        raise ExtractionError("fn without parameter list")
    depth = 0
    i = open_index
    while i < len(source):
        ch = source[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    raise ExtractionError("unbalanced parameter list")


def collect_inline_contract(lines, param_line, param_col_after_close):
    """Return (signature_tail, clauses_dict, body_line_index)."""
    clauses = {keyword: [] for keyword in CLAUSE_KEYWORDS}
    current_keyword = None
    current_lines = []
    signature_tail = []

    def flush():
        nonlocal current_keyword, current_lines
        if current_keyword is not None:
            rendered = canon("\n".join(current_lines))
            if rendered:
                clauses[current_keyword].append(rendered)
        current_keyword = None
        current_lines = []

    remainder = lines[param_line][param_col_after_close:]
    if "{" in strip_comments_and_strings(remainder):
        # Body opens on the signature line: no inline contract clauses.
        signature_tail.append(canon(remainder.split("{", 1)[0]))
        return canon("\n".join(signature_tail)), {
            k: v for k, v in clauses.items() if v
        }, param_line

    line_index = param_line + 1
    while line_index < len(lines):
        stripped = lines[line_index].strip()
        if stripped.startswith("//") or stripped == "":
            line_index += 1
            continue
        if stripped == "{" or stripped.startswith("{ //"):
            flush()
            return canon("\n".join(signature_tail)), {
                k: v for k, v in clauses.items() if v
            }, line_index
        keyword = None
        for candidate in CLAUSE_KEYWORDS:
            if re.match(rf"^{candidate}\b", stripped):
                keyword = candidate
                break
        if keyword is not None:
            flush()
            current_keyword = keyword
            current_lines = [lines[line_index].strip()[len(keyword) :]]
        elif current_keyword is not None:
            current_lines.append(lines[line_index])
        else:
            signature_tail.append(lines[line_index])
        line_index += 1
    raise ExtractionError("no function body opener found")


def extract_function(repo_root, module_files, qualified):
    parts = qualified.split("::")
    if len(parts) != 3 or parts[0] != "lib":
        raise ExtractionError(f"unsupported obligation key `{qualified}`")
    module, name = parts[1], parts[2]
    if module not in module_files:
        raise ExtractionError(
            f"module `{module}` is not a resolvable noble-pcc-core module"
        )
    path = module_files[module]
    rel = os.path.relpath(path, repo_root)
    with open(path, encoding="utf-8") as handle:
        source = handle.read()
    lines = source.splitlines()

    pattern = re.compile(
        rf"^[ \t]*(?:pub(?:\([^)]*\))?\s+)?(?:open\s+|closed\s+)?"
        rf"(?:proof\s+|spec\s+)?fn\s+{re.escape(name)}\b",
        re.MULTILINE,
    )
    matches = list(pattern.finditer(source))
    if not matches:
        raise ExtractionError(f"fn `{name}` not found in {rel}")
    if len(matches) != 1:
        raise ExtractionError(f"fn `{name}` is not unique in {rel}")

    match = matches[0]
    fn_line = source.count("\n", 0, match.start())
    fn_start = source.index("fn", match.start())
    param_close = find_param_close(source, fn_start)
    param_line = source.count("\n", 0, param_close)
    param_col = param_close - (source.rfind("\n", 0, param_close) + 1)

    attributes = collect_preceding_attributes(lines, fn_line)
    signature_tail, clauses, _ = collect_inline_contract(
        lines, param_line, param_col + 1
    )
    # The reviewed signature spans the fn keyword through the parameter list
    # and any return/where tail before the first contract clause, so a
    # parameter or return-type weakening also drifts the pin.
    fn_head = source[match.start() : param_close + 1]
    signature = canon(fn_head + (" " + signature_tail if signature_tail else ""))

    record = {
        "source": rel,
        "signature": signature,
        "attributes": [canon(attribute) for attribute in attributes],
        "requires": clauses.get("requires", []),
        "ensures": clauses.get("ensures", []),
        "decreases": clauses.get("decreases", []),
        "invariant": clauses.get("invariant", []),
        "recommends": clauses.get("recommends", []),
    }
    record["sha256"] = sha256_record(record)
    return record


def sha256_record(record):
    import hashlib

    payload = json.dumps(record, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(payload).hexdigest()


def discover_modules(repo_root):
    src_dir = os.path.join(repo_root, "crates", "noble-pcc-core", "src")
    lib = os.path.join(src_dir, "lib.rs")
    if not os.path.isfile(lib):
        raise ExtractionError(f"missing crate root {lib}")
    text = open(lib, encoding="utf-8").read()
    modules = {}
    for path_match, name in re.findall(
        r'#\[path\s*=\s*"([^"]+)"\][^{]*?\bpub\s+mod\s+(\w+)\s*;', text, re.S
    ):
        modules[name] = os.path.normpath(os.path.join(src_dir, path_match))
    for name in re.findall(r"^\s*pub\s+mod\s+(\w+)\s*;", text, re.M):
        candidate = os.path.join(src_dir, f"{name}.rs")
        if os.path.isfile(candidate) and name not in modules:
            modules[name] = candidate
    return modules


def diff_record(pinned, observed):
    changed = []
    for field in (
        "source",
        "signature",
        "attributes",
        "requires",
        "ensures",
        "decreases",
        "invariant",
        "recommends",
    ):
        if pinned.get(field) != observed.get(field):
            changed.append(
                {
                    "field": field,
                    "pinned": pinned.get(field),
                    "observed": observed.get(field),
                }
            )
    return changed


def read_bytes(path):
    with open(path, "rb") as handle:
        return handle.read()


def load_pins(path):
    try:
        with open(path, encoding="utf-8") as handle:
            pins = json.load(handle)
    except (OSError, json.JSONDecodeError) as err:
        raise SystemExit(f"ERROR: cannot read reviewed-property pins `{path}`: {err}")
    if pins.get("schema") != SCHEMA:
        raise SystemExit(
            f"ERROR: reviewed-property pins schema {pins.get('schema')!r} != {SCHEMA!r}"
        )
    functions = pins.get("functions")
    if not isinstance(functions, dict):
        raise SystemExit("ERROR: reviewed-property pins missing object `functions`")
    return pins


def write_pins(repo_root, required):
    modules = discover_modules(repo_root)
    pins = {
        "schema": SCHEMA,
        "policy": (
            "Reviewed Verus contract surface for the named noble-pcc-core production "
            "obligations. Any drift is a review event: a changed signature, attribute, "
            "requires, ensures, decreases, invariant or recommends clause may weaken a "
            "previously reviewed postcondition. Scope is the contract surface text; "
            "definitions of referenced spec helpers are reviewed in their own source diffs."
        ),
        "functions": {},
    }
    for qualified in required:
        pins["functions"][qualified] = extract_function(repo_root, modules, qualified)
    print(json.dumps(pins, indent=2, sort_keys=True))
    return 0


def check(repo_root, pins_path, required):
    pins = load_pins(pins_path)
    pinned_functions = set(pins["functions"])
    required_set = set(required)
    missing = sorted(required_set - pinned_functions)
    unexpected = sorted(pinned_functions - required_set)
    errors = []
    if missing:
        errors.append(
            {
                "code": "E_VERUS_REVIEWED_ROSTER_INCOMPLETE",
                "missing": missing,
                "detail": "required production obligations have no reviewed-property pin",
            }
        )
    if unexpected:
        errors.append(
            {
                "code": "E_VERUS_REVIEWED_ROSTER_UNEXPECTED",
                "unexpected": unexpected,
                "detail": "pins contain functions outside the required reviewed roster",
            }
        )
    if missing or unexpected:
        print(json.dumps({"status": "roster_error", "errors": errors}, indent=2))
        return E_ROSTER_INCOMPLETE if missing else E_ROSTER_UNEXPECTED

    try:
        modules = discover_modules(repo_root)
    except ExtractionError as err:
        print(
            json.dumps(
                {
                    "status": "unextractable",
                    "errors": [{"code": "E_VERUS_REVIEWED_PROPERTY_UNEXTRACTABLE", "detail": str(err)}],
                },
                indent=2,
            )
        )
        return E_UNEXTRACTABLE

    drifted = []
    unextractable = []
    for qualified in required:
        try:
            observed = extract_function(repo_root, modules, qualified)
        except ExtractionError as err:
            unextractable.append({"function": qualified, "detail": str(err)})
            continue
        pinned = pins["functions"][qualified]
        changes = diff_record(pinned, observed)
        if changes:
            drifted.append(
                {
                    "function": qualified,
                    "pinned_sha256": pinned.get("sha256"),
                    "observed_sha256": observed["sha256"],
                    "changes": changes,
                }
            )
    if unextractable:
        print(
            json.dumps(
                {
                    "status": "unextractable",
                    "errors": [
                        {"code": "E_VERUS_REVIEWED_PROPERTY_UNEXTRACTABLE", **entry}
                        for entry in unextractable
                    ],
                },
                indent=2,
            )
        )
        return E_UNEXTRACTABLE
    if drifted:
        print(
            json.dumps(
                {
                    "status": "drift",
                    "errors": [
                        {
                            "code": "E_VERUS_REVIEWED_PROPERTY_DRIFT",
                            "detail": (
                                "reviewed contract surface changed; a passing aggregate "
                                "proof does not preserve the previously reviewed "
                                "postconditions. Re-review the clauses, then update "
                                "scripts/verus-reviewed-properties.json deliberately."
                            ),
                            "drifted": drifted,
                        }
                    ],
                },
                indent=2,
            )
        )
        return E_PROPERTY_DRIFT
    print(
        json.dumps(
            {
                "status": "match",
                "reviewed_functions": len(required),
                "pins_sha256": __import__("hashlib").sha256(
                    read_bytes(pins_path)
                ).hexdigest(),
            },
            indent=2,
        )
    )
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for name in ("check", "print-pins"):
        cmd = sub.add_parser(name)
        cmd.add_argument("--repo-root", default=".")
        cmd.add_argument("--pins", default="scripts/verus-reviewed-properties.json")
        cmd.add_argument("--require", action="append", default=[])
    args = parser.parse_args(argv)
    required = args.require
    if not required:
        print("ERROR: at least one --require obligation is needed", file=sys.stderr)
        return 2
    if args.command == "print-pins":
        return write_pins(args.repo_root, required)
    return check(args.repo_root, args.pins, required)


if __name__ == "__main__":
    sys.exit(main())
