#!/usr/bin/env python3
"""Pin and check the reviewed Verus properties of `noble-pcc-core`.

`scripts/verify-verus.sh` proves the crate, but a proof of a *weakened*
contract (or weakened `spec fn` helper or security `pub const`) still passes
the aggregate gate.  This helper independently pins:
  1. Every named production obligation's contract surface (signature, attributes,
     and inline `requires`/`ensures`/`decreases`/`invariant`/`recommends` clauses),
  2. Every production `spec fn` definition (attributes + signature + body), and
  3. Every production `pub const` declaration (attributes + type + value).

Any source drift is a review event:

    python3 scripts/verus-reviewed-properties.py check \
        --pins scripts/verus-reviewed-properties.json \
        --require lib::elf64_loader::parse_elf64_header ...

Exit codes: 0 match, 2 usage/IO, 10 roster incomplete, 11 roster unexpected,
12 property drift, 13 unextractable source.
"""

import argparse
import hashlib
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

# Matches a valid Rust char literal at the current index (never Rust lifetimes like `'a` or `'static`).
_CHAR_LITERAL_RE = re.compile(
    r"'(?:[^'\\\r\n]|\\(?:['\"\\nrt0]|x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]{1,6}\}))'"
)
_IDENT_CONT_RE = re.compile(r"[A-Za-z0-9_]")


class ExtractionError(Exception):
    pass


def _match_raw_string(text, i):
    """If a Rust raw string (`r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`) starts at `i`,
    return `(prefix_len, end_index_exclusive)` else `None`."""
    n = len(text)
    if i > 0 and _IDENT_CONT_RE.match(text[i - 1]):
        return None
    prefix_len = 0
    if text[i] == "r":
        prefix_len = 1
    elif text[i] in ("b", "c") and i + 1 < n and text[i + 1] == "r":
        prefix_len = 2
    else:
        return None
    j = i + prefix_len
    hashes = 0
    while j < n and text[j] == "#":
        hashes += 1
        j += 1
    if j >= n or text[j] != '"':
        return None
    j += 1
    closing = '"' + ("#" * hashes)
    end = text.find(closing, j)
    if end < 0:
        return (prefix_len, n)
    return (prefix_len, end + len(closing))


def _blank_preserving_newlines(segment):
    return "".join("\n" if ch == "\n" else " " for ch in segment)


def _lex_rust(text, blank_strings):
    """Rust-aware comment (nested `/* ... */` and `//`) and string/char lexer.

    Always preserves exact character length (`len(out) == len(text)`) and newline
    positions so byte/char offsets map 1-for-1 back to `text`.
    Never treats Rust lifetimes (`'a`, `'static`, `'_`, `'label:`) as quoted strings.
    """
    out = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        # Line comment `// ...`
        if ch == "/" and nxt == "/":
            start = i
            while i < n and text[i] != "\n":
                i += 1
            out.append(" " * (i - start))
            continue

        # Nested block comment `/* ... /* ... */ ... */`
        if ch == "/" and nxt == "*":
            start = i
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "*":
                    depth += 1
                    i += 2
                elif text[i] == "*" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            out.append(_blank_preserving_newlines(text[start:i]))
            continue

        # Raw string literal `r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`
        raw = _match_raw_string(text, i)
        if raw is not None:
            _, end = raw
            seg = text[i:end]
            out.append(_blank_preserving_newlines(seg) if blank_strings else seg)
            i = end
            continue

        # Normal / byte / C string literal `"..."` (note: `b` or `c` prefix already emitted as code)
        if ch == '"':
            start = i
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if text[i] == '"':
                    i += 1
                    break
                i += 1
            seg = text[start:i]
            out.append(_blank_preserving_newlines(seg) if blank_strings else seg)
            continue

        # Char literal `'x'`, `'\n'`, `'\x7f'`, `'\u{1234}'` (never lifetimes `'a` / `'static`)
        if ch == "'":
            cm = _CHAR_LITERAL_RE.match(text, i)
            if cm is not None:
                seg = cm.group(0)
                out.append((" " * len(seg)) if blank_strings else seg)
                i = cm.end()
                continue

        out.append(ch)
        i += 1
    result = "".join(out)
    assert len(result) == len(text)
    return result


def strip_comments_and_strings(text):
    """Blank comments and string/char bodies so bracket counting sees code only."""
    return _lex_rust(text, blank_strings=True)


def strip_comments(text):
    """Blank comments (including nested `/* ... */`) while preserving strings/chars."""
    return _lex_rust(text, blank_strings=False)


def canon(text):
    return re.sub(r"\s+", " ", strip_comments(text)).strip()


def _find_matching_delim(stripped, open_pos, open_ch, close_ch):
    depth = 0
    i = open_pos
    n = len(stripped)
    while i < n:
        ch = stripped[i]
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return i
        i += 1
    raise ExtractionError(f"unbalanced `{open_ch}`..`{close_ch}` starting at offset {open_pos}")


def strip_test_modules(source, stripped=None):
    """Blank out `#[cfg(test)]` / `#[cfg(all(test, ...))]` `mod ... { ... }` items
    preserving exact character offsets and newlines."""
    if stripped is None:
        stripped = strip_comments_and_strings(source)
    cfg_test_re = re.compile(
        r"^[ \t]*#\[cfg\((?:test|all\(\s*test\b(?:\([^)]*\)|[^)])*\))\)\]",
        re.MULTILINE,
    )
    chars_src = list(source)
    chars_str = list(stripped)
    n = len(source)
    pos = 0
    while True:
        m = cfg_test_re.search(stripped, pos)
        if m is None:
            break
        # Scan past any additional attributes/whitespace to find `mod <ident> {`
        scan = m.end()
        mod_match = re.match(
            r"(?:\s*#\[[^\]]*\])*\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+\w+\s*\{",
            stripped[scan:],
        )
        if mod_match is None:
            pos = m.end()
            continue
        brace_open = scan + mod_match.end() - 1
        brace_close = _find_matching_delim(stripped, brace_open, "{", "}")
        for idx in range(m.start(), min(brace_close + 1, n)):
            if chars_src[idx] != "\n":
                chars_src[idx] = " "
                chars_str[idx] = " "
        pos = brace_close + 1
    return "".join(chars_src), "".join(chars_str)


_ATTR_START = re.compile(r"^\s*#!?\[")


def collect_preceding_attributes(lines, fn_index):
    """Contiguous outer attributes immediately preceding an item line.

    Skips blank lines and `//` comments so blank-line-separated outer attributes
    (e.g., `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` followed by a blank
    line before `pub fn`) are always captured.
    """
    attributes = []
    i = fn_index - 1
    while i >= 0:
        stripped = lines[i].strip()
        if stripped == "" or stripped.startswith("//"):
            i -= 1
            continue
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
            raise ExtractionError("unbalanced attribute block preceding item")
        attributes.append("\n".join(lines[start : i + 1]))
        i = start - 1
    attributes.reverse()
    return attributes


def find_param_close(stripped_source, fn_start):
    open_index = stripped_source.find("(", fn_start)
    if open_index < 0:
        raise ExtractionError("fn without parameter list")
    return _find_matching_delim(stripped_source, open_index, "(", ")")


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
    stripped_rem = strip_comments_and_strings(remainder)
    if "{" in stripped_rem:
        brace_idx = stripped_rem.index("{")
        signature_tail.append(canon(remainder[:brace_idx]))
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


def _blank_impl_bodies(stripped):
    """Return a copy of `stripped` with `impl ... { ... }` bodies blanked out
    (preserving exact offsets) so top-level free-fn search never collides with
    inherent or trait `impl` methods of the same name."""
    impl_re = re.compile(r"^[ \t]*(?:unsafe\s+)?impl\b", re.MULTILINE)
    chars = list(stripped)
    n = len(stripped)
    pos = 0
    while True:
        m = impl_re.search(stripped, pos)
        if m is None:
            break
        # Scan to top-level `{` opening the impl block
        i = m.end()
        paren = 0
        bracket = 0
        angle = 0
        brace_open = None
        while i < n:
            ch = stripped[i]
            if ch == "(":
                paren += 1
            elif ch == ")":
                paren -= 1
            elif ch == "[":
                bracket += 1
            elif ch == "]":
                bracket -= 1
            elif ch == "<":
                angle += 1
            elif ch == ">":
                if i > 0 and stripped[i - 1] == "-":
                    i += 1
                    continue
                if angle > 0:
                    angle -= 1
            elif ch == "{" and paren == 0 and bracket == 0 and angle == 0:
                brace_open = i
                break
            elif ch == ";" and paren == 0 and bracket == 0 and angle == 0:
                break
            i += 1
        if brace_open is None:
            pos = m.end()
            continue
        brace_close = _find_matching_delim(stripped, brace_open, "{", "}")
        for idx in range(brace_open, min(brace_close + 1, n)):
            if chars[idx] != "\n":
                chars[idx] = " "
        pos = brace_close + 1
    return "".join(chars)


def _find_impl_block_spans_for_type(stripped, type_name):
    """Return list of `(brace_open, brace_close)` spans for all inherent or trait
    `impl` blocks whose self type is `type_name`."""
    impl_re = re.compile(r"^[ \t]*(?:unsafe\s+)?impl\b", re.MULTILINE)
    spans = []
    n = len(stripped)
    pos = 0
    while True:
        m = impl_re.search(stripped, pos)
        if m is None:
            break
        i = m.end()
        paren = 0
        bracket = 0
        angle = 0
        brace_open = None
        while i < n:
            ch = stripped[i]
            if ch == "(":
                paren += 1
            elif ch == ")":
                paren -= 1
            elif ch == "[":
                bracket += 1
            elif ch == "]":
                bracket -= 1
            elif ch == "<":
                angle += 1
            elif ch == ">":
                if i > 0 and stripped[i - 1] == "-":
                    i += 1
                    continue
                if angle > 0:
                    angle -= 1
            elif ch == "{" and paren == 0 and bracket == 0 and angle == 0:
                brace_open = i
                break
            elif ch == ";" and paren == 0 and bracket == 0 and angle == 0:
                break
            i += 1
        if brace_open is None:
            pos = m.end()
            continue
        brace_close = _find_matching_delim(stripped, brace_open, "{", "}")
        header = stripped[m.end() : brace_open]
        # Drop `where ...` clause before identifying self type
        header_no_where = re.split(r"\bwhere\b", header, maxsplit=1)[0]
        # For `impl Trait for Type`, self type follows `for`; otherwise it's the target type.
        if re.search(r"\bfor\b", header_no_where):
            self_ty_part = re.split(r"\bfor\b", header_no_where, maxsplit=1)[1]
        else:
            self_ty_part = header_no_where
        # Strip leading generics `<...>` and trailing generics `<...>`
        self_ty_clean = re.sub(r"<[^>]*>", " ", self_ty_part).strip()
        # Take the final path segment identifier
        ident_matches = re.findall(r"\b(\w+)\b", self_ty_clean)
        if ident_matches and ident_matches[-1] == type_name:
            spans.append((brace_open, brace_close))
        pos = brace_close + 1
    return spans


def extract_function(repo_root, module_files, qualified):
    parts = qualified.split("::")
    if len(parts) not in (3, 4) or parts[0] != "lib":
        raise ExtractionError(f"unsupported obligation key `{qualified}`")
    module = parts[1]
    if module not in module_files:
        raise ExtractionError(
            f"module `{module}` is not a resolvable noble-pcc-core module"
        )
    path = module_files[module]
    rel = os.path.relpath(path, repo_root)
    with open(path, encoding="utf-8") as handle:
        raw_source = handle.read()
    source, stripped = strip_test_modules(raw_source)
    lines = source.splitlines()

    if len(parts) == 3:
        name = parts[2]
        search_text = _blank_impl_bodies(stripped)
        pattern = re.compile(
            rf"^[ \t]*(?:pub(?:\([^)]*\))?\s+)?(?:open\s+|closed\s+)?"
            rf"(?:broadcast\s+)?(?:proof\s+|spec\s+|const\s+)?fn\s+{re.escape(name)}\b",
            re.MULTILINE,
        )
        matches = list(pattern.finditer(search_text))
    else:
        type_name, name = parts[2], parts[3]
        impl_spans = _find_impl_block_spans_for_type(stripped, type_name)
        if not impl_spans:
            raise ExtractionError(f"impl `{type_name}` not found in {rel}")
        pattern = re.compile(
            rf"^[ \t]*(?:pub(?:\([^)]*\))?\s+)?(?:open\s+|closed\s+)?"
            rf"(?:broadcast\s+)?(?:proof\s+|spec\s+|const\s+)?fn\s+{re.escape(name)}\b",
            re.MULTILINE,
        )
        matches = []
        for lo, hi in impl_spans:
            for m in pattern.finditer(stripped, lo + 1, hi):
                matches.append(m)

    if not matches:
        raise ExtractionError(f"fn `{qualified}` not found in {rel}")
    if len(matches) != 1:
        raise ExtractionError(f"fn `{qualified}` is not unique in {rel}")

    match = matches[0]
    fn_line = source.count("\n", 0, match.start())
    fn_start = stripped.index("fn", match.start())
    param_close = find_param_close(stripped, fn_start)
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


def extract_spec_fns(repo_root, module_files):
    """Extract and pin every production `spec fn` definition (including body)
    across all reviewed modules so weakening a spec helper fails closed."""
    spec_pattern = re.compile(
        r"^[ \t]*(?:pub(?:\([^)]*\))?\s+)?(?:open\s+|closed\s+)?spec\s+fn\s+(\w+)\b",
        re.MULTILINE,
    )
    records = {}
    for module in sorted(module_files):
        path = module_files[module]
        rel = os.path.relpath(path, repo_root)
        with open(path, encoding="utf-8") as handle:
            raw_source = handle.read()
        source, stripped = strip_test_modules(raw_source)
        lines = source.splitlines()
        for match in spec_pattern.finditer(stripped):
            name = match.group(1)
            key = f"lib::{module}::{name}"
            if key in records:
                raise ExtractionError(f"spec fn `{name}` is not unique in {rel}")
            fn_line = source.count("\n", 0, match.start())
            fn_start = stripped.index("fn", match.start())
            param_close = find_param_close(stripped, fn_start)
            # Find opening `{` of body or `;` for uninterpreted spec fn,
            # tracking `()` and `[]` nesting depth so `{ ... }` inside
            # `decreases (...)` / `recommends (...)` clauses never truncates the body.
            i = param_close + 1
            n = len(stripped)
            paren_depth = 0
            bracket_depth = 0
            brace_open = None
            semi_pos = None
            end_pos = None
            while i < n:
                ch = stripped[i]
                if ch == "(":
                    paren_depth += 1
                elif ch == ")":
                    paren_depth -= 1
                elif ch == "[":
                    bracket_depth += 1
                elif ch == "]":
                    bracket_depth -= 1
                elif paren_depth == 0 and bracket_depth == 0:
                    if ch == "{":
                        candidate_end = _find_matching_delim(stripped, i, "{", "}")
                        # Also skip unparenthesized `if ... { ... } else { ... }` in `decreases`/`recommends`
                        tail = stripped[candidate_end + 1 :].lstrip()
                        if re.match(r"^(?:else\b|,)", tail):
                            i = candidate_end + 1
                            continue
                        brace_open = i
                        end_pos = candidate_end
                        break
                    if ch == ";":
                        semi_pos = i
                        end_pos = i
                        break
                i += 1
            if end_pos is None:
                raise ExtractionError(f"spec fn `{name}` in {rel} has no body or terminator")
            attributes = collect_preceding_attributes(lines, fn_line)
            definition = canon(source[match.start() : end_pos + 1])
            record = {
                "source": rel,
                "attributes": [canon(attribute) for attribute in attributes],
                "definition": definition,
            }
            record["sha256"] = sha256_record(record)
            records[key] = record
    return records


def extract_pub_consts(repo_root, module_files):
    """Extract and pin every production `pub const` declaration across all
    reviewed modules so weakening a security bound/flag fails closed."""
    const_pattern = re.compile(
        r"^[ \t]*pub(?:\([^)]*\))?\s+const\s+([A-Z0-9_]+)\s*:",
        re.MULTILINE,
    )
    records = {}
    for module in sorted(module_files):
        path = module_files[module]
        rel = os.path.relpath(path, repo_root)
        with open(path, encoding="utf-8") as handle:
            raw_source = handle.read()
        source, stripped = strip_test_modules(raw_source)
        lines = source.splitlines()
        for match in const_pattern.finditer(stripped):
            name = match.group(1)
            key = f"lib::{module}::{name}"
            if key in records:
                raise ExtractionError(f"pub const `{name}` is not unique in {rel}")
            const_line = source.count("\n", 0, match.start())
            # Scan to terminating `;` at bracket depth 0
            depth = 0
            i = match.end()
            n = len(stripped)
            semi_pos = None
            while i < n:
                ch = stripped[i]
                if ch in "([{":
                    depth += 1
                elif ch in ")]}":
                    depth -= 1
                elif ch == ";" and depth == 0:
                    semi_pos = i
                    break
                i += 1
            if semi_pos is None:
                raise ExtractionError(f"pub const `{name}` in {rel} missing `;` terminator")
            attributes = collect_preceding_attributes(lines, const_line)
            declaration = canon(source[match.start() : semi_pos + 1])
            record = {
                "source": rel,
                "attributes": [canon(attribute) for attribute in attributes],
                "declaration": declaration,
            }
            record["sha256"] = sha256_record(record)
            records[key] = record
    return records


def sha256_record(record):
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


def diff_record(pinned, observed, fields):
    changed = []
    for field in fields:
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
    for section in ("functions", "spec_fns", "consts"):
        if not isinstance(pins.get(section), dict):
            raise SystemExit(f"ERROR: reviewed-property pins missing object `{section}`")
    return pins


def write_pins(repo_root, required):
    modules = discover_modules(repo_root)
    pins = {
        "schema": SCHEMA,
        "policy": (
            "Reviewed Verus contract surface, spec-function bodies, and security "
            "constants for noble-pcc-core and noble-pcc-elf-core. Any drift in a "
            "function contract, spec fn body, or pub const value is a review event "
            "and fails closed until deliberately re-reviewed and re-pinned."
        ),
        "functions": {},
        "spec_fns": extract_spec_fns(repo_root, modules),
        "consts": extract_pub_consts(repo_root, modules),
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
        observed_specs = extract_spec_fns(repo_root, modules)
        observed_consts = extract_pub_consts(repo_root, modules)
    except ExtractionError as err:
        print(
            json.dumps(
                {
                    "status": "unextractable",
                    "errors": [
                        {
                            "code": "E_VERUS_REVIEWED_PROPERTY_UNEXTRACTABLE",
                            "detail": str(err),
                        }
                    ],
                },
                indent=2,
            )
        )
        return E_UNEXTRACTABLE

    # Check spec_fn and pub const rosters fail-closed.
    for section, observed_map in (("spec_fns", observed_specs), ("consts", observed_consts)):
        pinned_keys = set(pins[section])
        observed_keys = set(observed_map)
        sec_missing = sorted(observed_keys - pinned_keys)
        sec_unexpected = sorted(pinned_keys - observed_keys)
        if sec_missing:
            errors.append(
                {
                    "code": "E_VERUS_REVIEWED_ROSTER_INCOMPLETE",
                    "section": section,
                    "missing": sec_missing,
                    "detail": f"production `{section}` have no reviewed-property pin",
                }
            )
        if sec_unexpected:
            errors.append(
                {
                    "code": "E_VERUS_REVIEWED_ROSTER_UNEXPECTED",
                    "section": section,
                    "unexpected": sec_unexpected,
                    "detail": f"pins contain stale `{section}` not present in source",
                }
            )
    if errors:
        has_missing = any(e["code"] == "E_VERUS_REVIEWED_ROSTER_INCOMPLETE" for e in errors)
        print(json.dumps({"status": "roster_error", "errors": errors}, indent=2))
        return E_ROSTER_INCOMPLETE if has_missing else E_ROSTER_UNEXPECTED

    drifted = []
    unextractable = []
    fn_fields = (
        "source",
        "signature",
        "attributes",
        "requires",
        "ensures",
        "decreases",
        "invariant",
        "recommends",
    )
    for qualified in required:
        try:
            observed = extract_function(repo_root, modules, qualified)
        except ExtractionError as err:
            unextractable.append({"function": qualified, "detail": str(err)})
            continue
        pinned = pins["functions"][qualified]
        changes = diff_record(pinned, observed, fn_fields)
        if changes:
            drifted.append(
                {
                    "function": qualified,
                    "pinned_sha256": pinned.get("sha256"),
                    "observed_sha256": observed["sha256"],
                    "changes": changes,
                }
            )

    for key in sorted(observed_specs):
        pinned = pins["spec_fns"][key]
        observed = observed_specs[key]
        changes = diff_record(pinned, observed, ("source", "attributes", "definition"))
        if changes:
            drifted.append(
                {
                    "spec_fn": key,
                    "pinned_sha256": pinned.get("sha256"),
                    "observed_sha256": observed["sha256"],
                    "changes": changes,
                }
            )

    for key in sorted(observed_consts):
        pinned = pins["consts"][key]
        observed = observed_consts[key]
        changes = diff_record(pinned, observed, ("source", "attributes", "declaration"))
        if changes:
            drifted.append(
                {
                    "const": key,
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
                                "reviewed contract surface, spec fn body, or security "
                                "constant changed; a passing aggregate proof does not "
                                "preserve the previously reviewed properties. Re-review "
                                "the clauses, then update scripts/verus-reviewed-properties.json "
                                "deliberately."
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
                "reviewed_spec_fns": len(observed_specs),
                "reviewed_consts": len(observed_consts),
                "pins_sha256": hashlib.sha256(read_bytes(pins_path)).hexdigest(),
            },
            indent=2,
        )
    )
    return 0


def load_required_funcs_from_verify_script(repo_root):
    """Extract the `REQUIRED_FUNCS=(...)` array from `scripts/verify-verus.sh`."""
    script_path = os.path.join(repo_root, "scripts", "verify-verus.sh")
    if not os.path.isfile(script_path):
        raise SystemExit(f"ERROR: missing {script_path}")
    text = open(script_path, encoding="utf-8").read()
    m = re.search(r"REQUIRED_FUNCS=\((.*?)\n\)", text, re.S)
    if m is None:
        raise SystemExit(f"ERROR: could not parse REQUIRED_FUNCS from {script_path}")
    funcs = re.findall(r'"(lib::[^"]+)"', m.group(1))
    if not funcs:
        raise SystemExit(f"ERROR: empty REQUIRED_FUNCS in {script_path}")
    return funcs


def main(argv=None):
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    # Support convenience shorthand `verus-reviewed-properties.py --check [...]`
    # alongside the explicit `check` / `print-pins` / `strip-comments` subcommands.
    if raw_argv and raw_argv[0] == "--check":
        raw_argv = ["check"] + raw_argv[1:]
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for name in ("check", "print-pins"):
        cmd = sub.add_parser(name)
        cmd.add_argument("--repo-root", default=".")
        cmd.add_argument("--pins", default="scripts/verus-reviewed-properties.json")
        cmd.add_argument("--require", action="append", default=[])
    strip_cmd = sub.add_parser("strip-comments")
    strip_cmd.add_argument("path")
    strip_cmd.add_argument("--blank-strings", action="store_true")
    args = parser.parse_args(raw_argv)
    if args.command == "strip-comments":
        with open(args.path, encoding="utf-8") as handle:
            src = handle.read()
        out = strip_comments_and_strings(src) if args.blank_strings else strip_comments(src)
        sys.stdout.write(out)
        return 0
    required = args.require
    if not required:
        required = load_required_funcs_from_verify_script(args.repo_root)
    if args.command == "print-pins":
        return write_pins(args.repo_root, required)
    return check(args.repo_root, args.pins, required)


if __name__ == "__main__":
    sys.exit(main())
