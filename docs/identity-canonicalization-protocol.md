# Noble Identity Canonicalization Protocol (`noble-canon-json/v1`)

> **Status:** Normative specification for Wave 1 Rust porting of `tools/noble-spec-dossier/` and all cross-language (`Rust` / `JS` / `Lean`) content-addressed identity verifiers.
> **Baseline Commit:** `dce28382e39112d20ea936eba43fd411dc05cbe4`
> **Golden Vectors:** [`fixtures/identity-canonicalization-golden.json`](../fixtures/identity-canonicalization-golden.json)
> **Reference Implementations Audited:**
> - `tools/noble-spec-dossier/blake3.mjs` (legacy JS BLAKE3 + canonical JSON)
> - `tools/noble-spec-dossier/dossier.mjs` (4-layer identity + v1/v2 dossiers)
> - `crates/noble-ssa/src/identity.rs` (Rust 4-layer identity + `repr_id`)
> - `crates/noble-ssa/src/ir.rs` (`blake3_domain`)
> - `crates/noble-ssa/src/nssa_merkle.rs`, `crates/noble-ssa/src/sw_merkle_bridge.rs`, `crates/noble-ssa/src/os_roles.rs` (binary Merkle & `SwImportId`)

---

## 1. Scope & Two Identity Encoding Families

Noble uses two strictly separated canonical encoding families, both anchored on domain-separated BLAKE3:

1. **JSON-Canonical Identity Envelopes (`noble-canon-json/v1`)** — used for the 4-layer specification/contract/ABI/certificate hierarchy, representation descriptors, and signed dossiers (`spec_id`, `contract_id`, `abi_id`, `repr_id`, `impl_cert_blake3`, `dossier_blake3`, `subsumption_blake3`, `oracle_vector_blake3`, `diag_blake3`).
2. **Binary Length-Prefixed Merkle Identity (`noble-merkle-ssa/v1`, `noble-sw-import/v2`)** — used inside `crates/noble-ssa` for alpha-normalized `.nssa` IR, `StoreWorld` programs, and `SwImportId`. Binary identities **never** pass through JSON canonicalization.

### 1.1 Domain-Separated BLAKE3 Formula

Every Noble identity hash is defined identically in Rust (`crates/noble-ssa/src/ir.rs:blake3_domain`) and JS (`tools/noble-spec-dossier/blake3.mjs:blake3Domain`):

```text
blake3_domain(domain, payload_bytes) =
    lowercase_hex_64( BLAKE3( utf8(domain) || 0x00 || payload_bytes ) )
```

Normative constraints:
- `domain` MUST be a non-empty valid UTF-8 string containing **no NUL byte (`0x00`)** (otherwise reject with `E_CANON_INVALID_DOMAIN`).
- Output is always 64 lowercase ASCII hexadecimal characters matching `/^[0-9a-f]{64}$/`. Uppercase hex selectors are **rejected**.

### 1.2 Complete Registry of Canonical Domain Tags

| Layer / Role | Domain Tag | Encoding | Canonical Payload Structure |
|---|---|---|---|
| Layer 1 (`spec_id`, legacy v1) | `noble-spec/v1` | JSON | `{"pure_spec_ast":<obj>,"spec_sem_id":<str>}` |
| Layer 1 (`spec_id`, behavioral v2) | `noble-spec/v2` | JSON | `{"behavioral_spec_binding":<obj>,"canonical_behavioral_spec_source":<str>,"pure_spec_ast":<obj>,"spec_sem_id":<str>}` |
| Layer 1 Lean spec binding | `noble-behavioral-spec/v2` | JSON / UTF-8 | `{"defs":[{"canonical_source":<str>,"name":<str>},...],"lean_module":<str>}` (or raw canonical source when inline) |
| Layer 2 (`contract_id`) | `noble-contract/v1` | JSON | `{"capabilities":[...],"oom_success_region":<val\|null>,"ownership":<obj>,"sparse_grades":<obj>,"spec_id":<hex64>,"types":<obj>}` |
| Layer 3 (`abi_id`) | `noble-abi/v1` | JSON | `{"allowed_clobbers":[...],"calling_conv":<str>,"contract_id":<hex64>,"max_stack_bytes":<u53>,"target":<str>}` |
| Representation (`repr_id`) | `noble-repr/v1` | JSON | `{"abstraction_relation":<str>,"dict_op_spec_ids":<obj\|arr>,"layout":<obj\|str>}` |
| Layer 4 (`impl_cert_blake3`) | `noble-impl-cert/v1` | JSON | `{"abi_id":<hex64>,"artifact_blake3":<hex64>,"canonical_tier":<str>,"checker_id":<str>,"core_sem_id":<str>,"isa_required":[...],"residual_assumptions":[...],"target_sem_id":<str>,"verification_tier":<str>}` |
| Dossier envelope (v1 / v2) | `noble-spec-dossier/v1`, `noble-spec-dossier/v2` | JSON | Canonical JSON of dossier object omitting `dossier_blake3` |
| Dossier requirement text | `noble-requirement/v1` | Raw UTF-8 | Raw UTF-8 requirement text |
| Dossier oracle vector | `noble-oracle-vector/v1` | JSON | Canonical JSON of oracle vector object omitting `vector_blake3` |
| Dual-spec agreement | `noble-dual-spec-agreement/v1` | JSON | Canonical JSON of dual-spec agreement summary |
| Subsumption edge | `noble-subsumption/v1` | JSON | Canonical JSON of directional subsumption payload |
| Structured diagnostic | `noble-diag/v1` | JSON | Canonical JSON of diagnostic core omitting `diag_blake3` |
| Alpha-normalized `.nssa` IR | `noble-merkle-ssa/v1` | Binary | Length-prefixed alpha-normalized IR bytes (`crates/noble-ssa/src/nssa_merkle.rs`) |
| Unified `StoreWorld` Merkle | `noble-merkle-ssa/v1:store-world/v2` | Binary | Tag `'W'`, entry-pre digest, body digest, callee edges (`sw_merkle_bridge.rs`) |
| Portable OS `SwImportId` | `noble-sw-import/v2` | Binary | `child_prog_b3[32] \|\| 0x00 \|\| portable_contract_b3[32] \|\| 0x00 \|\| owned_effects_b3[32] \|\| 0x00` (`os_roles.rs`) |

---

## 2. Accepted Domain & Canonical JSON Byte Rules (`noble-canon-json/v1`)

All JSON-canonical identities are serialized to **compact UTF-8 bytes** with deterministic key ordering and a strict, fail-closed accepted domain. Any input outside this domain MUST be rejected with a structured error code — **never** silently rounded, silently dropped, or silently reordered.

### 2.1 Transport & Whitespace

- Input JSON MUST be valid UTF-8 with **no UTF-8 BOM (`0xEF 0xBB 0xBF`)** (`E_CANON_BOM_FORBIDDEN`).
- Arbitrary RFC 8259 insignificant whitespace (`0x20`, `0x09`, `0x0A`, `0x0D`) is accepted when parsing input JSON documents, and **completely stripped** in canonical output.
- Canonical output contains:
  - Zero whitespace outside string literals (no spaces after `,` or `:`, no newlines, no trailing newline).
  - Exact compact RFC 8259 syntax.

### 2.2 Numeric Domain (Exact Safe Integers Only)

JavaScript represents all JSON numbers as IEEE-754 binary64 (`f64`), whereas Rust `serde_json` parses arbitrary `i64`/`u64` integers losslessly. For example, `9007199254740993` (`2^53 + 1`) silently rounds to `9007199254740992` in JS `JSON.parse` while remaining `9007199254740993` in Rust — a catastrophic silent hash divergence.

An audit of all 23 committed dossiers under `tools/noble-spec-dossier/dossiers/` confirms:
- **0 non-integer floats** across all committed dossiers.
- **0 integers outside `[-261888, +8380416]`** across all committed dossiers.

**Normative Rules:**
1. **Safe Signed Integer Range:** Canonical identity JSON numbers MUST be exact integers in the IEEE-754 binary64 exact-integer domain:
   ```text
   -9007199254740991  <=  n  <=  +9007199254740991     (±(2^53 - 1))
   ```
   Any integer outside `[-(2^53 - 1), +(2^53 - 1)]` (including `9007199254740992`, `9007199254740993`, `-9007199254740992`, `u64::MAX`, `i64::MIN`) MUST be **REJECTED** with `E_CANON_UNSAFE_INTEGER`.
   - Values requiring full 64-bit or arbitrary precision (e.g., `u64` masks, addresses, cryptographic constants) MUST be encoded as JSON strings (decimal or lowercase hex, e.g., `"18446744073709551615"` or `"0xffffffffffffffff"`).
2. **No Non-Integer / Floating-Point Numbers:** Any fractional or scientific-notation number (e.g., `1.5`, `0.1`, `1.0`, `1e5`, `1e-5`, `1e20`) MUST be **REJECTED** with `E_CANON_NONINTEGER_NUMBER`.
   - Eliminates `1.0` vs `1` formatting discrepancies and ECMAScript vs Rust `ryu` float stringification edge cases.
3. **Negative Zero (`-0`):** Normalized to canonical integer `0` (preserving exact parity with `blake3.mjs:204` and `identity.rs:63`). Note: `-0.0` (with decimal point) is rejected by rule 2 (`E_CANON_NONINTEGER_NUMBER`); raw integer token `-0` (or in-memory `-0.0` passed from a typed host API) normalizes to `0`.
4. **Non-Finite Numbers (`NaN`, `Infinity`, `-Infinity`):** Always **REJECTED** with `E_CANON_NONFINITE_NUMBER`.
5. **Canonical Integer Formatting:** Base-10 ASCII digits with optional leading `-` for negative values, no leading `+`, no leading zeros except `0` itself, no decimal point, no exponent.

### 2.3 Object Key Ordering & Forbidden Keys

#### Lexicographic Ordering
- All JSON object keys are sorted in **strict ascending UTF-8 byte order** (= ascending Unicode scalar value order = ascending UTF-16 code-unit order for all Basic Multilingual Plane code points `U+0000..=U+FFFF`).

#### Astral (`>= U+10000`) Object Keys
- UTF-8 byte order (`U+E000 < U+FFFF < U+10000`) **differs** from JavaScript UTF-16 code-unit order (`0xD800 < 0xE000`, so `U+10000` sorts *before* `U+E000` in JS `Array.prototype.sort()`).
- **Normative Rule:** Object **keys** containing astral code points (`>= U+10000`) MUST be **REJECTED** with `E_CANON_ASTRAL_OBJECT_KEY`. (Astral code points remain **fully permitted** in JSON string *values*, where key sorting does not apply.)
- With astral keys disallowed, UTF-8 byte order, Unicode scalar order, and UTF-16 code-unit order are **mathematically identical** on every accepted object key!

#### Numeric / Array-Index Object Keys (`{"10":1,"2":2}`)
- In ECMAScript (`[[OwnPropertyKeys]]`, ECMA-262 §10.1.11.1), inserting keys into a plain JS object `out = {}` after `Object.keys(v).sort()` silently reorders all canonical array-index keys (`"0"`, `"1"`, ..., `"4294967294"`) **before** all other keys in ascending *numeric* order (`"2"` before `"10"`, and `"10"` before `"!"`), contradicting Rust `BTreeMap<String, Value>` (`"!"` < `"10"` < `"2"` < `"a"`).
- Audit of all 23 committed dossiers confirms **0 numeric object keys** anywhere in frozen identities.
- **Normative Rule:** Any object key consisting solely of ASCII digits matching `/^[0-9]+$/` (which strictly covers all ECMA-262 array indices `0..=4294967294` plus ambiguous zero-padded numeric keys like `"01"`) MUST be **REJECTED** with `E_CANON_NUMERIC_OBJECT_KEY`.
- Indexed data MUST use JSON arrays `[...]` or non-numeric prefixed keys (e.g., `"slot_2"`, `"slot_10"`).

#### Prototype-Pollution Keys (`__proto__`, `constructor`, `prototype`)
- In JavaScript, `out["__proto__"] = v` on a plain `{}` invokes `Object.prototype.__proto__` setter instead of creating an own property, silently dropping the key from `JSON.stringify(out)` while Rust `serde_json` retains it.
- **Normative Rule:** Object keys `"__proto__"`, `"constructor"`, and `"prototype"` at **any** nesting depth MUST be **REJECTED** with `E_CANON_FORBIDDEN_KEY` (never silently dropped or renamed).

#### Duplicate Object Keys
- Both JS `JSON.parse` and default `serde_json::from_str::<Value>` silently apply last-key-wins on duplicate keys, enabling parser-differential hash smuggling (including escape-aliased duplicates like `{"a":1,"\u0061":2}`).
- **Normative Rule:** Raw JSON parsers implementing `noble-canon-json/v1` MUST use a duplicate-detecting visitor that compares keys **after JSON unescaping** and **REJECTS** any duplicate key within the same object with `E_CANON_DUPLICATE_KEY`.

### 2.4 Strings, Unicode, Surrogate Pairs, and Escaping

1. **Unicode Validity & Surrogates:**
   - All strings MUST decode to valid Unicode scalar values (`U+0000..=U+D7FF` and `U+E000..=U+10FFFF`).
   - Lone UTF-16 surrogates (`\uD800`..`\uDFFF` unpaired, or reversed low-then-high `\uDC00\uD800`) MUST be **REJECTED** with `E_CANON_LONE_SURROGATE`.
   - Valid surrogate pairs in input JSON (e.g., `"\uD83D\uDE80"`) decode to their scalar value (`U+1F680`, `🚀`) and serialize as **unescaped UTF-8 bytes** (`F0 9F 9A 80`).
   - **No Unicode Normalization (NFC/NFD):** Exact code-point sequence is preserved verbatim (`"e\u0301"` != `"\u00e9"`).
2. **Exact Escaping Table (Bit-for-Bit Parity between ES2022 `JSON.stringify` and Rust `serde_json::to_string`):**
   - `U+0008` -> `\b`
   - `U+0009` -> `\t`
   - `U+000A` -> `\n`
   - `U+000C` -> `\f`
   - `U+000D` -> `\r`
   - Other control characters `U+0000..=U+001F` -> lowercase 6-char `\u00xx` (e.g., `\u0000`, `\u001b`, `\u001f`)
   - `U+0022` (`"`) -> `\"`
   - `U+005C` (`\`) -> `\\`
   - `U+002F` (`/`) -> `/` (**NEVER** escaped as `\/`)
   - All other Unicode scalar values `>= U+0020` (including `U+007F`, `U+00A7` `§`, `U+2028`, `U+2029`, `U+2192` `→`, `U+2264` `≤`, `U+1F680` `🚀`) -> emitted verbatim as raw UTF-8 bytes (**NEVER** `\uXXXX`-escaped).

### 2.5 Unknown Fields, `null` vs Missing Fields, and Layer-Specific Rules

1. **Generic Canonical JSON:**
   - Explicit `null` object values are **preserved** (`{"a":null}` != `{}`).
   - In JS host APIs, `undefined` object properties are omitted; `undefined` array elements serialize as `null`. (In JSON text, `undefined` is not valid JSON.)
   - Legacy JS `Uint8Array` helper encoding (`{"__bytes_hex__":"..."}`) and `bigint` helper encoding (`"<decimal>n"`) are host-side JS convenience transforms that already produce ordinary JSON objects/strings on the wire.
2. **Typed Identity Layer Envelopes (`SpecInput`, `ContractInput`, `AbiInput`, `ReprDescriptor`, `ImplCertInput`):**
   - **Unknown Fields:** Strictly **REJECTED** (`#[serde(deny_unknown_fields)]`, error `E_IDENTITY_UNKNOWN_FIELD`) on all typed identity input structs.
   - **Sparse-Grade Invariance (`ContractInput.sparse_grades`):** Top-level entries in `sparse_grades` whose value is `null`, omitted, or an empty object `{}` MUST be stripped before canonicalization so omitting an unmeasured grade dimension produces the **exact same `contract_id`**. Non-object `sparse_grades` (other than `null`) is rejected (`E_IDENTITY_INVALID`).
   - **`ContractInput.oom_success_region`:** Omitted `oom_success_region` normalizes to explicit JSON `null` (`"oom_success_region":null`) and is always present as a key in the canonical `noble-contract/v1` payload.
   - **Set-Valued String Lists (`capabilities`, `allowed_clobbers`, `residual_assumptions`, `isa_required`, `lean_defs`):** Deduplicated and sorted in ascending UTF-8 byte order; empty string elements are rejected (`E_IDENTITY_INVALID`).
   - **`verification_tier` Canonicalization:** New `impl_cert` artifacts MUST emit canonical tier names (`T1_NATIVE_BYTES`, `T1_RTL_HARDWARE`, `T2_PORTABLE_BYTECODE`, `T3_ACCEL_IR`). Legacy aliases (`T2_WASM_BYTECODE`, `T3_GPU_IR`) normalize to their canonical tier name in BOTH `canonical_tier` and `verification_tier` in Rust (`crates/noble-ssa/src/identity.rs:664-667`). *(Historical note: legacy `dossier.mjs:889` preserved the raw alias in `verification_tier` while setting `canonical_tier` to the canonical name; Wave 1 Rust port standardizes on canonical tier names in both fields and rejects raw alias divergence unless explicitly verifying a legacy v1 receipt.)*
   - **Honest Verification Tier & Timing Guards:**
     - `T2_PORTABLE_BYTECODE` and `T3_ACCEL_IR` MUST declare non-empty `residual_assumptions` (otherwise reject `E_CERT_INVALID_STEP`).
     - Non-cycle-deterministic targets (`x86_64`, `aarch64`, `wasm`, `gpu`/`ptx`/`spirv`) MUST NOT attach `exact_cycles_wcet` (reject `E_SUBSUMPTION_VIOLATED`).
     - Non-FPGA/RTL targets MUST NOT attach `lut_budget` or `bram_bytes` (reject `E_SUBSUMPTION_VIOLATED`).

### 2.6 Lean Behavioral Source Canonicalization (`noble-spec/v2`)

For v2 behavioral dossiers (`noble-spec/v2` + `noble-behavioral-spec/v2`), Lean source files referenced via `behavioral_spec_binding` are canonicalized before hashing:
1. Normalize `\r\n` to `\n`.
2. Strip Lean 4 line comments (`-- ...` to newline) and nested block comments (`/- ... -/`, preserving string literals `"..."` and backslash escapes). A top-level closed block comment emits a single ASCII space.
3. Extract top-level column-0 declarations (`def`, `abbrev`, `structure`, `inductive`, `theorem`, `lemma`, `axiom`, `opaque`, `class`, `instance`, with optional `@[...]` / visibility modifiers).
4. Collapse all whitespace runs (`' '`, `'\t'`, `'\n'`, `'\r'`) outside string literals to a single ASCII space `0x20`, and trim leading/trailing spaces.
5. Sort `lean_defs` uniquely in ascending UTF-8 byte order, construct `{"defs":[{"canonical_source":...,"name":...}],"lean_module":...}`, and hash with `blake3_domain("noble-behavioral-spec/v2", canonical_json)`.

---

## 3. Legacy Edge-Case Decision Table (Mandatory for Wave 1 Rust Port)

Every Wave 1 Rust canonicalizer/parser MUST implement this exact decision table and pass every positive and negative vector in [`fixtures/identity-canonicalization-golden.json`](../fixtures/identity-canonicalization-golden.json):

| # | Legacy / Adversarial Input | Legacy JS (`blake3.mjs`) Behavior | Naive Rust (`serde_json`) Behavior | Normative Protocol Decision | Required Error Code |
|---|---|---|---|---|---|
| 1 | `{"10":1,"2":2}` | Emits `{"2":2,"10":1}` (ECMA-262 array-index reorder!) | Emits `{"10":1,"2":2}` (UTF-8 sort) | **REJECT** all all-digit object keys `/^[0-9]+$/` | `E_CANON_NUMERIC_OBJECT_KEY` |
| 2 | `{"__proto__":{"a":1},"b":2}` | Silently drops `"__proto__"` via prototype setter! | Retains `"__proto__"` | **REJECT** `"__proto__"`, `"constructor"`, `"prototype"` at any depth | `E_CANON_FORBIDDEN_KEY` |
| 3 | `{"x":9007199254740993}` | Silently rounds to `9007199254740992`! | Keeps `9007199254740993` | **REJECT** integers outside `[-(2^53-1), +(2^53-1)]` | `E_CANON_UNSAFE_INTEGER` |
| 4 | `{"x":9007199254740992}` | Exact in `f64`, but `Number.isSafeInteger` is `false` | Exact `u64` | **REJECT** (`>= 2^53`, outside safe integer range) | `E_CANON_UNSAFE_INTEGER` |
| 5 | `{"x":1.5}` or `{"x":1.0}` or `{"x":1e5}` | `1.5`, `1`, `100000` (diverges from `1.0` / `ryu`) | `1.5`, `1.0`, `100000.0` | **REJECT** fractional / exponent numbers | `E_CANON_NONINTEGER_NUMBER` |
| 6 | `NaN`, `Infinity`, `-Infinity` | Throws Error | Invalid JSON / error | **REJECT** | `E_CANON_NONFINITE_NUMBER` |
| 7 | `{"z":-0}` | Normalizes to `{"z":0}` | Normalizes `-0.0` to `0` | **NORMALIZE** integer `-0` -> `0` | *(accepted)* |
| 8 | `{"a":1,"a":2}` or `{"a":1,"\u0061":2}` | Silently keeps last (`{"a":2}`) | Silently keeps last (`{"a":2}`) | **REJECT** duplicate keys (post-unescape) | `E_CANON_DUPLICATE_KEY` |
| 9 | `{"s":"\uD800"}` or `{"s":"\uDC00\uD800"}` | Produces invalid UTF-16 / escaped `\ud800` | Parse error | **REJECT** lone / reversed surrogates | `E_CANON_LONE_SURROGATE` |
| 10 | `{"s":"\uD83D\uDE80"}` (valid surrogate pair) | Emits raw UTF-8 `{"s":"🚀"}` | Emits raw UTF-8 `{"s":"🚀"}` | **ACCEPT** as raw UTF-8 scalar `U+1F680` in string values | *(accepted)* |
| 11 | `{"\uE000":1,"\uD83D\uDE80":2}` (astral key) | Sorts `U+1F680` BEFORE `U+E000` (UTF-16 order!) | Sorts `U+E000` BEFORE `U+1F680` (UTF-8 order!) | **REJECT** astral (`>= U+10000`) code points in object keys | `E_CANON_ASTRAL_OBJECT_KEY` |
| 12 | `\uFEFF{"a":1}` (UTF-8 BOM) | `JSON.parse` fails | `serde_json` fails | **REJECT** leading UTF-8 BOM | `E_CANON_BOM_FORBIDDEN` |
| 13 | Empty or NUL-containing domain tag | Empty throws; NUL silently splits domain! | Empty fails; NUL silently splits domain! | **REJECT** empty domain or domain containing `\0` | `E_CANON_INVALID_DOMAIN` |
| 14 | Unknown field on typed Layer 1–4 envelope | Silently ignored by destructuring | Rejected if `#[serde(deny_unknown_fields)]` | **REJECT** unknown fields on typed identity inputs | `E_IDENTITY_UNKNOWN_FIELD` |
| 15 | `sparse_grades: {"max_steps":512,"lut":null,"x":{}}` | Strips `null` and `{}` -> `{"max_steps":512}` | Strips `null` and `{}` -> `{"max_steps":512}` | **NORMALIZE** (sparse-grade invariance) | *(accepted)* |
| 16 | Missing `oom_success_region` vs `null` | Normalizes to `"oom_success_region":null` | Normalizes to `"oom_success_region":null` | **NORMALIZE** omitted `oom_success_region` -> `null` | *(accepted)* |

---

## 4. Implementation Requirements for Wave 1 Rust Port

When porting `tools/noble-spec-dossier/` and tightening `crates/noble-ssa/src/identity.rs` in Wave 1:
1. Parse untrusted JSON identity payloads with a **custom `serde::de::Visitor`** (or streaming token validator) that:
   - Rejects leading BOM (`E_CANON_BOM_FORBIDDEN`).
   - Rejects duplicate keys after unescaping (`E_CANON_DUPLICATE_KEY`).
   - Rejects prototype-pollution keys `"__proto__"`, `"constructor"`, `"prototype"` (`E_CANON_FORBIDDEN_KEY`).
   - Rejects all-digit object keys `/^[0-9]+$/` (`E_CANON_NUMERIC_OBJECT_KEY`).
   - Rejects astral (`>= U+10000`) object keys (`E_CANON_ASTRAL_OBJECT_KEY`).
   - Rejects integers outside `[-(2^53 - 1), +(2^53 - 1)]` (`E_CANON_UNSAFE_INTEGER`) and any fractional/exponent number token (`E_CANON_NONINTEGER_NUMBER`).
   - Normalizes `-0` to `0`.
2. Add `#[serde(deny_unknown_fields)]` to `ContractInput`, `AbiInput`, `ImplCertInput`, and `SpecInput` (matching `ReprDescriptor`).
3. Validate every domain string against `domain.is_empty() || domain.as_bytes().contains(&0)` before invoking `blake3_domain`.
4. Run a Rust integration test directly consuming [`fixtures/identity-canonicalization-golden.json`](../fixtures/identity-canonicalization-golden.json) asserting:
   - **100% bit-for-bit equality** of canonical JSON bytes and BLAKE3 digests on every `positive_vectors`, `four_layer_golden`, and `committed_dossier_vectors` entry.
   - **100% fail-closed rejection** with the exact specified error code on every `negative_vectors` entry.
