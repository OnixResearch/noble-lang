#![forbid(unsafe_code)]
//! Mechanized RFC / FIPS / SP-800 Standards Spec Library Registry & Fail-Closed
//! Dossier Correspondence Proof Binding (`r[RFCSPEC-LIB-01]`, `r[RFCSPEC-BIND-01]`,
//! `r[RFCSPEC-GATE-01]`).
//!
//! Enforces fail-closed verification (zero `..` struct wildcards, `#![forbid(unsafe_code)]`,
//! zero `#[allow(...)]`, private-constructor validated witness with zero `Deserialize`/`Default`):
//! - Anchors all 11 shipped crypto and parser standards to
//!   `verification/gpu-lower/proofs/NobleStandardsSpecLib.lean`.
//! - Recomputes `standards_lib_blake3` and `standard_spec_theorem_blake3` from a single
//!   canonicalized in-memory read of `NobleStandardsSpecLib.lean` (zero TOCTOU).
//! - Rejects missing, unknown, tampered, wrong-standard, or non-theorem bindings fail-closed
//!   with `E_DOSSIER_STANDARD_SPEC_UNPROVED`.

use std::fmt;
use std::fs;
use std::path::Path;

use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

use crate::canon::{blake3_domain, canonical_json_of, Hex64};
use crate::identity::IdentityError;
use crate::lean_spec::{canonicalize_lean_source, extract_lean_declarations_indexed};

pub const E_DOSSIER_STANDARD_SPEC_UNPROVED: &str = "E_DOSSIER_STANDARD_SPEC_UNPROVED";

pub const DOMAIN_STANDARDS_SPEC_LIB: &str = "noble-standards-spec-lib/v1";
pub const DOMAIN_STANDARD_SPEC_BINDING: &str = "noble-standard-spec-binding/v1";

pub const STANDARDS_SPEC_LIB_REL_PATH: &str =
    "verification/gpu-lower/proofs/NobleStandardsSpecLib.lean";
pub const STANDARDS_SPEC_LIB_MODULE: &str = "NobleStandardsSpecLib";

const ALL_ZERO_HEX64: &str = "0000000000000000000000000000000000000000000000000000000000000000";

const FORBIDDEN_THEOREM_TOKENS: &[&str] = &[
    "axiom",
    "sorry",
    "admit",
    "native_decide",
    "bv_decide",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
    "ofReduceBool",
    "ofReduceNat",
    "trustCompiler",
    "unsafe",
    "implemented_by",
    "extern",
];

/// Closed category classification for mechanized standard specifications.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StandardCategory {
    Crypto,
    Parser,
}

impl StandardCategory {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Crypto => "crypto",
            Self::Parser => "parser",
        }
    }
}

/// Closed registry of all 11 shipped crypto and parser standards mechanized in
/// `verification/gpu-lower/proofs/NobleStandardsSpecLib.lean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum StandardSpecId {
    #[serde(rename = "rfc8439_chacha20_poly1305")]
    Rfc8439ChaCha20Poly1305,
    #[serde(rename = "blake3")]
    Blake3,
    #[serde(rename = "fips202_sha3_shake256")]
    Fips202Sha3Shake256,
    #[serde(rename = "fips203_mlkem1024")]
    Fips203MlKem1024,
    #[serde(rename = "fips204_mldsa87")]
    Fips204MlDsa87,
    #[serde(rename = "sp800_208_lms_hss")]
    Sp800208LmsHss,
    #[serde(rename = "rfc3629_utf8")]
    Rfc3629Utf8,
    #[serde(rename = "rfc9112_http1")]
    Rfc9112Http1,
    #[serde(rename = "rfc1035_dns")]
    Rfc1035Dns,
    #[serde(rename = "rfc8949_cbor")]
    Rfc8949Cbor,
    #[serde(rename = "x690_asn1_der")]
    X690Asn1Der,
}

struct StandardSpecMeta {
    id: StandardSpecId,
    as_str: &'static str,
    category: StandardCategory,
    standard_ref: &'static str,
    canonical_theorem_name: &'static str,
    default_dossier_filename: &'static str,
    canonical_lean_defs: &'static [&'static str],
    classification_markers: &'static [&'static str],
}

const STANDARD_SPEC_META: &[StandardSpecMeta] = &[
    StandardSpecMeta {
        id: StandardSpecId::Rfc8439ChaCha20Poly1305,
        as_str: "rfc8439_chacha20_poly1305",
        category: StandardCategory::Crypto,
        standard_ref: "IETF RFC 8439",
        canonical_theorem_name:
            "NobleStandardsSpecLib.std_rfc8439_chacha20_poly1305_correspondence",
        default_dossier_filename: "rfc8439-chacha20-poly1305.standard.json",
        canonical_lean_defs: &[
            "chachaQuarterRound",
            "chachaDoubleRound",
            "chacha20Block",
            "chacha20Xor",
            "clampR",
            "poly1305Mac",
            "aeadSeal",
            "aeadOpen",
        ],
        classification_markers: &["rfc8439", "chacha20", "poly1305"],
    },
    StandardSpecMeta {
        id: StandardSpecId::Blake3,
        as_str: "blake3",
        category: StandardCategory::Crypto,
        standard_ref: "BLAKE3 Specification v1",
        canonical_theorem_name: "NobleStandardsSpecLib.std_blake3_correspondence",
        default_dossier_filename: "blake3.standard.json",
        canonical_lean_defs: &[
            "blake3IV",
            "blake3G",
            "blake3Round",
            "blake3PermMsg",
            "blake3Rounds",
            "blake3Compress",
            "blake3CompressBytes",
        ],
        classification_markers: &["blake3"],
    },
    StandardSpecMeta {
        id: StandardSpecId::Fips202Sha3Shake256,
        as_str: "fips202_sha3_shake256",
        category: StandardCategory::Crypto,
        standard_ref: "NIST FIPS 202",
        canonical_theorem_name: "NobleStandardsSpecLib.std_fips202_sha3_shake256_correspondence",
        default_dossier_filename: "fips202-sha3-shake256.standard.json",
        canonical_lean_defs: &[
            "keccakRC",
            "keccakRound",
            "keccakF1600",
            "keccakSponge",
            "sha3_384",
            "sha3_512",
            "shake256",
            "shake256_32",
        ],
        classification_markers: &["fips202", "keccak", "sha3", "shake256"],
    },
    StandardSpecMeta {
        id: StandardSpecId::Fips203MlKem1024,
        as_str: "fips203_mlkem1024",
        category: StandardCategory::Crypto,
        standard_ref: "NIST FIPS 203",
        canonical_theorem_name: "NobleStandardsSpecLib.std_fips203_mlkem1024_correspondence",
        default_dossier_filename: "fips203-mlkem1024.standard.json",
        canonical_lean_defs: &[
            "mlkemQ",
            "mlkemBarrettReduce",
            "mlkemMontReduce",
            "mlkemCompressExact",
            "mlkemCompressFast",
            "mlkemDecompress",
            "mlkemByteDecode12PairChecked",
            "mlkemBaseCaseMultiply",
            "mlkemNttFwdButterfly",
            "mlkemNttInvButterfly",
            "mlkemCtSelectWord",
        ],
        classification_markers: &["mlkem1024", "ml-kem-1024", "fips203"],
    },
    StandardSpecMeta {
        id: StandardSpecId::Fips204MlDsa87,
        as_str: "fips204_mldsa87",
        category: StandardCategory::Crypto,
        standard_ref: "NIST FIPS 204",
        canonical_theorem_name: "NobleStandardsSpecLib.std_fips204_mldsa87_correspondence",
        default_dossier_filename: "fips204-mldsa87.standard.json",
        canonical_lean_defs: &[
            "mldsaQ",
            "mldsaMontReduce",
            "mldsaBarrettReduce",
            "mldsaPower2Round",
            "mldsaDecomposeExact",
            "mldsaDecomposeFast",
            "mldsaHighBits",
            "mldsaLowBits",
            "mldsaMakeHint",
            "mldsaUseHint",
        ],
        classification_markers: &["mldsa87", "ml_dsa87", "ml-dsa-87", "fips204"],
    },
    StandardSpecMeta {
        id: StandardSpecId::Sp800208LmsHss,
        as_str: "sp800_208_lms_hss",
        category: StandardCategory::Crypto,
        standard_ref: "NIST SP 800-208 / RFC 8554",
        canonical_theorem_name: "NobleStandardsSpecLib.std_sp800_208_lms_hss_correspondence",
        default_dossier_filename: "sp800-208-lms-hss.standard.json",
        canonical_lean_defs: &[
            "lmsShakeM32H5",
            "lmotsShakeN32W8",
            "lmotsCksmSum",
            "lmotsChainStep",
            "lmotsChain",
            "lmsMerkleClimb",
            "lmsWellFormed",
            "lmsVerify",
            "hssL2Verify",
        ],
        classification_markers: &[
            "sp800-208",
            "sp800_208",
            "pqc-lms",
            "lms-cnsa2",
            "lms verifier",
        ],
    },
    StandardSpecMeta {
        id: StandardSpecId::Rfc3629Utf8,
        as_str: "rfc3629_utf8",
        category: StandardCategory::Parser,
        standard_ref: "IETF RFC 3629",
        canonical_theorem_name: "NobleStandardsSpecLib.std_rfc3629_utf8_correspondence",
        default_dossier_filename: "rfc3629-utf8.standard.json",
        canonical_lean_defs: &[
            "inByteSpan",
            "utf8StepAt",
            "utf8ValidateFuel",
            "utf8ValidateList",
        ],
        classification_markers: &["rfc3629", "utf8", "utf-8"],
    },
    StandardSpecMeta {
        id: StandardSpecId::Rfc9112Http1,
        as_str: "rfc9112_http1",
        category: StandardCategory::Parser,
        standard_ref: "IETF RFC 9112",
        canonical_theorem_name: "NobleStandardsSpecLib.std_rfc9112_http1_correspondence",
        default_dossier_filename: "rfc9112-http1.standard.json",
        canonical_lean_defs: &[
            "http1InitState",
            "http1StepByte",
            "http1Finalize",
            "http1RunLoop",
            "http1ReqParseSpec",
        ],
        classification_markers: &["rfc9112", "http1", "http/1.1"],
    },
    StandardSpecMeta {
        id: StandardSpecId::Rfc1035Dns,
        as_str: "rfc1035_dns",
        category: StandardCategory::Parser,
        standard_ref: "IETF RFC 1035",
        canonical_theorem_name: "NobleStandardsSpecLib.std_rfc1035_dns_correspondence",
        default_dossier_filename: "rfc1035-dns.standard.json",
        canonical_lean_defs: &[
            "dnsNameStep",
            "dnsWalkNameFuel",
            "dnsDecodeName",
            "dnsParseRecords",
            "dnsWireParseSpec",
        ],
        classification_markers: &["rfc1035", "dns-wire", "dns_wire", "parse-dns", "dns wire"],
    },
    StandardSpecMeta {
        id: StandardSpecId::Rfc8949Cbor,
        as_str: "rfc8949_cbor",
        category: StandardCategory::Parser,
        standard_ref: "IETF RFC 8949 §4.2",
        canonical_theorem_name: "NobleStandardsSpecLib.std_rfc8949_cbor_correspondence",
        default_dossier_filename: "rfc8949-cbor.standard.json",
        canonical_lean_defs: &["stdUlt64Msb", "cborCanonGateSpec", "cborMinCanonVal"],
        classification_markers: &["rfc8949", "cbor"],
    },
    StandardSpecMeta {
        id: StandardSpecId::X690Asn1Der,
        as_str: "x690_asn1_der",
        category: StandardCategory::Parser,
        standard_ref: "ITU-T X.690 DER",
        canonical_theorem_name: "NobleStandardsSpecLib.std_x690_asn1_der_correspondence",
        default_dossier_filename: "x690-asn1-der.standard.json",
        canonical_lean_defs: &["stdUlt64Msb", "asn1DerGateSpec", "derLengthFormCanonical"],
        classification_markers: &["x690", "x.690", "asn1", "asn.1"],
    },
];

/// Classification priority order (mirrors historical precedence: ML-KEM/ML-DSA/LMS before FIPS 202).
const CLASSIFICATION_ORDER: &[StandardSpecId] = &[
    StandardSpecId::Rfc8439ChaCha20Poly1305,
    StandardSpecId::Blake3,
    StandardSpecId::Fips203MlKem1024,
    StandardSpecId::Fips204MlDsa87,
    StandardSpecId::Sp800208LmsHss,
    StandardSpecId::Fips202Sha3Shake256,
    StandardSpecId::Rfc3629Utf8,
    StandardSpecId::Rfc9112Http1,
    StandardSpecId::Rfc1035Dns,
    StandardSpecId::Rfc8949Cbor,
    StandardSpecId::X690Asn1Der,
];

impl StandardSpecId {
    /// Complete ordered list of all 11 shipped standards (6 crypto + 5 parser).
    pub const ALL: &'static [Self] = &[
        Self::Rfc8439ChaCha20Poly1305,
        Self::Blake3,
        Self::Fips202Sha3Shake256,
        Self::Fips203MlKem1024,
        Self::Fips204MlDsa87,
        Self::Sp800208LmsHss,
        Self::Rfc3629Utf8,
        Self::Rfc9112Http1,
        Self::Rfc1035Dns,
        Self::Rfc8949Cbor,
        Self::X690Asn1Der,
    ];

    const fn meta(self) -> &'static StandardSpecMeta {
        let idx = match self {
            Self::Rfc8439ChaCha20Poly1305 => 0,
            Self::Blake3 => 1,
            Self::Fips202Sha3Shake256 => 2,
            Self::Fips203MlKem1024 => 3,
            Self::Fips204MlDsa87 => 4,
            Self::Sp800208LmsHss => 5,
            Self::Rfc3629Utf8 => 6,
            Self::Rfc9112Http1 => 7,
            Self::Rfc1035Dns => 8,
            Self::Rfc8949Cbor => 9,
            Self::X690Asn1Der => 10,
        };
        &STANDARD_SPEC_META[idx]
    }

    pub const fn as_str(self) -> &'static str {
        self.meta().as_str
    }

    pub fn parse_str(raw: &str) -> Result<Self, IdentityError> {
        for entry in STANDARD_SPEC_META {
            if entry.as_str == raw {
                return Ok(entry.id);
            }
        }
        Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!("unrecognized StandardSpecId `{raw}`"),
        ))
    }

    pub const fn category(self) -> StandardCategory {
        self.meta().category
    }

    pub const fn standard_ref(self) -> &'static str {
        self.meta().standard_ref
    }

    /// Exact fully-qualified Lean 4.35 correspondence theorem in `NobleStandardsSpecLib.lean`.
    pub const fn canonical_theorem_name(self) -> &'static str {
        self.meta().canonical_theorem_name
    }

    /// Canonical Lean definitions in `NobleStandardsSpecLib.lean` for this standard's
    /// `behavioral_spec_binding`.
    pub const fn canonical_lean_defs(self) -> &'static [&'static str] {
        self.meta().canonical_lean_defs
    }

    pub const fn default_dossier_filename(self) -> &'static str {
        self.meta().default_dossier_filename
    }
}

impl fmt::Display for StandardSpecId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Wire/input representation of a dossier's mechanized standard-spec correspondence binding.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StandardSpecBindingInput {
    pub standard_id: StandardSpecId,
    pub standard_spec_theorem: String,
    pub standards_lib_module: String,
    pub standards_lib_blake3: String,
    pub standard_spec_theorem_blake3: String,
}

/// Private-constructor validated standard-spec correspondence witness (ZERO `Deserialize`,
/// ZERO `Default`). Can ONLY be constructed by verifying `NobleStandardsSpecLib.lean` on disk.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ValidatedStandardSpecBinding {
    standard_id: StandardSpecId,
    standard_ref: &'static str,
    category: StandardCategory,
    standard_spec_theorem: String,
    standards_lib_module: String,
    standards_lib_blake3: Hex64,
    standard_spec_theorem_blake3: Hex64,
    #[serde(skip)]
    _sealed: (),
}

impl ValidatedStandardSpecBinding {
    pub const fn standard_id(&self) -> StandardSpecId {
        self.standard_id
    }

    pub const fn standard_ref(&self) -> &'static str {
        self.standard_ref
    }

    pub const fn category(&self) -> StandardCategory {
        self.category
    }

    pub fn standard_spec_theorem(&self) -> &str {
        &self.standard_spec_theorem
    }

    pub fn standards_lib_module(&self) -> &str {
        &self.standards_lib_module
    }

    pub fn standards_lib_blake3(&self) -> &Hex64 {
        &self.standards_lib_blake3
    }

    pub fn standard_spec_theorem_blake3(&self) -> &Hex64 {
        &self.standard_spec_theorem_blake3
    }

    pub fn to_input(&self) -> StandardSpecBindingInput {
        StandardSpecBindingInput {
            standard_id: self.standard_id,
            standard_spec_theorem: self.standard_spec_theorem.clone(),
            standards_lib_module: self.standards_lib_module.clone(),
            standards_lib_blake3: self.standards_lib_blake3.as_str().to_string(),
            standard_spec_theorem_blake3: self.standard_spec_theorem_blake3.as_str().to_string(),
        }
    }

    pub fn to_json_value(&self) -> Value {
        let mut map = Map::new();
        map.insert(
            "standard_id".to_string(),
            Value::String(self.standard_id.as_str().to_string()),
        );
        map.insert(
            "standard_spec_theorem".to_string(),
            Value::String(self.standard_spec_theorem.clone()),
        );
        map.insert(
            "standard_spec_theorem_blake3".to_string(),
            Value::String(self.standard_spec_theorem_blake3.as_str().to_string()),
        );
        map.insert(
            "standards_lib_blake3".to_string(),
            Value::String(self.standards_lib_blake3.as_str().to_string()),
        );
        map.insert(
            "standards_lib_module".to_string(),
            Value::String(self.standards_lib_module.clone()),
        );
        Value::Object(map)
    }
}

fn is_lean_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'.'
}

pub(crate) fn contains_bounded_token(
    haystack: &str,
    tok: &str,
    is_word_byte: fn(u8) -> bool,
) -> bool {
    if tok.is_empty() {
        return false;
    }
    let bytes = haystack.as_bytes();
    let tbytes = tok.as_bytes();
    let mut start = 0usize;
    while let Some(pos) = haystack[start..].find(tok) {
        let abs = start + pos;
        let left_ok = abs == 0 || !is_word_byte(bytes[abs - 1]);
        let right_idx = abs + tbytes.len();
        let right_ok = right_idx == bytes.len() || !is_word_byte(bytes[right_idx]);
        if left_ok && right_ok {
            return true;
        }
        start = abs + haystack[abs..].chars().next().map_or(1, char::len_utf8);
    }
    false
}

fn contains_forbidden_proof_token(canonical_src: &str) -> Option<&'static str> {
    let found = FORBIDDEN_THEOREM_TOKENS
        .iter()
        .copied()
        .find(|tok| contains_bounded_token(canonical_src, tok, is_lean_word_byte));
    let has_sorry = matches!(found, Some("sorry") | Some("sorryAx") | Some("admit"));
    let has_axiom = matches!(found, Some("axiom"));
    let has_of_reduce = matches!(
        found,
        Some("Lean.ofReduceBool")
            | Some("Lean.ofReduceNat")
            | Some("ofReduceBool")
            | Some("ofReduceNat")
    );
    let has_native_decide = matches!(found, Some("native_decide") | Some("bv_decide"));
    if noble_verified_cores::dossier_core::check_lean_source_clean(
        has_sorry,
        has_axiom,
        has_of_reduce,
        has_native_decide,
    )
    .is_err()
    {
        return found.or(Some("forbidden_proof_token"));
    }
    found
}

fn read_standards_lib_source(repo_root: &Path) -> Result<String, IdentityError> {
    let resolved_root = fs::canonicalize(repo_root).map_err(|e| {
        IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!(
                "failed to canonicalize repo_root `{}`: {e}",
                repo_root.display()
            ),
        )
    })?;
    let candidate = resolved_root.join(STANDARDS_SPEC_LIB_REL_PATH);
    if !candidate.exists() {
        return Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!("mechanized standards library not found at `{STANDARDS_SPEC_LIB_REL_PATH}`"),
        ));
    }
    let full_path = fs::canonicalize(&candidate).map_err(|e| {
        IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!("failed to canonicalize `{STANDARDS_SPEC_LIB_REL_PATH}`: {e}"),
        )
    })?;
    if !full_path.starts_with(&resolved_root) {
        return Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!("standards library path `{STANDARDS_SPEC_LIB_REL_PATH}` escapes repo_root"),
        ));
    }
    fs::read_to_string(&full_path).map_err(|e| {
        IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!("failed reading `{STANDARDS_SPEC_LIB_REL_PATH}`: {e}"),
        )
    })
}

/// Computes the canonical BLAKE3 digest of `NobleStandardsSpecLib.lean` from its raw source.
pub fn compute_standards_lib_blake3_from_source(source: &str) -> Result<Hex64, IdentityError> {
    let canon = canonicalize_lean_source(source);
    if canon.is_empty() {
        return Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            "NobleStandardsSpecLib.lean is empty after canonicalization",
        ));
    }
    blake3_domain(DOMAIN_STANDARDS_SPEC_LIB, canon.as_bytes()).map_err(|e| {
        IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!("failed to hash NobleStandardsSpecLib.lean: {e}"),
        )
    })
}

/// Computes the canonical BLAKE3 digest of `NobleStandardsSpecLib.lean` from disk.
pub fn compute_standards_lib_blake3(repo_root: &Path) -> Result<Hex64, IdentityError> {
    let src = read_standards_lib_source(repo_root)?;
    compute_standards_lib_blake3_from_source(&src)
}

#[derive(Serialize)]
struct TheoremBindingDigestPayload<'a> {
    canonical_theorem_source: &'a str,
    standard_id: &'a str,
    standard_spec_theorem: &'a str,
    standards_lib_blake3: &'a str,
}

/// Extracts and validates the authoritative correspondence binding for `standard_id` from a
/// single in-memory snapshot of `NobleStandardsSpecLib.lean`.
pub fn extract_standard_spec_binding_from_source(
    standard_id: StandardSpecId,
    source: &str,
) -> Result<ValidatedStandardSpecBinding, IdentityError> {
    let canon_full = canonicalize_lean_source(source);
    if canon_full.is_empty() {
        return Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            "NobleStandardsSpecLib.lean is empty after canonicalization",
        ));
    }
    // Scan the ENTIRE canonicalized `NobleStandardsSpecLib.lean` file (not just the single
    // theorem body) so helper `axiom` / `sorry` / `unsafe` / `implemented_by` / `extern` /
    // `Lean.ofReduceNat` declarations anywhere in the file fail closed!
    if let Some(bad_tok) = contains_forbidden_proof_token(&canon_full) {
        return Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!("{STANDARDS_SPEC_LIB_REL_PATH} contains forbidden token `{bad_tok}`"),
        ));
    }
    let standards_lib_blake3 = blake3_domain(DOMAIN_STANDARDS_SPEC_LIB, canon_full.as_bytes())
        .map_err(|e| {
            IdentityError::new(
                E_DOSSIER_STANDARD_SPEC_UNPROVED,
                format!("failed to hash NobleStandardsSpecLib.lean: {e}"),
            )
        })?;
    let theorem_name = standard_id.canonical_theorem_name();
    let decl_index = extract_lean_declarations_indexed(source);

    if decl_index.duplicate_qualified.contains(theorem_name) {
        return Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!("duplicate correspondence theorem declaration `{theorem_name}` in {STANDARDS_SPEC_LIB_REL_PATH}"),
        ));
    }
    let Some(canon_thm) = decl_index.qualified.get(theorem_name) else {
        return Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!("correspondence theorem `{theorem_name}` missing from {STANDARDS_SPEC_LIB_REL_PATH}"),
        ));
    };
    if !canon_thm.starts_with("theorem ") {
        return Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!(
                "standard-spec binding `{theorem_name}` must be a Lean `theorem`, not `{}`",
                canon_thm.split_whitespace().next().unwrap_or("")
            ),
        ));
    }
    if let Some(bad_tok) = contains_forbidden_proof_token(canon_thm) {
        return Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!("correspondence theorem `{theorem_name}` contains forbidden token `{bad_tok}`"),
        ));
    }

    let payload = TheoremBindingDigestPayload {
        canonical_theorem_source: canon_thm.as_str(),
        standard_id: standard_id.as_str(),
        standard_spec_theorem: theorem_name,
        standards_lib_blake3: standards_lib_blake3.as_str(),
    };
    let canon_json = canonical_json_of(&payload).map_err(|e| {
        IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!("failed canonicalizing standard_spec_binding payload: {e}"),
        )
    })?;
    let theorem_b3 =
        blake3_domain(DOMAIN_STANDARD_SPEC_BINDING, canon_json.as_bytes()).map_err(|e| {
            IdentityError::new(
                E_DOSSIER_STANDARD_SPEC_UNPROVED,
                format!("failed hashing standard_spec_binding payload: {e}"),
            )
        })?;

    Ok(ValidatedStandardSpecBinding {
        standard_id,
        standard_ref: standard_id.standard_ref(),
        category: standard_id.category(),
        standard_spec_theorem: theorem_name.to_string(),
        standards_lib_module: STANDARDS_SPEC_LIB_REL_PATH.to_string(),
        standards_lib_blake3,
        standard_spec_theorem_blake3: theorem_b3,
        _sealed: (),
    })
}

/// Extracts and validates the authoritative correspondence binding for `standard_id` from
/// `repo_root/verification/gpu-lower/proofs/NobleStandardsSpecLib.lean`.
pub fn extract_standard_spec_binding(
    standard_id: StandardSpecId,
    repo_root: &Path,
) -> Result<ValidatedStandardSpecBinding, IdentityError> {
    let source = read_standards_lib_source(repo_root)?;
    extract_standard_spec_binding_from_source(standard_id, &source)
}

fn parse_nonzero_binding_hex64(field: &str, raw: &str) -> Result<Hex64, IdentityError> {
    let parsed = Hex64::parse(raw).map_err(|_| {
        IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!("standard_spec_binding.{field} `{raw}` must be 64 lowercase hex chars"),
        )
    })?;
    if parsed.as_str() == ALL_ZERO_HEX64 {
        return Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!("standard_spec_binding.{field} cannot be the all-zero placeholder"),
        ));
    }
    Ok(parsed)
}

fn require_binding_str_field<'a>(
    obj: &'a Map<String, Value>,
    field: &str,
) -> Result<&'a str, IdentityError> {
    obj.get(field).and_then(Value::as_str).ok_or_else(|| {
        IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!("standard_spec_binding.{field} must be a string"),
        )
    })
}

/// Fail-closed validation of a [`StandardSpecBindingInput`] against on-disk
/// `verification/gpu-lower/proofs/NobleStandardsSpecLib.lean`.
pub fn validate_standard_spec_binding(
    input: &StandardSpecBindingInput,
    repo_root: &Path,
) -> Result<ValidatedStandardSpecBinding, IdentityError> {
    // Exhaustive destructuring (ZERO `..` wildcards!) so any added field is a compile error.
    let StandardSpecBindingInput {
        standard_id,
        standard_spec_theorem,
        standards_lib_module,
        standards_lib_blake3,
        standard_spec_theorem_blake3,
    } = input;

    if standards_lib_module != STANDARDS_SPEC_LIB_REL_PATH {
        return Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!(
                "standard_spec_binding.standards_lib_module `{standards_lib_module}` must equal `{STANDARDS_SPEC_LIB_REL_PATH}`"
            ),
        ));
    }

    let expected_theorem = standard_id.canonical_theorem_name();
    if standard_spec_theorem != expected_theorem {
        return Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!(
                "standard_spec_binding.standard_spec_theorem `{standard_spec_theorem}` does not match canonical theorem `{expected_theorem}` for `{}`",
                standard_id.as_str()
            ),
        ));
    }

    let declared_lib_b3 =
        parse_nonzero_binding_hex64("standards_lib_blake3", standards_lib_blake3)?;
    let declared_thm_b3 =
        parse_nonzero_binding_hex64("standard_spec_theorem_blake3", standard_spec_theorem_blake3)?;

    let authoritative = extract_standard_spec_binding(*standard_id, repo_root)?;

    if declared_lib_b3 != authoritative.standards_lib_blake3 {
        return Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!(
                "standards_lib_blake3 mismatch: dossier declares `{}`, on-disk `{STANDARDS_SPEC_LIB_REL_PATH}` hashes to `{}`",
                declared_lib_b3.as_str(),
                authoritative.standards_lib_blake3.as_str()
            ),
        ));
    }

    if declared_thm_b3 != authoritative.standard_spec_theorem_blake3 {
        return Err(IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            format!(
                "standard_spec_theorem_blake3 mismatch for `{expected_theorem}`: dossier declares `{}`, recomputed `{}`",
                declared_thm_b3.as_str(),
                authoritative.standard_spec_theorem_blake3.as_str()
            ),
        ));
    }

    Ok(authoritative)
}

/// Strict fail-closed JSON parser and validator for `standard_spec_binding`.
/// Rejects unknown fields, missing fields, malformed hashes, unknown theorem names, or
/// on-disk digest divergence with `E_DOSSIER_STANDARD_SPEC_UNPROVED`.
pub fn parse_and_validate_standard_spec_binding_value(
    val: &Value,
    repo_root: &Path,
) -> Result<ValidatedStandardSpecBinding, IdentityError> {
    let obj = val.as_object().ok_or_else(|| {
        IdentityError::new(
            E_DOSSIER_STANDARD_SPEC_UNPROVED,
            "standard_spec_binding must be a JSON object",
        )
    })?;
    for key in obj.keys() {
        if !matches!(
            key.as_str(),
            "standard_id"
                | "standard_spec_theorem"
                | "standards_lib_module"
                | "standards_lib_blake3"
                | "standard_spec_theorem_blake3"
        ) {
            return Err(IdentityError::new(
                E_DOSSIER_STANDARD_SPEC_UNPROVED,
                format!("unknown field `{key}` in standard_spec_binding"),
            ));
        }
    }
    let standard_id = StandardSpecId::parse_str(require_binding_str_field(obj, "standard_id")?)?;
    let input = StandardSpecBindingInput {
        standard_id,
        standard_spec_theorem: require_binding_str_field(obj, "standard_spec_theorem")?.to_string(),
        standards_lib_module: require_binding_str_field(obj, "standards_lib_module")?.to_string(),
        standards_lib_blake3: require_binding_str_field(obj, "standards_lib_blake3")?.to_string(),
        standard_spec_theorem_blake3: require_binding_str_field(
            obj,
            "standard_spec_theorem_blake3",
        )?
        .to_string(),
    };
    validate_standard_spec_binding(&input, repo_root)
}

fn dossier_metadata_haystack(inner: &Value) -> String {
    let mut haystack = String::new();
    for s in [
        inner
            .get("identity")
            .and_then(|i| i.get("spec_sem_id"))
            .and_then(Value::as_str),
        inner.get("title").and_then(Value::as_str),
        inner.get("entry_symbol").and_then(Value::as_str),
        inner.get("requirement_id").and_then(Value::as_str),
    ]
    .into_iter()
    .flatten()
    {
        haystack.push(' ');
        haystack.push_str(&s.to_ascii_lowercase());
    }
    haystack
}

/// Classifies a dossier JSON object into one of the 11 shipped crypto/parser standards if
/// it declares a `standard_id` or matches a shipped standard's `spec_sem_id`/`title`/`entry_symbol`.
pub fn classify_dossier_standard(dossier_or_artifact: &Value) -> Option<StandardSpecId> {
    let inner = dossier_or_artifact
        .get("dossier")
        .filter(|v| v.is_object())
        .unwrap_or(dossier_or_artifact);

    if let Some(raw_id) = inner
        .get("standard_spec_binding")
        .and_then(|b| b.get("standard_id"))
        .and_then(Value::as_str)
        .or_else(|| inner.get("standard_id").and_then(Value::as_str))
    {
        if let Ok(parsed) = StandardSpecId::parse_str(raw_id) {
            return Some(parsed);
        }
    }

    let haystack = dossier_metadata_haystack(inner);
    CLASSIFICATION_ORDER.iter().copied().find(|std_id| {
        std_id
            .meta()
            .classification_markers
            .iter()
            .any(|marker| haystack.contains(marker))
    })
}

fn is_ascii_alpha(b: u8) -> bool {
    b.is_ascii_alphabetic()
}

/// Returns `true` if the dossier belongs to Noble's crypto or parser surface and therefore
/// requires a verified `standard_spec_binding` in release profile (`r[RFCSPEC-GATE-01]`).
pub fn is_crypto_or_parser_dossier(dossier_or_artifact: &Value) -> bool {
    let inner = dossier_or_artifact
        .get("dossier")
        .filter(|v| v.is_object())
        .unwrap_or(dossier_or_artifact);

    if inner.get("standard_spec_required").and_then(Value::as_bool) == Some(true) {
        return true;
    }
    if classify_dossier_standard(dossier_or_artifact).is_some() {
        return true;
    }

    let haystack = dossier_metadata_haystack(inner);

    const SUBSTR_MARKERS: &[&str] = &[
        "crypto",
        "aead",
        "cipher",
        "parser",
        "parse-sem",
        "pqc",
        "sha256",
        "sha-256",
        "sha512",
        "sha-512",
        "ed25519",
        "json",
        "hmac",
        "x25519",
        "ecdsa",
        "eddsa",
        "chacha",
        "poly1305",
        "blake",
        "keccak",
        "utf8",
        "utf-8",
        "http",
        "cbor",
        "asn1",
        "asn.1",
        "x509",
        "x.509",
        "mlkem",
        "mldsa",
    ];
    if SUBSTR_MARKERS.iter().any(|m| haystack.contains(m)) {
        return true;
    }

    const BOUNDED_MARKERS: &[&str] = &[
        "aes", "tls", "rsa", "dns", "der", "kem", "dsa", "lms", "hss",
    ];
    BOUNDED_MARKERS
        .iter()
        .any(|m| contains_bounded_token(&haystack, m, is_ascii_alpha))
}

/// Verifies that all 11 shipped standards exist as valid, axiom-clean correspondence theorems
/// in `verification/gpu-lower/proofs/NobleStandardsSpecLib.lean` from a single file read.
pub fn verify_all_standards_in_library(
    repo_root: &Path,
) -> Result<Vec<ValidatedStandardSpecBinding>, IdentityError> {
    let source = read_standards_lib_source(repo_root)?;
    let mut bindings = Vec::with_capacity(StandardSpecId::ALL.len());
    for &std_id in StandardSpecId::ALL {
        bindings.push(extract_standard_spec_binding_from_source(std_id, &source)?);
    }
    Ok(bindings)
}
