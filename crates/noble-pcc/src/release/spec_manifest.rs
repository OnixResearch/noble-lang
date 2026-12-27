use super::{check::decode_strict_lower_hex_32, custody::ReleaseDenial, dn, hex32, RRes};
use crate::{
    pqc_lms::*,
    strict_json::{
        map_decode_err, parse_strict_json_object, DecodeObj, DecodeObjError, StrictJsonError,
    },
};
use alloc::{borrow::ToOwned, string::String, vec::Vec};
use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::spec_api::*;
pub use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::spec_pub::*;
pub use noble_ssa_ast::SwImportId;
use noble_verify_core::ports::JsonWriter;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type B3 = [u8; 32];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_MANIFEST_SIGNATURE_MALFORMED: &'static str = "E_MANIFEST_SIGNATURE_MALFORMED";

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HardeningPolicy {
    pub require_pku_no_wrpkru: bool,
    pub require_constant_time: bool,
    pub require_zero_indirect_gadgets: bool,
    pub require_spectre_v1_slh: bool,
    pub require_w_xor_x: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl HardeningPolicy {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn strict_all() -> Self {
        Self {
            require_pku_no_wrpkru: true,
            require_constant_time: true,
            require_zero_indirect_gadgets: true,
            require_spectre_v1_slh: true,
            require_w_xor_x: true,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    const fn bits(self) -> [bool; 5] {
        let Self {
            require_pku_no_wrpkru,
            require_constant_time,
            require_zero_indirect_gadgets,
            require_spectre_v1_slh,
            require_w_xor_x,
        } = self;
        [
            require_pku_no_wrpkru,
            require_constant_time,
            require_zero_indirect_gadgets,
            require_spectre_v1_slh,
            require_w_xor_x,
        ]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_json_obj(obj: DecodeObj<'_>) -> Result<Self, DecodeObjError> {
        let allowed: [&str; 5] = [
            "require_pku_no_wrpkru",
            "require_constant_time",
            "require_zero_indirect_gadgets",
            "require_spectre_v1_slh",
            "require_w_xor_x",
        ];
        obj.check_keys(&allowed)?;
        Ok(Self {
            require_pku_no_wrpkru: obj.bool_val("require_pku_no_wrpkru")?,
            require_constant_time: obj.bool_val("require_constant_time")?,
            require_zero_indirect_gadgets: obj.bool_val("require_zero_indirect_gadgets")?,
            require_spectre_v1_slh: obj.bool_val("require_spectre_v1_slh")?,
            require_w_xor_x: obj.bool_val("require_w_xor_x")?,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json_field(&self, key: &str, w: &mut JsonWriter) {
        w.field_begin_obj(key);
        w.field_bool("require_pku_no_wrpkru", self.require_pku_no_wrpkru);
        w.field_bool("require_constant_time", self.require_constant_time);
        w.field_bool(
            "require_zero_indirect_gadgets",
            self.require_zero_indirect_gadgets,
        );
        w.field_bool("require_spectre_v1_slh", self.require_spectre_v1_slh);
        w.field_bool("require_w_xor_x", self.require_w_xor_x);
        w.end_obj();
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ManifestDisplayMetadata {
    pub label: Option<String>,
    pub notes: Option<String>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ManifestDisplayMetadata {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_json_obj(obj: DecodeObj<'_>) -> Result<Self, DecodeObjError> {
        let allowed: [&str; 2] = ["label", "notes"];
        obj.check_keys(&allowed)?;
        Ok(Self {
            label: obj.opt_string("label")?,
            notes: obj.opt_string("notes")?,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json_field(&self, key: &str, w: &mut JsonWriter) {
        w.field_begin_obj(key);
        let l = match &self.label {
            Some(s) => Some(s.as_str()),
            None => None,
        };
        let n = match &self.notes {
            Some(s) => Some(s.as_str()),
            None => None,
        };
        w.field_opt_str("label", l, false);
        w.field_opt_str("notes", n, false);
        w.end_obj();
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UntrustedSpecProfileManifest {
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub semantics_closure_blake3: String,
    pub target_theorem_ast_blake3: String,
    pub allowed_sw_imports: Vec<String>,
    pub max_stack_bytes: u64,
    pub max_unverified_rx_bytes: u64,
    pub hardening_policy: HardeningPolicy,
    pub schema: String,
    pub manifest_blake3: String,
    pub signature_kind: String,
    pub lms_signature_hex: String,
    pub display_metadata: Option<ManifestDisplayMetadata>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl UntrustedSpecProfileManifest {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_json_obj(obj: DecodeObj<'_>) -> Result<Self, DecodeObjError> {
        let allowed: [&str; 14] = [
            "schema",
            "spec_id",
            "contract_id",
            "abi_id",
            "semantics_closure_blake3",
            "target_theorem_ast_blake3",
            "allowed_sw_imports",
            "max_stack_bytes",
            "max_unverified_rx_bytes",
            "hardening_policy",
            "manifest_blake3",
            "signature_kind",
            "lms_signature_hex",
            "display_metadata",
        ];
        obj.check_keys(&allowed)?;
        let hp_obj = obj.req("hardening_policy")?.as_object()?;
        let hp = HardeningPolicy::from_json_obj(DecodeObj::new(hp_obj))?;
        let dm = match obj.opt_get("display_metadata") {
            Some(v) => Some(ManifestDisplayMetadata::from_json_obj(DecodeObj::new(
                v.as_object()?,
            ))?),
            None => None,
        };
        Ok(Self {
            schema: obj.string("schema")?,
            spec_id: obj.string("spec_id")?,
            contract_id: obj.string("contract_id")?,
            abi_id: obj.string("abi_id")?,
            semantics_closure_blake3: obj.string("semantics_closure_blake3")?,
            target_theorem_ast_blake3: obj.string("target_theorem_ast_blake3")?,
            allowed_sw_imports: obj.str_vec("allowed_sw_imports")?,
            max_stack_bytes: obj.u64("max_stack_bytes")?,
            max_unverified_rx_bytes: obj.u64("max_unverified_rx_bytes")?,
            hardening_policy: hp,
            manifest_blake3: obj.string("manifest_blake3")?,
            signature_kind: obj.string("signature_kind")?,
            lms_signature_hex: obj.string("lms_signature_hex")?,
            display_metadata: dm,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json(&self, w: &mut JsonWriter) {
        w.begin_obj();
        w.field_str("schema", self.schema.as_str());
        w.field_str("spec_id", self.spec_id.as_str());
        w.field_str("contract_id", self.contract_id.as_str());
        w.field_str("abi_id", self.abi_id.as_str());
        w.field_str(
            "semantics_closure_blake3",
            self.semantics_closure_blake3.as_str(),
        );
        w.field_str(
            "target_theorem_ast_blake3",
            self.target_theorem_ast_blake3.as_str(),
        );
        w.field_str_slice("allowed_sw_imports", self.allowed_sw_imports.as_slice());
        w.field_u64("max_stack_bytes", self.max_stack_bytes);
        w.field_u64("max_unverified_rx_bytes", self.max_unverified_rx_bytes);
        self.hardening_policy
            .write_json_field("hardening_policy", w);
        w.field_str("manifest_blake3", self.manifest_blake3.as_str());
        w.field_str("signature_kind", self.signature_kind.as_str());
        w.field_str("lms_signature_hex", self.lms_signature_hex.as_str());
        match &self.display_metadata {
            Some(dm) => dm.write_json_field("display_metadata", w),
            None => w.field_null("display_metadata"),
        }
        w.end_obj();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string(&self) -> String {
        let mut w = JsonWriter::new(false);
        self.write_json(&mut w);
        w.finish()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string_pretty(&self) -> String {
        let mut w = JsonWriter::new(true);
        self.write_json(&mut w);
        w.finish()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecProfileIdentityInput {
    pub spec_id: B3,
    pub contract_id: B3,
    pub abi_id: B3,
    pub semantics_closure_blake3: B3,
    pub target_theorem_ast_blake3: B3,
    pub allowed_sw_imports: Vec<B3>,
    pub max_stack_bytes: u64,
    pub max_unverified_rx_bytes: u64,
    pub hardening_policy: HardeningPolicy,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn b3_lt(a: &B3, b: &B3) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= 32, decreases 32 - i))]
    while i < 32 {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i = i + 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn sort_b3_vec(xs: &mut Vec<B3>) {
    let n = xs.len();
    let mut i: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant n == xs@.len(), 1 <= i <= n || n == 0, decreases if n > i { n - i } else { 0 }))]
    while i < n {
        let key = xs[i];
        let mut j = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= i < n, n == xs@.len(), decreases j))]
        while j > 0 && b3_lt(&key, &xs[j - 1]) {
            let prev = xs[j - 1];
            xs[j] = prev;
            j = j - 1;
        }
        xs[j] = key;
        i = i + 1;
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_spec_profile_manifest_blake3(i: &SpecProfileIdentityInput) -> B3 {
    let SpecProfileIdentityInput {
        spec_id: s,
        contract_id: c,
        abi_id: a,
        semantics_closure_blake3: sc,
        target_theorem_ast_blake3: tt,
        ref allowed_sw_imports,
        max_stack_bytes: ms,
        max_unverified_rx_bytes: mu,
        hardening_policy: hp,
    } = *i;
    let mut sv: Vec<B3> = Vec::new();
    let mut idx: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant idx <= allowed_sw_imports@.len(), decreases allowed_sw_imports@.len() - idx))]
    while idx < allowed_sw_imports.len() {
        sv.push(allowed_sw_imports[idx]);
        idx = idx + 1;
    }
    sort_b3_vec(&mut sv);
    hash_sorted(&[s, c, a, sc, tt], sv.as_slice(), ms, mu, hp.bits())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
struct B3Ids {
    spec_id: B3,
    contract_id: B3,
    abi_id: B3,
    semantics_closure_blake3: B3,
    target_theorem_ast_blake3: B3,
}

#[doc = "```compile_fail,E0451\nuse noble_pcc::{pqc_lms::VerifiedLmsSignature as L, release::spec_manifest::{HardeningPolicy as H, VerifiedSpecProfileManifest as V}}; fn f(lms_signature: L) -> V { V { schema: todo!(), manifest_blake3: todo!(), i: todo!(), allowed_sw_imports: todo!(), max_stack_bytes: 0, max_unverified_rx_bytes: 0, hardening_policy: H::strict_all(), lms_signature, manifest_blake3_bytes: [0; 32] } }\n```"]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedSpecProfileManifest {
    schema: String,
    manifest_blake3: String,
    i: B3Ids,
    allowed_sw_imports: Vec<SwImportId>,
    max_stack_bytes: u64,
    max_unverified_rx_bytes: u64,
    hardening_policy: HardeningPolicy,
    lms_signature: VerifiedLmsSignature,
    manifest_blake3_bytes: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedSpecProfileManifest {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn spec_id(&self) -> &B3 {
        &self.i.spec_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn contract_id(&self) -> &B3 {
        &self.i.contract_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn abi_id(&self) -> &B3 {
        &self.i.abi_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn semantics_closure_blake3(&self) -> &B3 {
        &self.i.semantics_closure_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn target_theorem_ast_blake3(&self) -> &B3 {
        &self.i.target_theorem_ast_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn schema(&self) -> &str {
        self.schema.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn manifest_blake3_hex(&self) -> &str {
        self.manifest_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn allowed_sw_imports(&self) -> &[SwImportId] {
        self.allowed_sw_imports.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn max_unverified_rx_bytes(&self) -> u64 {
        self.max_unverified_rx_bytes
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn hardening_policy(&self) -> HardeningPolicy {
        self.hardening_policy
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lms_signature(&self) -> &VerifiedLmsSignature {
        &self.lms_signature
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn manifest_blake3(&self) -> &B3 {
        &self.manifest_blake3_bytes
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json(&self, w: &mut JsonWriter) {
        w.begin_obj();
        w.field_str("schema", self.schema.as_str());
        w.field_str("manifest_blake3", self.manifest_blake3.as_str());
        w.field_str("spec_id", hex32(&self.i.spec_id).as_str());
        w.field_str("contract_id", hex32(&self.i.contract_id).as_str());
        w.field_str("abi_id", hex32(&self.i.abi_id).as_str());
        w.field_str(
            "semantics_closure_blake3",
            hex32(&self.i.semantics_closure_blake3).as_str(),
        );
        w.field_str(
            "target_theorem_ast_blake3",
            hex32(&self.i.target_theorem_ast_blake3).as_str(),
        );
        w.field_begin_arr("allowed_sw_imports");
        let mut idx: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant idx <= self.allowed_sw_imports@.len(), decreases self.allowed_sw_imports@.len() - idx))]
        while idx < self.allowed_sw_imports.len() {
            let hx = self.allowed_sw_imports[idx].to_hex();
            w.elem_str(hx.as_str());
            idx = idx + 1;
        }
        w.end_arr();
        w.field_u64("max_stack_bytes", self.max_stack_bytes);
        w.field_u64("max_unverified_rx_bytes", self.max_unverified_rx_bytes);
        self.hardening_policy
            .write_json_field("hardening_policy", w);
        self.lms_signature.write_json_field("lms_signature", w);
        w.end_obj();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string(&self) -> String {
        let mut w = JsonWriter::new(false);
        self.write_json(&mut w);
        w.finish()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string_pretty(&self) -> String {
        let mut w = JsonWriter::new(true);
        self.write_json(&mut w);
        w.finish()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_untrusted_spec_profile_manifest_json(raw: &str) -> RRes<UntrustedSpecProfileManifest> {
    let map = match parse_strict_json_object(raw) {
        Ok(m) => m,
        Err(StrictJsonError::DuplicateKey(k)) => return Err(dn(E_MANIFEST_DUPLICATE_JSON_KEY, k)),
        Err(StrictJsonError::NonObjectRoot) => {
            return Err(dn(E_MANIFEST_INVALID_JSON, "non-object".to_owned()))
        }
        Err(StrictJsonError::Syntax(m)) => return Err(dn(E_MANIFEST_INVALID_JSON, m)),
    };
    let obj = DecodeObj::new(&map);
    match UntrustedSpecProfileManifest::from_json_obj(obj) {
        Ok(v) => Ok(v),
        Err(e) => {
            let (c, m) = map_decode_err(
                e,
                E_MANIFEST_DUPLICATE_JSON_KEY,
                E_MANIFEST_UNKNOWN_JSON_FIELD,
                E_MANIFEST_INVALID_JSON,
                "manifest",
            );
            Err(ReleaseDenial::new(c, m))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_spec_profile_manifest_json(
    raw: &str,
    pk: &LmsPublicKey,
    r: &[SwImportId],
) -> RRes<VerifiedSpecProfileManifest> {
    let parsed = parse_untrusted_spec_profile_manifest_json(raw)?;
    verify_spec_profile_manifest(&parsed, pk, r)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_spec_profile_manifest(
    u: &UntrustedSpecProfileManifest,
    pk: &LmsPublicKey,
    res: &[SwImportId],
) -> RRes<VerifiedSpecProfileManifest> {
    let UntrustedSpecProfileManifest {
        ref schema,
        spec_id: ref sid,
        contract_id: ref cid,
        abi_id: ref aid,
        semantics_closure_blake3: ref sc,
        target_theorem_ast_blake3: ref tt,
        allowed_sw_imports: ref imps,
        max_stack_bytes: ms,
        max_unverified_rx_bytes: mu,
        hardening_policy: hp,
        manifest_blake3: ref mb,
        signature_kind: ref sk,
        lms_signature_hex: ref sh,
        display_metadata: _,
    } = *u;
    let mut ib: Vec<&[u8]> = Vec::new();
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant k <= imps@.len(), decreases imps@.len() - k))]
    while k < imps.len() {
        ib.push(imps[k].as_str().as_bytes());
        k = k + 1;
    }
    let mut cb: Vec<B3> = Vec::new();
    let mut r_idx: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant r_idx <= res@.len(), decreases res@.len() - r_idx))]
    while r_idx < res.len() {
        cb.push(*res[r_idx].as_bytes());
        r_idx = r_idx + 1;
    }
    let mut sv = [[0u8; 32]; MAX_MANIFEST_SW_IMPORTS];
    let mut ix = [0usize; MAX_MANIFEST_SW_IMPORTS];
    let ids6: [&[u8]; 6] = [
        sid.as_str().as_bytes(),
        cid.as_str().as_bytes(),
        aid.as_str().as_bytes(),
        sc.as_str().as_bytes(),
        tt.as_str().as_bytes(),
        mb.as_str().as_bytes(),
    ];
    let w: Smw = match v_manifest(
        schema.as_str().as_bytes(),
        sk.as_str().as_bytes(),
        ids6,
        ib.as_slice(),
        cb.as_slice(),
        ms,
        mu,
        hp.bits(),
        &mut sv,
        &mut ix,
    ) {
        Ok(v) => v,
        Err(Sce::ManifestSwImportUnresolved(idx)) => {
            let msg = if idx < sv.len() {
                hex32(&sv[idx])
            } else {
                "unresolved".to_owned()
            };
            return Err(dn(Sce::ManifestSwImportUnresolved(idx).error_code(), msg));
        }
        Err(e) => return Err(dn(e.error_code(), e.error_code().to_owned())),
    };
    let _ = decode_strict_lower_hex_32(mb.as_str(), "mb", E_MANIFEST_INVALID_HEX)?;
    let sig = match LmsSignature::from_hex(sh.as_str()) {
        Ok(v) => v,
        Err(e) => return Err(dn(E_MANIFEST_SIGNATURE_MALFORMED, e.message)),
    };
    let lms = match verify_lms_signature(pk, &sig, w.signing_message()) {
        Ok(v) => v,
        Err(e) => return Err(dn(cls_lms_err(e.code.as_bytes()), e.message)),
    };
    let rec = w.manifest_blake3();
    let ids5 = w.ids5();
    let cnt = w.import_count();
    let mut allowed_out: Vec<SwImportId> = Vec::new();
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= cnt, decreases if cnt > j { cnt - j } else { 0 }))]
    while j < cnt && j < ix.len() {
        let ri = ix[j];
        if ri < res.len() {
            allowed_out.push(res[ri]);
        }
        j = j + 1;
    }
    Ok(VerifiedSpecProfileManifest {
        schema: schema.clone(),
        manifest_blake3: hex32(&rec),
        i: B3Ids {
            spec_id: ids5[0],
            contract_id: ids5[1],
            abi_id: ids5[2],
            semantics_closure_blake3: ids5[3],
            target_theorem_ast_blake3: ids5[4],
        },
        allowed_sw_imports: allowed_out,
        max_stack_bytes: w.max_stack_bytes(),
        max_unverified_rx_bytes: w.max_unverified_rx_bytes(),
        hardening_policy: hp,
        lms_signature: lms,
        manifest_blake3_bytes: rec,
    })
}
