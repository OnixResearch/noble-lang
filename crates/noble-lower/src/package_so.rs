//! Phase 2 Boundary Binary Packager (`noble-package`):
//! Packages a compiled StoreWorld `.nssa` kernel into a standalone, drop-in ELF64 PIC `.so`
//! with a canonical BLAKE3 + domain-separated integrity-binding `boundary-package/v1` manifest
//! envelope and C header.
//!
//! `noble-lower` is strictly **untrusted**: every emitted manifest is explicitly tagged
//! `"admission_status": "unverified-build-artifact"` until independently certified by `noble-pcc`.
//! Note: `keyed_mac_blake3` is derived from public 4-layer identity fields (domain-separated
//! structural integrity binding, NOT a secret-key authentication MAC against bundle writers).

use crate::store_world_regalloc::{
    compile_store_world_ssa_regalloc, RegallocStoreWorldArtifact,
};
use noble_pcc::loader_image::{DynamicCarrier, LoaderImage};
use noble_pcc::pcc_elf::extract_elf_dynamic_symbol_text_loader_view_only;
use serde::{Deserialize, Serialize};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

/// Schema identifier for the Phase 2 boundary package manifest envelope.
pub const BOUNDARY_PACKAGE_SCHEMA: &str = "boundary-package/v1";

/// Honest pre-certification status emitted by untrusted `noble-lower`.
pub const UNVERIFIED_BUILD_ARTIFACT_STATUS: &str = "unverified-build-artifact";

/// Domain separation context for keyed BLAKE3 MAC derivation.
const MANIFEST_MAC_KEY_CONTEXT: &str = "noble/boundary-package/v1/manifest-mac";

/// Maximum allowed `.text` size for packaged boundary `.so` symbols.
pub const MAX_BOUNDARY_TEXT_BYTES: usize = 262_144;

const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ET_DYN: u16 = 3;
const EM_X86_64: u16 = 62;
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PF_X: u32 = 0x1;
const PF_W: u32 = 0x2;

const DT_NULL: i64 = 0;
const DT_NEEDED: i64 = 1;
const DT_RELA: i64 = 7;
const DT_INIT: i64 = 12;
const DT_FINI: i64 = 13;
const DT_REL: i64 = 17;
const DT_TEXTREL: i64 = 22;
const DT_INIT_ARRAY: i64 = 25;
const DT_FINI_ARRAY: i64 = 26;

/// Structured error for `noble-package` build & manifest verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageError {
    pub code: &'static str,
    pub message: String,
}

impl PackageError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for PackageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for PackageError {}

/// Extracted 4-layer behavioral identity from a frozen spec dossier JSON.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DossierIdentity {
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub dossier_blake3: String,
    pub entry_symbol: Option<String>,
    pub max_stack_bytes: Option<usize>,
    pub max_text_bytes: Option<usize>,
}

/// Loader-view ELF64 `.so` security audit summary.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ElfSecuritySummary {
    pub elf_type: String,
    pub wx_clean: bool,
    pub pt_load_count: usize,
    pub dt_needed_count: usize,
    pub dt_init_present: bool,
    pub dt_fini_present: bool,
    pub dt_textrel_present: bool,
    pub dt_reloc_present: bool,
}

/// Canonical manifest payload covered by `payload_blake3` and `keyed_mac_blake3`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundaryManifestPayload {
    pub schema: String,
    pub admission_status: String,
    pub trust_role: String,
    pub fn_name: String,
    pub so_filename: String,
    pub header_filename: String,
    pub alloc_map_filename: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub dossier_blake3: String,
    pub ssa_blake3: String,
    pub so_blake3: String,
    pub so_size_bytes: usize,
    pub symbol_vaddr: u64,
    pub symbol_text_len: usize,
    pub symbol_text_blake3: String,
    pub alloc_map_blake3: String,
    pub header_blake3: String,
    pub static_stack_bound_bytes: usize,
    pub frame_bytes: usize,
    pub saved_callee_regs: Vec<String>,
    pub elf_security: ElfSecuritySummary,
}

/// Outer manifest envelope written to `boundary-manifest.json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundaryManifestEnvelope {
    #[serde(flatten)]
    pub payload: BoundaryManifestPayload,
    pub payload_blake3: String,
    pub keyed_mac_blake3: String,
}

/// Result of `noble-package build`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BoundaryPackageBuildReport {
    pub status: String,
    pub admission_status: String,
    pub fn_name: String,
    pub out_dir: String,
    pub so_path: String,
    pub header_path: String,
    pub alloc_map_path: String,
    pub manifest_path: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub dossier_blake3: String,
    pub ssa_blake3: String,
    pub so_blake3: String,
    pub symbol_text_len: usize,
    pub symbol_text_blake3: String,
    pub static_stack_bound_bytes: usize,
    pub payload_blake3: String,
    pub keyed_mac_blake3: String,
}

/// Result of `noble-package verify-manifest`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BoundaryManifestVerifyReport {
    pub status: String,
    pub admission_status: String,
    pub fn_name: String,
    pub so_blake3: String,
    pub symbol_vaddr: u64,
    pub symbol_text_len: usize,
    pub symbol_text_blake3: String,
    pub payload_blake3: String,
    pub keyed_mac_blake3: String,
    pub elf_security: ElfSecuritySummary,
}

fn validate_hex_64(raw: &str, field: &str) -> Result<String, PackageError> {
    let trimmed = raw.trim();
    if trimmed.len() != 64 || !trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(PackageError::new(
            "E_PKG_INVALID_DIGEST",
            format!("field `{field}` must be 64 hex chars, got `{trimmed}`"),
        ));
    }
    Ok(trimmed.to_ascii_lowercase())
}

fn validate_safe_filename(name: &str, field: &str) -> Result<(), PackageError> {
    if name.is_empty()
        || name.contains('/')
        || name.contains('\\')
        || name.contains("..")
        || name.contains('\0')
    {
        return Err(PackageError::new(
            "E_PKG_INVALID_FILENAME",
            format!("manifest field `{field}` contains unsafe filename `{name}`"),
        ));
    }
    Ok(())
}

/// Parse 4-layer behavioral identity from a frozen spec dossier JSON artifact.
pub fn parse_dossier_identity(dossier_path: &Path) -> Result<DossierIdentity, PackageError> {
    let raw = fs::read_to_string(dossier_path).map_err(|e| {
        PackageError::new(
            "E_PKG_DOSSIER_IO",
            format!("failed reading dossier `{}`: {e}", dossier_path.display()),
        )
    })?;
    let val: serde_json::Value = serde_json::from_str(&raw).map_err(|e| {
        PackageError::new(
            "E_PKG_DOSSIER_PARSE",
            format!("invalid JSON in dossier `{}`: {e}", dossier_path.display()),
        )
    })?;

    let root = val.get("dossier").unwrap_or(&val);
    let spec_id = root
        .pointer("/identity/spec_id")
        .or_else(|| root.pointer("/spec_layer/spec_id"))
        .or_else(|| root.get("spec_id"))
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| PackageError::new("E_PKG_DOSSIER_FIELD", "missing spec_id in dossier"))?;
    let contract_id = root
        .pointer("/identity/contract_id")
        .or_else(|| root.pointer("/contract_layer/contract_id"))
        .or_else(|| root.get("contract_id"))
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            PackageError::new("E_PKG_DOSSIER_FIELD", "missing contract_id in dossier")
        })?;
    let abi_id = root
        .pointer("/identity/abi_ids/0/abi_id")
        .or_else(|| root.pointer("/abi_layers/0/abi_id"))
        .or_else(|| root.get("abi_id"))
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| PackageError::new("E_PKG_DOSSIER_FIELD", "missing abi_id in dossier"))?;
    let dossier_blake3 = root
        .get("dossier_blake3")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            PackageError::new("E_PKG_DOSSIER_FIELD", "missing dossier_blake3 in dossier")
        })?;

    let entry_symbol = root
        .pointer("/spec_layer/pure_spec_ast/entry_symbol")
        .and_then(serde_json::Value::as_str)
        .map(ToString::to_string)
        .or_else(|| {
            val.get("spec_canonical_json")
                .and_then(serde_json::Value::as_str)
                .and_then(|s| serde_json::from_str::<serde_json::Value>(s).ok())
                .and_then(|v| {
                    v.pointer("/pure_spec_ast/entry_symbol")
                        .and_then(serde_json::Value::as_str)
                        .map(ToString::to_string)
                })
        });
    let max_stack_bytes = root
        .pointer("/identity/abi_ids/0/max_stack_bytes")
        .or_else(|| root.pointer("/abi_layers/0/max_stack_bytes"))
        .and_then(serde_json::Value::as_u64)
        .and_then(|v| usize::try_from(v).ok());
    let max_text_bytes = root
        .pointer("/identity/abi_ids/0/max_text_bytes")
        .or_else(|| root.pointer("/abi_layers/0/max_text_bytes"))
        .and_then(serde_json::Value::as_u64)
        .and_then(|v| usize::try_from(v).ok());

    Ok(DossierIdentity {
        spec_id: validate_hex_64(spec_id, "spec_id")?,
        contract_id: validate_hex_64(contract_id, "contract_id")?,
        abi_id: validate_hex_64(abi_id, "abi_id")?,
        dossier_blake3: validate_hex_64(dossier_blake3, "dossier_blake3")?,
        entry_symbol,
        max_stack_bytes,
        max_text_bytes,
    })
}

fn read_u16_le(bytes: &[u8], off: usize) -> Result<u16, PackageError> {
    let slice = bytes
        .get(off..off + 2)
        .ok_or_else(|| PackageError::new("E_PKG_ELF_TRUNCATED", "ELF truncated reading u16"))?;
    let mut arr = [0u8; 2];
    arr.copy_from_slice(slice);
    Ok(u16::from_le_bytes(arr))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, PackageError> {
    let slice = bytes
        .get(off..off + 4)
        .ok_or_else(|| PackageError::new("E_PKG_ELF_TRUNCATED", "ELF truncated reading u32"))?;
    let mut arr = [0u8; 4];
    arr.copy_from_slice(slice);
    Ok(u32::from_le_bytes(arr))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, PackageError> {
    let slice = bytes
        .get(off..off + 8)
        .ok_or_else(|| PackageError::new("E_PKG_ELF_TRUNCATED", "ELF truncated reading u64"))?;
    let mut arr = [0u8; 8];
    arr.copy_from_slice(slice);
    Ok(u64::from_le_bytes(arr))
}

fn read_i64_le(bytes: &[u8], off: usize) -> Result<i64, PackageError> {
    Ok(i64::from_le_bytes(read_u64_le(bytes, off)?.to_le_bytes()))
}

/// Strict loader-view ELF64 PIC `.so` inspection:
/// - Verifies `ET_DYN` + `EM_X86_64`
/// - Verifies `LoaderImage<DynamicCarrier>::from_bytes` (`PT_LOAD` W^X, non-overlap)
/// - Verifies `PT_DYNAMIC` has zero `DT_NEEDED`, `DT_INIT`, `DT_FINI`, `DT_INIT_ARRAY`,
///   `DT_FINI_ARRAY`, `DT_TEXTREL`, `DT_RELA`, `DT_REL`
/// - Extracts exact loader-view symbol bytes via `noble_pcc::pcc_elf::extract_elf_dynamic_symbol_text_loader_view_only`
pub fn inspect_elf64_so_security(
    so_bytes: &[u8],
    fn_name: &str,
) -> Result<(ElfSecuritySummary, u64, Vec<u8>), PackageError> {
    if so_bytes.len() < 64 || so_bytes[0..4] != ELF_MAGIC {
        return Err(PackageError::new(
            "E_PKG_ELF_MAGIC",
            "input is not a valid ELF64 binary",
        ));
    }
    if so_bytes[4] != 2 || so_bytes[5] != 1 {
        return Err(PackageError::new(
            "E_PKG_ELF_CLASS",
            "expected ELF64 little-endian shared object",
        ));
    }
    let e_type = read_u16_le(so_bytes, 16)?;
    if e_type != ET_DYN {
        return Err(PackageError::new(
            "E_PKG_ELF_TYPE",
            format!("expected ET_DYN ({ET_DYN}), got e_type={e_type}"),
        ));
    }
    let e_machine = read_u16_le(so_bytes, 18)?;
    if e_machine != EM_X86_64 {
        return Err(PackageError::new(
            "E_PKG_ELF_ARCH",
            format!("expected EM_X86_64 ({EM_X86_64}), got e_machine={e_machine}"),
        ));
    }

    // 1. Cross-check via trusted noble-pcc LoaderImage<DynamicCarrier>
    let loader_img = LoaderImage::<DynamicCarrier>::from_bytes(so_bytes.to_vec(), 0).map_err(|e| {
        PackageError::new(
            "E_PKG_LOADER_IMAGE",
            format!("LoaderImage<DynamicCarrier> rejected .so: {e}"),
        )
    })?;

    // 2. Strict loader-view dynamic symbol extraction via trusted noble-pcc extractor
    let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
        so_bytes,
        fn_name,
        MAX_BOUNDARY_TEXT_BYTES,
    )
    .map_err(|e| {
        PackageError::new(
            "E_PKG_SYMBOL_EXTRACT",
            format!("loader-view dynamic symbol extraction failed for `{fn_name}`: {e}"),
        )
    })?;

    // 3. Explicit PHDR W^X and PT_DYNAMIC forbidden-tag audit
    let e_phoff = usize::try_from(read_u64_le(so_bytes, 32)?).map_err(|_| {
        PackageError::new("E_PKG_ELF_PHDR", "e_phoff overflows usize")
    })?;
    let e_phentsize = usize::from(read_u16_le(so_bytes, 54)?);
    let e_phnum = usize::from(read_u16_le(so_bytes, 56)?);
    if e_phentsize != 56 || e_phnum == 0 {
        return Err(PackageError::new(
            "E_PKG_ELF_PHDR",
            format!("invalid ELF64 PHDR table (phentsize={e_phentsize}, phnum={e_phnum})"),
        ));
    }

    let mut pt_load_count = 0usize;
    let mut wx_clean = true;
    let mut dt_needed_count = 0usize;
    let mut dt_init_present = false;
    let mut dt_fini_present = false;
    let mut dt_textrel_present = false;
    let mut dt_reloc_present = false;
    let mut dynamic_found = false;

    for i in 0..e_phnum {
        let ph = e_phoff
            .checked_add(i.saturating_mul(e_phentsize))
            .ok_or_else(|| PackageError::new("E_PKG_ELF_PHDR", "PHDR offset overflow"))?;
        let p_type = read_u32_le(so_bytes, ph)?;
        let p_flags = read_u32_le(so_bytes, ph + 4)?;
        let p_offset = usize::try_from(read_u64_le(so_bytes, ph + 8)?).map_err(|_| {
            PackageError::new("E_PKG_ELF_PHDR", "p_offset overflows usize")
        })?;
        let p_filesz = usize::try_from(read_u64_le(so_bytes, ph + 32)?).map_err(|_| {
            PackageError::new("E_PKG_ELF_PHDR", "p_filesz overflows usize")
        })?;

        if p_type == PT_LOAD {
            pt_load_count += 1;
            if (p_flags & PF_W) != 0 && (p_flags & PF_X) != 0 {
                wx_clean = false;
            }
        } else if p_type == PT_DYNAMIC {
            dynamic_found = true;
            let dyn_end = p_offset
                .checked_add(p_filesz)
                .filter(|&end| end <= so_bytes.len())
                .ok_or_else(|| {
                    PackageError::new("E_PKG_ELF_DYNAMIC", "PT_DYNAMIC out of file bounds")
                })?;
            let mut pos = p_offset;
            while pos + 16 <= dyn_end {
                let d_tag = read_i64_le(so_bytes, pos)?;
                pos += 16;
                if d_tag == DT_NULL {
                    break;
                }
                match d_tag {
                    DT_NEEDED => dt_needed_count += 1,
                    DT_INIT | DT_INIT_ARRAY => dt_init_present = true,
                    DT_FINI | DT_FINI_ARRAY => dt_fini_present = true,
                    DT_TEXTREL => dt_textrel_present = true,
                    DT_RELA | DT_REL => dt_reloc_present = true,
                    _ => {}
                }
            }
        }
    }

    if !wx_clean {
        return Err(PackageError::new(
            "E_PKG_WX_VIOLATION",
            "ELF64 PT_LOAD segment violates W^X (PF_W | PF_X set)",
        ));
    }
    if !dynamic_found {
        return Err(PackageError::new(
            "E_PKG_ELF_DYNAMIC",
            "ET_DYN shared object is missing PT_DYNAMIC",
        ));
    }
    if pt_load_count != loader_img.pt_loads().len() {
        return Err(PackageError::new(
            "E_PKG_PT_LOAD_MISMATCH",
            format!(
                "PT_LOAD count mismatch (raw={pt_load_count}, loader_image={})",
                loader_img.pt_loads().len()
            ),
        ));
    }
    if dt_needed_count > 0 || dt_init_present || dt_fini_present || dt_textrel_present || dt_reloc_present {
        return Err(PackageError::new(
            "E_PKG_DYNAMIC_FORBIDDEN_TAG",
            format!(
                "forbidden PT_DYNAMIC entries: DT_NEEDED={dt_needed_count}, DT_INIT={dt_init_present}, DT_FINI={dt_fini_present}, DT_TEXTREL={dt_textrel_present}, DT_RELOC={dt_reloc_present}"
            ),
        ));
    }

    let summary = ElfSecuritySummary {
        elf_type: "ET_DYN".to_string(),
        wx_clean,
        pt_load_count,
        dt_needed_count,
        dt_init_present,
        dt_fini_present,
        dt_textrel_present,
        dt_reloc_present,
    };
    Ok((summary, extracted.vaddr, extracted.bytes))
}

fn derive_manifest_mac_key(payload: &BoundaryManifestPayload) -> [u8; 32] {
    let key_material = format!(
        "{}|{}|{}|{}|{}",
        payload.schema,
        payload.spec_id,
        payload.contract_id,
        payload.abi_id,
        payload.dossier_blake3
    );
    blake3::derive_key(MANIFEST_MAC_KEY_CONTEXT, key_material.as_bytes())
}

fn compute_manifest_digests(
    payload: &BoundaryManifestPayload,
) -> Result<(String, String), PackageError> {
    let canon = serde_json::to_vec(payload).map_err(|e| {
        PackageError::new(
            "E_PKG_MANIFEST_SER",
            format!("failed serializing canonical manifest payload: {e}"),
        )
    })?;
    let payload_blake3 = blake3::hash(&canon).to_hex().to_string();
    let mac_key = derive_manifest_mac_key(payload);
    let keyed_mac_blake3 = blake3::keyed_hash(&mac_key, &canon).to_hex().to_string();
    Ok((payload_blake3, keyed_mac_blake3))
}

/// Render a drop-in C header with exact System V AMD64 signature & ABI bounds.
pub fn render_boundary_c_header(
    art: &RegallocStoreWorldArtifact,
    dossier: &DossierIdentity,
) -> String {
    let guard = format!(
        "NOBLE_BOUNDARY_{}_H",
        art.fn_name
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_uppercase() } else { '_' })
            .collect::<String>()
    );
    format!(
        "/* Auto-generated by noble-package ({BOUNDARY_PACKAGE_SCHEMA})\n\
         * Admission status: {UNVERIFIED_BUILD_ARTIFACT_STATUS}\n\
         *   (Requires independent noble-pcc certification before production admission.)\n\
         *\n\
         * 4-Layer Behavioral Identity:\n\
         *   spec_id:        {spec_id}\n\
         *   contract_id:    {contract_id}\n\
         *   abi_id:         {abi_id}\n\
         *   dossier_blake3: {dossier_blake3}\n\
         *   ssa_blake3:     {ssa_blake3}\n\
         */\n\
         #ifndef {guard}\n\
         #define {guard}\n\
         \n\
         #include <stddef.h>\n\
         #include <stdint.h>\n\
         \n\
         #ifdef __cplusplus\n\
         extern \"C\" {{\n\
         #endif\n\
         \n\
         #define NOBLE_BOUNDARY_REQ_BUF_BYTES     4096u\n\
         #define NOBLE_BOUNDARY_POLICY_BUF_BYTES  128u\n\
         #define NOBLE_BOUNDARY_STACK_BOUND_BYTES {stack_bytes}u\n\
         #define NOBLE_BOUNDARY_TEXT_BYTES        {text_bytes}u\n\
         \n\
         /* System V AMD64 4-arg StoreWorld ABI (rdi, rsi, rdx, rcx -> rax).\n\
          * Caller MUST supply 4096 B readable `req` and 128 B writable `policy` buffers.\n\
          * `req` is never mutated by the gatekeeper; audit results are written to `policy[96..128)`.\n\
          */\n\
         int64_t {fn_name}(\n\
             const uint8_t *req,\n\
             uint8_t *policy,\n\
             int64_t req_len,\n\
             int64_t flags\n\
         );\n\
         \n\
         #ifdef __cplusplus\n\
         }}\n\
         #endif\n\
         \n\
         #endif /* {guard} */\n",
        spec_id = dossier.spec_id,
        contract_id = dossier.contract_id,
        abi_id = dossier.abi_id,
        dossier_blake3 = dossier.dossier_blake3,
        ssa_blake3 = art.ssa_blake3,
        stack_bytes = art.static_stack_bound_bytes,
        text_bytes = art.text_len,
        fn_name = art.fn_name,
    )
}

/// Compile a StoreWorld `.nssa` file and package it into a drop-in `.so` bundle directory.
pub fn build_boundary_package(
    ssa_path: &Path,
    dossier_path: &Path,
    out_dir: &Path,
) -> Result<BoundaryPackageBuildReport, PackageError> {
    let ssa_src = fs::read_to_string(ssa_path).map_err(|e| {
        PackageError::new(
            "E_PKG_SSA_IO",
            format!("failed reading `.nssa` file `{}`: {e}", ssa_path.display()),
        )
    })?;
    let dossier = parse_dossier_identity(dossier_path)?;

    let art = compile_store_world_ssa_regalloc(&ssa_src, None).map_err(|e| {
        PackageError::new(
            "E_PKG_COMPILE",
            format!("failed compiling StoreWorld `.nssa`: {e}"),
        )
    })?;

    if let Some(expected_sym) = dossier.entry_symbol.as_deref() {
        if expected_sym != art.fn_name {
            return Err(PackageError::new(
                "E_PKG_SYMBOL_MISMATCH",
                format!(
                    "dossier entry_symbol `{expected_sym}` != compiled `.nssa` fn_name `{}`",
                    art.fn_name
                ),
            ));
        }
    }
    if let Some(max_stack) = dossier.max_stack_bytes {
        if art.static_stack_bound_bytes > max_stack {
            return Err(PackageError::new(
                "E_PKG_STACK_BOUND",
                format!(
                    "compiled static_stack_bound_bytes ({}) exceeds dossier ABI max_stack_bytes ({max_stack})",
                    art.static_stack_bound_bytes
                ),
            ));
        }
    }
    if let Some(max_text) = dossier.max_text_bytes {
        if art.text_len > max_text {
            return Err(PackageError::new(
                "E_PKG_TEXT_BOUND",
                format!(
                    "compiled text_len ({}) exceeds dossier ABI max_text_bytes ({max_text})",
                    art.text_len
                ),
            ));
        }
    }

    // Self-check the emitted `.so` via strict loader-view ELF64 audit before writing.
    let (elf_security, symbol_vaddr, extracted_text) =
        inspect_elf64_so_security(&art.elf_bytes, &art.fn_name)?;
    if extracted_text != art.text_bytes {
        return Err(PackageError::new(
            "E_PKG_SYMBOL_BYTES_MISMATCH",
            "extracted loader-view symbol bytes differ from compiled text_bytes",
        ));
    }

    let so_filename = format!("{}.so", art.fn_name);
    let header_filename = format!("{}.h", art.fn_name);
    let alloc_map_filename = format!("{}.alloc_map.json", art.fn_name);
    validate_safe_filename(&so_filename, "so_filename")?;
    validate_safe_filename(&header_filename, "header_filename")?;
    validate_safe_filename(&alloc_map_filename, "alloc_map_filename")?;

    let header_text = render_boundary_c_header(&art, &dossier);
    let alloc_map_json = serde_json::to_string_pretty(&art.alloc_map).map_err(|e| {
        PackageError::new(
            "E_PKG_ALLOC_MAP_SER",
            format!("failed serializing alloc_map JSON: {e}"),
        )
    })? + "\n";

    let so_blake3 = blake3::hash(&art.elf_bytes).to_hex().to_string();
    let symbol_text_blake3 = blake3::hash(&extracted_text).to_hex().to_string();
    let alloc_map_blake3 = blake3::hash(alloc_map_json.as_bytes()).to_hex().to_string();
    let header_blake3 = blake3::hash(header_text.as_bytes()).to_hex().to_string();

    let payload = BoundaryManifestPayload {
        schema: BOUNDARY_PACKAGE_SCHEMA.to_string(),
        admission_status: UNVERIFIED_BUILD_ARTIFACT_STATUS.to_string(),
        trust_role: "untrusted_build_artifact_requires_noble_pcc_certification".to_string(),
        fn_name: art.fn_name.clone(),
        so_filename: so_filename.clone(),
        header_filename: header_filename.clone(),
        alloc_map_filename: alloc_map_filename.clone(),
        spec_id: dossier.spec_id.clone(),
        contract_id: dossier.contract_id.clone(),
        abi_id: dossier.abi_id.clone(),
        dossier_blake3: dossier.dossier_blake3.clone(),
        ssa_blake3: art.ssa_blake3.clone(),
        so_blake3: so_blake3.clone(),
        so_size_bytes: art.elf_bytes.len(),
        symbol_vaddr,
        symbol_text_len: extracted_text.len(),
        symbol_text_blake3: symbol_text_blake3.clone(),
        alloc_map_blake3,
        header_blake3,
        static_stack_bound_bytes: art.static_stack_bound_bytes,
        frame_bytes: art.frame_bytes,
        saved_callee_regs: art.saved_callee_regs.clone(),
        elf_security,
    };

    let (payload_blake3, keyed_mac_blake3) = compute_manifest_digests(&payload)?;
    let envelope = BoundaryManifestEnvelope {
        payload,
        payload_blake3: payload_blake3.clone(),
        keyed_mac_blake3: keyed_mac_blake3.clone(),
    };
    let manifest_json = serde_json::to_string_pretty(&envelope).map_err(|e| {
        PackageError::new(
            "E_PKG_MANIFEST_SER",
            format!("failed serializing manifest JSON: {e}"),
        )
    })? + "\n";

    fs::create_dir_all(out_dir).map_err(|e| {
        PackageError::new(
            "E_PKG_OUT_IO",
            format!("failed creating out_dir `{}`: {e}", out_dir.display()),
        )
    })?;

    let so_path = out_dir.join(&so_filename);
    let header_path = out_dir.join(&header_filename);
    let alloc_map_path = out_dir.join(&alloc_map_filename);
    let manifest_path = out_dir.join("boundary-manifest.json");

    fs::write(&so_path, &art.elf_bytes).map_err(|e| {
        PackageError::new("E_PKG_OUT_IO", format!("failed writing `{}`: {e}", so_path.display()))
    })?;
    fs::write(&header_path, header_text.as_bytes()).map_err(|e| {
        PackageError::new(
            "E_PKG_OUT_IO",
            format!("failed writing `{}`: {e}", header_path.display()),
        )
    })?;
    fs::write(&alloc_map_path, alloc_map_json.as_bytes()).map_err(|e| {
        PackageError::new(
            "E_PKG_OUT_IO",
            format!("failed writing `{}`: {e}", alloc_map_path.display()),
        )
    })?;
    fs::write(&manifest_path, manifest_json.as_bytes()).map_err(|e| {
        PackageError::new(
            "E_PKG_OUT_IO",
            format!("failed writing `{}`: {e}", manifest_path.display()),
        )
    })?;

    Ok(BoundaryPackageBuildReport {
        status: "ok".to_string(),
        admission_status: UNVERIFIED_BUILD_ARTIFACT_STATUS.to_string(),
        fn_name: art.fn_name,
        out_dir: out_dir.display().to_string(),
        so_path: so_path.display().to_string(),
        header_path: header_path.display().to_string(),
        alloc_map_path: alloc_map_path.display().to_string(),
        manifest_path: manifest_path.display().to_string(),
        spec_id: dossier.spec_id,
        contract_id: dossier.contract_id,
        abi_id: dossier.abi_id,
        dossier_blake3: dossier.dossier_blake3,
        ssa_blake3: art.ssa_blake3,
        so_blake3,
        symbol_text_len: extracted_text.len(),
        symbol_text_blake3,
        static_stack_bound_bytes: art.static_stack_bound_bytes,
        payload_blake3,
        keyed_mac_blake3,
    })
}

/// Fail-closed verification of a `boundary-package/v1` bundle directory.
/// Verifies manifest integrity (canonical BLAKE3 + keyed MAC), honest `admission_status`,
/// exact ELF64 loader-view symbol extraction, `PT_LOAD` W^X, zero `DT_NEEDED`/`DT_INIT`/
/// `DT_FINI`/`DT_TEXTREL`, and exact BLAKE3 match for `.so`, symbol bytes, header, and alloc_map.
pub fn verify_boundary_manifest(bundle_dir: &Path) -> Result<BoundaryManifestVerifyReport, PackageError> {
    let manifest_path: PathBuf = bundle_dir.join("boundary-manifest.json");
    let raw_manifest = fs::read_to_string(&manifest_path).map_err(|e| {
        PackageError::new(
            "E_PKG_MANIFEST_IO",
            format!("failed reading `{}`: {e}", manifest_path.display()),
        )
    })?;
    let env: BoundaryManifestEnvelope = serde_json::from_str(&raw_manifest).map_err(|e| {
        PackageError::new(
            "E_PKG_MANIFEST_PARSE",
            format!("invalid manifest JSON in `{}`: {e}", manifest_path.display()),
        )
    })?;

    if env.payload.schema != BOUNDARY_PACKAGE_SCHEMA {
        return Err(PackageError::new(
            "E_PKG_SCHEMA_MISMATCH",
            format!(
                "unexpected schema `{}` (expected `{BOUNDARY_PACKAGE_SCHEMA}`)",
                env.payload.schema
            ),
        ));
    }
    if env.payload.admission_status != UNVERIFIED_BUILD_ARTIFACT_STATUS {
        return Err(PackageError::new(
            "E_PKG_FORGED_ADMISSION_STATUS",
            format!(
                "manifest admission_status `{}` is forbidden for boundary-package/v1 (must be `{UNVERIFIED_BUILD_ARTIFACT_STATUS}` until certified by noble-pcc)",
                env.payload.admission_status
            ),
        ));
    }

    // Validate all digest formats and safe filenames before touching disk.
    let _ = validate_hex_64(&env.payload.spec_id, "spec_id")?;
    let _ = validate_hex_64(&env.payload.contract_id, "contract_id")?;
    let _ = validate_hex_64(&env.payload.abi_id, "abi_id")?;
    let _ = validate_hex_64(&env.payload.dossier_blake3, "dossier_blake3")?;
    let _ = validate_hex_64(&env.payload.ssa_blake3, "ssa_blake3")?;
    let _ = validate_hex_64(&env.payload.so_blake3, "so_blake3")?;
    let _ = validate_hex_64(&env.payload.symbol_text_blake3, "symbol_text_blake3")?;
    let _ = validate_hex_64(&env.payload.alloc_map_blake3, "alloc_map_blake3")?;
    let _ = validate_hex_64(&env.payload.header_blake3, "header_blake3")?;
    validate_safe_filename(&env.payload.so_filename, "so_filename")?;
    validate_safe_filename(&env.payload.header_filename, "header_filename")?;
    validate_safe_filename(&env.payload.alloc_map_filename, "alloc_map_filename")?;

    // 1. Recompute canonical payload BLAKE3 & keyed MAC (rejects any 1-bit manifest tamper)
    let (expected_payload_b3, expected_mac_b3) = compute_manifest_digests(&env.payload)?;
    if env.payload_blake3 != expected_payload_b3 {
        return Err(PackageError::new(
            "E_PKG_MANIFEST_TAMPERED",
            format!(
                "manifest payload_blake3 mismatch (recorded={}, recomputed={expected_payload_b3})",
                env.payload_blake3
            ),
        ));
    }
    if env.keyed_mac_blake3 != expected_mac_b3 {
        return Err(PackageError::new(
            "E_PKG_MANIFEST_MAC_MISMATCH",
            format!(
                "manifest keyed_mac_blake3 mismatch (recorded={}, recomputed={expected_mac_b3})",
                env.keyed_mac_blake3
            ),
        ));
    }

    // 2. Read & verify `.so` whole-file digest + loader-view ELF64 security + symbol bytes
    let so_path = bundle_dir.join(&env.payload.so_filename);
    let so_bytes = fs::read(&so_path).map_err(|e| {
        PackageError::new("E_PKG_SO_IO", format!("failed reading `{}`: {e}", so_path.display()))
    })?;
    if so_bytes.len() != env.payload.so_size_bytes {
        return Err(PackageError::new(
            "E_PKG_SO_SIZE_MISMATCH",
            format!(
                "`.so` size mismatch (recorded={}, actual={})",
                env.payload.so_size_bytes,
                so_bytes.len()
            ),
        ));
    }
    let actual_so_b3 = blake3::hash(&so_bytes).to_hex().to_string();
    if actual_so_b3 != env.payload.so_blake3 {
        return Err(PackageError::new(
            "E_PKG_SO_TAMPERED",
            format!(
                "`.so` BLAKE3 mismatch (recorded={}, actual={actual_so_b3})",
                env.payload.so_blake3
            ),
        ));
    }

    let (elf_security, symbol_vaddr, symbol_bytes) =
        inspect_elf64_so_security(&so_bytes, &env.payload.fn_name)?;
    if symbol_vaddr != env.payload.symbol_vaddr {
        return Err(PackageError::new(
            "E_PKG_SYMBOL_VADDR_MISMATCH",
            format!(
                "loader-view symbol vaddr mismatch (recorded=0x{:x}, actual=0x{symbol_vaddr:x})",
                env.payload.symbol_vaddr
            ),
        ));
    }
    if symbol_bytes.len() != env.payload.symbol_text_len {
        return Err(PackageError::new(
            "E_PKG_SYMBOL_LEN_MISMATCH",
            format!(
                "loader-view symbol len mismatch (recorded={}, actual={})",
                env.payload.symbol_text_len,
                symbol_bytes.len()
            ),
        ));
    }
    let actual_sym_b3 = blake3::hash(&symbol_bytes).to_hex().to_string();
    if actual_sym_b3 != env.payload.symbol_text_blake3 {
        return Err(PackageError::new(
            "E_PKG_SYMBOL_TAMPERED",
            format!(
                "loader-view symbol bytes BLAKE3 mismatch (recorded={}, actual={actual_sym_b3})",
                env.payload.symbol_text_blake3
            ),
        ));
    }
    if elf_security != env.payload.elf_security {
        return Err(PackageError::new(
            "E_PKG_ELF_SECURITY_MISMATCH",
            "recomputed ELF64 security summary differs from manifest",
        ));
    }

    // 3. Verify header & alloc_map digests
    let header_bytes = fs::read(bundle_dir.join(&env.payload.header_filename)).map_err(|e| {
        PackageError::new("E_PKG_HEADER_IO", format!("failed reading C header: {e}"))
    })?;
    let actual_header_b3 = blake3::hash(&header_bytes).to_hex().to_string();
    if actual_header_b3 != env.payload.header_blake3 {
        return Err(PackageError::new(
            "E_PKG_HEADER_TAMPERED",
            format!(
                "header BLAKE3 mismatch (recorded={}, actual={actual_header_b3})",
                env.payload.header_blake3
            ),
        ));
    }

    let alloc_map_bytes =
        fs::read(bundle_dir.join(&env.payload.alloc_map_filename)).map_err(|e| {
            PackageError::new(
                "E_PKG_ALLOC_MAP_IO",
                format!("failed reading alloc_map JSON: {e}"),
            )
        })?;
    let actual_alloc_b3 = blake3::hash(&alloc_map_bytes).to_hex().to_string();
    if actual_alloc_b3 != env.payload.alloc_map_blake3 {
        return Err(PackageError::new(
            "E_PKG_ALLOC_MAP_TAMPERED",
            format!(
                "alloc_map BLAKE3 mismatch (recorded={}, actual={actual_alloc_b3})",
                env.payload.alloc_map_blake3
            ),
        ));
    }

    Ok(BoundaryManifestVerifyReport {
        status: "ok".to_string(),
        admission_status: env.payload.admission_status,
        fn_name: env.payload.fn_name,
        so_blake3: actual_so_b3,
        symbol_vaddr,
        symbol_text_len: symbol_bytes.len(),
        symbol_text_blake3: actual_sym_b3,
        payload_blake3: expected_payload_b3,
        keyed_mac_blake3: expected_mac_b3,
        elf_security,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};

    static TEST_DIR_COUNTER: AtomicU64 = AtomicU64::new(0);

    fn repo_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
    }

    fn temp_test_dir(tag: &str) -> PathBuf {
        let id = TEST_DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-package-{tag}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
        dir
    }

    /// Independent Rust reference oracle for `mcp_egress_filter`.
    fn mcp_egress_oracle_rust(
        req: &[u8; 4096],
        policy: &[u8; 128],
        req_len: u64,
        flags: u64,
    ) -> (i64, u64, i64, u64) {
        let rd_u64 = |off: usize| -> u64 {
            let mut b = [0u8; 8];
            b.copy_from_slice(&policy[off..off + 8]);
            u64::from_le_bytes(b)
        };
        let min_len = rd_u64(0);
        let max_len = rd_u64(8);
        let slot_count = rd_u64(16);
        let prefix_off = rd_u64(24);
        let strict_bs = (flags & 1) != 0;

        if !(2 <= min_len && min_len <= max_len && max_len <= 4096 && min_len <= req_len && req_len <= max_len) {
            return (-1, 0, -1, 0);
        }
        let n = req_len as usize;
        if req[0] != b'{' {
            return (-2, 0, -1, 1);
        }
        if req[n - 1] != b'}' {
            return (-2, (n - 1) as u64, -1, n as u64);
        }

        let mut prev: u8 = 0;
        for (i, &ch) in req[..n].iter().enumerate() {
            let bad_ctrl = ch < 0x20 && ch != b'\t' && ch != b'\n' && ch != b'\r';
            let is_forbid = bad_ctrl
                || ch == 0x7f
                || ch == b'`'
                || ch == b'|'
                || ch == b';'
                || (strict_bs && ch == b'\\');
            if is_forbid {
                return (-3, i as u64, -1, (i + 1) as u64);
            }
            if prev == b'$' && ch == b'(' {
                return (-3, (i - 1) as u64, -1, (i + 1) as u64);
            }
            if prev == b'.' && ch == b'.' {
                return (-4, (i - 1) as u64, -1, (i + 1) as u64);
            }
            prev = ch;
        }

        if !(1..=4).contains(&slot_count) || prefix_off >= req_len {
            return (-5, prefix_off, -1, n as u64);
        }
        let p_off = prefix_off as usize;
        for s in 0..(slot_count as usize) {
            let base = 32 + s * 16;
            let sl = policy[base] as usize;
            if (1..=15).contains(&sl)
                && sl <= n - p_off
                && policy[base + 1..base + 1 + sl] == req[p_off..p_off + sl]
            {
                return (0, 0, s as i64, n as u64);
            }
        }
        (-5, prefix_off, -1, n as u64)
    }

    #[test]
    fn build_and_verify_mcp_egress_package_and_tamper_controls() {
        let root = repo_root();
        let ssa_path = root.join("kernels/gatekeeper/mcp_egress_filter.nssa");
        let dossier_path = root.join("tools/noble-spec-dossier/dossiers/mcp-egress-filter.v1.json");
        let out_dir = temp_test_dir("verify");

        let report = build_boundary_package(&ssa_path, &dossier_path, &out_dir)
            .expect("build_boundary_package must succeed on mcp_egress_filter.nssa");
        assert_eq!(report.fn_name, "mcp_egress_filter");
        assert_eq!(report.admission_status, UNVERIFIED_BUILD_ARTIFACT_STATUS);
        assert!(
            report.symbol_text_len <= 4096,
            "mcp_egress_filter .text {} B exceeds 4096 B ceiling",
            report.symbol_text_len
        );
        assert!(
            report.static_stack_bound_bytes <= 1024,
            "mcp_egress_filter stack {} B exceeds 1024 B ceiling",
            report.static_stack_bound_bytes
        );

        let verify = verify_boundary_manifest(&out_dir)
            .expect("verify_boundary_manifest must PASS on clean bundle");
        assert_eq!(verify.fn_name, "mcp_egress_filter");
        assert_eq!(verify.admission_status, UNVERIFIED_BUILD_ARTIFACT_STATUS);
        assert!(verify.elf_security.wx_clean);
        assert_eq!(verify.elf_security.dt_needed_count, 0);
        assert!(!verify.elf_security.dt_init_present);
        assert!(!verify.elf_security.dt_fini_present);
        assert!(!verify.elf_security.dt_textrel_present);

        // Negative control 1: 1-bit flip inside `.so` symbol bytes MUST fail closed
        let so_path = out_dir.join("mcp_egress_filter.so");
        let orig_so = fs::read(&so_path).expect("read .so");
        let mut tampered_so = orig_so.clone();
        tampered_so[0x1000] ^= 0x01;
        fs::write(&so_path, &tampered_so).expect("write tampered .so");
        let err_so = verify_boundary_manifest(&out_dir)
            .expect_err("1-bit .so tamper MUST fail closed");
        assert_eq!(err_so.code, "E_PKG_SO_TAMPERED");
        fs::write(&so_path, &orig_so).expect("restore .so");

        // Negative control 2: 1-bit tamper in manifest keyed MAC MUST fail closed
        let manifest_path = out_dir.join("boundary-manifest.json");
        let orig_manifest = fs::read_to_string(&manifest_path).expect("read manifest");
        let mut env: BoundaryManifestEnvelope =
            serde_json::from_str(&orig_manifest).expect("parse manifest");
        env.payload.static_stack_bound_bytes += 8;
        fs::write(
            &manifest_path,
            serde_json::to_string_pretty(&env).expect("ser"),
        )
        .expect("write tampered manifest");
        let err_manifest = verify_boundary_manifest(&out_dir)
            .expect_err("1-bit manifest tamper MUST fail closed");
        assert_eq!(err_manifest.code, "E_PKG_MANIFEST_TAMPERED");

        // Negative control 3: forged admission_status MUST fail closed even with recomputed digests
        let mut forged_env: BoundaryManifestEnvelope =
            serde_json::from_str(&orig_manifest).expect("parse manifest");
        forged_env.payload.admission_status = "certified".to_string();
        let (pb3, mac) = compute_manifest_digests(&forged_env.payload).expect("digests");
        forged_env.payload_blake3 = pb3;
        forged_env.keyed_mac_blake3 = mac;
        fs::write(
            &manifest_path,
            serde_json::to_string_pretty(&forged_env).expect("ser"),
        )
        .expect("write forged manifest");
        let err_forged = verify_boundary_manifest(&out_dir)
            .expect_err("forged admission_status MUST fail closed");
        assert_eq!(err_forged.code, "E_PKG_FORGED_ADMISSION_STATUS");
        fs::write(&manifest_path, &orig_manifest).expect("restore manifest");

        // Negative control 4: 1-bit flip in C header MUST fail closed
        let header_path = out_dir.join("mcp_egress_filter.h");
        let orig_header = fs::read(&header_path).expect("read header");
        let mut tampered_header = orig_header.clone();
        tampered_header[0] ^= 0x01;
        fs::write(&header_path, &tampered_header).expect("write tampered header");
        let err_header = verify_boundary_manifest(&out_dir)
            .expect_err("1-bit header tamper MUST fail closed");
        assert_eq!(err_header.code, "E_PKG_HEADER_TAMPERED");
        fs::write(&header_path, &orig_header).expect("restore header");

        let _ = fs::remove_dir_all(&out_dir);
    }

    #[test]
    fn mcp_egress_5000_call_zen5_prot_none_silicon_parity_and_hotswap() {
        let root = repo_root();
        let ssa_path = root.join("kernels/gatekeeper/mcp_egress_filter.nssa");
        let dossier_path = root.join("tools/noble-spec-dossier/dossiers/mcp-egress-filter.v1.json");
        let out_dir = temp_test_dir("silicon-5000");

        let report = build_boundary_package(&ssa_path, &dossier_path, &out_dir)
            .expect("build_boundary_package must succeed");
        let so_bytes = fs::read(out_dir.join("mcp_egress_filter.so")).expect("read .so");
        let (_, _, symbol_bytes) =
            inspect_elf64_so_security(&so_bytes, "mcp_egress_filter").expect("extract symbol");

        // Generate 5,000 deterministic test cases covering all 6 decision codes + boundaries
        // and evaluate each against the independent Rust reference oracle.
        const TOTAL_CALLS: usize = 5000;
        let mut rng: u64 = 0x5048_4153_4532_4D43;
        let mut next_u64 = || -> u64 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };

        let default_slots: [&[u8]; 4] = [
            b"tools/read",
            b"tools/list",
            b"resources/read",
            b"prompts/get",
        ];
        let methods: [&[u8]; 6] = [
            b"tools/read",
            b"tools/list",
            b"resources/read",
            b"prompts/get",
            b"tools/exec",
            b"admin/root",
        ];

        // Compact binary test vector file:
        // Header: u64 count
        // Per case: u64 req_len, u64 flags, u8 policy[128], u32 payload_len, u8 payload[payload_len],
        //           i64 exp_rc, u64 exp_off, i64 exp_slot, u64 exp_scan
        let mut vectors = Vec::with_capacity(TOTAL_CALLS * 260);
        vectors.extend_from_slice(&(TOTAL_CALLS as u64).to_le_bytes());

        let mut code_counts = [0usize; 6]; // idx 0..5 => decisions 0, -1, -2, -3, -4, -5

        for case_idx in 0..TOTAL_CALLS {
            let mut req = [0u8; 4096];
            let mut policy = [0u8; 128];

            let mut min_len: u64 = 2;
            let mut max_len: u64 = 4096;
            let mut slot_count: u64 = 4;
            let mut prefix_off: u64 = 11;
            let flags: u64 = next_u64() & 1;

            for (s, slot) in default_slots.iter().enumerate() {
                let base = 32 + s * 16;
                policy[base] = slot.len() as u8;
                policy[base + 1..base + 1 + slot.len()].copy_from_slice(slot);
            }

            let mode = case_idx % 16;
            let method = methods[(next_u64() as usize) % methods.len()];
            let mut payload = Vec::with_capacity(128);
            payload.extend_from_slice(b"{\"method\":\"");
            payload.extend_from_slice(method);
            payload.extend_from_slice(b"\",\"arg\":\"");
            let tag = format!("v{}", next_u64() & 0xffff);
            payload.extend_from_slice(tag.as_bytes());
            match mode {
                0..=3 => {
                    // Valid JSON + allowed/denied methods
                    payload.extend_from_slice(b"\"}");
                }
                4 => {
                    // Allowed whitespace (\t \n \r) + safe single dot + safe dollar
                    payload.extend_from_slice(b"\t\n\r$9.5\"}");
                }
                5 => {
                    // Path traversal `..` -> -4
                    payload.extend_from_slice(b"/../../etc/passwd\"}");
                }
                6 => {
                    // Command substitution `$(` -> -3
                    payload.extend_from_slice(b"$(whoami)\"}");
                }
                7 => {
                    // Backtick -> -3
                    payload.extend_from_slice(b"`id`\"}");
                }
                8 => {
                    // Pipe or semicolon -> -3
                    if (case_idx & 1) == 0 {
                        payload.extend_from_slice(b"a|b\"}");
                    } else {
                        payload.extend_from_slice(b"a;b\"}");
                    }
                }
                9 => {
                    // NUL or control byte or DEL -> -3
                    let bad = match case_idx % 3 {
                        0 => 0x00u8,
                        1 => 0x07u8,
                        _ => 0x7fu8,
                    };
                    payload.push(bad);
                    payload.extend_from_slice(b"\"}");
                }
                10 => {
                    // Backslash (denied iff flags & 1 == 1)
                    payload.extend_from_slice(b"a\\nb\"}");
                }
                11 => {
                    // Bad open brace -> -2
                    payload[0] = b'[';
                    payload.extend_from_slice(b"\"}");
                }
                12 => {
                    // Bad close brace -> -2
                    payload.extend_from_slice(b"\"]");
                }
                13 => {
                    // Bounds violation -> -1
                    payload.extend_from_slice(b"\"}");
                    if (case_idx & 1) == 0 {
                        min_len = 256;
                    } else {
                        max_len = 12;
                    }
                }
                14 => {
                    // slot_count == 0 or > 4 -> -5
                    payload.extend_from_slice(b"\"}");
                    slot_count = if (case_idx & 1) == 0 { 0 } else { 5 };
                }
                _ => {
                    // Exact 4096 B max-length boundary test (exercises hi PROT_NONE flush!)
                    payload.extend_from_slice(b"\"");
                    while payload.len() < 4095 {
                        payload.push(b' ');
                    }
                    payload.push(b'}');
                }
            }

            let req_len: u64 = if mode == 13 && (case_idx % 4) == 3 {
                u64::MAX // negative i64 (-1) -> must fail unsigned ule max_len!
            } else {
                payload.len() as u64
            };
            if mode == 14 && (case_idx % 4) == 3 {
                prefix_off = 4095;
            }

            policy[0..8].copy_from_slice(&min_len.to_le_bytes());
            policy[8..16].copy_from_slice(&max_len.to_le_bytes());
            policy[16..24].copy_from_slice(&slot_count.to_le_bytes());
            policy[24..32].copy_from_slice(&prefix_off.to_le_bytes());

            let copy_len = payload.len().min(4096);
            req[..copy_len].copy_from_slice(&payload[..copy_len]);

            let (exp_rc, exp_off, exp_slot, exp_scan) =
                mcp_egress_oracle_rust(&req, &policy, req_len, flags);
            let bucket = (-exp_rc) as usize;
            assert!(bucket < 6, "unexpected oracle decision {exp_rc}");
            code_counts[bucket] += 1;

            vectors.extend_from_slice(&req_len.to_le_bytes());
            vectors.extend_from_slice(&flags.to_le_bytes());
            vectors.extend_from_slice(&policy);
            vectors.extend_from_slice(&(copy_len as u32).to_le_bytes());
            vectors.extend_from_slice(&payload[..copy_len]);
            vectors.extend_from_slice(&exp_rc.to_le_bytes());
            vectors.extend_from_slice(&exp_off.to_le_bytes());
            vectors.extend_from_slice(&exp_slot.to_le_bytes());
            vectors.extend_from_slice(&exp_scan.to_le_bytes());
        }

        // Verify all 6 decision codes are exercised in the 5,000-call suite!
        for (idx, &cnt) in code_counts.iter().enumerate() {
            assert!(
                cnt > 0,
                "decision code -{} was not exercised in 5,000-call silicon suite",
                idx
            );
        }

        let sym_bin = out_dir.join("mcp_egress_symbol.bin");
        let vec_bin = out_dir.join("mcp_egress_vectors.bin");
        let tramp_s = out_dir.join("trampoline.S");
        let harness_c = out_dir.join("harness.c");
        let harness_bin = out_dir.join("mcp_egress_silicon_harness");

        let tramp_src = r#"
.text
.globl call_abi_checked
.type call_abi_checked, @function
call_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)
    movq %r9, 16(%rsp)

    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8,  %rcx

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_loop:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_loop

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r10
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je .Lok_rbx
    orq $1, %rcx
.Lok_rbx:
    movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je .Lok_rbp
    orq $2, %rcx
.Lok_rbp:
    movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je .Lok_r12
    orq $4, %rcx
.Lok_r12:
    movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je .Lok_r13
    orq $8, %rcx
.Lok_r13:
    movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je .Lok_r14
    orq $16, %rcx
.Lok_r14:
    movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je .Lok_r15
    orq $32, %rcx
.Lok_r15:
    cmpq 8(%rsp), %rsp
    je .Lok_rsp
    orq $64, %rcx
.Lok_rsp:
    movq 16(%rsp), %r9
    movq %rcx, (%r9)

    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_abi_checked, .-call_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

        let harness_src = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

extern uint64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

typedef struct {
    uint8_t *base;
    uint8_t *data;
    size_t data_size;
    size_t total_size;
} GuardedMem;

static GuardedMem alloc_guarded_rw(size_t data_pages_bytes) {
    const size_t page = 4096;
    size_t total = page + data_pages_bytes + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap"); exit(2); }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(b + page + data_pages_bytes, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    GuardedMem g = { b, b + page, data_pages_bytes, total };
    return g;
}

static GuardedMem load_guarded_rx(const uint8_t *code, size_t n) {
    size_t data_pages = ((n + 4095) / 4096) * 4096;
    GuardedMem g = alloc_guarded_rw(data_pages);
    memset(g.data, 0xCC, data_pages);
    memcpy(g.data, code, n);
    if (mprotect(g.data, data_pages, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect RX");
        exit(2);
    }
    return g;
}

static uint64_t rd_u64(const uint8_t *p) {
    uint64_t v = 0;
    memcpy(&v, p, 8);
    return v;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: %s <symbol_bin> <vectors_bin>\n", argv[0]);
        return 2;
    }

    FILE *fc = fopen(argv[1], "rb");
    if (!fc) { perror("open symbol"); return 2; }
    fseek(fc, 0, SEEK_END);
    long csz = ftell(fc);
    rewind(fc);
    uint8_t *code = (uint8_t *)malloc((size_t)csz);
    if (!code || fread(code, 1, (size_t)csz, fc) != (size_t)csz) { perror("read symbol"); return 2; }
    fclose(fc);

    FILE *fv = fopen(argv[2], "rb");
    if (!fv) { perror("open vectors"); return 2; }
    uint64_t total_calls = 0;
    if (fread(&total_calls, 8, 1, fv) != 1) { perror("read count"); return 2; }

    /* Slot A: initial W^X PROT_READ|PROT_EXEC mapping */
    GuardedMem rx_a = load_guarded_rx(code, (size_t)csz);
    GuardedMem rx_b = { NULL, NULL, 0, 0 };
    void *active_fn = rx_a.data;

    /* 4096 B req flush against BOTH lo and hi PROT_NONE simultaneously;
     * 128 B policy alternating lo-guard and hi-guard PROT_NONE flush. */
    GuardedMem req_mem = alloc_guarded_rw(4096);
    GuardedMem pol_mem = alloc_guarded_rw(4096);
    uint8_t req_snap[4096];
    uint8_t pol_hdr_snap[96];

    uint64_t mismatches = 0;
    uint64_t clobbers = 0;
    uint64_t req_mutations = 0;
    uint64_t hotswaps = 0;

    for (uint64_t i = 0; i < total_calls; i++) {
        if (i == total_calls / 2) {
            /* Live W^X hot-swap A -> B via mprotect(PROT_READ|PROT_EXEC) and retire A to PROT_NONE */
            rx_b = load_guarded_rx(code, (size_t)csz);
            if (mprotect(rx_a.data, rx_a.data_size, PROT_NONE) != 0) {
                perror("retire slot A");
                return 2;
            }
            active_fn = rx_b.data;
            hotswaps++;
        }

        uint64_t req_len = 0, flags = 0;
        uint8_t pol_in[128];
        uint32_t plen = 0;
        if (fread(&req_len, 8, 1, fv) != 1 ||
            fread(&flags, 8, 1, fv) != 1 ||
            fread(pol_in, 1, 128, fv) != 128 ||
            fread(&plen, 4, 1, fv) != 1 ||
            plen > 4096) {
            fprintf(stderr, "corrupt vector at %llu\n", (unsigned long long)i);
            return 2;
        }
        memset(req_mem.data, 0, 4096);
        if (plen > 0 && fread(req_mem.data, 1, plen, fv) != plen) {
            fprintf(stderr, "corrupt payload at %llu\n", (unsigned long long)i);
            return 2;
        }
        int64_t exp_rc = 0, exp_slot = 0;
        uint64_t exp_off = 0, exp_scan = 0;
        if (fread(&exp_rc, 8, 1, fv) != 1 ||
            fread(&exp_off, 8, 1, fv) != 1 ||
            fread(&exp_slot, 8, 1, fv) != 1 ||
            fread(&exp_scan, 8, 1, fv) != 1) {
            fprintf(stderr, "corrupt expected at %llu\n", (unsigned long long)i);
            return 2;
        }

        uint8_t *pol = (i & 1) ? (pol_mem.data + 4096 - 128) : pol_mem.data;
        memcpy(pol, pol_in, 128);
        memcpy(req_snap, req_mem.data, 4096);
        memcpy(pol_hdr_snap, pol_in, 96);

        uint64_t clob = 0;
        uint64_t rc_u = call_abi_checked(
            active_fn,
            (uint64_t)(uintptr_t)req_mem.data,
            (uint64_t)(uintptr_t)pol,
            req_len,
            flags,
            &clob
        );
        int64_t got_rc = (int64_t)rc_u;
        int64_t got_dec = (int64_t)rd_u64(pol + 96);
        uint64_t got_off = rd_u64(pol + 104);
        int64_t got_slot = (int64_t)rd_u64(pol + 112);
        uint64_t got_scan = rd_u64(pol + 120);

        if (clob != 0) clobbers++;
        if (memcmp(req_mem.data, req_snap, 4096) != 0) req_mutations++;
        if (memcmp(pol, pol_hdr_snap, 96) != 0 ||
            got_rc != exp_rc ||
            got_dec != exp_rc ||
            got_off != exp_off ||
            got_slot != exp_slot ||
            got_scan != exp_scan) {
            if (mismatches < 5) {
                fprintf(stderr,
                    "MISMATCH call=%llu got=(rc=%lld dec=%lld off=%llu slot=%lld scan=%llu) exp=(rc=%lld off=%llu slot=%lld scan=%llu)\n",
                    (unsigned long long)i,
                    (long long)got_rc, (long long)got_dec, (unsigned long long)got_off,
                    (long long)got_slot, (unsigned long long)got_scan,
                    (long long)exp_rc, (unsigned long long)exp_off,
                    (long long)exp_slot, (unsigned long long)exp_scan);
            }
            mismatches++;
        }
    }

    fclose(fv);
    free(code);
    printf("CALLS=%llu MISMATCHES=%llu CLOBBERS=%llu REQ_MUTATIONS=%llu HOTSWAPS=%llu\n",
        (unsigned long long)total_calls,
        (unsigned long long)mismatches,
        (unsigned long long)clobbers,
        (unsigned long long)req_mutations,
        (unsigned long long)hotswaps);
    return (mismatches == 0 && clobbers == 0 && req_mutations == 0 && hotswaps == 1) ? 0 : 1;
}
"#;

        fs::write(&sym_bin, &symbol_bytes).expect("write symbol bin");
        fs::write(&vec_bin, &vectors).expect("write vectors bin");
        fs::write(&tramp_s, tramp_src.as_bytes()).expect("write trampoline.S");
        fs::write(&harness_c, harness_src.as_bytes()).expect("write harness.c");

        let cc = std::env::var("CC")
            .ok()
            .filter(|s| !s.trim().is_empty())
            .unwrap_or_else(|| {
                let nix_clang =
                    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
                if Path::new(nix_clang).is_file() {
                    nix_clang.to_string()
                } else {
                    "cc".to_string()
                }
            });

        let compile = Command::new(&cc)
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&harness_c)
            .arg(&tramp_s)
            .arg("-o")
            .arg(&harness_bin)
            .output()
            .expect("spawn host C compiler");
        assert!(
            compile.status.success(),
            "failed compiling silicon harness:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&compile.stdout),
            String::from_utf8_lossy(&compile.stderr)
        );

        let run = Command::new(&harness_bin)
            .arg(&sym_bin)
            .arg(&vec_bin)
            .output()
            .expect("run Zen 5 PROT_NONE silicon harness");
        let stdout = String::from_utf8_lossy(&run.stdout).trim().to_string();
        let stderr = String::from_utf8_lossy(&run.stderr).trim().to_string();
        assert!(
            run.status.success(),
            "5,000-call Zen 5 PROT_NONE parity harness failed (text_len={} B, stack={} B):\nstdout: {stdout}\nstderr: {stderr}",
            report.symbol_text_len,
            report.static_stack_bound_bytes
        );
        assert_eq!(
            stdout,
            "CALLS=5000 MISMATCHES=0 CLOBBERS=0 REQ_MUTATIONS=0 HOTSWAPS=1",
            "unexpected silicon harness output"
        );

        let _ = fs::remove_dir_all(&out_dir);
    }
}
