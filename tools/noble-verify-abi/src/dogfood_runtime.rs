//! Audited Native StoreWorld `.npkg` v3 Execution Runtime (`AdmittedStoreWorldRuntime`).
//!
//! Gate 17 (`xtask::admission_gate`) compliant admission + W^X RX sealing + safe 4-arg StoreWorld
//! native x86-64 / AArch64 execution backed exclusively by:
//! 1. `noble_verify_core::npkg_v3_core::verify_npkg_v3_and_admit` (UNCONDITIONAL `#![no_std]`
//!    `NoStdLeanKernel` `NLD1` proof replay + consumer statement binding + exact code-byte binding
//!    + meaning-closure pin + authentication).
//! 2. `NpkgV3Admitted::mint_seal_permit()` + `native_exec_image()` + Verus checks
//!    (`check_npkg_v3_replay_before_rx`, `check_fat_host_isa_selected`).
//! 3. `OsExecMemoryPort` (`mmap(RW)` -> `mprotect(RX)` + `CPUID; LFENCE` / `DC CVAU; DSB ISH;
//!    IC IVAU; DSB ISH; ISB`), re-verifying the sealed RX BLAKE3 against `SealPermit` before
//!    exposing any callable symbol.

use core::fmt;
use std::collections::BTreeMap;

use noble_pcc_elf_core::tcb_parsers::strict_json_core::{
    parse_strict_u64_decimal, scan_json_string_end, skip_json_ws, validate_strict_json_document,
    STRICT_JSON_MAX_DEPTH,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit, verify_npkg_v3_and_admit_integrity_only, NpkgExecArch,
    NpkgV3AdmissionPolicy, NpkgV3Auth, NpkgV3CodeBound, ProofSemanticsClass, SealPermit,
    E_NPKG_V3_EXEC_ARCH_ABSENT, E_NPKG_V3_STRUCTURAL_INVALID, E_NPKG_V3_UNAUTHENTICATED,
};
use noble_verify_core::ports::SealedExecRegion;

use crate::os_exec_memory::OsExecMemoryPort;

pub const E_DOGFOOD_UNKNOWN_SYMBOL: &str = "E_DOGFOOD_UNKNOWN_SYMBOL";
pub const E_DOGFOOD_SYMBOL_OOB: &str = "E_DOGFOOD_SYMBOL_OOB";
pub const E_DOGFOOD_EMPTY_BUFFER: &str = "E_DOGFOOD_EMPTY_BUFFER";
pub const E_DOGFOOD_ABI_MISMATCH: &str = "E_DOGFOOD_ABI_MISMATCH";
pub const E_DOGFOOD_BUFFER_TOO_SMALL: &str = "E_DOGFOOD_BUFFER_TOO_SMALL";
pub const E_DOGFOOD_BUFFER_OVERLAP: &str = "E_DOGFOOD_BUFFER_OVERLAP";

/// Structured fail-closed error returned by [`AdmittedStoreWorldRuntime`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DogfoodRuntimeError {
    pub code: &'static str,
    pub message: String,
}

impl DogfoodRuntimeError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for DogfoodRuntimeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for DogfoodRuntimeError {}

/// Verified calling-convention ABI for an admitted host-ISA symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmittedSymbolAbi {
    /// Pure zero-pointer scalar ABI: up to 6 `i64` arguments returning `i64`.
    Scalar6,
    /// StoreWorld 4-arg ABI `(ro_buf0, rw_buf1, arg2, arg3) -> i64` with verified `@pre`
    /// minimum byte-length bounds for `buf0` and `buf1`.
    StoreWorldRo0 {
        min_buf0_len: usize,
        min_buf1_len: usize,
    },
    /// StoreWorld 4-arg ABI `(rw_buf0, rw_buf1, arg2, arg3) -> i64` with verified `@pre`
    /// minimum byte-length bounds for `buf0` and `buf1`.
    StoreWorldRw {
        min_buf0_len: usize,
        min_buf1_len: usize,
    },
    /// No explicit ABI metadata declared in container; C-ABI entrypoints fail closed.
    Unspecified,
}

/// Metadata for a single host-ISA admitted symbol inside [`AdmittedStoreWorldRuntime`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedSymbolInfo {
    pub name: String,
    pub exec_offset: usize,
    pub size_bytes: usize,
    pub stack_bound_bytes: u32,
    pub spec_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub abi: AdmittedSymbolAbi,
}

struct MetaJsonCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> MetaJsonCursor<'a> {
    fn skip_ws(&mut self) {
        self.pos = skip_json_ws(self.bytes, self.pos);
    }

    fn err(msg: impl Into<String>) -> DogfoodRuntimeError {
        DogfoodRuntimeError::new(E_NPKG_V3_STRUCTURAL_INVALID, msg)
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), DogfoodRuntimeError> {
        self.skip_ws();
        if self.pos < self.bytes.len() && self.bytes[self.pos] == expected {
            self.pos += 1;
            Ok(())
        } else {
            Err(Self::err("unexpected token in .npkg v3 metadata JSON"))
        }
    }

    fn parse_plain_string(&mut self) -> Result<String, DogfoodRuntimeError> {
        self.skip_ws();
        if self.pos >= self.bytes.len() || self.bytes[self.pos] != b'"' {
            return Err(Self::err("expected JSON string in .npkg v3 metadata"));
        }
        let end = scan_json_string_end(self.bytes, self.pos)
            .map_err(|_| Self::err("invalid JSON string in .npkg v3 metadata"))?;
        let inner = &self.bytes[self.pos + 1..end - 1];
        if inner.contains(&b'\\') {
            return Err(Self::err(
                "escaped string unsupported in symbol_abis metadata",
            ));
        }
        let s = core::str::from_utf8(inner)
            .map_err(|_| Self::err("non-UTF8 string in .npkg v3 metadata"))?
            .to_string();
        self.pos = end;
        Ok(s)
    }

    fn parse_usize_pos(&mut self) -> Result<usize, DogfoodRuntimeError> {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let v = parse_strict_u64_decimal(&self.bytes[start..self.pos])
            .map_err(|_| Self::err("invalid integer bound in symbol_abis metadata"))?;
        let out = usize::try_from(v)
            .map_err(|_| Self::err("integer bound overflow in symbol_abis metadata"))?;
        if out == 0 {
            return Err(Self::err("symbol_abis minimum buffer length must be >= 1"));
        }
        Ok(out)
    }

    fn skip_value(&mut self, depth: usize) -> Result<(), DogfoodRuntimeError> {
        if depth > STRICT_JSON_MAX_DEPTH {
            return Err(Self::err("metadata JSON depth exceeded"));
        }
        self.skip_ws();
        let Some(&b) = self.bytes.get(self.pos) else {
            return Err(Self::err("unexpected EOF in metadata JSON"));
        };
        match b {
            b'"' => {
                self.pos = scan_json_string_end(self.bytes, self.pos)
                    .map_err(|_| Self::err("invalid JSON string in metadata"))?;
                Ok(())
            }
            b'{' => {
                self.pos += 1;
                self.skip_ws();
                if self.bytes.get(self.pos) == Some(&b'}') {
                    self.pos += 1;
                    return Ok(());
                }
                loop {
                    self.skip_ws();
                    self.pos = scan_json_string_end(self.bytes, self.pos)
                        .map_err(|_| Self::err("invalid object key in metadata"))?;
                    self.expect_byte(b':')?;
                    self.skip_value(depth + 1)?;
                    self.skip_ws();
                    match self.bytes.get(self.pos) {
                        Some(&b',') => self.pos += 1,
                        Some(&b'}') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        _ => return Err(Self::err("malformed object in metadata")),
                    }
                }
            }
            b'[' => {
                self.pos += 1;
                self.skip_ws();
                if self.bytes.get(self.pos) == Some(&b']') {
                    self.pos += 1;
                    return Ok(());
                }
                loop {
                    self.skip_value(depth + 1)?;
                    self.skip_ws();
                    match self.bytes.get(self.pos) {
                        Some(&b',') => self.pos += 1,
                        Some(&b']') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        _ => return Err(Self::err("malformed array in metadata")),
                    }
                }
            }
            _ => {
                while let Some(&c) = self.bytes.get(self.pos) {
                    if c == b',' || c == b'}' || c == b']' || c.is_ascii_whitespace() {
                        break;
                    }
                    self.pos += 1;
                }
                Ok(())
            }
        }
    }

    fn parse_symbol_abi_entry(&mut self) -> Result<AdmittedSymbolAbi, DogfoodRuntimeError> {
        self.expect_byte(b'{')?;
        let mut abi_kind: Option<String> = None;
        let mut min_buf0_len: Option<usize> = None;
        let mut min_buf1_len: Option<usize> = None;
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b'}') {
            return Err(Self::err("empty symbol_abis entry"));
        }
        loop {
            let key = self.parse_plain_string()?;
            self.expect_byte(b':')?;
            match key.as_str() {
                "abi" => {
                    if abi_kind.replace(self.parse_plain_string()?).is_some() {
                        return Err(Self::err("duplicate `abi` key in symbol_abis entry"));
                    }
                }
                "min_buf0_len" => {
                    if min_buf0_len.replace(self.parse_usize_pos()?).is_some() {
                        return Err(Self::err(
                            "duplicate `min_buf0_len` key in symbol_abis entry",
                        ));
                    }
                }
                "min_buf1_len" => {
                    if min_buf1_len.replace(self.parse_usize_pos()?).is_some() {
                        return Err(Self::err(
                            "duplicate `min_buf1_len` key in symbol_abis entry",
                        ));
                    }
                }
                _ => {
                    return Err(Self::err(format!(
                        "unknown key `{key}` in symbol_abis entry"
                    )))
                }
            }
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b'}') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err(Self::err("malformed symbol_abis entry")),
            }
        }
        match (abi_kind.as_deref(), min_buf0_len, min_buf1_len) {
            (Some("scalar6"), None, None) => Ok(AdmittedSymbolAbi::Scalar6),
            (Some("store_world_ro0"), Some(b0), Some(b1)) => Ok(AdmittedSymbolAbi::StoreWorldRo0 {
                min_buf0_len: b0,
                min_buf1_len: b1,
            }),
            (Some("store_world_rw"), Some(b0), Some(b1)) => Ok(AdmittedSymbolAbi::StoreWorldRw {
                min_buf0_len: b0,
                min_buf1_len: b1,
            }),
            _ => Err(Self::err(
                "invalid symbol_abis entry (kind or buffer bounds mismatch)",
            )),
        }
    }

    fn parse_symbol_abis_map(
        &mut self,
    ) -> Result<BTreeMap<String, AdmittedSymbolAbi>, DogfoodRuntimeError> {
        self.expect_byte(b'{')?;
        let mut out = BTreeMap::new();
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            return Ok(out);
        }
        loop {
            let sym = self.parse_plain_string()?;
            self.expect_byte(b':')?;
            let abi = self.parse_symbol_abi_entry()?;
            if out.insert(sym, abi).is_some() {
                return Err(Self::err("duplicate symbol in symbol_abis metadata"));
            }
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b'}') => {
                    self.pos += 1;
                    return Ok(out);
                }
                _ => return Err(Self::err("malformed symbol_abis map")),
            }
        }
    }
}

fn parse_symbol_abis_from_metadata(
    meta_bytes: &[u8],
) -> Result<BTreeMap<String, AdmittedSymbolAbi>, DogfoodRuntimeError> {
    if meta_bytes.is_empty() {
        return Ok(BTreeMap::new());
    }
    validate_strict_json_document(meta_bytes, STRICT_JSON_MAX_DEPTH)
        .map_err(|_| MetaJsonCursor::err("metadata is not valid strict JSON"))?;
    let mut cur = MetaJsonCursor {
        bytes: meta_bytes,
        pos: 0,
    };
    cur.skip_ws();
    if cur.bytes.get(cur.pos) != Some(&b'{') {
        return Ok(BTreeMap::new());
    }
    cur.pos += 1;
    cur.skip_ws();
    if cur.bytes.get(cur.pos) == Some(&b'}') {
        return Ok(BTreeMap::new());
    }
    let mut abis: Option<BTreeMap<String, AdmittedSymbolAbi>> = None;
    loop {
        cur.skip_ws();
        let key_start = cur.pos;
        let key_end = scan_json_string_end(cur.bytes, key_start)
            .map_err(|_| MetaJsonCursor::err("invalid top-level metadata key"))?;
        cur.pos = key_end;
        let key_inner = &cur.bytes[key_start + 1..key_end - 1];
        cur.expect_byte(b':')?;
        if key_inner == b"symbol_abis" {
            let map = cur.parse_symbol_abis_map()?;
            if abis.replace(map).is_some() {
                return Err(MetaJsonCursor::err(
                    "duplicate `symbol_abis` key in metadata",
                ));
            }
        } else {
            cur.skip_value(1)?;
        }
        cur.skip_ws();
        match cur.bytes.get(cur.pos) {
            Some(&b',') => cur.pos += 1,
            Some(&b'}') => break,
            _ => return Err(MetaJsonCursor::err("malformed top-level metadata JSON")),
        }
    }
    Ok(abis.unwrap_or_default())
}

fn derive_symbol_abi(
    symbol_name: &str,
    target_root: &str,
    declared_abis: &BTreeMap<String, AdmittedSymbolAbi>,
) -> AdmittedSymbolAbi {
    if let Some(&abi) = declared_abis.get(symbol_name) {
        return abi;
    }
    if target_root == "NobleCodeBind.x86_code_returns_zero"
        || target_root == "NobleCodeBind.a64_code_returns_zero"
    {
        return AdmittedSymbolAbi::Scalar6;
    }
    AdmittedSymbolAbi::Unspecified
}

/// Live OS-W^X sealed native `.npkg` v3 execution runtime for admitted StoreWorld 4-arg kernels.
///
/// Can ONLY be constructed through [`Self::admit_and_seal_npkg_v3`], which enforces Gate 17
/// `verify_npkg_v3_and_admit` + `SealPermit` + `native_exec_image()` + Verus W^X invariants +
/// hardware I-cache coherency barrier before any machine code becomes executable.
pub struct AdmittedStoreWorldRuntime {
    exec_port: OsExecMemoryPort,
    sealed: SealedExecRegion,
    symbols: BTreeMap<String, AdmittedSymbolInfo>,
    exec_text_blake3: [u8; 32],
    npkg_blake3: [u8; 32],
    replayed_symbol_count: usize,
    delta_checked_decls: u32,
    delta_checked_theorems: u32,
    delta_checked_defs: u32,
    steps_used: u64,
    semantics_class: ProofSemanticsClass,
}

impl AdmittedStoreWorldRuntime {
    /// Semantic strength class of the proof that admitted this runtime (`IsaRefinement` vs
    /// `IntegrityByteBindingOnly`).
    pub const fn semantics_class(&self) -> ProofSemanticsClass {
        self.semantics_class
    }

    /// Admit an `.npkg` v3 container under `auth` and `policy` (requiring ISA-refinement consumer
    /// statements, code bindings, meaning-closure pins, and authentication for 100% of symbols),
    /// then seal ONLY the host-ISA executable image into OS W^X `PROT_READ | PROT_EXEC` pages.
    pub fn admit_and_seal_npkg_v3(
        npkg_bytes: &[u8],
        auth: &NpkgV3Auth<'_>,
        policy: &NpkgV3AdmissionPolicy<'_>,
        max_exec_pool_bytes: usize,
    ) -> Result<Self, DogfoodRuntimeError> {
        let admitted = verify_npkg_v3_and_admit(npkg_bytes, auth, policy)
            .map_err(|e| DogfoodRuntimeError::new(e.code, e.message))?;
        let permit = admitted
            .mint_seal_permit()
            .map_err(|e| DogfoodRuntimeError::new(e.code, e.message))?;
        Self::seal_verified_permit_rx(
            npkg_bytes,
            admitted.code_bound(),
            permit,
            ProofSemanticsClass::IsaRefinement,
            max_exec_pool_bytes,
        )
    }

    /// Admit an `.npkg` v3 container carrying an integrity-only byte-binding theorem
    /// (e.g. `*CodeNonEmpty` dogfood harnesses) via `verify_npkg_v3_and_admit_integrity_only`.
    /// Records `semantics_class() == ProofSemanticsClass::IntegrityByteBindingOnly`.
    pub fn admit_and_seal_npkg_v3_integrity_only(
        npkg_bytes: &[u8],
        auth: &NpkgV3Auth<'_>,
        policy: &NpkgV3AdmissionPolicy<'_>,
        max_exec_pool_bytes: usize,
    ) -> Result<Self, DogfoodRuntimeError> {
        let admitted = verify_npkg_v3_and_admit_integrity_only(npkg_bytes, auth, policy)
            .map_err(|e| DogfoodRuntimeError::new(e.code, e.message))?;
        let permit = admitted
            .mint_integrity_seal_permit()
            .map_err(|e| DogfoodRuntimeError::new(e.code, e.message))?;
        Self::seal_verified_permit_rx(
            npkg_bytes,
            admitted.code_bound(),
            permit,
            ProofSemanticsClass::IntegrityByteBindingOnly,
            max_exec_pool_bytes,
        )
    }

    fn seal_verified_permit_rx(
        npkg_bytes: &[u8],
        code_bound: &NpkgV3CodeBound<'_>,
        permit: SealPermit,
        semantics_class: ProofSemanticsClass,
        max_exec_pool_bytes: usize,
    ) -> Result<Self, DogfoodRuntimeError> {
        let view = code_bound.view();
        let structure = view.structure();
        let exec_bytes = structure
            .native_exec_image()
            .map_err(|e| DogfoodRuntimeError::new(e.code, e.message))?;

        let permit_ok = match semantics_class {
            ProofSemanticsClass::IsaRefinement => permit.is_admitted(),
            ProofSemanticsClass::IntegrityByteBindingOnly => permit.is_integrity_admitted(),
        };
        let host_code: u8 = u8::from(!exec_bytes.is_empty());
        let selected_code: u8 = u8::from(permit.matches_staged_bytes(&exec_bytes));
        if noble_verified_cores::embed_core::check_npkg_v3_replay_before_rx(
            view.statement_bound(),
            view.code_bound(),
            view.authenticated(),
        )
        .is_err()
            || noble_verified_cores::embed_core::check_fat_host_isa_selected(
                selected_code,
                host_code,
            )
            .is_err()
            || noble_verified_cores::store_core::check_store_first_execution_admitted(
                true,
                permit.matches_staged_bytes(&exec_bytes),
                permit_ok,
                false,
            )
            .is_err()
            || !permit_ok
            || !permit.matches_staged_bytes(&exec_bytes)
        {
            return Err(DogfoodRuntimeError::new(
                E_NPKG_V3_UNAUTHENTICATED,
                "SealPermit digest/length or provenance mismatch before RX sealing",
            ));
        }

        let host_arch = NpkgExecArch::native().ok_or_else(|| {
            DogfoodRuntimeError::new(
                E_NPKG_V3_EXEC_ARCH_ABSENT,
                "host architecture is not supported by .npkg v3 native execution",
            )
        })?;

        let declared_abis = parse_symbol_abis_from_metadata(structure.metadata_slice())?;
        let flat_syms = structure.symbols();
        let mut symbols = BTreeMap::new();
        for entry in structure.proof_entries() {
            if NpkgExecArch::of_profile(entry.isa_profile()) != Some(host_arch) {
                continue;
            }
            let sym = flat_syms.get(entry.symbol_index()).ok_or_else(|| {
                DogfoodRuntimeError::new(
                    E_NPKG_V3_STRUCTURAL_INVALID,
                    format!(
                        "proof entry symbol_index {} out of bounds (len={})",
                        entry.symbol_index(),
                        flat_syms.len()
                    ),
                )
            })?;
            let exec_offset = usize::try_from(sym.exec_offset()).map_err(|_| {
                DogfoodRuntimeError::new(E_DOGFOOD_SYMBOL_OOB, "symbol exec_offset overflow")
            })?;
            let size_bytes = usize::try_from(sym.size_bytes()).map_err(|_| {
                DogfoodRuntimeError::new(E_DOGFOOD_SYMBOL_OOB, "symbol size_bytes overflow")
            })?;
            let end = exec_offset.checked_add(size_bytes).ok_or_else(|| {
                DogfoodRuntimeError::new(E_DOGFOOD_SYMBOL_OOB, "symbol range overflow")
            })?;
            if size_bytes == 0 || end > exec_bytes.len() {
                return Err(DogfoodRuntimeError::new(
                    E_DOGFOOD_SYMBOL_OOB,
                    format!(
                        "symbol `{}` range [{exec_offset}..{end}) outside host exec image ({} B)",
                        entry.symbol_name(),
                        exec_bytes.len()
                    ),
                ));
            }
            if symbols.contains_key(entry.symbol_name()) {
                return Err(DogfoodRuntimeError::new(
                    E_NPKG_V3_STRUCTURAL_INVALID,
                    format!(
                        "duplicate host-ISA symbol `{}` in admitted .npkg v3",
                        entry.symbol_name()
                    ),
                ));
            }
            let abi = derive_symbol_abi(entry.symbol_name(), entry.target_root(), &declared_abis);
            symbols.insert(
                entry.symbol_name().to_string(),
                AdmittedSymbolInfo {
                    name: entry.symbol_name().to_string(),
                    exec_offset,
                    size_bytes,
                    stack_bound_bytes: entry.stack_bound_bytes(),
                    spec_id: *entry.spec_id(),
                    artifact_blake3: *entry.artifact_blake3(),
                    abi,
                },
            );
        }

        if symbols.is_empty() {
            return Err(DogfoodRuntimeError::new(
                E_NPKG_V3_EXEC_ARCH_ABSENT,
                "admitted .npkg v3 contains zero host-ISA symbols",
            ));
        }

        let mut delta_checked_decls: u32 = 0;
        let mut delta_checked_theorems: u32 = 0;
        let mut delta_checked_defs: u32 = 0;
        let mut steps_used: u64 = 0;
        for rec in view.replayed_symbols() {
            let rep = rec.kernel_report();
            delta_checked_decls = delta_checked_decls
                .saturating_add(u32::try_from(rep.delta_checked_decls()).unwrap_or(u32::MAX));
            delta_checked_theorems = delta_checked_theorems
                .saturating_add(u32::try_from(rep.delta_checked_theorems()).unwrap_or(u32::MAX));
            delta_checked_defs = delta_checked_defs
                .saturating_add(u32::try_from(rep.delta_checked_defs()).unwrap_or(u32::MAX));
            steps_used = steps_used.saturating_add(rep.steps_used());
        }

        let page_aligned_min = exec_bytes
            .len()
            .div_ceil(4096)
            .saturating_mul(4096)
            .max(4096);
        let pool_cap = max_exec_pool_bytes.max(page_aligned_min);
        let mut exec_port = OsExecMemoryPort::new(pool_cap);
        let sealed = noble_verify_core::npkg_v3_core::stage_and_seal_exec_port_with_permit(
            &mut exec_port,
            &permit,
            &exec_bytes,
        )
        .map_err(|e| DogfoodRuntimeError::new(e.code, e.message))?;

        let exec_text_blake3 = *structure.exec_text_blake3();
        let npkg_blake3 = *blake3::hash(npkg_bytes).as_bytes();
        let replayed_symbol_count = view.replayed_symbol_count();

        Ok(Self {
            exec_port,
            sealed,
            symbols,
            exec_text_blake3,
            npkg_blake3,
            replayed_symbol_count,
            delta_checked_decls,
            delta_checked_theorems,
            delta_checked_defs,
            steps_used,
            semantics_class,
        })
    }

    fn lookup_symbol(&self, symbol: &str) -> Result<&AdmittedSymbolInfo, DogfoodRuntimeError> {
        self.symbols.get(symbol).ok_or_else(|| {
            DogfoodRuntimeError::new(
                E_DOGFOOD_UNKNOWN_SYMBOL,
                format!("unknown admitted symbol `{symbol}`"),
            )
        })
    }

    pub(crate) fn require_symbols(
        &self,
        facade: &str,
        syms: &[&str],
    ) -> Result<(), DogfoodRuntimeError> {
        for &sym in syms {
            if self.symbol_info(sym).is_none() {
                return Err(DogfoodRuntimeError::new(
                    E_DOGFOOD_UNKNOWN_SYMBOL,
                    format!("{facade} missing required symbol `{sym}`"),
                ));
            }
        }
        Ok(())
    }

    /// Invoke an admitted StoreWorld symbol `(ctx, io, arg2, arg3)` where `io` holds a
    /// bounded read-only copy of `input` (padded to `io_cap`) and verify non-mutation.
    ///
    /// # Safety
    /// Caller guarantees `ctx.len()` and `io_cap` satisfy the symbol's admitted `@pre` bounds.
    pub(crate) unsafe fn call_ctx_ro_io(
        &self,
        sym: &str,
        ctx: &mut [u8],
        input: &[u8],
        io_cap: usize,
        arg2: i64,
        arg3: i64,
        err_large: &'static str,
        err_mutated: &'static str,
    ) -> Result<i64, DogfoodRuntimeError> {
        if input.len() > io_cap {
            return Err(DogfoodRuntimeError::new(
                err_large,
                format!("{sym} input {} > {io_cap}", input.len()),
            ));
        }
        let mut io = vec![0u8; io_cap];
        io[..input.len()].copy_from_slice(input);
        let rc = unsafe { self.call_symbol_rw(sym, ctx, &mut io, arg2, arg3)? };
        if &io[..input.len()] != input {
            return Err(DogfoodRuntimeError::new(
                err_mutated,
                format!("{sym} mutated read-only input buffer"),
            ));
        }
        Ok(rc)
    }

    /// Invoke an admitted StoreWorld symbol `(req_buf, out, arg2, arg3)` where `req_buf` holds
    /// a bounded read-only copy of `req` (padded to `req_cap`) and verify non-mutation.
    ///
    /// # Safety
    /// Caller guarantees `req_cap` and `out.len()` satisfy the symbol's admitted `@pre` bounds.
    pub(crate) unsafe fn call_ro_req_out(
        &self,
        sym: &str,
        req: &[u8],
        req_cap: usize,
        out: &mut [u8],
        arg2: i64,
        arg3: i64,
        err_large: &'static str,
        err_mutated: &'static str,
    ) -> Result<i64, DogfoodRuntimeError> {
        if req.len() > req_cap {
            return Err(DogfoodRuntimeError::new(
                err_large,
                format!("{sym} req {} > {req_cap}", req.len()),
            ));
        }
        let mut req_buf = vec![0u8; req_cap];
        req_buf[..req.len()].copy_from_slice(req);
        let rc = unsafe { self.call_symbol_rw(sym, &mut req_buf, out, arg2, arg3)? };
        if &req_buf[..req.len()] != req {
            return Err(DogfoodRuntimeError::new(
                err_mutated,
                format!("{sym} mutated read-only request buffer"),
            ));
        }
        Ok(rc)
    }

    /// Return the live OS-W^X `PROT_READ | PROT_EXEC` entry address of an admitted symbol
    /// for compositional trampoline dispatch across independently sealed RX pages.
    pub fn symbol_rx_vaddr(&self, symbol: &str) -> Result<usize, DogfoodRuntimeError> {
        let info = self.lookup_symbol(symbol)?;
        self.exec_port
            .sealed_entry_ptr(&self.sealed, info.exec_offset)
            .map(|p| p as usize)
            .map_err(|e| DogfoodRuntimeError::new(e.code, e.message))
    }

    /// Invoke an admitted StoreWorld 4-arg symbol whose first buffer is read-only (`buf0`)
    /// and second buffer is writable (`buf1`).
    ///
    /// # Safety
    /// The caller must ensure `buf0` and `buf1` satisfy the symbol's admitted `@pre` byte-length
    /// preconditions and that the admitted symbol obeys the StoreWorld 4-arg System V / AAPCS64
    /// calling convention.
    pub unsafe fn call_symbol_ro0(
        &self,
        symbol: &str,
        buf0: &[u8],
        buf1: &mut [u8],
        arg2: i64,
        arg3: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        let info = self.lookup_symbol(symbol)?;
        let fn_ptr = self
            .exec_port
            .sealed_entry_ptr(&self.sealed, info.exec_offset)
            .map_err(|e| DogfoodRuntimeError::new(e.code, e.message))?;
        // SAFETY: `self.sealed` was admitted via `verify_npkg_v3_and_admit`, sealed RX with
        // I-cache coherency barrier, and `info.exec_offset < exec_bytes.len()`.
        let func: extern "C" fn(*const u8, *mut u8, i64, i64) -> i64 =
            unsafe { core::mem::transmute(fn_ptr) };
        Ok(func(buf0.as_ptr(), buf1.as_mut_ptr(), arg2, arg3))
    }

    /// Invoke an admitted StoreWorld 4-arg symbol whose both buffers (`buf0`, `buf1`) are writable.
    ///
    /// # Safety
    /// Same preconditions as [`Self::call_symbol_ro0`], with both `buf0` and `buf1` writable and
    /// non-overlapping (guaranteed by Rust `&mut [u8]` references).
    pub unsafe fn call_symbol_rw(
        &self,
        symbol: &str,
        buf0: &mut [u8],
        buf1: &mut [u8],
        arg2: i64,
        arg3: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        let info = self.lookup_symbol(symbol)?;
        let fn_ptr = self
            .exec_port
            .sealed_entry_ptr(&self.sealed, info.exec_offset)
            .map_err(|e| DogfoodRuntimeError::new(e.code, e.message))?;
        // SAFETY: `self.sealed` was admitted via `verify_npkg_v3_and_admit`, sealed RX with
        // I-cache coherency barrier, and `info.exec_offset < exec_bytes.len()`.
        let func: extern "C" fn(*mut u8, *mut u8, i64, i64) -> i64 =
            unsafe { core::mem::transmute(fn_ptr) };
        Ok(func(buf0.as_mut_ptr(), buf1.as_mut_ptr(), arg2, arg3))
    }

    /// Invoke an admitted pure-scalar (zero-pointer) symbol taking up to 6 `i64` arguments.
    ///
    /// # Safety
    /// The caller must ensure the admitted symbol obeys the System V AMD64 / AAPCS64 integer-only
    /// calling convention with `<= 6` scalar arguments and zero pointer dereferences.
    pub unsafe fn call_symbol_scalar_6arg(
        &self,
        symbol: &str,
        a0: i64,
        a1: i64,
        a2: i64,
        a3: i64,
        a4: i64,
        a5: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        let info = self.lookup_symbol(symbol)?;
        let fn_ptr = self
            .exec_port
            .sealed_entry_ptr(&self.sealed, info.exec_offset)
            .map_err(|e| DogfoodRuntimeError::new(e.code, e.message))?;
        // SAFETY: `self.sealed` was admitted via `verify_npkg_v3_and_admit`, sealed RX with
        // I-cache coherency barrier, and `info.exec_offset < exec_bytes.len()`.
        let func: extern "C" fn(i64, i64, i64, i64, i64, i64) -> i64 =
            unsafe { core::mem::transmute(fn_ptr) };
        Ok(func(a0, a1, a2, a3, a4, a5))
    }

    /// Invoke an admitted pure-scalar (zero-pointer) symbol taking up to 6 `i64` arguments,
    /// enforcing that the symbol's verified ABI is `AdmittedSymbolAbi::Scalar6`.
    pub fn call_symbol_scalar6_checked(
        &self,
        symbol: &str,
        a0: i64,
        a1: i64,
        a2: i64,
        a3: i64,
        a4: i64,
        a5: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        let info = self.lookup_symbol(symbol)?;
        if !matches!(info.abi, AdmittedSymbolAbi::Scalar6) {
            return Err(DogfoodRuntimeError::new(
                E_DOGFOOD_ABI_MISMATCH,
                format!("symbol `{symbol}` does not have verified Scalar6 ABI"),
            ));
        }
        // SAFETY: `info.abi == AdmittedSymbolAbi::Scalar6` was verified at admission time.
        unsafe { self.call_symbol_scalar_6arg(symbol, a0, a1, a2, a3, a4, a5) }
    }

    /// Invoke an admitted StoreWorld 4-arg symbol `(ro_buf0, rw_buf1, arg2, arg3)` from raw FFI
    /// pointers, enforcing `AdmittedSymbolAbi::StoreWorldRo0 { min_buf0_len, min_buf1_len }`,
    /// checked non-overlap of `[buf0_ptr, buf0_ptr + buf0_len)` and `[buf1_ptr, buf1_ptr + buf1_len)`
    /// (zero Rust `&[u8]`/`&mut [u8]` aliasing UB), and minimum `@pre` byte-length bounds.
    ///
    /// # Safety
    /// Caller guarantees `[buf0_ptr, buf0_ptr + buf0_len)` is readable and
    /// `[buf1_ptr, buf1_ptr + buf1_len)` is writable for the duration of the call.
    pub unsafe fn call_symbol_ro0_checked_raw(
        &self,
        symbol: &str,
        buf0_ptr: *const u8,
        buf0_len: usize,
        buf1_ptr: *mut u8,
        buf1_len: usize,
        arg2: i64,
        arg3: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        let info = self.lookup_symbol(symbol)?;
        let AdmittedSymbolAbi::StoreWorldRo0 {
            min_buf0_len,
            min_buf1_len,
        } = info.abi
        else {
            return Err(DogfoodRuntimeError::new(
                E_DOGFOOD_ABI_MISMATCH,
                format!("symbol `{symbol}` does not have verified StoreWorldRo0 ABI"),
            ));
        };
        if buf0_ptr.is_null() || buf1_ptr.is_null() || buf0_len == 0 || buf1_len == 0 {
            return Err(DogfoodRuntimeError::new(
                E_DOGFOOD_EMPTY_BUFFER,
                "StoreWorldRo0 buffers must be non-null and non-empty",
            ));
        }
        if buf0_len < min_buf0_len || buf1_len < min_buf1_len {
            return Err(DogfoodRuntimeError::new(
                E_DOGFOOD_BUFFER_TOO_SMALL,
                format!(
                    "symbol `{symbol}` requires buf0 >= {min_buf0_len} B and buf1 >= {min_buf1_len} B (got {buf0_len}, {buf1_len})"
                ),
            ));
        }
        let b0_start = buf0_ptr as usize;
        let b0_end = b0_start.checked_add(buf0_len).ok_or_else(|| {
            DogfoodRuntimeError::new(E_DOGFOOD_BUFFER_OVERLAP, "buf0 address range overflow")
        })?;
        let b1_start = buf1_ptr as usize;
        let b1_end = b1_start.checked_add(buf1_len).ok_or_else(|| {
            DogfoodRuntimeError::new(E_DOGFOOD_BUFFER_OVERLAP, "buf1 address range overflow")
        })?;
        if b0_start < b1_end && b1_start < b0_end {
            return Err(DogfoodRuntimeError::new(
                E_DOGFOOD_BUFFER_OVERLAP,
                format!(
                    "symbol `{symbol}` buf0 [0x{b0_start:x}..0x{b0_end:x}) overlaps buf1 [0x{b1_start:x}..0x{b1_end:x})"
                ),
            ));
        }
        let fn_ptr = self
            .exec_port
            .sealed_entry_ptr(&self.sealed, info.exec_offset)
            .map_err(|e| DogfoodRuntimeError::new(e.code, e.message))?;
        // SAFETY: `self.sealed` was admitted via `verify_npkg_v3_and_admit`, sealed RX with
        // I-cache coherency barrier, ABI and `@pre` lengths match, and buffers are disjoint.
        let func: extern "C" fn(*const u8, *mut u8, i64, i64) -> i64 =
            unsafe { core::mem::transmute(fn_ptr) };
        Ok(func(buf0_ptr, buf1_ptr, arg2, arg3))
    }

    /// Irreversibly revoke the sealed RX pages to `PROT_NONE` guard pages.
    pub fn revoke_rx(&mut self) -> Result<(), DogfoodRuntimeError> {
        self.exec_port
            .revoke_rx_region(self.sealed)
            .map_err(|e| DogfoodRuntimeError::new(e.code, e.message))
    }

    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        &self.exec_text_blake3
    }

    pub const fn npkg_blake3(&self) -> &[u8; 32] {
        &self.npkg_blake3
    }

    pub const fn sealed(&self) -> &SealedExecRegion {
        &self.sealed
    }

    pub const fn replayed_symbol_count(&self) -> usize {
        self.replayed_symbol_count
    }

    pub const fn delta_checked_decls(&self) -> u32 {
        self.delta_checked_decls
    }

    pub const fn delta_checked_theorems(&self) -> u32 {
        self.delta_checked_theorems
    }

    pub const fn delta_checked_defs(&self) -> u32 {
        self.delta_checked_defs
    }

    pub const fn steps_used(&self) -> u64 {
        self.steps_used
    }

    pub fn symbol_info(&self, name: &str) -> Option<&AdmittedSymbolInfo> {
        self.symbols.get(name)
    }

    pub fn symbol_names(&self) -> Vec<&str> {
        self.symbols.keys().map(String::as_str).collect()
    }
}

pub(crate) fn read_u64_le_at(buf: &[u8], off: usize) -> u64 {
    let mut b = [0u8; 8];
    b.copy_from_slice(&buf[off..off + 8]);
    u64::from_le_bytes(b)
}
