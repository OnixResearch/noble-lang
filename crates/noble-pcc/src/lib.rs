#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
extern crate alloc;

use alloc::string::String;
use noble_pcc_elf_core::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher;
use noble_ssa_ast::pcc_types::bytes_to_hex;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn pcc_err(code: &'static str, msg: impl Into<String>) -> pcc_elf::PccElfError {
    pcc_elf::PccElfError::new(code, msg)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct HashBuf(pub(crate) CoreDomainHasher);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl HashBuf {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn new(d: &str) -> Self {
        Self(CoreDomainHasher::new_domain(d.as_bytes()))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn raw(&mut self, b: &[u8]) {
        self.0.update_bytes(b);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn u64(&mut self, v: u64) {
        self.0.update_u64_le(v);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn lstr0(&mut self, s: &str) {
        self.0.update_len_prefixed_cstr(s.as_bytes());
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn opt_str(&mut self, o: Option<&str>, nul: bool) {
        match o {
            Some(s) => {
                self.raw(&[1u8]);
                self.0.update_u64_le(s.len() as u64);
                self.raw(s.as_bytes());
                if nul {
                    self.raw(&[0u8]);
                }
            }
            None => self.raw(&[0u8]),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn strs(&mut self, xs: &[String], nul: bool) {
        self.u64(xs.len() as u64);
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= xs@.len(), decreases xs@.len() - i))]
        while i < xs.len() {
            let s = xs[i].as_str();
            self.u64(s.len() as u64);
            self.raw(s.as_bytes());
            if nul {
                self.raw(&[0u8]);
            }
            i = i + 1;
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn hex(self) -> String {
        let d = self.0.finalize();
        bytes_to_hex(&d)
    }
}

pub mod claim_registry;
pub mod cli;
pub mod loader_image;
pub mod pcc_elf;
pub mod pcc_report;
pub mod pqc_lms;
pub mod release;
pub mod strict_json;
