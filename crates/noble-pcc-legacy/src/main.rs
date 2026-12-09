#![forbid(unsafe_code)]

use noble_pcc_legacy::cli::{run_register_refinement_cli, try_dispatch_legacy_pcc_cli};

fn print_usage() {
    eprintln!(
        "noble-pcc-legacy 0.1.0 — Legacy Pre-StoreWorld PCC & Refinement Store CLI\n\
         \n\
         Subcommands:\n\
           verify-elf-pcc                  Verify scalar ELF64 PCC certificate in Lean 4.35\n\
           verify-leaf-pcc                 Verify HW-56 proved leaf kernel against ELF64\n\
           verify-linked-pcc               Verify compositional linked ELF64 binary\n\
           verify-store-world-pcc          Verify StoreWorld linked ELF64 binary\n\
           verify-store-world-regalloc-pcc Verify register-allocated StoreWorld ELF64 binary\n\
           certify-sw-base                 Build & certify X86_64StoreWorldSem base .olean cache\n\
           prove-elf-btv                   Prove & embed scalar ELF64 BTV note\n\
           verify-mem-pcc          Verify memory/loop/SIMD ELF64 PCC certificate\n\
           prove-mem-btv           Prove & embed memory/loop/SIMD ELF64 BTV note\n\
           verify-nanoda-export    Independently verify a Lean NDJSON export with nanoda_bin\n\
           verify-elf              Verify FFI ELF64 `.note.noble.cert` integrity receipt\n\
           register-refinement     Register a verified SSA refinement in BLAKE3 store\n\
           resolve-pinned          Resolve a pinned implementation from BLAKE3 store\n\
           resolve-and-check-call  Resolve callee by BLAKE3 hash & check call preconditions\n\
           refinement-store        Grouped store commands (register|resolve-pinned|resolve-and-check-call)"
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 || matches!(args[1].as_str(), "--help" | "-h" | "help") {
        print_usage();
        std::process::exit(if args.len() < 2 { 2 } else { 0 });
    }
    if args[1] == "register-refinement" {
        run_register_refinement_cli(&args[2..]);
        return;
    }
    if try_dispatch_legacy_pcc_cli(&args) {
        return;
    }
    print_usage();
    std::process::exit(2);
}

#[cfg(test)]
mod tests {
    use noble_pcc_legacy::cli::parse_register_refinement_args;

    fn to_args(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn register_refinement_cli_defaults_to_strict_pinned_prover() {
        let (args, opts) = parse_register_refinement_args(&to_args(&[
            "--store",
            "store.json",
            "--ref",
            "ref.nssa",
            "--impl",
            "fast.nssa",
            "--fn",
            "rwkv7_offset_poly",
            "--expected-prior-store-blake3",
            "absent",
        ]))
        .expect("valid register-refinement CLI args");
        assert_eq!(args.fn_name, "rwkv7_offset_poly");
        assert!(!opts.allow_unpinned_prover);

        let (_args2, opts2) = parse_register_refinement_args(&to_args(&[
            "--store",
            "store.json",
            "--ref",
            "ref.nssa",
            "--impl",
            "fast.nssa",
            "--fn",
            "rwkv7_offset_poly",
            "--expected-prior-store-blake3",
            "absent",
            "--allow-unpinned-prover",
        ]))
        .expect("diagnostic opt-in flag parsed");
        assert!(opts2.allow_unpinned_prover);
    }
}
