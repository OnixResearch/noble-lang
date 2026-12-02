#![forbid(unsafe_code)]

use noble_pcc::cli::try_dispatch_pcc_cli;

fn print_usage() {
    eprintln!(
        "noble-pcc 0.1.0 — Trusted Noble SSA Proof-Carrying Code Consumer\n\
         \n\
         Subcommands:\n\
           verify-elf-pcc          Verify scalar ELF64 PCC certificate in Lean 4.35\n\
           verify-linked-pcc       Verify compositional linked ELF64 binary (validateLinkedBinary + checkProgSafe + nanoda_bin 8MB)\n\
           coverage-report         Emit canonical loader-view ELF64 PF_X coverage report from verified PCC receipts\n\
           check-coverage-gate     Fail-closed CI monotonicity gate on absolute unverified_text_bytes\n\
           prove-elf-btv           Prove & embed scalar ELF64 BTV note\n\
           verify-mem-pcc          Verify memory/loop/SIMD ELF64 PCC certificate (+ nanoda_bin / leanchecker-paranoid)\n\
           prove-mem-btv           Prove & embed memory/loop/SIMD ELF64 BTV note\n\
           verify-nanoda-export    Independently verify a Lean NDJSON export with nanoda_bin\n\
           verify-elf              Verify FFI ELF64 `.note.noble.cert` integrity receipt\n\
           register-refinement     Register a verified SSA refinement in BLAKE3 store\n\
           resolve-pinned          Resolve a pinned implementation from BLAKE3 store\n\
           resolve-and-check-call  Resolve callee by BLAKE3 hash & check call preconditions\n\
           propagate-hash          Propagate hash updates across namespace/files\n\
           refinement-store        Grouped store commands (register|resolve-pinned|resolve-and-check-call|propagate-hash)"
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--version" {
        println!("noble-pcc 0.1.0");
        return;
    }
    if args.len() == 2 && matches!(args[1].as_str(), "--help" | "-h") {
        print_usage();
        return;
    }
    if try_dispatch_pcc_cli(&args) {
        return;
    }
    print_usage();
    std::process::exit(2);
}
