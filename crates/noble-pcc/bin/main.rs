#![forbid(unsafe_code)]

use noble_os_port::StdHostIoPort;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let usage = || {
        eprintln!(
            "noble-pcc 0.1.0 — Trusted Noble SSA Proof-Carrying Code Consumer\n\n\
             Subcommands:\n  verify-static-pvh-entry  verify-lms-envelope  \
             boundary-audit  check-claim-registry"
        );
    };
    match args.get(1).map(String::as_str) {
        Some("--version") if args.len() == 2 => println!("noble-pcc 0.1.0"),
        Some("--help" | "-h") if args.len() == 2 => usage(),
        _ => match noble_pcc::cli::try_dispatch_pcc_cli(&StdHostIoPort::new(), &args) {
            Some(0) => {}
            Some(code) => std::process::exit(code),
            None => {
                usage();
                std::process::exit(2);
            }
        },
    }
}
