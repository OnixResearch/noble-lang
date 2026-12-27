#![forbid(unsafe_code)]

use noble_os_port::StdHostIoPort;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let code =
        noble_witness_check::cli_dispatch::dispatch_witness_check_cli(&StdHostIoPort::new(), &args);
    if code != 0 {
        std::process::exit(code);
    }
}
