#![forbid(unsafe_code)]

mod babble;
mod contract_prove;
mod egg_p1;
mod ngraph_opt;
mod protocol;
mod wire_opt;

use std::io::Read as _;

use protocol::{ProducerStats, Request, Response};

fn dispatch(req: &Request) -> Response {
    match req {
        Request::EggP1(r) => egg_p1::handle(r),
        Request::ContractProve(r) => contract_prove::handle(r),
        Request::NgraphOpt(r) => ngraph_opt::handle(r),
        Request::WireOpt(r) => wire_opt::handle(r),
        Request::BabbleExtract(r) => babble::handle(r),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let input = if args.len() == 3 && args[1] == "--request" {
        match std::fs::read_to_string(&args[2]) {
            Ok(s) => s,
            Err(err) => {
                let resp = Response::unknown(
                    "producer-internal",
                    format!("failed reading request file: {err}"),
                    ProducerStats::default(),
                );
                println!("{}", serde_json::to_string(&resp).unwrap_or_default());
                std::process::exit(2);
            }
        }
    } else if args.len() == 2 && args[1] == "--version" {
        println!("noble-egglog-worker 0.1.0 (egglog 3.0.0)");
        return;
    } else {
        let mut buf = String::new();
        if let Err(err) = std::io::stdin().read_to_string(&mut buf) {
            let resp = Response::unknown(
                "producer-internal",
                format!("failed reading stdin: {err}"),
                ProducerStats::default(),
            );
            println!("{}", serde_json::to_string(&resp).unwrap_or_default());
            std::process::exit(2);
        }
        buf
    };

    const MAX_EGGLOG_REQ_BYTES: u64 = 64 * 1024 * 1024;
    if noble_verified_cores::tools_dev_core::check_egglog_and_codebase_gate(
        input.len() as u64,
        MAX_EGGLOG_REQ_BYTES,
        !input.trim().is_empty(),
    )
    .is_err()
    {
        let resp = Response::unknown(
            "producer-internal",
            format!("invalid request payload length {}", input.len()),
            ProducerStats::default(),
        );
        println!("{}", serde_json::to_string(&resp).unwrap_or_default());
        std::process::exit(2);
    }

    let req: Request = match serde_json::from_str(&input) {
        Ok(r) => r,
        Err(err) => {
            let resp = Response::unknown(
                "producer-internal",
                format!("invalid JSON request: {err}"),
                ProducerStats::default(),
            );
            println!("{}", serde_json::to_string(&resp).unwrap_or_default());
            std::process::exit(2);
        }
    };

    let resp = dispatch(&req);
    println!("{}", serde_json::to_string(&resp).unwrap_or_default());
}

