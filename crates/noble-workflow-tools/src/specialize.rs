#![forbid(unsafe_code)]
//! Proof-Carrying Runtime Specialization for Declarative Firewall Policies.
//!
//! Ports `tools/noble-specialize/specialize.mjs`.

use std::fs;
use std::path::PathBuf;

use noble_spec_dossier::canon::canonicalize_serde_value;
use serde::{Deserialize, Serialize};
use serde_json::json;

use crate::common::{blake3_domain_hex, blake3_hex, ParsedArgs};

pub const ACTION_ALLOW: i64 = 1;
pub const ACTION_DROP: i64 = -30;
pub const ACTION_RATE_LIMIT: i64 = -42;
pub const TBL_BYTE_LEN: usize = 1024;
pub const PKT_BYTE_LEN: usize = 64;
pub const MAX_RULES: usize = 8;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FirewallRule {
    pub id: u32,
    pub name: String,
    pub proto: u32,
    pub dst_port: u32,
    pub src_prefix: u32,
    pub src_mask: u32,
    pub action: i64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FirewallPolicy {
    pub name: String,
    pub version: u32,
    pub default_action: i64,
    pub rules: Vec<FirewallRule>,
}

#[derive(Clone, Debug, Serialize)]
pub struct SpecializedNssa {
    pub fn_name: String,
    pub policy_blake3: String,
    pub nssa_blake3: String,
    pub wildcard_checks_eliminated: usize,
    pub immediate_comparisons_emitted: usize,
    pub table_mem_loads_eliminated: usize,
    pub nssa_source: String,
}

pub fn policy_v1() -> FirewallPolicy {
    FirewallPolicy {
        name: "edge-http-acl-v1".to_string(),
        version: 1,
        default_action: ACTION_DROP,
        rules: vec![
            FirewallRule {
                id: 1,
                name: "allow_public_https".to_string(),
                proto: 6,
                dst_port: 443,
                src_prefix: 0,
                src_mask: 0,
                action: ACTION_ALLOW,
            },
            FirewallRule {
                id: 2,
                name: "allow_internal_http".to_string(),
                proto: 6,
                dst_port: 80,
                src_prefix: 0x0a00_0000,
                src_mask: 0xff00_0000,
                action: ACTION_ALLOW,
            },
            FirewallRule {
                id: 3,
                name: "ratelimit_external_http".to_string(),
                proto: 6,
                dst_port: 80,
                src_prefix: 0,
                src_mask: 0,
                action: ACTION_RATE_LIMIT,
            },
            FirewallRule {
                id: 4,
                name: "allow_admin_ssh".to_string(),
                proto: 6,
                dst_port: 22,
                src_prefix: 0xc0a8_0100,
                src_mask: 0xffff_ff00,
                action: ACTION_ALLOW,
            },
            FirewallRule {
                id: 5,
                name: "drop_external_ssh".to_string(),
                proto: 6,
                dst_port: 22,
                src_prefix: 0,
                src_mask: 0,
                action: ACTION_DROP,
            },
            FirewallRule {
                id: 6,
                name: "allow_internal_dns".to_string(),
                proto: 17,
                dst_port: 53,
                src_prefix: 0x0a00_0000,
                src_mask: 0xff00_0000,
                action: ACTION_ALLOW,
            },
            FirewallRule {
                id: 7,
                name: "drop_redis_exposure".to_string(),
                proto: 6,
                dst_port: 6379,
                src_prefix: 0,
                src_mask: 0,
                action: ACTION_DROP,
            },
            FirewallRule {
                id: 8,
                name: "ratelimit_dmz_icmp".to_string(),
                proto: 1,
                dst_port: 0,
                src_prefix: 0xac10_0000,
                src_mask: 0xffff_0000,
                action: ACTION_RATE_LIMIT,
            },
        ],
    }
}

pub fn policy_v2() -> FirewallPolicy {
    FirewallPolicy {
        name: "edge-http-acl-v2-hotswap".to_string(),
        version: 2,
        default_action: ACTION_DROP,
        rules: vec![
            FirewallRule {
                id: 1,
                name: "emergency_block_203_0_113_24".to_string(),
                proto: 0,
                dst_port: 0,
                src_prefix: 0xcb00_7100,
                src_mask: 0xffff_ff00,
                action: ACTION_DROP,
            },
            FirewallRule {
                id: 2,
                name: "allow_internal_http_alt_8080".to_string(),
                proto: 6,
                dst_port: 8080,
                src_prefix: 0x0a00_0000,
                src_mask: 0xff00_0000,
                action: ACTION_ALLOW,
            },
            FirewallRule {
                id: 3,
                name: "allow_public_https".to_string(),
                proto: 6,
                dst_port: 443,
                src_prefix: 0,
                src_mask: 0,
                action: ACTION_ALLOW,
            },
            FirewallRule {
                id: 4,
                name: "allow_internal_http".to_string(),
                proto: 6,
                dst_port: 80,
                src_prefix: 0x0a00_0000,
                src_mask: 0xff00_0000,
                action: ACTION_ALLOW,
            },
            FirewallRule {
                id: 5,
                name: "drop_external_http".to_string(),
                proto: 6,
                dst_port: 80,
                src_prefix: 0,
                src_mask: 0,
                action: ACTION_DROP,
            },
            FirewallRule {
                id: 6,
                name: "allow_admin_ssh".to_string(),
                proto: 6,
                dst_port: 22,
                src_prefix: 0xc0a8_0100,
                src_mask: 0xffff_ff00,
                action: ACTION_ALLOW,
            },
            FirewallRule {
                id: 7,
                name: "allow_internal_dns".to_string(),
                proto: 17,
                dst_port: 53,
                src_prefix: 0x0a00_0000,
                src_mask: 0xff00_0000,
                action: ACTION_ALLOW,
            },
            FirewallRule {
                id: 8,
                name: "ratelimit_internal_redis_diag".to_string(),
                proto: 6,
                dst_port: 6379,
                src_prefix: 0x0a00_0000,
                src_mask: 0xff00_0000,
                action: ACTION_RATE_LIMIT,
            },
        ],
    }
}

pub fn compute_policy_blake3(policy: &FirewallPolicy) -> Result<String, String> {
    let v = serde_json::to_value(policy).map_err(|e| format!("JSON error: {e}"))?;
    let canon = canonicalize_serde_value(&v).map_err(|e| format!("Canon error: {e}"))?;
    Ok(blake3_domain_hex(
        "noble-firewall-policy/v1",
        canon.as_str(),
    ))
}

pub fn eval_policy_oracle(
    policy: &FirewallPolicy,
    proto: u32,
    dst_port: u32,
    src_ip: u32,
) -> (i64, u32) {
    for r in &policy.rules {
        let p_ok = r.proto == 0 || proto == r.proto;
        let pt_ok = r.dst_port == 0 || dst_port == r.dst_port;
        let ip_ok = (src_ip & r.src_mask) == (r.src_prefix & r.src_mask);
        if p_ok && pt_ok && ip_ok {
            return (r.action, r.id);
        }
    }
    (policy.default_action, 0)
}

fn emit_rule_chain(
    rules: &[FirewallRule],
    idx: usize,
    indent: &str,
    lines: &mut Vec<String>,
    wildcard_eliminated: &mut usize,
    imm_cmps: &mut usize,
) {
    if idx >= rules.len() {
        return;
    }
    let r = &rules[idx];
    let mut cond_vars = Vec::new();
    if r.proto != 0 {
        lines.push(format!("{indent}%r{idx}_p = i64.eq %proto, {}", r.proto));
        cond_vars.push(format!("%r{idx}_p"));
        *imm_cmps += 1;
    } else {
        *wildcard_eliminated += 1;
    }
    if r.dst_port != 0 {
        lines.push(format!(
            "{indent}%r{idx}_pt = i64.eq %dst_port, {}",
            r.dst_port
        ));
        cond_vars.push(format!("%r{idx}_pt"));
        *imm_cmps += 1;
    } else {
        *wildcard_eliminated += 1;
    }
    if r.src_mask != 0 {
        let mask_hex = format!("0x{:X}", r.src_mask);
        let pref_hex = format!("0x{:X}", r.src_prefix & r.src_mask);
        lines.push(format!("{indent}%r{idx}_m = const {mask_hex}"));
        lines.push(format!("{indent}%r{idx}_pf = const {pref_hex}"));
        lines.push(format!("{indent}%r{idx}_ipm = i64.and %src_ip, %r{idx}_m"));
        lines.push(format!("{indent}%r{idx}_ip = i64.eq %r{idx}_ipm, %r{idx}_pf"));
        cond_vars.push(format!("%r{idx}_ip"));
        *imm_cmps += 1;
    } else {
        *wildcard_eliminated += 1;
    }

    if cond_vars.is_empty() {
        lines.push(format!("{indent}%verdict = const {}", r.action));
        lines.push(format!("{indent}%matched_id = const {}", r.id));
        return;
    }

    let mut cur = cond_vars[0].clone();
    for (ci, next) in cond_vars.iter().enumerate().skip(1) {
        let combined = format!("%r{idx}_c{ci}");
        lines.push(format!("{indent}{combined} = i64.and {cur}, {next}"));
        cur = combined;
    }
    lines.push(format!("{indent}if {cur} {{"));
    lines.push(format!("{indent}  %verdict = const {}", r.action));
    lines.push(format!("{indent}  %matched_id = const {}", r.id));
    if idx + 1 < rules.len() {
        lines.push(format!("{indent}}} else {{"));
        let next_indent = format!("{indent}  ");
        emit_rule_chain(
            rules,
            idx + 1,
            &next_indent,
            lines,
            wildcard_eliminated,
            imm_cmps,
        );
    }
    lines.push(format!("{indent}}}"));
}

pub fn specialize_policy_to_nssa(
    policy: &FirewallPolicy,
    fn_name: &str,
) -> Result<SpecializedNssa, String> {
    if policy.rules.is_empty() || policy.rules.len() > MAX_RULES {
        return Err(format!(
            "Policy rule count {} outside 1..={MAX_RULES}",
            policy.rules.len()
        ));
    }
    let mut wildcard_checks_eliminated = 0usize;
    let mut immediate_comparisons_emitted = 0usize;
    let table_mem_loads_eliminated = policy.rules.len() * 6;

    let mut lines = vec![
        format!("// Proof-Carrying Runtime-Specialized Firewall Kernel: {fn_name}"),
        format!(
            "// Policy: {} (version={}, rules={})",
            policy.name,
            policy.version,
            policy.rules.len()
        ),
        format!("@pre writable_const 0 {TBL_BYTE_LEN}"),
        format!("@pre writable_const 1 {PKT_BYTE_LEN}"),
        format!("fn {fn_name}(buf.u8 %tbl, buf.u8 %pkt, %op: i64, %arg: i64) -> i64 {{"),
        "  %c0 = const 0".to_string(),
        "  %c1 = const 1".to_string(),
        "  %c8 = const 8".to_string(),
        "  %c16 = const 16".to_string(),
        "  %c24 = const 24".to_string(),
        "  %c32 = const 32".to_string(),
        "  %c40 = const 40".to_string(),
        "  %c48 = const 48".to_string(),
        "  %c56 = const 56".to_string(),
        format!("  %act_allow = const {ACTION_ALLOW}"),
        format!("  %act_rl = const {ACTION_RATE_LIMIT}"),
        "  %proto = buf.load.u64 %pkt, %c0".to_string(),
        "  %dst_port = buf.load.u64 %pkt, %c8".to_string(),
        "  %src_ip = buf.load.u64 %pkt, %c16".to_string(),
        format!("  let mut %verdict = const {}", policy.default_action),
        "  let mut %matched_id = copy %c0".to_string(),
    ];

    emit_rule_chain(
        &policy.rules,
        0,
        "  ",
        &mut lines,
        &mut wildcard_checks_eliminated,
        &mut immediate_comparisons_emitted,
    );

    lines.extend([
        "  %cnt = buf.load.u64 %tbl, %c24".to_string(),
        "  %cnt1 = i64.add %cnt, %c1".to_string(),
        "  buf.store.u64 %tbl, %c24, %cnt1".to_string(),
        "  buf.store.u64 %tbl, %c56, %matched_id".to_string(),
        "  buf.store.u64 %pkt, %c32, %verdict".to_string(),
        "  buf.store.u64 %pkt, %c40, %matched_id".to_string(),
        "  ret %verdict".to_string(),
        "}".to_string(),
    ]);

    let nssa_source = format!("{}\n", lines.join("\n"));
    let policy_blake3 = compute_policy_blake3(policy)?;
    let nssa_blake3 = blake3_hex(nssa_source.as_bytes());
    Ok(SpecializedNssa {
        fn_name: fn_name.to_string(),
        policy_blake3,
        nssa_blake3,
        wildcard_checks_eliminated,
        immediate_comparisons_emitted,
        table_mem_loads_eliminated,
        nssa_source,
    })
}

pub fn run_specialize_cli(args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err(
            "Usage: noble-workflow-tools specialize <emit-nssa|eval-oracle> [--policy v1|v2|<file.json>] [--out FILE]"
                .to_string(),
        );
    }
    let parsed = ParsedArgs::parse(&args[1..])?;
    let policy = match parsed.get("policy").unwrap_or("v1") {
        "v1" => policy_v1(),
        "v2" => policy_v2(),
        path => {
            let raw =
                fs::read_to_string(path).map_err(|e| format!("Failed reading policy {path}: {e}"))?;
            serde_json::from_str(&raw).map_err(|e| format!("Invalid policy JSON {path}: {e}"))?
        }
    };
    match args[0].as_str() {
        "emit-nssa" => {
            let fn_name = parsed.get("fn-name").unwrap_or("spec_firewall_exec");
            let spec = specialize_policy_to_nssa(&policy, fn_name)?;
            if let Some(out_path) = parsed.get("out") {
                let p = PathBuf::from(out_path);
                if let Some(parent) = p.parent() {
                    fs::create_dir_all(parent)
                        .map_err(|e| format!("Failed creating {}: {e}", parent.display()))?;
                }
                fs::write(&p, &spec.nssa_source)
                    .map_err(|e| format!("Failed writing {}: {e}", p.display()))?;
            }
            println!(
                "{}",
                serde_json::to_string_pretty(&spec).map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        "eval-oracle" => {
            let proto = parsed.get_u64("proto")?.unwrap_or(6) as u32;
            let dst_port = parsed.get_u64("dst-port")?.unwrap_or(443) as u32;
            let src_ip = parsed.get_u64("src-ip")?.unwrap_or(0x0a00_0001) as u32;
            let (verdict, matched_id) = eval_policy_oracle(&policy, proto, dst_port, src_ip);
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({
                    "policy": policy.name,
                    "policy_blake3": compute_policy_blake3(&policy)?,
                    "proto": proto,
                    "dst_port": dst_port,
                    "src_ip": src_ip,
                    "verdict": verdict,
                    "matched_rule_id": matched_id,
                }))
                .map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        other => Err(format!(
            "Unknown specialize subcommand '{other}' (expected emit-nssa or eval-oracle)"
        )),
    }
}
