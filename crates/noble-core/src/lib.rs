#![forbid(unsafe_code)]
//! First-Class Rust `Noble Core` Compiler Crate (`crates/noble-core`).
//!
//! Compiles high-level structured `Noble Core` (`.ncore`) featuring packed POD structs,
//! typed `Arena<T, N>`, tagged enums, `Result<i64, i64>` (`Ok`/`Err`), `match`,
//! big-endian `@be` fields, and `import @callee` / `call_sw` into canonical
//! `StoreWorld` `.nssa`, self-checked through
//! `noble_ssa::nssa_store_world_ir::parse_store_world_ssa_with_sw_store`.

pub mod ast;
pub mod lower;

pub use ast::{
    compute_core_alpha_blake3, parse_noble_core, CoreError, CoreErrorCode, CoreModule,
    CORE_ALPHA_DOMAIN, CORE_LAYOUT_DOMAIN,
};
pub use lower::{
    compile_to_store_world, compile_to_store_world_with_store, lower_module_to_nssa,
    CompileOutput, EnumSummary, FieldSummary, LoweredNssa, StructSummary,
};

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use noble_ssa::nssa_call_ir::{BuiltinCalleeKind, CalleeRegistry};
    use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

    use super::*;

    const SANDBOX_EXAMPLE: &str = include_str!("../examples/sandbox_policy.ncore");

    #[test]
    fn sandbox_policy_compiles_deterministically_and_validates() {
        let out1 = compile_to_store_world(SANDBOX_EXAMPLE).expect("compile run 1");
        let out2 = compile_to_store_world(SANDBOX_EXAMPLE).expect("compile run 2");

        assert!(out1.validated_by_noble_ssa);
        assert_eq!(out1.fn_name, "sandbox_policy_exec");
        assert_eq!(out1.nssa, out2.nssa, "nssa emission must be byte-identical");
        assert_eq!(out1.nssa_blake3, out2.nssa_blake3);
        assert_eq!(out1.core_blake3, out2.core_blake3);
        assert_eq!(out1.core_alpha_blake3, out2.core_alpha_blake3);
        assert_eq!(out1.ssa_canonical_blake3, out2.ssa_canonical_blake3);
        assert!(out1.stmt_count > 20);

        // Packed layout checks (zero manual byte-offset math!)
        assert_eq!(out1.structs["SandboxSlot"].size, 32);
        assert_eq!(out1.structs["SandboxSlot"].stride, 32);
        assert_eq!(out1.structs["SandboxTable"].size, 544);
        assert_eq!(out1.structs["SandboxReq"].size, 64);
        assert_eq!(out1.structs["SandboxTable"].fields[4].offset, 32);
        assert_eq!(
            out1.structs["SandboxTable"].fields[4].field_type,
            "Arena<SandboxSlot, 16>"
        );
        assert!(out1.nssa.contains("buf.store_be.u32"));
        assert!(out1.nssa.contains("buf.store_be.u16"));
    }

    #[test]
    fn alpha_renaming_and_whitespace_preserve_alpha_blake3() {
        let renamed = format!(
            "// Extra leading comment and whitespace\n\n{}",
            SANDBOX_EXAMPLE
                .replace("alloc_slot", "chosen_slot_idx")
                .replace("next_epoch", "bumped_epoch_val")
                .replace("caps_ok", "capabilities_valid")
                .replace("pages_ok", "page_budget_valid")
        );
        let out_orig = compile_to_store_world(SANDBOX_EXAMPLE).expect("compile orig");
        let out_ren = compile_to_store_world(&renamed).expect("compile renamed");

        assert_ne!(out_orig.core_blake3, out_ren.core_blake3);
        assert_eq!(out_orig.core_alpha_blake3, out_ren.core_alpha_blake3);
    }

    #[test]
    fn result_match_arena_and_be_roundtrip_eval() {
        let out = compile_to_store_world(SANDBOX_EXAMPLE).expect("compile sandbox_policy");
        let registry = CalleeRegistry::with_builtin_proved_kernels();
        let prog = parse_store_world_ssa(&out.nssa, &registry).expect("noble-ssa parse");

        let table_base: u64 = 0x10_0000;
        let io_base: u64 = 0x20_0000;
        let mut mem: BTreeMap<u64, u8> = BTreeMap::new();

        let write_u64 = |m: &mut BTreeMap<u64, u8>, addr: u64, v: u64| {
            for i in 0..8 {
                m.insert(addr + i, ((v >> (8 * i)) & 0xFF) as u8);
            }
        };
        let read_u32_be = |m: &BTreeMap<u64, u8>, addr: u64| -> u32 {
            let mut v = 0u32;
            for i in 0..4 {
                v = (v << 8) | u32::from(m.get(&(addr + i)).copied().unwrap_or(0));
            }
            v
        };

        // 1. SPAWN_SANDBOX (op=1): caps=0x07, mem_pages=16, step_quota=2 -> Ok(0)
        write_u64(&mut mem, io_base + 16, 0x07);
        write_u64(&mut mem, io_base + 24, 16);
        write_u64(&mut mem, io_base + 32, 2);
        let rc_spawn = eval_store_world_ssa(&prog, [table_base, io_base, 1, 0], &mut mem)
            .expect("eval spawn") as i64;
        assert_eq!(rc_spawn, 0);
        assert_eq!(read_u32_be(&mem, io_base + 56), 0x5342_4F58); // "SBOX"

        // 2. CHECK_SYSCALL (op=2): slot=0, epoch=1, caps=0x05, pages=8 -> Ok(1)
        write_u64(&mut mem, io_base, 0);
        write_u64(&mut mem, io_base + 8, 1);
        write_u64(&mut mem, io_base + 16, 0x05);
        write_u64(&mut mem, io_base + 24, 8);
        let rc_check1 = eval_store_world_ssa(&prog, [table_base, io_base, 2, 0], &mut mem)
            .expect("eval check1") as i64;
        assert_eq!(rc_check1, 1);

        // 3. Cap denied (0x08 not in 0x07) -> Err(-30), does not consume quota
        write_u64(&mut mem, io_base + 16, 0x08);
        let rc_deny = eval_store_world_ssa(&prog, [table_base, io_base, 2, 0], &mut mem)
            .expect("eval cap deny") as i64;
        assert_eq!(rc_deny, -30);

        // 4. Consume last step -> Ok(0), next -> Err(-36)
        write_u64(&mut mem, io_base + 16, 0x01);
        let rc_check2 = eval_store_world_ssa(&prog, [table_base, io_base, 2, 0], &mut mem)
            .expect("eval check2") as i64;
        assert_eq!(rc_check2, 0);
        let rc_exhausted = eval_store_world_ssa(&prog, [table_base, io_base, 2, 0], &mut mem)
            .expect("eval exhausted") as i64;
        assert_eq!(rc_exhausted, -36);

        // 5. KILL_SANDBOX (op=3) -> Ok(0), stale epoch=1 now fails closed with Err(-30)
        let rc_kill = eval_store_world_ssa(&prog, [table_base, io_base, 3, 0], &mut mem)
            .expect("eval kill") as i64;
        assert_eq!(rc_kill, 0);
        let rc_stale = eval_store_world_ssa(&prog, [table_base, io_base, 2, 0], &mut mem)
            .expect("eval stale") as i64;
        assert_eq!(rc_stale, -30);
    }

    #[test]
    fn import_and_call_sw_lowering() {
        let src = r#"
            import @update_slot from "0123456789abcdef0123456789abcdef";

            struct State {
              val: u64,
            }

            @pre writable_const %s 64
            fn caller(buf %s: State, %x: i64) -> Result<i64, i64> {
              let r = call_sw @update_slot(%s, %x);
              return Ok(r);
            }
        "#;
        let module = parse_noble_core(src).expect("parse call_sw module");
        let lowered = lower_module_to_nssa(&module).expect("lower call_sw module");
        assert!(lowered.has_call_sw);
        assert!(lowered
            .nssa
            .contains("call_sw update_slot#0123456789abcdef0123456789abcdef(%s, %x)"));
    }

    #[test]
    fn import_and_builtin_call_validated_by_noble_ssa() {
        let registry = CalleeRegistry::with_builtin_proved_kernels();
        let fnv = registry.get_builtin(BuiltinCalleeKind::Fnv1aHashU8);
        let hash = fnv.raw_text_blake3.as_str();
        let src = format!(
            r#"
            import @fnv1a from "{hash}";

            @pre readable_const %buf 64
            fn hash_header(buf %buf: u8, %len: i64) -> Result<i64, i64> {{
              let h = call @fnv1a(%buf, 16);
              return Ok(h);
            }}
            "#
        );
        let out = compile_to_store_world(&src).expect("compile + noble-ssa validate builtin call");
        assert!(out.validated_by_noble_ssa);
        assert!(out.nssa.contains(&format!("call fnv1a#{hash}")));
    }

    #[test]
    fn match_supports_multi_pattern_and_early_return_in_loop() {
        let src = r#"
            enum Code {
              A = 1,
              B = 2,
              C = 3,
            }

            struct Item {
              tag: u32,
              val: u32,
            }

            struct Bag {
              items: Arena<Item, 8>,
            }

            @pre readable_const %bag 64
            fn find_ab(buf %bag: Bag, %limit: i64) -> Result<i64, i64> {
              for i in 0..8 {
                let t = %bag.items[i].tag;
                match t {
                  Code::A | Code::B => {
                    let v = %bag.items[i].val;
                    return Ok(v);
                  }
                  _ => {}
                }
              }
              return Err(-30);
            }
        "#;
        let out = compile_to_store_world(src).expect("compile match + early return in for");
        assert!(out.validated_by_noble_ssa);
        let registry = CalleeRegistry::with_builtin_proved_kernels();
        let prog = parse_store_world_ssa(&out.nssa, &registry).expect("parse nssa");
        let base: u64 = 0x30_0000;
        let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
        // Put Code::B (2) with val=42 at slot 3 (offset 24), and Code::A (1) with val=99 at slot 5 (offset 40)
        mem.insert(base + 24, 2);
        mem.insert(base + 28, 42);
        mem.insert(base + 40, 1);
        mem.insert(base + 44, 99);
        // Must return FIRST match (42), NOT overwrite with slot 5 (99)!
        let rc = eval_store_world_ssa(&prog, [base, 8, 0, 0], &mut mem).expect("eval") as i64;
        assert_eq!(rc, 42);
    }

    #[test]
    fn fail_closed_e_ncore_parse() {
        let err_empty = compile_to_store_world("   ").unwrap_err();
        assert_eq!(err_empty.code, CoreErrorCode::Parse);

        let err_dup_arm = compile_to_store_world(
            r#"
            fn f(%x: i64) -> Result<i64, i64> {
              match %x {
                1 => { return Ok(1); }
                1 => { return Ok(2); }
                _ => { return Err(-1); }
              }
            }
            "#,
        )
        .unwrap_err();
        assert_eq!(err_dup_arm.code, CoreErrorCode::Parse);

        let err_ok_neg = compile_to_store_world(
            "fn f(%x: i64) -> Result<i64, i64> { return Ok(-5); }",
        )
        .unwrap_err();
        assert_eq!(err_ok_neg.code, CoreErrorCode::Parse);

        let err_err_pos = compile_to_store_world(
            "fn f(%x: i64) -> Result<i64, i64> { return Err(0); }",
        )
        .unwrap_err();
        assert_eq!(err_err_pos.code, CoreErrorCode::Parse);
    }

    #[test]
    fn fail_closed_e_ncore_non_pod() {
        let err_ptr = compile_to_store_world(
            "struct Bad { p: *u64 }\nfn f(%x: i64) -> i64 { return %x; }",
        )
        .unwrap_err();
        assert_eq!(err_ptr.code, CoreErrorCode::NonPod);

        let err_ref = compile_to_store_world(
            "struct Bad { r: &u32 }\nfn f(%x: i64) -> i64 { return %x; }",
        )
        .unwrap_err();
        assert_eq!(err_ref.code, CoreErrorCode::NonPod);

        let err_box = compile_to_store_world(
            "struct Bad { b: box }\nfn f(%x: i64) -> i64 { return %x; }",
        )
        .unwrap_err();
        assert_eq!(err_box.code, CoreErrorCode::NonPod);
    }

    #[test]
    fn fail_closed_e_ncore_unbounded_loop() {
        let err_while = compile_to_store_world(
            "fn f(%x: i64) -> i64 { while (1) { } return %x; }",
        )
        .unwrap_err();
        assert_eq!(err_while.code, CoreErrorCode::UnboundedLoop);

        let err_loop = compile_to_store_world(
            "fn f(%x: i64) -> i64 { loop { } return %x; }",
        )
        .unwrap_err();
        assert_eq!(err_loop.code, CoreErrorCode::UnboundedLoop);

        let err_nonzero_for = compile_to_store_world(
            "fn f(%x: i64) -> i64 { for i in 1..4 { } return %x; }",
        )
        .unwrap_err();
        assert_eq!(err_nonzero_for.code, CoreErrorCode::UnboundedLoop);
    }

    #[test]
    fn fail_closed_e_ncore_oob_arena() {
        let err_zero_arena = compile_to_store_world(
            "struct S { a: Arena<u64, 0> }\nfn f(%x: i64) -> i64 { return %x; }",
        )
        .unwrap_err();
        assert_eq!(err_zero_arena.code, CoreErrorCode::OobArena);

        let err_const_oob = compile_to_store_world(
            r#"
            struct Slot { v: u64 }
            struct Tbl { slots: Arena<Slot, 4> }
            @pre readable_const %t 64
            fn f(buf %t: Tbl) -> i64 {
              return %t.slots[4].v;
            }
            "#,
        )
        .unwrap_err();
        assert_eq!(err_const_oob.code, CoreErrorCode::OobArena);

        let err_pre_oob = compile_to_store_world(
            r#"
            struct Slot { v: u64 }
            struct Tbl { slots: Arena<Slot, 16> }
            @pre readable_const %t 64
            fn f(buf %t: Tbl, %idx: i64) -> i64 {
              return %t.slots[%idx].v;
            }
            "#,
        )
        .unwrap_err();
        assert_eq!(err_pre_oob.code, CoreErrorCode::OobArena);
    }

    #[test]
    fn fail_closed_e_ncore_unknown_ident() {
        let err_var = compile_to_store_world(
            "fn f(%x: i64) -> i64 { return missing_var; }",
        )
        .unwrap_err();
        assert_eq!(err_var.code, CoreErrorCode::UnknownIdent);

        let err_field = compile_to_store_world(
            r#"
            struct S { a: u64 }
            @pre readable_const %s 16
            fn f(buf %s: S) -> i64 { return %s.nope; }
            "#,
        )
        .unwrap_err();
        assert_eq!(err_field.code, CoreErrorCode::UnknownIdent);

        let err_callee = compile_to_store_world(
            r#"
            @pre writable_const %s 64
            fn f(buf %s: u8) -> i64 {
              let r = call_sw @undeclared(%s);
              return r;
            }
            "#,
        )
        .unwrap_err();
        assert_eq!(err_callee.code, CoreErrorCode::UnknownIdent);
    }
}
