#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::sync::{Barrier, Mutex};

use noble_ssa::par_split_mut::{
    execute_par_split_mut, parse_and_check_par_split_mut, parse_and_check_par_split_mut_with_len,
    DisjointPartitionPlan, ParSplitError, ParSplitErrorCode, ParSplitSchedule, MAX_PAR_CHUNKS,
    MAX_PAR_WORKERS,
};

fn deterministic_seed_buffer(len: usize) -> Vec<u8> {
    let mut buf = Vec::with_capacity(len);
    let mut acc: u64 = 0x1234_5678_9ABC_DEF0;
    for i in 0..len {
        acc = acc
            .wrapping_mul(6364136223846793005)
            .wrapping_add(u64::try_from(i).unwrap_or(0) ^ 0xA5A5_5A5A);
        buf.push((acc >> 24) as u8);
    }
    buf
}

fn transform_chunk(chunk_idx: usize, slice: &mut [u8]) -> Result<u64, ParSplitError> {
    let mut fnv: u64 = 0xcbf2_9ce4_8422_2325;
    let salt = u8::try_from(chunk_idx % 251).unwrap_or(0);
    for (offset, byte) in slice.iter_mut().enumerate() {
        let off_byte = u8::try_from(offset % 256).unwrap_or(0);
        let next = byte.wrapping_add(salt).rotate_left(3) ^ off_byte;
        *byte = next;
        fnv ^= u64::from(next);
        fnv = fnv.wrapping_mul(0x0000_0100_0000_01b3);
    }
    Ok(fnv)
}

#[test]
fn schedule_invariance_64kib_64_chunks_all_four_schedules() {
    let total_len = 64 * 1024;
    let chunk_size = 1024;
    let plan = DisjointPartitionPlan::uniform_chunks(total_len, chunk_size)
        .expect("64 KiB / 1 KiB uniform plan must succeed");
    assert_eq!(plan.chunk_count(), 64);
    assert_eq!(plan.total_len(), total_len);

    let initial = deterministic_seed_buffer(total_len);
    let schedules = [
        ParSplitSchedule::Sequential,
        ParSplitSchedule::ChaosReverse,
        ParSplitSchedule::ChaosDeterministicShuffle { seed: 42 },
        ParSplitSchedule::ScopedThreads { max_workers: 8 },
    ];

    let mut outputs = Vec::new();
    let mut receipts = Vec::new();
    for schedule in schedules {
        let mut buf = initial.clone();
        let receipt = execute_par_split_mut(&mut buf, &plan, schedule, transform_chunk)
            .expect("disjoint transform must succeed");
        assert_eq!(receipt.chunk_count(), 64);
        assert_eq!(receipt.total_bytes(), total_len);
        assert_eq!(receipt.chunk_checksums().len(), 64);
        assert!(!receipt.execution_admitted());
        assert!(!receipt.admitted());
        outputs.push(buf);
        receipts.push(receipt);
    }

    for idx in 1..schedules.len() {
        assert_eq!(
            outputs[0], outputs[idx],
            "output bytes diverged for schedule {:?}",
            schedules[idx]
        );
        assert_eq!(
            receipts[0].output_blake3(),
            receipts[idx].output_blake3(),
            "output_blake3 diverged for schedule {:?}",
            schedules[idx]
        );
        assert_eq!(
            receipts[0].receipt_blake3(),
            receipts[idx].receipt_blake3(),
            "receipt_blake3 diverged for schedule {:?}",
            schedules[idx]
        );
        assert_eq!(
            receipts[0], receipts[idx],
            "full ParSplitMutReceipt diverged for schedule {:?}",
            schedules[idx]
        );
    }
    assert_ne!(
        outputs[0], initial,
        "transform must visibly mutate buffer bytes"
    );
}

#[test]
fn lowest_index_error_is_schedule_invariant_across_all_schedules() {
    let plan = DisjointPartitionPlan::uniform_chunks(16 * 128, 128)
        .expect("16-chunk uniform plan must succeed");
    let initial = deterministic_seed_buffer(16 * 128);
    let schedules = [
        ParSplitSchedule::Sequential,
        ParSplitSchedule::ChaosReverse,
        ParSplitSchedule::ChaosDeterministicShuffle { seed: 99 },
        ParSplitSchedule::ScopedThreads { max_workers: 8 },
    ];

    for schedule in schedules {
        let mut buf = initial.clone();
        let err = execute_par_split_mut(&mut buf, &plan, schedule, |idx, slice| {
            if idx == 3 {
                return Err(ParSplitError::kernel_failed(3, "injected failure at 3"));
            }
            if idx == 11 {
                return Err(ParSplitError::kernel_failed(11, "injected failure at 11"));
            }
            transform_chunk(idx, slice)
        })
        .expect_err("chunks 3 and 11 must fail");

        assert_eq!(err.code, ParSplitErrorCode::KernelFailed);
        assert_eq!(err.code_str(), "E_PAR_KERNEL_FAILED");
        assert_eq!(
            err.chunk_index,
            Some(3),
            "lowest failing chunk index 3 must always win under {:?}",
            schedule
        );
        assert_eq!(err.message, "injected failure at 3");
    }
}

#[test]
fn multicore_scoped_threads_runs_across_multiple_os_threads_honestly() {
    let total_len = 256 * 1024;
    let plan = DisjointPartitionPlan::uniform_chunks(total_len, 4096)
        .expect("64-chunk 256 KiB plan must succeed");
    let mut buf = deterministic_seed_buffer(total_len);
    let observed_threads = Mutex::new(HashSet::new());

    let receipt = execute_par_split_mut(
        &mut buf,
        &plan,
        ParSplitSchedule::ScopedThreads { max_workers: 8 },
        |idx, slice| {
            if let Ok(mut guard) = observed_threads.lock() {
                let _ = guard.insert(std::thread::current().id());
            }
            transform_chunk(idx, slice)
        },
    )
    .expect("8-worker scoped execution must succeed");

    assert_eq!(receipt.chunk_count(), 64);
    assert_eq!(receipt.total_bytes(), total_len);
    assert!(!receipt.execution_admitted());
    assert!(!receipt.admitted());
    let thread_count = observed_threads.lock().map(|g| g.len()).unwrap_or(0);
    assert!(
        thread_count >= 2,
        "expected genuine multicore execution across >=2 OS threads, saw {thread_count}"
    );
}

#[test]
fn non_uniform_partition_and_negative_plan_controls() {
    let plan = DisjointPartitionPlan::from_chunk_lengths(30, &[5, 0, 12, 13])
        .expect("non-uniform exact partition must succeed");
    let mut buf = deterministic_seed_buffer(30);
    let seq = execute_par_split_mut(
        &mut buf.clone(),
        &plan,
        ParSplitSchedule::Sequential,
        transform_chunk,
    )
    .expect("sequential non-uniform");
    let par = execute_par_split_mut(
        &mut buf,
        &plan,
        ParSplitSchedule::ScopedThreads { max_workers: 4 },
        transform_chunk,
    )
    .expect("parallel non-uniform");
    assert_eq!(seq.receipt_blake3(), par.receipt_blake3());

    let err_empty =
        DisjointPartitionPlan::from_chunk_lengths(0, &[]).expect_err("empty partition must fail");
    assert_eq!(err_empty.code, ParSplitErrorCode::EmptyPartition);
    assert_eq!(err_empty.code_str(), "E_PAR_EMPTY_PARTITION");

    let err_mismatch = DisjointPartitionPlan::from_chunk_lengths(32, &[10, 10])
        .expect_err("sum mismatch must fail");
    assert_eq!(err_mismatch.code, ParSplitErrorCode::LenMismatch);
    assert_eq!(err_mismatch.code_str(), "E_PAR_LEN_MISMATCH");

    let too_many = vec![1usize; MAX_PAR_CHUNKS + 1];
    let err_chunks = DisjointPartitionPlan::from_chunk_lengths(MAX_PAR_CHUNKS + 1, &too_many)
        .expect_err("exceeding MAX_PAR_CHUNKS must fail");
    assert_eq!(err_chunks.code, ParSplitErrorCode::TooManyChunks);
    assert_eq!(err_chunks.code_str(), "E_PAR_TOO_MANY_CHUNKS");

    let err_overflow = DisjointPartitionPlan::from_chunk_lengths(16, &[usize::MAX, 1])
        .expect_err("usize overflow must fail");
    assert_eq!(err_overflow.code, ParSplitErrorCode::Overflow);
    assert_eq!(err_overflow.code_str(), "E_PAR_OVERFLOW");

    let err_zero_workers = execute_par_split_mut(
        &mut buf,
        &plan,
        ParSplitSchedule::ScopedThreads { max_workers: 0 },
        transform_chunk,
    )
    .expect_err("0 workers must fail");
    assert_eq!(err_zero_workers.code, ParSplitErrorCode::InvalidWorkers);
    assert_eq!(err_zero_workers.code_str(), "E_PAR_INVALID_WORKERS");

    let err_too_many_workers = execute_par_split_mut(
        &mut buf,
        &plan,
        ParSplitSchedule::ScopedThreads {
            max_workers: MAX_PAR_WORKERS + 1,
        },
        transform_chunk,
    )
    .expect_err("> MAX_PAR_WORKERS must fail");
    assert_eq!(err_too_many_workers.code, ParSplitErrorCode::InvalidWorkers);
    assert_eq!(err_too_many_workers.code_str(), "E_PAR_INVALID_WORKERS");

    let mut wrong_buf = vec![0u8; 29];
    let err_buf_len = execute_par_split_mut(
        &mut wrong_buf,
        &plan,
        ParSplitSchedule::Sequential,
        transform_chunk,
    )
    .expect_err("buffer length mismatch must fail");
    assert_eq!(err_buf_len.code, ParSplitErrorCode::LenMismatch);
}

#[test]
fn surface_par_split_mut_positive_and_negative_controls() {
    let valid_src = r#"
        par_split_mut(frame, 32) {
            |left|
                let a = load.u8 left[0];
                let b = xor(a, 0x11);
                store.u8 left[0], b;
            ||
            |right|
                let c = right[0];
                let d = add(c, 1);
                right[0] = d;
        }
    "#;
    let checked = parse_and_check_par_split_mut(valid_src)
        .expect("valid disjoint two-branch par_split_mut must pass");
    assert_eq!(checked.parent_buf(), "frame");
    assert_eq!(checked.split_mid(), 32);
    assert_eq!(checked.left_alias(), "left");
    assert_eq!(checked.right_alias(), "right");
    assert_eq!(checked.left_stmts().len(), 3);
    assert_eq!(checked.right_stmts().len(), 3);
    assert!(checked.obligation().is_discharged());
    assert!(!checked.execution_admitted());
    assert!(!checked.admitted());
    assert_eq!(checked.ast_blake3().len(), 64);

    // Negative Control 1: left branch escapes to right slice
    let escape_src = r#"
        par_split_mut(frame, 32) {
            |left|
                store.u8 right[0], 0xAA;
            ||
            |right|
                store.u8 right[0], 0xBB;
        }
    "#;
    let err_escape = parse_and_check_par_split_mut(escape_src)
        .expect_err("left accessing right must be rejected");
    assert_eq!(err_escape.code, ParSplitErrorCode::BranchEscape);
    assert_eq!(err_escape.code_str(), "E_PAR_BRANCH_ESCAPE");

    // Negative Control 2: right branch escapes to left's local scalar
    let scalar_escape_src = r#"
        par_split_mut(frame, 32) {
            |left|
                let secret = load.u8 left[0];
                store.u8 left[1], secret;
            ||
            |right|
                store.u8 right[0], secret;
        }
    "#;
    let err_scalar_escape = parse_and_check_par_split_mut(scalar_escape_src)
        .expect_err("right capturing left's local scalar must be rejected");
    assert_eq!(err_scalar_escape.code, ParSplitErrorCode::BranchEscape);
    assert_eq!(err_scalar_escape.code_str(), "E_PAR_BRANCH_ESCAPE");

    // Negative Control 3: branch accesses frozen parent buffer
    let parent_frozen_src = r#"
        par_split_mut(frame, 32) {
            |left|
                let x = load.u8 frame[0];
                store.u8 left[0], x;
            ||
            |right|
                store.u8 right[0], 1;
        }
    "#;
    let err_parent = parse_and_check_par_split_mut(parent_frozen_src)
        .expect_err("branch accessing frozen parent must be rejected");
    assert_eq!(err_parent.code, ParSplitErrorCode::ParentFrozen);
    assert_eq!(err_parent.code_str(), "E_PAR_PARENT_FROZEN");

    // Negative Control 4: trailing source tokens after closing brace
    let trailing_src = r#"
        par_split_mut(frame, 32) {
            |left| store.u8 left[0], 1;
            ||
            |right| store.u8 right[0], 2;
        }
        let trailing = 99;
    "#;
    let err_trailing =
        parse_and_check_par_split_mut(trailing_src).expect_err("trailing source must be rejected");
    assert_eq!(err_trailing.code, ParSplitErrorCode::TrailingSource);
    assert_eq!(err_trailing.code_str(), "E_PAR_TRAILING_SOURCE");
}

#[test]
fn multi_worker_simultaneous_panic_caught_without_repanic() {
    let plan = DisjointPartitionPlan::uniform_chunks(64, 16)
        .expect("4-chunk uniform plan must succeed");
    let mut buf = deterministic_seed_buffer(64);
    let barrier = Barrier::new(4);

    let err = execute_par_split_mut(
        &mut buf,
        &plan,
        ParSplitSchedule::ScopedThreads { max_workers: 4 },
        |idx, _slice| {
            let _ = barrier.wait();
            panic!("intentional simultaneous worker panic on chunk {idx}");
        },
    )
    .expect_err("all 4 simultaneous worker panics must be caught as KernelFailed");

    assert_eq!(err.code, ParSplitErrorCode::KernelFailed);
    assert_eq!(err.code_str(), "E_PAR_KERNEL_FAILED");
}

#[test]
fn zero_length_buffer_policy_is_consistent_across_constructors() {
    let err_uniform = DisjointPartitionPlan::uniform_chunks(0, 16)
        .expect_err("uniform_chunks(0, 16) must fail");
    assert_eq!(err_uniform.code, ParSplitErrorCode::EmptyPartition);
    assert_eq!(err_uniform.code_str(), "E_PAR_EMPTY_PARTITION");

    let err_single_zero = DisjointPartitionPlan::from_chunk_lengths(0, &[0])
        .expect_err("from_chunk_lengths(0, &[0]) must fail");
    assert_eq!(err_single_zero.code, ParSplitErrorCode::EmptyPartition);
    assert_eq!(err_single_zero.code_str(), "E_PAR_EMPTY_PARTITION");

    let err_multi_zero = DisjointPartitionPlan::from_chunk_lengths(0, &[0, 0])
        .expect_err("from_chunk_lengths(0, &[0, 0]) must fail");
    assert_eq!(err_multi_zero.code, ParSplitErrorCode::EmptyPartition);
    assert_eq!(err_multi_zero.code_str(), "E_PAR_EMPTY_PARTITION");

    let err_empty_slice = DisjointPartitionPlan::from_chunk_lengths(0, &[])
        .expect_err("from_chunk_lengths(0, &[]) must fail");
    assert_eq!(err_empty_slice.code, ParSplitErrorCode::EmptyPartition);
}

#[test]
fn surface_par_split_mut_rejects_oob_and_overflow_offsets() {
    // Exact boundary access succeeds when total_len is specified.
    let valid_bounded = r#"
        par_split_mut(frame, 16, 32) {
            |l|
                let a = load.u8 l[15];
                store.u8 l[15], a;
            ||
            |r|
                let b = load.u8 r[15];
                store.u8 r[15], b;
        }
    "#;
    let checked =
        parse_and_check_par_split_mut(valid_bounded).expect("exact in-bounds [15] must pass");
    assert_eq!(checked.split_mid(), 16);
    assert_eq!(checked.total_len(), Some(32));

    // Left branch OOB load: l[16] aliases r[0] when split_mid == 16.
    let left_load_oob = r#"
        par_split_mut(frame, 16) {
            |l|
                let a = load.u8 l[16];
            ||
            |r|
                store.u8 r[0], 1;
        }
    "#;
    let err_left_load = parse_and_check_par_split_mut(left_load_oob)
        .expect_err("l[16] load on split_mid=16 must fail");
    assert_eq!(err_left_load.code, ParSplitErrorCode::AccessOob);
    assert_eq!(err_left_load.code_str(), "E_PAR_ACCESS_OOB");

    // Left branch OOB store: l[16] aliases r[0] when split_mid == 16.
    let left_store_oob = r#"
        par_split_mut(frame, 16) {
            |l|
                store.u8 l[16], 0xFF;
            ||
            |r|
                store.u8 r[0], 1;
        }
    "#;
    let err_left_store = parse_and_check_par_split_mut(left_store_oob)
        .expect_err("l[16] store on split_mid=16 must fail");
    assert_eq!(err_left_store.code, ParSplitErrorCode::AccessOob);
    assert_eq!(err_left_store.code_str(), "E_PAR_ACCESS_OOB");

    // Right branch OOB against 3-arg total_len (right_len = 32 - 16 = 16, r[16] is OOB).
    let right_oob_3arg = r#"
        par_split_mut(frame, 16, 32) {
            |l|
                store.u8 l[0], 1;
            ||
            |r|
                store.u8 r[16], 2;
        }
    "#;
    let err_right_3arg = parse_and_check_par_split_mut(right_oob_3arg)
        .expect_err("r[16] on right_len=16 must fail");
    assert_eq!(err_right_3arg.code, ParSplitErrorCode::AccessOob);
    assert_eq!(err_right_3arg.code_str(), "E_PAR_ACCESS_OOB");

    // Right branch OOB via parse_and_check_par_split_mut_with_len on 2-arg syntax.
    let right_oob_2arg = r#"
        par_split_mut(frame, 16) {
            |l|
                store.u8 l[0], 1;
            ||
            |r|
                let x = load.u8 r[16];
        }
    "#;
    let err_right_with_len = parse_and_check_par_split_mut_with_len(right_oob_2arg, 32)
        .expect_err("r[16] with explicit total_len=32 must fail");
    assert_eq!(err_right_with_len.code, ParSplitErrorCode::AccessOob);
    assert_eq!(err_right_with_len.code_str(), "E_PAR_ACCESS_OOB");

    // Right branch overflow: split_mid + offset wraps u64.
    let right_overflow = r#"
        par_split_mut(frame, 16) {
            |l|
                store.u8 l[0], 1;
            ||
            |r|
                store.u8 r[0xfffffffffffffff0], 2;
        }
    "#;
    let err_right_overflow = parse_and_check_par_split_mut(right_overflow)
        .expect_err("split_mid + offset overflow must fail");
    assert_eq!(err_right_overflow.code, ParSplitErrorCode::Overflow);
    assert_eq!(err_right_overflow.code_str(), "E_PAR_OVERFLOW");

    // Right branch byte-end overflow: split_mid + offset == u64::MAX so +1 wraps.
    let right_end_overflow = r#"
        par_split_mut(frame, 16) {
            |l|
                store.u8 l[0], 1;
            ||
            |r|
                store.u8 r[0xffffffffffffffef], 2;
        }
    "#;
    let err_right_end = parse_and_check_par_split_mut(right_end_overflow)
        .expect_err("split_mid + offset + 1 overflow must fail");
    assert_eq!(err_right_end.code, ParSplitErrorCode::Overflow);

    // split_mid > total_len fails closed with LenMismatch.
    let bad_mid = r#"
        par_split_mut(frame, 40, 32) {
            |l|
                store.u8 l[0], 1;
            ||
            |r|
                store.u8 r[0], 2;
        }
    "#;
    let err_bad_mid =
        parse_and_check_par_split_mut(bad_mid).expect_err("split_mid > total_len must fail");
    assert_eq!(err_bad_mid.code, ParSplitErrorCode::LenMismatch);
}
