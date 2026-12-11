/// @pre writable_const 0 512
/// @pre readable_const 1 4096
pub fn noble_cbor_canon_parse(ctx: &mut [u8], io: &[u8], op: i64, len: i64) -> i64 {
    let mut rc: i64 = -44i64;
    if op == 1i64 {
        let ulen: u64 = len as u64;
        if ulen >= 1u64 && ulen <= 4096u64 {
            let mut err: i64 = 0i64;
            let mut off: u64 = 0u64;
            let mut depth: u64 = 1u64;
            let mut max_depth: u64 = 1u64;
            let mut item_count: u64 = 0u64;
            write_u64_le(ctx, 32u64, 1u64);

            for _step in 0..4096u64 {
                if err != 0i64 || depth == 0u64 {
                    break;
                }

                if off >= ulen {
                    err = -5i64;
                } else {
                    // Consume one expected item from current container frame.
                    let top_slot: u64 = 32u64.wrapping_add((depth.wrapping_sub(1u64)) << 3u64);
                    let cur_rem: u64 = read_u64_le(ctx, top_slot);
                    write_u64_le(ctx, top_slot, cur_rem.wrapping_sub(1u64));

                    let ib: u64 = io[off & 4095u64] as u64;
                    off = off.wrapping_add(1u64);
                    let major: u64 = ib >> 5u64;
                    let ai: u64 = ib & 31u64;

                    if ai == 31u64 {
                        // RFC 8949 §4.2.1 forbids indefinite-length items and break stop codes.
                        err = -2i64;
                    } else if ai >= 28u64 {
                        // RFC 8949 reserves additional info 28..=30.
                        err = -3i64;
                    } else {
                        let mut arg_val: u64 = ai;
                        let mut arg_bytes: u64 = 0u64;
                        let mut min_canon: u64 = 0u64;

                        if ai == 24u64 {
                            arg_bytes = 1u64;
                            min_canon = 24u64;
                        } else if ai == 25u64 {
                            arg_bytes = 2u64;
                            min_canon = 256u64;
                        } else if ai == 26u64 {
                            arg_bytes = 4u64;
                            min_canon = 65536u64;
                        } else if ai == 27u64 {
                            arg_bytes = 8u64;
                            min_canon = 4294967296u64;
                        }

                        if arg_bytes > 0u64 {
                            if off.wrapping_add(arg_bytes) > ulen {
                                err = -5i64;
                            } else {
                                arg_val = 0u64;
                                for _bi in 0..arg_bytes {
                                    let b: u64 = io[off & 4095u64] as u64;
                                    arg_val = (arg_val << 8u64) | b;
                                    off = off.wrapping_add(1u64);
                                }
                                if major != 7u64 && arg_val < min_canon {
                                    err = -4i64;
                                } else if major == 7u64 && ai == 24u64 && arg_val < 32u64 {
                                    err = -4i64;
                                }
                            }
                        }

                        if err == 0i64 {
                            item_count = item_count.wrapping_add(1u64);
                            if major == 2u64 || major == 3u64 {
                                let rem_bytes: u64 = ulen.wrapping_sub(off);
                                if arg_val > rem_bytes {
                                    err = -5i64;
                                } else {
                                    off = off.wrapping_add(arg_val);
                                }
                            } else if major == 4u64 {
                                if arg_val > 0u64 {
                                    if depth >= 31u64 {
                                        err = -6i64;
                                    } else if arg_val > 4096u64 {
                                        err = -5i64;
                                    } else {
                                        let push_slot: u64 = 32u64.wrapping_add(depth << 3u64);
                                        write_u64_le(ctx, push_slot, arg_val);
                                        depth = depth.wrapping_add(1u64);
                                        if depth > max_depth {
                                            max_depth = depth;
                                        }
                                    }
                                }
                            } else if major == 5u64 {
                                if arg_val > 0u64 {
                                    if depth >= 31u64 {
                                        err = -6i64;
                                    } else if arg_val > 2048u64 {
                                        err = -5i64;
                                    } else {
                                        let push_slot: u64 = 32u64.wrapping_add(depth << 3u64);
                                        write_u64_le(ctx, push_slot, arg_val << 1u64);
                                        depth = depth.wrapping_add(1u64);
                                        if depth > max_depth {
                                            max_depth = depth;
                                        }
                                    }
                                }
                            } else if major == 6u64 {
                                if depth >= 31u64 {
                                    err = -6i64;
                                } else {
                                    let push_slot: u64 = 32u64.wrapping_add(depth << 3u64);
                                    write_u64_le(ctx, push_slot, 1u64);
                                    depth = depth.wrapping_add(1u64);
                                    if depth > max_depth {
                                        max_depth = depth;
                                    }
                                }
                            }
                        }

                        // Pop completed container frames.
                        for _pop in 0..32u64 {
                            if depth == 0u64 || err != 0i64 {
                                break;
                            }
                            let pslot: u64 = 32u64.wrapping_add((depth.wrapping_sub(1u64)) << 3u64);
                            let prem: u64 = read_u64_le(ctx, pslot);
                            if prem == 0u64 {
                                depth = depth.wrapping_sub(1u64);
                            } else {
                                break;
                            }
                        }
                    }
                }
            }

            if err == 0i64 {
                if depth != 0u64 {
                    err = -5i64;
                } else if off != ulen {
                    err = -7i64;
                }
            }

            rc = err;
            write_u64_le(ctx, 0u64, rc as u64);
            write_u64_le(ctx, 8u64, item_count);
            write_u64_le(ctx, 16u64, max_depth);
            write_u64_le(ctx, 24u64, off);
        } else {
            rc = -1i64;
        }
    }
    return rc;
}
