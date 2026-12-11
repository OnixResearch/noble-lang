/// @pre writable_const 0 512
/// @pre readable_const 1 4096
pub fn noble_asn1_der_parse(ctx: &mut [u8], io: &[u8], op: i64, len: i64) -> i64 {
    let mut rc: i64 = -44i64;
    if op == 1i64 {
        let ulen: u64 = len as u64;
        if ulen >= 2u64 && ulen <= 4096u64 {
            let mut err: i64 = 0i64;
            let mut off: u64 = 0u64;
            let mut depth: u64 = 0u64;
            let mut max_depth: u64 = 0u64;
            let mut tlv_count: u64 = 0u64;
            let mut done: u64 = 0u64;

            for _step in 0..2048u64 {
                if err != 0i64 || done != 0u64 {
                    break;
                }

                // Pop completed constructed parent frames in bounded depth order.
                for _pop in 0..32u64 {
                    if depth == 0u64 || err != 0i64 {
                        break;
                    }
                    let top_slot: u64 = 32u64.wrapping_add((depth.wrapping_sub(1u64)) << 3u64);
                    let top_end: u64 = read_u64_le(ctx, top_slot);
                    if off == top_end {
                        depth = depth.wrapping_sub(1u64);
                    } else if off > top_end {
                        err = -7i64;
                    } else {
                        break;
                    }
                }

                if err == 0i64 {
                    if depth == 0u64 && tlv_count > 0u64 {
                        if off != ulen {
                            err = -7i64;
                        } else {
                            done = 1u64;
                        }
                    } else if off >= ulen {
                        err = -5i64;
                    } else {
                        let mut cur_limit: u64 = ulen;
                        if depth != 0u64 {
                            let lim_slot: u64 = 32u64.wrapping_add((depth.wrapping_sub(1u64)) << 3u64);
                            cur_limit = read_u64_le(ctx, lim_slot);
                        }

                        let tag: u64 = io[off & 4095u64] as u64;
                        off = off.wrapping_add(1u64);
                        let is_constructed: u64 = (tag >> 5u64) & 1u64;
                        let tag_low: u64 = tag & 31u64;

                        // High-tag-number form (X.690 §8.1.2.4): strictly minimal, <= 4 octets, value >= 31.
                        if tag_low == 31u64 {
                            let mut tag_val: u64 = 0u64;
                            let mut tag_done: u64 = 0u64;
                            for ti in 0..4u64 {
                                if tag_done != 0u64 || err != 0i64 {
                                    break;
                                }
                                if off >= cur_limit {
                                    err = -4i64;
                                } else {
                                    let tb: u64 = io[off & 4095u64] as u64;
                                    off = off.wrapping_add(1u64);
                                    if ti == 0u64 && (tb & 127u64) == 0u64 {
                                        err = -4i64;
                                    } else {
                                        tag_val = (tag_val << 7u64) | (tb & 127u64);
                                        if (tb & 128u64) == 0u64 {
                                            tag_done = 1u64;
                                        }
                                    }
                                }
                            }
                            if err == 0i64 && (tag_done == 0u64 || tag_val < 31u64) {
                                err = -4i64;
                            }
                        }

                        // Parse DER length (X.690 §10.1): reject 0x80 indefinite, 0xFF reserved, >4 octets, non-minimal.
                        if err == 0i64 {
                            if off >= cur_limit {
                                err = -5i64;
                            } else {
                                let len_byte: u64 = io[off & 4095u64] as u64;
                                off = off.wrapping_add(1u64);
                                let mut content_len: u64 = 0u64;

                                if len_byte == 0x80u64 {
                                    err = -2i64;
                                } else if len_byte == 0xffu64 {
                                    err = -3i64;
                                } else if len_byte < 0x80u64 {
                                    content_len = len_byte;
                                } else {
                                    let num_octs: u64 = len_byte & 0x7fu64;
                                    if num_octs > 4u64 {
                                        err = -3i64;
                                    } else if off.wrapping_add(num_octs) > cur_limit {
                                        err = -5i64;
                                    } else {
                                        let first_oct: u64 = io[off & 4095u64] as u64;
                                        if num_octs > 1u64 && first_oct == 0u64 {
                                            err = -3i64;
                                        } else {
                                            for _li in 0..num_octs {
                                                let lb: u64 = io[off & 4095u64] as u64;
                                                content_len = (content_len << 8u64) | lb;
                                                off = off.wrapping_add(1u64);
                                            }
                                            if content_len < 128u64 {
                                                err = -3i64;
                                            }
                                        }
                                    }
                                }

                                if err == 0i64 {
                                    let rem_avail: u64 = cur_limit.wrapping_sub(off);
                                    if content_len > rem_avail {
                                        err = -5i64;
                                    } else {
                                        let tlv_end: u64 = off.wrapping_add(content_len);
                                        tlv_count = tlv_count.wrapping_add(1u64);
                                        if is_constructed != 0u64 {
                                            if content_len > 0u64 {
                                                if depth >= 31u64 {
                                                    err = -6i64;
                                                } else {
                                                    let push_slot: u64 = 32u64.wrapping_add(depth << 3u64);
                                                    write_u64_le(ctx, push_slot, tlv_end);
                                                    depth = depth.wrapping_add(1u64);
                                                    if depth > max_depth {
                                                        max_depth = depth;
                                                    }
                                                }
                                            }
                                        } else {
                                            off = tlv_end;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            if err == 0i64 {
                if depth != 0u64 || off != ulen || done == 0u64 {
                    err = -7i64;
                }
            }

            rc = err;
            write_u64_le(ctx, 0u64, rc as u64);
            write_u64_le(ctx, 8u64, tlv_count);
            write_u64_le(ctx, 16u64, max_depth);
            write_u64_le(ctx, 24u64, off);
        } else {
            rc = -1i64;
        }
    }
    return rc;
}
