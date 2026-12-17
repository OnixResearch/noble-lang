/**
 * Tests & Canonical Conformance Runner for Zero-`dlopen` Bun TypeScript `NSTO` v1 SDK.
 *
 * Covers:
 * 1. All 40 canonical vectors in `tests/nsto-conformance-v1/conformance_vectors.json` (0 divergences).
 * 2. Live zero-`dlopen` / zero-`ld.so` execution via `bun:ffi` `CFunction` on anonymous W^X `mmap(RW->RX)`.
 * 3. Live zero-rebuild atomic hot-swap (`v1 -> v2` with shifted `body_offset`) + fail-closed rejection
 *    BEFORE any `mmap` on tamper, cap escalation, stack widening, indirect gadget, and entry shrink.
 * 4. 4 KiB page alignment, pairwise VA disjointness (including retiring slot), canonical `table_blake3`
 *    golden digest parity, and unsigned 64-bit `MAP_FAILED` (`0xffffffffffffffffn`) detection.
 */

import { describe, expect, test } from "bun:test";
import { CFunction, FFIType, ptr } from "bun:ffi";
import { existsSync, readFileSync } from "node:fs";
import { resolve } from "node:path";
import { discoverVerifiedAbiLib } from "./noble_npkg";
import {
  ArtifactBaseTable,
  NSTO_HONEST_TRUST_LEVEL,
  NSTO_ISA_X86_64_BASELINE,
  NSTO_MAX_BASE_SLOTS,
  NstoError,
  computeBaseTableBlake3ViaVerifiedAbi,
  isMmapFailedAddress,
  parseAndVerifyNsto,
  verifyHotswapSubsumptionViaVerifiedAbi,
  verifyNstoPinned,
  verifyNstoViaVerifiedAbi,
} from "./noble_nsto";

const VERIFIER_ID = "sdk-bun";
const EXPECTED_SCHEMA = "noble-nsto-conformance-vectors/v1";
const SUITE_ROOT = resolve(import.meta.dir, "../../tests/nsto-conformance-v1");

interface NstoMutation {
  kind: "truncate" | "append_hex" | "overwrite_hex" | "xor_byte";
  offset?: number;
  mask?: number;
  len?: number;
  bytes_hex?: string;
}

interface NstoConformanceVector {
  id: string;
  category: string;
  operation: "verify" | "hotswap";
  description: string;
  nsto_file: string;
  base_nsto_file: string | null;
  mutation: NstoMutation | null;
  expected_artifact_blake3: string | null;
  expected_code_blake3: string | null;
  expected_isa_wire_id: number | null;
  expected_entry_count: number | null;
  expected_dep_count: number | null;
  expected_accept: boolean;
  expected_error_code: string | null;
  applicable_verifiers: string[];
  verifier_divergences: Record<string, unknown>;
}

interface NstoConformanceSuite {
  schema: string;
  fixtures_total_bytes: number;
  known_divergences: unknown[];
  vectors: NstoConformanceVector[];
}

function decodeHex(hex: string): Uint8Array {
  if (hex.length % 2 !== 0) {
    throw new Error(`odd hex length: ${hex.length}`);
  }
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function applyMutation(base: Uint8Array, mutation: NstoMutation | null): Uint8Array {
  if (!mutation) return base;
  switch (mutation.kind) {
    case "truncate":
      return base.slice(0, mutation.len!);
    case "append_hex": {
      const extra = decodeHex(mutation.bytes_hex!);
      const out = new Uint8Array(base.length + extra.length);
      out.set(base, 0);
      out.set(extra, base.length);
      return out;
    }
    case "overwrite_hex": {
      const patch = decodeHex(mutation.bytes_hex!);
      const out = new Uint8Array(base);
      out.set(patch, mutation.offset!);
      return out;
    }
    case "xor_byte": {
      const out = new Uint8Array(base);
      out[mutation.offset!] ^= mutation.mask!;
      return out;
    }
  }
}

function expectNstoError(fn: () => unknown, expectedCode: string, label: string): void {
  let caught: unknown = null;
  try {
    fn();
  } catch (err) {
    caught = err;
  }
  expect(caught, `${label}: expected NstoError(${expectedCode})`).toBeInstanceOf(NstoError);
  expect((caught as NstoError).code, `${label}: error code mismatch`).toBe(expectedCode);
}

describe("noble_nsto zero-dlopen Bun SDK", () => {
  test("passes all canonical NSTO conformance v1 vectors with 0 divergences", () => {
    const suite = JSON.parse(
      readFileSync(resolve(SUITE_ROOT, "conformance_vectors.json"), "utf8")
    ) as NstoConformanceSuite;

    expect(suite.schema).toBe(EXPECTED_SCHEMA);
    expect(suite.known_divergences).toEqual([]);
    expect(suite.fixtures_total_bytes).toBeLessThan(16 * 1024);
    expect(suite.vectors.length).toBe(40);

    let executed = 0;
    for (const vec of suite.vectors) {
      if (!vec.applicable_verifiers.includes(VERIFIER_ID)) continue;
      expect(vec.verifier_divergences).toEqual({});

      const raw = new Uint8Array(readFileSync(resolve(SUITE_ROOT, vec.nsto_file)));
      const mutated = applyMutation(raw, vec.mutation);

      if (vec.expected_accept) {
        let art;
        if (vec.operation === "verify") {
          art = verifyNstoPinned(mutated, {
            expectedArtifactBlake3: vec.expected_artifact_blake3,
            expectedCodeBlake3: vec.expected_code_blake3,
            expectedIsaWireId: vec.expected_isa_wire_id,
          });
        } else {
          const baseRaw = new Uint8Array(readFileSync(resolve(SUITE_ROOT, vec.base_nsto_file!)));
          const tbl = new ArtifactBaseTable({ liveMmap: false });
          try {
            const depIdx = tbl.registerArtifact(baseRaw);
            art = tbl.hotSwapArtifact(depIdx, mutated, {
              expectedArtifactBlake3: vec.expected_artifact_blake3,
              expectedCodeBlake3: vec.expected_code_blake3,
            });
          } finally {
            tbl.close();
          }
        }
        expect(art.trustLevel).toBe(NSTO_HONEST_TRUST_LEVEL);
        expect(art.leanProofReplayed).toBe(false);
        expect(art.admitted).toBe(false);
        expect(art.independentKernelVerified).toBe(false);
        expect(art.unverifiedTextBytes).toBe(0);
        expect(art.wxClean).toBe(true);
        expect(art.isaWireId).toBe(vec.expected_isa_wire_id!);
        expect(art.entryCount).toBe(vec.expected_entry_count!);
        expect(art.depCount).toBe(vec.expected_dep_count!);
        expect(art.artifactBlake3Hex).toBe(vec.expected_artifact_blake3!);
        expect(art.codeBlake3Hex).toBe(vec.expected_code_blake3!);
      } else {
        expectNstoError(
          () => {
            if (vec.operation === "verify") {
              verifyNstoPinned(mutated, {
                expectedArtifactBlake3: vec.expected_artifact_blake3,
                expectedCodeBlake3: vec.expected_code_blake3,
                expectedIsaWireId: vec.expected_isa_wire_id,
              });
            } else {
              const baseRaw = new Uint8Array(
                readFileSync(resolve(SUITE_ROOT, vec.base_nsto_file!))
              );
              const tbl = new ArtifactBaseTable({ liveMmap: false });
              try {
                const depIdx = tbl.registerArtifact(baseRaw);
                tbl.hotSwapArtifact(depIdx, mutated, {
                  expectedArtifactBlake3: vec.expected_artifact_blake3,
                  expectedCodeBlake3: vec.expected_code_blake3,
                });
              } finally {
                tbl.close();
              }
            }
          },
          vec.expected_error_code!,
          vec.id
        );
      }
      executed += 1;
    }

    expect(executed).toBe(suite.vectors.length);
    expect(executed).toBe(40);
  });

  test("executes live zero-dlopen x86_64 NSTO via bun:ffi CFunction + atomic hot-swap", () => {
    if (process.platform !== "linux" || process.arch !== "x64") {
      return;
    }

    const v1Bytes = new Uint8Array(readFileSync(resolve(SUITE_ROOT, "fixtures/x86_64_v1.nsto")));
    const v2Bytes = new Uint8Array(
      readFileSync(resolve(SUITE_ROOT, "fixtures/x86_64_v2_hotswap.nsto"))
    );
    const v1Art = parseAndVerifyNsto(v1Bytes);
    const v2Art = parseAndVerifyNsto(v2Bytes);

    expect(v1Art.entries[0].bodyOffset).not.toBe(v2Art.entries[0].bodyOffset);
    expect(v1Art.entries[1].bodyOffset).not.toBe(v2Art.entries[1].bodyOffset);

    const tbl = new ArtifactBaseTable({ liveMmap: true });
    try {
      // 1. Fail-closed 1-bit tamper BEFORE any mmap!
      const tampered = new Uint8Array(v1Bytes);
      tampered[192] ^= 0x01;
      expectNstoError(
        () =>
          tbl.registerArtifact(tampered, {
            expectedArtifactBlake3: v1Art.artifactBlake3Hex,
          }),
        "E_NSTO_ARTIFACT_PIN_MISMATCH",
        "tampered_v1_before_mmap"
      );
      expect(tbl.mmapAllocCount).toBe(0);
      expect(tbl.artifactCount).toBe(0);

      // 2. Register v1 into anonymous RW -> RX mmap (ZERO temp .so, ZERO dlopen of artifact).
      const depIdx = tbl.registerArtifact(v1Bytes, {
        expectedArtifactBlake3: v1Art.artifactBlake3Hex,
        expectedCodeBlake3: v1Art.codeBlake3Hex,
        expectedIsaWireId: NSTO_ISA_X86_64_BASELINE,
      });
      expect(depIdx).toBe(0);
      expect(tbl.mmapAllocCount).toBe(1);

      const baseV1 = tbl.getBaseAddr(depIdx);
      expect(tbl.resolveSlotOffset(depIdx, 0)).toBe(0);
      expect(tbl.resolveSlotOffset(depIdx, 1)).toBe(8);
      expect(tbl.resolveSlotAddress(depIdx, 1)).toBe(baseV1 + 8);

      // Direct CFunction dispatch via baseAddr + slotIdx * 8 trampoline!
      const fnAddV1 = new CFunction({
        ptr: (baseV1 + 0 * 8) as unknown as ReturnType<typeof ptr>,
        args: [FFIType.u32, FFIType.u32],
        returns: FFIType.u32,
      });
      const fnXorV1 = tbl.getCFunction(depIdx, 1, {
        args: [FFIType.u32, FFIType.u32],
        returns: FFIType.u32,
      });

      for (let i = 0; i < 256; i++) {
        const a = Math.imul(i, 2654435761) >>> 0;
        const b = Math.imul(i ^ 0x5a, 40503) >>> 0;
        // Coerce u32 args through |0 and return through >>>0 to preserve full 32-bit unsigned
        // bit-patterns across Bun 1.3.10's JSC int32/double FFI bridge.
        expect(fnAddV1.native(a | 0, b | 0) >>> 0).toBe((a + b) >>> 0);
        expect(fnXorV1.native(a | 0, b | 0) >>> 0).toBe((((a ^ b) >>> 0) + 1) >>> 0);
      }

      const digestBefore = tbl.tableBlake3();

      // 3. Fail-closed hot-swap rejections BEFORE any mmap (active v1 remains untouched)!
      const capEscalated = new Uint8Array(v2Bytes);
      new DataView(capEscalated.buffer).setBigUint64(96, 0x0fn, true);
      expectNstoError(
        () => tbl.hotSwapArtifact(depIdx, capEscalated),
        "E_NSTO_HOTSWAP_CAP_ESCALATION",
        "cap_escalation_before_mmap"
      );
      expect(tbl.mmapAllocCount).toBe(1);

      const stackWidened = new Uint8Array(v2Bytes);
      new DataView(stackWidened.buffer).setUint32(92, 68, true);
      expectNstoError(
        () => tbl.hotSwapArtifact(depIdx, stackWidened),
        "E_NSTO_HOTSWAP_STACK_WIDENED",
        "stack_widened_before_mmap"
      );
      expect(tbl.mmapAllocCount).toBe(1);

      const gadgetV2 = new Uint8Array(v2Bytes);
      gadgetV2[240] = 0xff;
      gadgetV2[241] = 0xe0;
      expectNstoError(
        () => tbl.hotSwapArtifact(depIdx, gadgetV2),
        "E_NSTO_INDIRECT_GADGET_FORBIDDEN",
        "indirect_gadget_before_mmap"
      );
      expect(tbl.mmapAllocCount).toBe(1);

      // Active v1 still executes cleanly after failed swap attempts!
      expect(tbl.getBaseAddr(depIdx)).toBe(baseV1);
      expect(fnXorV1.native(10, 3)).toBe(((10 ^ 3) + 1) >>> 0);

      // 4. Atomic live zero-rebuild hot-swap v1 -> v2 (shifted body_offsets, tighter caps/stack)!
      const swapped = tbl.hotSwapArtifact(depIdx, v2Bytes, {
        expectedArtifactBlake3: v2Art.artifactBlake3Hex,
        expectedCodeBlake3: v2Art.codeBlake3Hex,
      });
      expect(swapped.entryCount).toBe(3);
      expect(tbl.mmapAllocCount).toBe(2);
      expect(tbl.hotswapCount).toBe(1);
      expect(tbl.retiredSlabCount).toBe(1);
      expect(Buffer.from(tbl.tableBlake3()).equals(Buffer.from(digestBefore))).toBe(false);

      // Previously bound v1 handle MUST remain valid (no immediate munmap UAF!) until drained.
      expect(fnXorV1.native(10, 3)).toBe(((10 ^ 3) + 1) >>> 0);
      expect(tbl.retireOldSlabs()).toBe(1);
      expect(tbl.retiredSlabCount).toBe(0);

      const baseV2 = tbl.getBaseAddr(depIdx);
      const fnAddV2 = new CFunction({
        ptr: (baseV2 + 0 * 8) as unknown as ReturnType<typeof ptr>,
        args: [FFIType.u32, FFIType.u32],
        returns: FFIType.u32,
      });
      const fnXorV2 = tbl.getCFunction(depIdx, 1, {
        args: [FFIType.u32, FFIType.u32],
        returns: FFIType.u32,
      });
      const fnMulV2 = tbl.getCFunction(depIdx, 2, {
        args: [FFIType.u32, FFIType.u32],
        returns: FFIType.u32,
      });

      for (let i = 0; i < 256; i++) {
        const a = Math.imul(i, 2654435761) >>> 0;
        const b = Math.imul(i ^ 0xa5, 65521) >>> 0;
        expect(fnAddV2.native(a | 0, b | 0) >>> 0).toBe((a + b) >>> 0);
        expect(fnXorV2.native(a | 0, b | 0) >>> 0).toBe((((a ^ b) >>> 0) + 2) >>> 0);
        expect(fnMulV2.native(a | 0, b | 0) >>> 0).toBe(Math.imul(a, b) >>> 0);
      }

      // 5. Reverse swap (v2 -> v1) rejected because entry_count shrinks 3 -> 2!
      expectNstoError(
        () => tbl.hotSwapArtifact(depIdx, v1Bytes),
        "E_NSTO_HOTSWAP_ENTRY_SHRINK",
        "reverse_entry_shrink"
      );
      expect(tbl.mmapAllocCount).toBe(2);
    } finally {
      tbl.close();
    }
  });

  test("enforces ArtifactBaseTable 4 KiB page alignment, VA disjointness, retiring-slot non-aliasing, and max 64 slots", () => {
    const v1Bytes = new Uint8Array(readFileSync(resolve(SUITE_ROOT, "fixtures/x86_64_v1.nsto")));
    const v2Bytes = new Uint8Array(
      readFileSync(resolve(SUITE_ROOT, "fixtures/x86_64_v2_hotswap.nsto"))
    );
    const tbl = new ArtifactBaseTable({ liveMmap: false });
    try {
      // Non-4KiB-aligned base address rejected fail-closed.
      expectNstoError(
        () => tbl.registerArtifact(v1Bytes, { syntheticBaseAddr: 0x10000080 }),
        "E_NSTO_UNALIGNED_BASE",
        "unaligned_base_register"
      );
      expect(tbl.artifactCount).toBe(0);

      const d0 = tbl.registerArtifact(v1Bytes, { syntheticBaseAddr: 0x20000000 });
      expect(d0).toBe(0);
      expect(tbl.getGeneration(d0)).toBe(1n);

      // Non-4KiB-aligned overlapping address rejected for alignment first.
      expectNstoError(
        () => tbl.registerArtifact(v1Bytes, { syntheticBaseAddr: 0x20000010 }),
        "E_NSTO_UNALIGNED_BASE",
        "unaligned_overlapping"
      );
      // 4KiB-aligned overlapping VA range rejected fail-closed.
      expectNstoError(
        () => tbl.registerArtifact(v1Bytes, { syntheticBaseAddr: 0x20000000 }),
        "E_NSTO_OVERLAPPING_BASE_RANGE",
        "overlapping_range"
      );
      // Hot-swap to non-4KiB-aligned base rejected fail-closed.
      expectNstoError(
        () => tbl.hotSwapArtifact(d0, v2Bytes, { syntheticBaseAddr: 0x21000080 }),
        "E_NSTO_UNALIGNED_BASE",
        "hotswap_unaligned"
      );
      // Hot-swap aliasing the retiring slot's own VA range rejected fail-closed!
      expectNstoError(
        () => tbl.hotSwapArtifact(d0, v2Bytes, { syntheticBaseAddr: 0x20000000 }),
        "E_NSTO_OVERLAPPING_BASE_RANGE",
        "hotswap_retiring_alias"
      );
      expect(tbl.getGeneration(d0)).toBe(1n);

      expectNstoError(
        () => tbl.resolveSlotOffset(d0, 2),
        "E_NSTO_BAD_SLOT_LOOKUP",
        "oob_slot_lookup"
      );
      for (let i = 1; i < NSTO_MAX_BASE_SLOTS; i++) {
        tbl.registerArtifact(v1Bytes, { syntheticBaseAddr: 0x20000000 + i * 0x1000 });
      }
      expectNstoError(
        () => tbl.registerArtifact(v1Bytes, { syntheticBaseAddr: 0x30000000 }),
        "E_NSTO_TABLE_FULL",
        "table_full"
      );
    } finally {
      tbl.close();
    }
  });

  test("computes canonical tableBlake3 golden digest matching Rust, Python, and Go", () => {
    const x86V1 = new Uint8Array(readFileSync(resolve(SUITE_ROOT, "fixtures/x86_64_v1.nsto")));
    const x86V2 = new Uint8Array(
      readFileSync(resolve(SUITE_ROOT, "fixtures/x86_64_v2_hotswap.nsto"))
    );
    const a64V1 = new Uint8Array(readFileSync(resolve(SUITE_ROOT, "fixtures/aarch64_v1.nsto")));

    const expectedGoldenV1 = "50350b720682e632f276ecee9b34d2e1593a0af6d07f85044a1d043484c0e947";
    const expectedGoldenV2 = "8b457ec4334a3f6139ddc970c9968d1d5fe25f12817386b24d4e815f5540c720";

    const tbl = new ArtifactBaseTable({ liveMmap: false });
    try {
      const d0 = tbl.registerArtifact(x86V1, { syntheticBaseAddr: 0x10000000 });
      const d1 = tbl.registerArtifact(a64V1, { syntheticBaseAddr: 0x11000000 });
      expect(d0).toBe(0);
      expect(d1).toBe(1);
      expect(tbl.getGeneration(0)).toBe(1n);
      expect(tbl.getGeneration(1)).toBe(1n);
      expect(Buffer.from(tbl.tableBlake3()).toString("hex")).toBe(expectedGoldenV1);

      tbl.hotSwapArtifact(0, x86V2, { syntheticBaseAddr: 0x12000000 });
      expect(tbl.getGeneration(0)).toBe(2n);
      expect(tbl.getGeneration(1)).toBe(1n);
      expect(Buffer.from(tbl.tableBlake3()).toString("hex")).toBe(expectedGoldenV2);
    } finally {
      tbl.close();
    }
  });

  test("detects unsigned 64-bit MAP_FAILED (0xffffffffffffffffn) and NULL accurately", () => {
    expect(isMmapFailedAddress(0n)).toBe(true);
    expect(isMmapFailedAddress(0xffffffffffffffffn)).toBe(true);
    expect(isMmapFailedAddress(0x7f0000001000n)).toBe(false);
  });

  test("executes all 40 NSTO vectors + golden base-table BLAKE3 via Verus-backed libnoble_verify_abi", () => {
    const libPath = discoverVerifiedAbiLib();
    if (!libPath || !existsSync(libPath)) {
      return;
    }
    const suite = JSON.parse(readFileSync(resolve(SUITE_ROOT, "conformance_vectors.json"), "utf8"));
    expect(suite.vectors.length).toBe(40);
    for (const vec of suite.vectors) {
      const baseBytes = new Uint8Array(readFileSync(resolve(SUITE_ROOT, vec.nsto_file)));
      const nstoBytes = applyMutation(baseBytes, vec.mutation);
      if (vec.expected_accept) {
        const res =
          vec.operation === "verify"
            ? verifyNstoViaVerifiedAbi(
                nstoBytes,
                {
                  expectedArtifactBlake3: vec.expected_artifact_blake3,
                  expectedCodeBlake3: vec.expected_code_blake3,
                  expectedIsaWireId: vec.expected_isa_wire_id,
                },
                libPath
              )
            : verifyHotswapSubsumptionViaVerifiedAbi(
                new Uint8Array(readFileSync(resolve(SUITE_ROOT, vec.base_nsto_file))),
                nstoBytes,
                libPath
              );
        expect(Buffer.from(res.artifactBlake3).toString("hex")).toBe(vec.expected_artifact_blake3);
        expect(Buffer.from(res.codeBlake3).toString("hex")).toBe(vec.expected_code_blake3);
        expect(res.entryCount).toBe(vec.expected_entry_count);
      } else {
        expectNstoError(
          () => {
            if (vec.operation === "verify") {
              verifyNstoViaVerifiedAbi(
                nstoBytes,
                {
                  expectedArtifactBlake3: vec.expected_artifact_blake3,
                  expectedCodeBlake3: vec.expected_code_blake3,
                  expectedIsaWireId: vec.expected_isa_wire_id,
                },
                libPath
              );
            } else {
              verifyHotswapSubsumptionViaVerifiedAbi(
                new Uint8Array(readFileSync(resolve(SUITE_ROOT, vec.base_nsto_file))),
                nstoBytes,
                libPath
              );
            }
          },
          vec.expected_error_code,
          vec.id
        );
      }
    }

    const x86V1 = new Uint8Array(readFileSync(resolve(SUITE_ROOT, "fixtures/x86_64_v1.nsto")));
    const x86V2 = new Uint8Array(readFileSync(resolve(SUITE_ROOT, "fixtures/x86_64_v2_hotswap.nsto")));
    const a64V1 = new Uint8Array(readFileSync(resolve(SUITE_ROOT, "fixtures/aarch64_v1.nsto")));
    const tbl = new ArtifactBaseTable({ liveMmap: false });
    try {
      tbl.registerArtifact(x86V1, { syntheticBaseAddr: 0x10000000 });
      tbl.registerArtifact(a64V1, { syntheticBaseAddr: 0x11000000 });
      expect(
        Buffer.from(computeBaseTableBlake3ViaVerifiedAbi(tbl, libPath)).toString("hex")
      ).toBe(Buffer.from(tbl.tableBlake3()).toString("hex"));
      tbl.hotSwapArtifact(0, x86V2, { syntheticBaseAddr: 0x12000000 });
      expect(
        Buffer.from(computeBaseTableBlake3ViaVerifiedAbi(tbl, libPath)).toString("hex")
      ).toBe(Buffer.from(tbl.tableBlake3()).toString("hex"));
    } finally {
      tbl.close();
    }
  });
});
