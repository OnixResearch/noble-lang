import { describe, expect, test } from 'bun:test';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import { blake3Hex } from '../noble-spec-dossier/blake3.mjs';
import {
  ERR_SHIP_BAD_SIGNATURE,
  ERR_SHIP_CLASSICAL_SIG_FORBIDDEN,
  ERR_SHIP_LMS_KEY_EXHAUSTED,
  LMS_SHAKE_M32_H5_MAX_LEAVES,
  LMS_SHAKE_M32_H5_PUBKEY_BYTES,
  LMS_SHAKE_M32_H5_SIGNATURE_BYTES,
  PQ_LMS_PARAMETERS,
  PQ_SIGNATURE_ALGORITHM,
  buildImplCertSigningMessage,
  canonicalJson,
  generateShipKeyPair,
  generateSigningKeyPair,
  signImplCert,
  verifySignedImplCert,
  verifySignedImplCertWithRustPcc,
} from './noble-ship.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

function flipHexByte(hexStr, byteIndex) {
  const bytes = Buffer.from(hexStr, 'hex');
  bytes[byteIndex] ^= 0x01;
  return bytes.toString('hex');
}

function sampleImplCertPayload(tag = 'v1') {
  return {
    schema: 'noble-ship-impl-cert/v1',
    spec_id: blake3Hex(Buffer.from(`spec:${tag}`)),
    contract_id: blake3Hex(Buffer.from(`contract:${tag}`)),
    abi_id: blake3Hex(Buffer.from(`abi:${tag}`)),
    fn_name: 'sandbox_policy_exec',
    x86_64_linked_text_blake3: blake3Hex(Buffer.from(`x86:${tag}`)),
    x86_64_linked_text_len: 1024,
    wasm32_blake3: blake3Hex(Buffer.from(`wasm:${tag}`)),
    wasm32_byte_len: 768,
    trust_model: 'lean4.35+nanoda-8MB+pinned-paranoid-base',
    axioms: ['propext', 'Classical.choice', 'Quot.sound'],
    nanoda_stack_size_bytes: 8_388_608,
    verification_tier: 'T1_NATIVE_BYTES+T2_PORTABLE_BYTECODE',
  };
}

describe('noble-ship Post-Quantum SP 800-208 LMS_SHAKE_M32_H5 + BLAKE3 signing', () => {
  const kp = generateShipKeyPair({
    treeI: Uint8Array.from({ length: 16 }, (_, i) => (0x31 + i * 7) & 0xff),
    seed: Uint8Array.from({ length: 32 }, (_, i) => (0x5a + i * 13) & 0xff),
  });
  const wrongKp = generateSigningKeyPair({
    treeI: Uint8Array.from({ length: 16 }, (_, i) => (0x99 + i * 5) & 0xff),
    seed: Uint8Array.from({ length: 32 }, (_, i) => (0xc3 + i * 11) & 0xff),
  });

  const payload0 = sampleImplCertPayload('leaf-0');
  const cert0 = signImplCert(payload0, kp, {
    nonce: Uint8Array.from({ length: 32 }, (_, i) => (0x10 + i) & 0xff),
  });
  const payload1 = sampleImplCertPayload('leaf-1');
  const cert1 = signImplCert(payload1, kp, {
    nonce: Uint8Array.from({ length: 32 }, (_, i) => (0x80 + i) & 0xff),
  });

  test('generates valid 56-byte SP 800-208 LMS_SHAKE_M32_H5 keypair and 1,292-byte signatures', () => {
    expect(kp.algorithm).toBe(PQ_SIGNATURE_ALGORITHM);
    expect(kp.lmsParameters).toBe(PQ_LMS_PARAMETERS);
    expect(kp.publicKeyBytes.length).toBe(LMS_SHAKE_M32_H5_PUBKEY_BYTES);
    expect(kp.publicKeyHex).toMatch(/^0000000f0000000c[0-9a-f]{96}$/);
    expect(kp.publicKeyBlake3).toBe(blake3Hex(kp.publicKeyBytes));
    expect(kp.maxLeaves).toBe(LMS_SHAKE_M32_H5_MAX_LEAVES);
    expect(kp.remainingLeaves()).toBe(LMS_SHAKE_M32_H5_MAX_LEAVES - 2);

    expect(cert0.signature_algorithm).toBe('lms_shake_m32_h5');
    expect(cert0.hash_algorithm).toBe('blake3');
    expect(cert0.signature_bytes).toBe(LMS_SHAKE_M32_H5_SIGNATURE_BYTES);
    expect(cert0.signature_hex.length).toBe(LMS_SHAKE_M32_H5_SIGNATURE_BYTES * 2);
    expect(cert0.leaf_index_q).toBe(0);
    expect(cert1.leaf_index_q).toBe(1);
    expect(cert0.payload_blake3).toBe(blake3Hex(Buffer.from(canonicalJson(payload0), 'utf8')));

    // Stateful OTS invariant: reusing leaf q=0 MUST throw fail-closed
    let reuseErr = null;
    try {
      signImplCert(payload0, kp, { leafQ: 0 });
    } catch (err) {
      reuseErr = err;
    }
    expect(reuseErr).not.toBeNull();
    expect(reuseErr.code).toBe(ERR_SHIP_LMS_KEY_EXHAUSTED);
  });

  test('verifies PQ LMS_SHAKE_M32_H5 signatures in JS and cross-verifies bit-for-bit against trusted Rust noble-pcc', () => {
    for (const [expectedQ, cert] of [
      [0, cert0],
      [1, cert1],
    ]) {
      const jsRes = verifySignedImplCert(cert, kp.publicKeyHex);
      expect(jsRes.ok).toBe(true);
      expect(jsRes.error_code).toBeNull();
      expect(jsRes.algorithm).toBe('lms_shake_m32_h5');
      expect(jsRes.leaf_index_q).toBe(expectedQ);
      expect(jsRes.payload_blake3).toBe(cert.payload_blake3);
      expect(jsRes.public_key_blake3).toBe(kp.publicKeyBlake3);

      const rustRes = verifySignedImplCertWithRustPcc(cert, kp.publicKeyHex);
      expect(rustRes.ok).toBe(true);
      expect(rustRes.rust_verdict.verified).toBe(true);
      expect(rustRes.rust_verdict.kind).toBe('raw');
      expect(rustRes.rust_verdict.lms_signature.algorithm).toBe(PQ_LMS_PARAMETERS);
      expect(rustRes.rust_verdict.lms_signature.leaf_index_q).toBe(expectedQ);
      expect(rustRes.rust_verdict.lms_signature.pubkey_blake3).toBe(kp.publicKeyBlake3);

      const expectedMsgBytes = buildImplCertSigningMessage(cert.payload_blake3);
      expect(rustRes.rust_verdict.lms_signature.message_blake3).toBe(blake3Hex(expectedMsgBytes));
      expect(rustRes.rust_verdict.lms_signature.signature_blake3).toBe(
        blake3Hex(Buffer.from(cert.signature_hex, 'hex')),
      );
    }
  });

  test('Negative Control 1: 1-bit flip in PQ LMS signature fails closed (E_SHIP_BAD_SIGNATURE + Rust reject)', () => {
    // Flip inside LM-OTS y[] chain AND inside Merkle authentication path
    for (const byteOffset of [100, 1200]) {
      const tampered = {
        ...cert0,
        signature_hex: flipHexByte(cert0.signature_hex, byteOffset),
      };
      const jsRes = verifySignedImplCert(tampered, kp.publicKeyHex);
      expect(jsRes.ok).toBe(false);
      expect(jsRes.error_code).toBe(ERR_SHIP_BAD_SIGNATURE);

      const rustRes = verifySignedImplCertWithRustPcc(tampered, kp.publicKeyHex);
      expect(rustRes.ok).toBe(false);
      expect(rustRes.error_code).toBe(ERR_SHIP_BAD_SIGNATURE);
      expect(rustRes.rust_error_code).toBe('E_LMS_ROOT_MISMATCH');
    }
  });

  test('Negative Control 2: 1-bit flip in impl_cert payload fails closed (E_SHIP_BAD_SIGNATURE + Rust reject)', () => {
    const mutatedPayload = {
      ...cert0.payload,
      x86_64_linked_text_blake3: flipHexByte(cert0.payload.x86_64_linked_text_blake3, 15),
    };
    // Case 2a: raw payload tamper (digest mismatch)
    const rawTampered = {
      ...cert0,
      payload: mutatedPayload,
    };
    const jsRaw = verifySignedImplCert(rawTampered, kp.publicKeyHex);
    expect(jsRaw.ok).toBe(false);
    expect(jsRaw.error_code).toBe(ERR_SHIP_BAD_SIGNATURE);

    // Case 2b: attacker also updates payload_blake3 -> cryptographic LMS Merkle root check MUST fail
    const recomputedDigest = blake3Hex(Buffer.from(canonicalJson(mutatedPayload), 'utf8'));
    const digestUpdatedTamper = {
      ...cert0,
      payload: mutatedPayload,
      payload_blake3: recomputedDigest,
    };
    const jsCrypto = verifySignedImplCert(digestUpdatedTamper, kp.publicKeyHex);
    expect(jsCrypto.ok).toBe(false);
    expect(jsCrypto.error_code).toBe(ERR_SHIP_BAD_SIGNATURE);

    const rustRes = verifySignedImplCertWithRustPcc(digestUpdatedTamper, kp.publicKeyHex);
    expect(rustRes.ok).toBe(false);
    expect(rustRes.error_code).toBe(ERR_SHIP_BAD_SIGNATURE);
    expect(rustRes.rust_error_code).toBe('E_LMS_ROOT_MISMATCH');
  });

  test('Negative Control 3: wrong PQ LMS public key fails closed (E_SHIP_BAD_SIGNATURE + Rust reject)', () => {
    // Case 3a: cert verified against wrong public key
    const jsWrong = verifySignedImplCert(cert0, wrongKp.publicKeyHex);
    expect(jsWrong.ok).toBe(false);
    expect(jsWrong.error_code).toBe(ERR_SHIP_BAD_SIGNATURE);

    // Case 3b: attacker also replaces public_key_blake3 -> cryptographic LMS root check MUST fail
    const swappedKeyMeta = {
      ...cert0,
      public_key_blake3: wrongKp.publicKeyBlake3,
    };
    const jsSwapped = verifySignedImplCert(swappedKeyMeta, wrongKp.publicKeyHex);
    expect(jsSwapped.ok).toBe(false);
    expect(jsSwapped.error_code).toBe(ERR_SHIP_BAD_SIGNATURE);

    const rustRes = verifySignedImplCertWithRustPcc(swappedKeyMeta, wrongKp.publicKeyHex);
    expect(rustRes.ok).toBe(false);
    expect(rustRes.error_code).toBe(ERR_SHIP_BAD_SIGNATURE);
    expect(rustRes.rust_error_code).toBe('E_LMS_ROOT_MISMATCH');
  });

  test('Negative Control 4: classical "ed25519" (and RSA/ECDSA) explicitly rejected with E_SHIP_CLASSICAL_SIG_FORBIDDEN', () => {
    for (const classicalAlg of ['ed25519', 'Ed25519', 'rsa', 'ecdsa', 'secp256k1']) {
      const classicalCert = {
        ...cert0,
        signature_algorithm: classicalAlg,
        signature_hex: 'aa'.repeat(64),
        signature_bytes: 64,
      };
      const jsRes = verifySignedImplCert(classicalCert, kp.publicKeyHex);
      expect(jsRes.ok).toBe(false);
      expect(jsRes.error_code).toBe(ERR_SHIP_CLASSICAL_SIG_FORBIDDEN);

      const rustRes = verifySignedImplCertWithRustPcc(classicalCert, kp.publicKeyHex);
      expect(rustRes.ok).toBe(false);
      expect(rustRes.error_code).toBe(ERR_SHIP_CLASSICAL_SIG_FORBIDDEN);
    }
  });

  test('static guard: noble-ship.mjs contains zero classical Ed25519 keygen/sign/verify calls', () => {
    const src = fs.readFileSync(path.join(__dirname, 'noble-ship.mjs'), 'utf8');
    expect(src).not.toMatch(/generateKeyPairSync\s*\(/);
    expect(src).not.toMatch(/crypto\.sign\s*\(/);
    expect(src).not.toMatch(/crypto\.verify\s*\(/);
    expect(src).not.toMatch(/signature_algorithm\s*:\s*['"]ed25519['"]/i);
  });
});
