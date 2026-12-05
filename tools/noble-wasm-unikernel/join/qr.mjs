/**
 * Self-Contained Offline ISO/IEC 18004 QR Code Encoder (Byte Mode, Level L, Versions 1..15)
 *
 * Zero dependencies, zero external URLs, outputs crisp inline `<svg>`.
 */

// [ecPerBlock, g1Blocks, g1Data, g2Blocks, g2Data] for Level L, Versions 1..15
const VERSION_L_TABLE = [
  null,
  [7, 1, 19, 0, 0],     // V1  (21x21)  17 B max
  [10, 1, 34, 0, 0],    // V2  (25x25)  32 B max
  [15, 1, 55, 0, 0],    // V3  (29x29)  53 B max
  [20, 1, 80, 0, 0],    // V4  (33x33)  78 B max
  [26, 1, 108, 0, 0],   // V5  (37x37) 106 B max
  [18, 2, 68, 0, 0],    // V6  (41x41) 134 B max
  [20, 2, 78, 0, 0],    // V7  (45x45) 154 B max
  [24, 2, 97, 0, 0],    // V8  (49x49) 192 B max
  [30, 2, 116, 0, 0],   // V9  (53x53) 230 B max
  [18, 2, 68, 2, 69],   // V10 (57x57) 271 B max
  [20, 4, 81, 0, 0],    // V11 (61x61) 321 B max
  [24, 2, 92, 2, 93],   // V12 (65x65) 367 B max
  [26, 4, 107, 0, 0],   // V13 (69x69) 425 B max
  [30, 3, 115, 1, 116], // V14 (73x73) 458 B max
  [22, 5, 87, 1, 88],   // V15 (77x77) 520 B max
];

const ALIGNMENT_CENTERS = [
  [],
  [],
  [6, 18],
  [6, 22],
  [6, 26],
  [6, 30],
  [6, 34],
  [6, 22, 38],
  [6, 24, 42],
  [6, 26, 46],
  [6, 28, 50],
  [6, 30, 54],
  [6, 32, 58],
  [6, 34, 62],
  [6, 26, 46, 66],
  [6, 26, 48, 70],
];

// GF(256) with primitive polynomial 0x11D (x^8 + x^4 + x^3 + x^2 + 1)
const GF_EXP = new Uint8Array(512);
const GF_LOG = new Uint8Array(256);
{
  let x = 1;
  for (let i = 0; i < 255; i++) {
    GF_EXP[i] = x;
    GF_LOG[x] = i;
    x <<= 1;
    if (x & 0x100) x ^= 0x11d;
  }
  for (let i = 255; i < 512; i++) {
    GF_EXP[i] = GF_EXP[i - 255];
  }
}

function gfMul(a, b) {
  if (a === 0 || b === 0) return 0;
  return GF_EXP[GF_LOG[a] + GF_LOG[b]];
}

function rsGeneratorPoly(degree) {
  let poly = new Uint8Array([1]);
  for (let i = 0; i < degree; i++) {
    const next = new Uint8Array(poly.length + 1);
    const factor = GF_EXP[i];
    for (let j = 0; j < poly.length; j++) {
      next[j] ^= poly[j];
      next[j + 1] ^= gfMul(poly[j], factor);
    }
    poly = next;
  }
  return poly;
}

function rsComputeEcc(data, ecCount) {
  const gen = rsGeneratorPoly(ecCount);
  const rem = new Uint8Array(ecCount);
  for (let i = 0; i < data.length; i++) {
    const factor = data[i] ^ rem[0];
    for (let j = 0; j < ecCount - 1; j++) {
      rem[j] = rem[j + 1] ^ gfMul(gen[j + 1], factor);
    }
    rem[ecCount - 1] = gfMul(gen[ecCount], factor);
  }
  return rem;
}

function computeFormatBits(maskPattern) {
  // Level L indicator = 01 (2 bits) << 3 | maskPattern (3 bits)
  const data = (0b01 << 3) | (maskPattern & 7);
  let rem = data << 10;
  const poly = 0b10100110111;
  for (let i = 14; i >= 10; i--) {
    if ((rem >> i) & 1) rem ^= poly << (i - 10);
  }
  return ((data << 10) | rem) ^ 0b101010000010010;
}

function computeVersionBits(version) {
  let rem = version << 12;
  const poly = 0b1111100100101;
  for (let i = 17; i >= 12; i--) {
    if ((rem >> i) & 1) rem ^= poly << (i - 12);
  }
  return (version << 12) | rem;
}

function selectVersion(byteLen) {
  for (let v = 1; v < VERSION_L_TABLE.length; v++) {
    const [, g1b, g1d, g2b, g2d] = VERSION_L_TABLE[v];
    const totalDataBytes = g1b * g1d + g2b * g2d;
    const countBits = v <= 9 ? 8 : 16;
    const neededBits = 4 + countBits + byteLen * 8;
    if (neededBits <= totalDataBytes * 8) return v;
  }
  throw new Error(`QR payload too long (${byteLen} bytes; max 520 bytes for Version 15 Level L)`);
}

function buildCodewords(bytes, version) {
  const [ecPerBlock, g1Blocks, g1Data, g2Blocks, g2Data] = VERSION_L_TABLE[version];
  const totalDataBytes = g1Blocks * g1Data + g2Blocks * g2Data;
  const countBits = version <= 9 ? 8 : 16;

  // Bit buffer
  const bits = [];
  const pushBits = (val, len) => {
    for (let i = len - 1; i >= 0; i--) bits.push((val >> i) & 1);
  };

  // Mode: Byte (0100)
  pushBits(0b0100, 4);
  pushBits(bytes.length, countBits);
  for (let i = 0; i < bytes.length; i++) pushBits(bytes[i], 8);

  // Terminator (up to 4 zero bits)
  const capBits = totalDataBytes * 8;
  const term = Math.min(4, capBits - bits.length);
  pushBits(0, term);

  // Pad to byte boundary
  while (bits.length % 8 !== 0) bits.push(0);

  const dataBytes = new Uint8Array(totalDataBytes);
  let byteIdx = 0;
  for (let i = 0; i < bits.length; i += 8) {
    let b = 0;
    for (let k = 0; k < 8; k++) b = (b << 1) | bits[i + k];
    dataBytes[byteIdx++] = b;
  }

  // Alternating pad bytes 0xEC, 0x11
  let padToggle = 0;
  while (byteIdx < totalDataBytes) {
    dataBytes[byteIdx++] = padToggle === 0 ? 0xec : 0x11;
    padToggle ^= 1;
  }

  // Split into blocks and compute RS ECC
  const dataBlocks = [];
  const eccBlocks = [];
  let offset = 0;
  for (let i = 0; i < g1Blocks; i++) {
    const blk = dataBytes.subarray(offset, offset + g1Data);
    dataBlocks.push(blk);
    eccBlocks.push(rsComputeEcc(blk, ecPerBlock));
    offset += g1Data;
  }
  for (let i = 0; i < g2Blocks; i++) {
    const blk = dataBytes.subarray(offset, offset + g2Data);
    dataBlocks.push(blk);
    eccBlocks.push(rsComputeEcc(blk, ecPerBlock));
    offset += g2Data;
  }

  // Interleave data codewords, then ECC codewords
  const maxDataLen = Math.max(g1Data, g2Data);
  const out = [];
  for (let i = 0; i < maxDataLen; i++) {
    for (let b = 0; b < dataBlocks.length; b++) {
      if (i < dataBlocks[b].length) out.push(dataBlocks[b][i]);
    }
  }
  for (let i = 0; i < ecPerBlock; i++) {
    for (let b = 0; b < eccBlocks.length; b++) {
      out.push(eccBlocks[b][i]);
    }
  }
  return new Uint8Array(out);
}

function buildFunctionMatrix(version) {
  const size = version * 4 + 17;
  const modules = new Uint8Array(size * size);
  const isFunc = new Uint8Array(size * size);

  const setFunc = (r, c, dark) => {
    if (r < 0 || r >= size || c < 0 || c >= size) return;
    modules[r * size + c] = dark ? 1 : 0;
    isFunc[r * size + c] = 1;
  };

  // Finder patterns + 1-module white separator
  const drawFinder = (r0, c0) => {
    for (let dr = -1; dr <= 7; dr++) {
      for (let dc = -1; dc <= 7; dc++) {
        const r = r0 + dr;
        const c = c0 + dc;
        if (r < 0 || r >= size || c < 0 || c >= size) continue;
        const inOuter = dr >= 0 && dr <= 6 && dc >= 0 && dc <= 6;
        const onBorder = dr === 0 || dr === 6 || dc === 0 || dc === 6;
        const inInner = dr >= 2 && dr <= 4 && dc >= 2 && dc <= 4;
        setFunc(r, c, inOuter && (onBorder || inInner));
      }
    }
  };
  drawFinder(0, 0);
  drawFinder(0, size - 7);
  drawFinder(size - 7, 0);

  // Alignment patterns (Versions 2..15)
  const centers = ALIGNMENT_CENTERS[version];
  for (let i = 0; i < centers.length; i++) {
    for (let j = 0; j < centers.length; j++) {
      const cr = centers[i];
      const cc = centers[j];
      // Skip if overlapping any of the 3 finder patterns
      const inTL = cr <= 8 && cc <= 8;
      const inTR = cr <= 8 && cc >= size - 9;
      const inBL = cr >= size - 9 && cc <= 8;
      if (inTL || inTR || inBL) continue;
      for (let dr = -2; dr <= 2; dr++) {
        for (let dc = -2; dc <= 2; dc++) {
          const dist = Math.max(Math.abs(dr), Math.abs(dc));
          setFunc(cr + dr, cc + dc, dist === 0 || dist === 2);
        }
      }
    }
  }

  // Timing patterns
  for (let i = 8; i < size - 8; i++) {
    if (!isFunc[6 * size + i]) setFunc(6, i, (i & 1) === 0);
    if (!isFunc[i * size + 6]) setFunc(i, 6, (i & 1) === 0);
  }

  // Dark module
  setFunc(size - 8, 8, true);

  // Reserve format information areas
  for (let i = 0; i <= 8; i++) {
    if (!isFunc[8 * size + i]) setFunc(8, i, false);
    if (!isFunc[i * size + 8]) setFunc(i, 8, false);
  }
  for (let i = size - 8; i < size; i++) {
    if (!isFunc[8 * size + i]) setFunc(8, i, false);
    if (!isFunc[i * size + 8]) setFunc(i, 8, false);
  }

  // Version information (Versions 7..15)
  if (version >= 7) {
    const vbits = computeVersionBits(version);
    for (let i = 0; i < 18; i++) {
      const bit = ((vbits >> i) & 1) === 1;
      const a = Math.floor(i / 3);
      const b = size - 11 + (i % 3);
      setFunc(a, b, bit);
      setFunc(b, a, bit);
    }
  }

  return { size, modules, isFunc };
}

function writeFormatInfo(modules, size, maskPattern) {
  const fbits = computeFormatBits(maskPattern);
  const bit = (i) => (fbits >> i) & 1;

  // Top-left around finder
  for (let i = 0; i <= 5; i++) modules[8 * size + i] = bit(14 - i);
  modules[8 * size + 7] = bit(8);
  modules[8 * size + 8] = bit(7);
  modules[7 * size + 8] = bit(6);
  for (let i = 0; i <= 5; i++) modules[(5 - i) * size + 8] = bit(5 - i);

  // Top-right & bottom-left
  for (let i = 0; i <= 7; i++) modules[8 * size + (size - 1 - i)] = bit(i);
  for (let i = 0; i <= 6; i++) modules[(size - 1 - i) * size + 8] = bit(14 - i);
}

function maskCondition(mask, r, c) {
  switch (mask) {
    case 0: return ((r + c) & 1) === 0;
    case 1: return (r & 1) === 0;
    case 2: return c % 3 === 0;
    case 3: return (r + c) % 3 === 0;
    case 4: return ((Math.floor(r / 2) + Math.floor(c / 3)) & 1) === 0;
    case 5: return ((r * c) % 2) + ((r * c) % 3) === 0;
    case 6: return ((((r * c) % 2) + ((r * c) % 3)) & 1) === 0;
    case 7: return ((((r + c) % 2) + ((r * c) % 3)) & 1) === 0;
    default: return false;
  }
}

function evaluatePenalty(modules, size) {
  let penalty = 0;

  // Rule 1: 5+ consecutive same-color modules in row or col
  for (let r = 0; r < size; r++) {
    let runVal = modules[r * size];
    let runLen = 1;
    for (let c = 1; c < size; c++) {
      const v = modules[r * size + c];
      if (v === runVal) {
        runLen++;
      } else {
        if (runLen >= 5) penalty += 3 + (runLen - 5);
        runVal = v;
        runLen = 1;
      }
    }
    if (runLen >= 5) penalty += 3 + (runLen - 5);
  }
  for (let c = 0; c < size; c++) {
    let runVal = modules[c];
    let runLen = 1;
    for (let r = 1; r < size; r++) {
      const v = modules[r * size + c];
      if (v === runVal) {
        runLen++;
      } else {
        if (runLen >= 5) penalty += 3 + (runLen - 5);
        runVal = v;
        runLen = 1;
      }
    }
    if (runLen >= 5) penalty += 3 + (runLen - 5);
  }

  // Rule 2: 2x2 blocks of same color
  for (let r = 0; r < size - 1; r++) {
    for (let c = 0; c < size - 1; c++) {
      const v = modules[r * size + c];
      if (
        v === modules[r * size + c + 1] &&
        v === modules[(r + 1) * size + c] &&
        v === modules[(r + 1) * size + c + 1]
      ) {
        penalty += 3;
      }
    }
  }

  // Rule 3: finder-like patterns 10111010000 or 00001011101
  const matchFinder = (arr, idx, step) => {
    const p1 = [1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0];
    const p2 = [0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1];
    let ok1 = true;
    let ok2 = true;
    for (let k = 0; k < 11; k++) {
      const v = arr[idx + k * step];
      if (v !== p1[k]) ok1 = false;
      if (v !== p2[k]) ok2 = false;
      if (!ok1 && !ok2) return false;
    }
    return true;
  };
  for (let r = 0; r < size; r++) {
    for (let c = 0; c <= size - 11; c++) {
      if (matchFinder(modules, r * size + c, 1)) penalty += 40;
    }
  }
  for (let c = 0; c < size; c++) {
    for (let r = 0; r <= size - 11; r++) {
      if (matchFinder(modules, r * size + c, size)) penalty += 40;
    }
  }

  // Rule 4: dark module balance
  let dark = 0;
  for (let i = 0; i < modules.length; i++) dark += modules[i];
  const pct = (dark * 100) / modules.length;
  const k = Math.floor(Math.abs(pct - 50) / 5);
  penalty += k * 10;

  return penalty;
}

export function encodeQrMatrix(text) {
  const bytes = typeof text === 'string' ? new TextEncoder().encode(text) : new Uint8Array(text);
  const version = selectVersion(bytes.length);
  const codewords = buildCodewords(bytes, version);
  const { size, modules: baseModules, isFunc } = buildFunctionMatrix(version);

  // Place data bits in 2-column zig-zag
  const dataPlaced = new Uint8Array(baseModules);
  let bitIdx = 0;
  const totalBits = codewords.length * 8;
  let upward = true;
  for (let col = size - 1; col >= 1; col -= 2) {
    if (col === 6) col--; // skip vertical timing column
    for (let step = 0; step < size; step++) {
      const row = upward ? size - 1 - step : step;
      for (let dc = 0; dc < 2; dc++) {
        const c = col - dc;
        const pos = row * size + c;
        if (isFunc[pos]) continue;
        let bit = 0;
        if (bitIdx < totalBits) {
          bit = (codewords[bitIdx >> 3] >> (7 - (bitIdx & 7))) & 1;
          bitIdx++;
        }
        dataPlaced[pos] = bit;
      }
    }
    upward = !upward;
  }

  // Try all 8 masks and pick lowest penalty
  let bestMask = 0;
  let bestPenalty = Infinity;
  let bestModules = null;

  for (let mask = 0; mask < 8; mask++) {
    const cand = new Uint8Array(dataPlaced);
    for (let r = 0; r < size; r++) {
      for (let c = 0; c < size; c++) {
        const pos = r * size + c;
        if (!isFunc[pos] && maskCondition(mask, r, c)) {
          cand[pos] ^= 1;
        }
      }
    }
    writeFormatInfo(cand, size, mask);
    const pen = evaluatePenalty(cand, size);
    if (pen < bestPenalty) {
      bestPenalty = pen;
      bestMask = mask;
      bestModules = cand;
    }
  }

  return { version, size, mask: bestMask, modules: bestModules };
}

export function renderQrSvg(text, opts = {}) {
  const quiet = opts.quietZone ?? 4;
  const fg = opts.fg ?? '#111214';
  const bg = opts.bg ?? '#ffffff';
  const label = opts.label ?? 'QR code';
  const { version, size, mask, modules } = encodeQrMatrix(text);
  const full = size + quiet * 2;

  // Compact horizontal-run SVG path
  let d = '';
  for (let r = 0; r < size; r++) {
    let c = 0;
    while (c < size) {
      if (modules[r * size + c] === 1) {
        const start = c;
        while (c < size && modules[r * size + c] === 1) c++;
        const len = c - start;
        d += `M${start + quiet},${r + quiet}h${len}v1h-${len}z`;
      } else {
        c++;
      }
    }
  }

  const svg =
    `<svg viewBox="0 0 ${full} ${full}" role="img" aria-label="${label}" ` +
    `data-qr-version="${version}" data-qr-size="${size}" data-qr-mask="${mask}" ` +
    `shape-rendering="crispEdges" style="display:block;width:100%;height:auto">` +
    `<rect width="${full}" height="${full}" fill="${bg}"/>` +
    `<path d="${d}" fill="${fg}"/>` +
    `</svg>`;

  return { svg, version, size, mask, modules };
}
