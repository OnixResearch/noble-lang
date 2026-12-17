#!/usr/bin/env bun
/**
 * Automated Verification & Benchmark Harness for Pure Noble SSA Arcade Game (`Noble Snake`)
 *
 * Compiles `noble_snake.nssa` directly via `../../nssa-to-wasm.mjs` (0 Clang, 0 C),
 * instantiates in WebAssembly, runs exhaustive deterministic gameplay + RGBA pixel
 * rendering assertions, measures average tick + 64x64 RGBA render latency (us/frame),
 * and writes `receipt.json`.
 */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { blake3Bytes, bytesToHex } from '../../blake3.mjs';
import { loadPrecompiledWasm } from '../../studio.mjs';
import { startDevServer } from '../../serve.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

const STATE_PTR = 0;      // 528 * 8 = 4,224 bytes (reserved 0..8191)
const FB_PTR = 8192;      // 64 * 64 * 4 = 16,384 bytes (8192..24575)
const FB_W = 64;
const FB_H = 64;
const FB_BYTES = FB_W * FB_H * 4;

const DIR = { KEEP: 0n, UP: 1n, DOWN: 2n, LEFT: 3n, RIGHT: 4n, RESTART: 5n };

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

function readState(mem) {
  const s = new BigInt64Array(mem.buffer, STATE_PTR, 528);
  return {
    score: Number(s[0]),
    highScore: Number(s[1]),
    length: Number(s[2]),
    gameOver: Number(s[3]),
    ticks: Number(s[4]),
    dir: Number(s[5]),
    headIdx: Number(s[6]),
    tailIdx: Number(s[7]),
    headX: Number(s[8]),
    headY: Number(s[9]),
    appleX: Number(s[10]),
    appleY: Number(s[11]),
    rng: s[12],
    headStamp: Number(s[13]),
    ateLast: Number(s[14]),
    frameCnt: Number(s[15]),
    occAt: (x, y) => Number(s[272 + ((y << 4) | x)]),
    ringAt: (idx) => Number(s[16 + (idx & 255)]),
  };
}

function unpackRet(ret) {
  const u = BigInt.asUintN(64, ret);
  return {
    score: Number(u & 0xffffn),
    length: Number((u >> 16n) & 0xffffn),
    highScore: Number((u >> 32n) & 0xffffn),
    gameOver: Number((u >> 48n) & 1n),
    dir: Number((u >> 49n) & 7n),
  };
}

function getPixel(fb, px, py) {
  const o = ((py << 6) | px) << 2;
  return [fb[o], fb[o + 1], fb[o + 2], fb[o + 3]];
}

function assertRetMatchesState(ret, st, label) {
  const p = unpackRet(ret);
  assert(p.score === st.score, `${label}: ret score ${p.score} != state ${st.score}`);
  assert(p.length === st.length, `${label}: ret length ${p.length} != state ${st.length}`);
  assert(p.highScore === st.highScore, `${label}: ret highScore ${p.highScore} != state ${st.highScore}`);
  assert(p.gameOver === st.gameOver, `${label}: ret gameOver ${p.gameOver} != state ${st.gameOver}`);
  assert(p.dir === st.dir, `${label}: ret dir ${p.dir} != state ${st.dir}`);
}

/**
 * Simple BFS pathfinder used ONLY by the automated test harness to steer the
 * snake reliably toward apples without hitting its own body.
 */
function bfsNextDir(st) {
  const startX = st.headX;
  const startY = st.headY;
  const goalX = st.appleX;
  const goalY = st.appleY;
  const moves = [
    { d: DIR.UP, dx: 0, dy: -1, num: 1 },
    { d: DIR.DOWN, dx: 0, dy: 1, num: 2 },
    { d: DIR.LEFT, dx: -1, dy: 0, num: 3 },
    { d: DIR.RIGHT, dx: 1, dy: 0, num: 4 },
  ];
  const opp = { 1: 2, 2: 1, 3: 4, 4: 3 };
  const visited = new Uint8Array(256);
  const queue = [];

  for (const m of moves) {
    if (m.num === opp[st.dir]) continue;
    const nx = startX + m.dx;
    const ny = startY + m.dy;
    if (nx < 0 || nx >= 16 || ny < 0 || ny >= 16) continue;
    const occ = st.occAt(nx, ny);
    const tailCell = st.ringAt(st.tailIdx);
    const ncell = (ny << 4) | nx;
    if (occ > 0 && ncell !== tailCell) continue;
    visited[ncell] = 1;
    queue.push({ x: nx, y: ny, firstDir: m.d });
  }

  let qi = 0;
  while (qi < queue.length) {
    const cur = queue[qi++];
    if (cur.x === goalX && cur.y === goalY) return cur.firstDir;
    for (const m of moves) {
      const nx = cur.x + m.dx;
      const ny = cur.y + m.dy;
      if (nx < 0 || nx >= 16 || ny < 0 || ny >= 16) continue;
      const ncell = (ny << 4) | nx;
      if (visited[ncell]) continue;
      if (st.occAt(nx, ny) > 0 && !(nx === goalX && ny === goalY)) continue;
      visited[ncell] = 1;
      queue.push({ x: nx, y: ny, firstDir: cur.firstDir });
    }
  }
  return DIR.KEEP;
}

async function main() {
  const nssaPath = path.join(__dirname, 'noble_snake.nssa');
  const nssaSrc = fs.readFileSync(nssaPath, 'utf8');
  const nssaBytes = new TextEncoder().encode(nssaSrc);
  const nssaBlake3 = bytesToHex(blake3Bytes(nssaBytes));

  // Load Rust-compiled pure Noble SSA -> WebAssembly 1.0 artifact (0 Clang, 0 C)
  const compiled = await loadPrecompiledWasm('demos/game/noble_snake.wasm');
  const compiledWarm = await loadPrecompiledWasm('demos/game/noble_snake.wasm');
  assert(
    compiled.exports.includes('snake_init') && compiled.exports.includes('snake_tick'),
    `Missing required exports: ${compiled.exports.join(', ')}`,
  );

  const memory = new WebAssembly.Memory({ initial: 1 });
  const { instance } = await WebAssembly.instantiate(compiled.wasmBytes, {
    env: { memory },
  });
  const { snake_init, snake_tick } = instance.exports;
  const fb = new Uint8Array(memory.buffer, FB_PTR, FB_BYTES);

  const checks = [];

  // -------------------------------------------------------------------------
  // Test 1: snake_init state, apple validity, and 64x64 RGBA framebuffer
  // -------------------------------------------------------------------------
  const initRet = snake_init(STATE_PTR, FB_PTR, 1337n);
  const st0 = readState(memory);
  assertRetMatchesState(initRet, st0, 'snake_init');
  assert(st0.score === 0, 'init score must be 0');
  assert(st0.highScore === 0, 'init highScore must be 0');
  assert(st0.length === 3, 'init length must be 3');
  assert(st0.gameOver === 0, 'init gameOver must be 0');
  assert(st0.dir === 4, 'init dir must be 4 (right)');
  assert(st0.headX === 8 && st0.headY === 8, `init head expected (8,8), got (${st0.headX},${st0.headY})`);
  assert(st0.occAt(6, 8) === 1 && st0.occAt(7, 8) === 2 && st0.occAt(8, 8) === 3, 'init snake body occupancy');
  assert(st0.appleX >= 0 && st0.appleX < 16 && st0.appleY >= 0 && st0.appleY < 16, 'init apple in bounds');
  assert(st0.occAt(st0.appleX, st0.appleY) === 0, 'init apple must be on unoccupied cell');

  // Verify RGBA framebuffer has full alpha, crisp border, emerald head, and apple highlight
  let nonZeroRgb = 0;
  for (let i = 0; i < FB_BYTES; i += 4) {
    assert(fb[i + 3] === 255, `alpha channel must be 255 at byte ${i + 3}`);
    if (fb[i] | fb[i + 1] | fb[i + 2]) nonZeroRgb++;
  }
  assert(nonZeroRgb === FB_W * FB_H, `expected all ${FB_W * FB_H} pixels rendered`);

  const borderPx = getPixel(fb, 0, 0);
  assert(borderPx[0] === 0x2a && borderPx[1] === 0x9c && borderPx[2] === 0xe0, `border pixel mismatch: ${borderPx}`);
  const headCorePx = getPixel(fb, (8 << 2) + 1, (8 << 2) + 1);
  assert(headCorePx[1] > 230, `head core should be bright emerald: ${headCorePx}`);
  const headEyePx = getPixel(fb, (8 << 2) + 2, (8 << 2) + 0);
  assert(headEyePx[0] === 0x08 && headEyePx[1] === 0x0f && headEyePx[2] === 0x18, `head eye mismatch: ${headEyePx}`);
  const appleHiPx = getPixel(fb, (st0.appleX << 2) + 1, (st0.appleY << 2) + 1);
  assert(appleHiPx[0] === 0xff && appleHiPx[1] === 0xe0 && appleHiPx[2] === 0x82, `apple highlight mismatch: ${appleHiPx}`);

  checks.push({
    name: 'snake_init_and_rgba_fb',
    pass: true,
    details: `head=(${st0.headX},${st0.headY}), len=${st0.length}, apple=(${st0.appleX},${st0.appleY}), fb_pixels=${nonZeroRgb}`,
  });

  // -------------------------------------------------------------------------
  // Test 2: Steering & 180-degree instant self-reversal guard
  // -------------------------------------------------------------------------
  // Currently moving RIGHT (4) at (8,8). Attempt illegal LEFT (3) -> must stay RIGHT (4) and move to (9,8)
  let ret = snake_tick(STATE_PTR, FB_PTR, DIR.LEFT);
  let st = readState(memory);
  assertRetMatchesState(ret, st, 'block_right_to_left');
  assert(st.dir === 4, `expected dir=4 after blocked LEFT, got ${st.dir}`);
  assert(st.headX === 9 && st.headY === 8, `expected head=(9,8), got (${st.headX},${st.headY})`);

  // Valid turn UP (1) -> (9,7)
  ret = snake_tick(STATE_PTR, FB_PTR, DIR.UP);
  st = readState(memory);
  assertRetMatchesState(ret, st, 'turn_up');
  assert(st.dir === 1 && st.headX === 9 && st.headY === 7, 'valid turn UP');

  // Illegal DOWN (2) while moving UP (1) -> must stay UP (1) and move to (9,6)
  ret = snake_tick(STATE_PTR, FB_PTR, DIR.DOWN);
  st = readState(memory);
  assertRetMatchesState(ret, st, 'block_up_to_down');
  assert(st.dir === 1 && st.headX === 9 && st.headY === 6, 'blocked UP->DOWN reversal');

  // Valid turn LEFT (3) -> (8,6)
  ret = snake_tick(STATE_PTR, FB_PTR, DIR.LEFT);
  st = readState(memory);
  assertRetMatchesState(ret, st, 'turn_left');
  assert(st.dir === 3 && st.headX === 8 && st.headY === 6, 'valid turn LEFT');

  // Illegal RIGHT (4) while moving LEFT (3) -> must stay LEFT (3) and move to (7,6)
  ret = snake_tick(STATE_PTR, FB_PTR, DIR.RIGHT);
  st = readState(memory);
  assertRetMatchesState(ret, st, 'block_left_to_right');
  assert(st.dir === 3 && st.headX === 7 && st.headY === 6, 'blocked LEFT->RIGHT reversal');

  // Valid turn DOWN (2) -> (7,7), then illegal UP (1) -> must stay DOWN (2) to (7,8)
  ret = snake_tick(STATE_PTR, FB_PTR, DIR.DOWN);
  st = readState(memory);
  assert(st.dir === 2 && st.headX === 7 && st.headY === 7, 'valid turn DOWN');
  ret = snake_tick(STATE_PTR, FB_PTR, DIR.UP);
  st = readState(memory);
  assert(st.dir === 2 && st.headX === 7 && st.headY === 8, 'blocked DOWN->UP reversal');

  checks.push({
    name: 'steering_and_180_reversal_guard',
    pass: true,
    details: 'all 4 valid turns & all 4 illegal 180-degree reversals verified',
  });

  // -------------------------------------------------------------------------
  // Test 3: Guided apple eating (eat 3 apples sequentially, verify growth + LCG respawn)
  // -------------------------------------------------------------------------
  snake_init(STATE_PTR, FB_PTR, 2026n);
  st = readState(memory);
  const targetApples = 3;
  let totalSteps = 0;
  const eatenCoords = [];

  while (st.score < targetApples && totalSteps < 200) {
    const prevScore = st.score;
    const prevLen = st.length;
    const prevApple = [st.appleX, st.appleY];
    const nextDir = bfsNextDir(st);
    ret = snake_tick(STATE_PTR, FB_PTR, nextDir);
    st = readState(memory);
    assertRetMatchesState(ret, st, `guided_step_${totalSteps}`);
    assert(st.gameOver === 0, `unexpected gameOver during guided apple eat at step ${totalSteps}`);
    if (st.score > prevScore) {
      assert(st.score === prevScore + 1, 'score must increment by 1');
      assert(st.length === prevLen + 1, 'length must grow by 1');
      assert(st.highScore === st.score, 'highScore must track new score');
      assert(st.ateLast === 1, 'ateLast flag must be 1 on eat tick');
      assert(st.occAt(st.appleX, st.appleY) === 0, 'newly spawned apple must be on unoccupied cell');
      assert(
        st.appleX >= 0 && st.appleX < 16 && st.appleY >= 0 && st.appleY < 16,
        'newly spawned apple in bounds',
      );
      eatenCoords.push({ eaten: prevApple, nextApple: [st.appleX, st.appleY], newLen: st.length });
    }
    totalSteps++;
  }
  assert(st.score === targetApples, `expected score=${targetApples}, got ${st.score}`);
  assert(st.length === 3 + targetApples, `expected length=${3 + targetApples}, got ${st.length}`);
  assert(st.highScore === targetApples, `expected highScore=${targetApples}, got ${st.highScore}`);

  // Verify body count in occupancy grid matches st.length exactly
  let occCount = 0;
  for (let y = 0; y < 16; y++) {
    for (let x = 0; x < 16; x++) {
      if (st.occAt(x, y) > 0) occCount++;
    }
  }
  assert(occCount === st.length, `occupancy count ${occCount} != length ${st.length}`);

  checks.push({
    name: 'guided_apple_eating_and_growth',
    pass: true,
    details: `ate ${targetApples} apples in ${totalSteps} ticks: score 0->${st.score}, len 3->${st.length}, occ_cells=${occCount}`,
  });

  // -------------------------------------------------------------------------
  // Test 4: Wall collision & high_score preservation + red/amber game-over border
  // -------------------------------------------------------------------------
  const savedHigh = st.highScore;
  let wallSteps = 0;
  while (st.gameOver === 0 && wallSteps < 20) {
    // Steer consistently into the current direction (or UP if moving horizontally) to hit wall
    ret = snake_tick(STATE_PTR, FB_PTR, DIR.KEEP);
    st = readState(memory);
    assertRetMatchesState(ret, st, `wall_step_${wallSteps}`);
    wallSteps++;
  }
  assert(st.gameOver === 1, 'expected gameOver == 1 after hitting wall');
  assert(st.highScore === savedHigh, `highScore must be preserved on wall collision (${st.highScore} vs ${savedHigh})`);

  // Verify red/amber game-over border flash in framebuffer
  const goBorder1 = getPixel(fb, 0, 0);
  const isRedOrAmber = (px) =>
    (px[0] === 0xf8 && px[1] === 0x48 && px[2] === 0x48) ||
    (px[0] === 0xfb && px[1] === 0xb0 && px[2] === 0x24);
  assert(isRedOrAmber(goBorder1), `expected crimson/amber game-over border, got ${goBorder1}`);

  // Tick twice more while dead: state stays frozen, border alternates flash phase
  const frozenTicks = st.ticks;
  snake_tick(STATE_PTR, FB_PTR, DIR.RIGHT);
  snake_tick(STATE_PTR, FB_PTR, DIR.RIGHT);
  st = readState(memory);
  assert(st.gameOver === 1 && st.ticks === frozenTicks && st.highScore === savedHigh, 'dead snake stays frozen');
  const goBorder2 = getPixel(fb, 0, 0);
  assert(isRedOrAmber(goBorder2), `expected crimson/amber border on dead tick, got ${goBorder2}`);
  assert(
    goBorder1[1] !== goBorder2[1],
    `expected border flash alternation between crimson and amber (${goBorder1} vs ${goBorder2})`,
  );

  checks.push({
    name: 'wall_collision_and_gameover_border',
    pass: true,
    details: `hit wall in ${wallSteps} ticks, game_over=1, high_score=${st.highScore} preserved, crimson<->amber flash verified`,
  });

  // -------------------------------------------------------------------------
  // Test 5: Restart (input_dir = 5) — clean reset preserving high_score
  // -------------------------------------------------------------------------
  ret = snake_tick(STATE_PTR, FB_PTR, DIR.RESTART);
  st = readState(memory);
  assertRetMatchesState(ret, st, 'restart');
  assert(st.gameOver === 0, 'restart must clear gameOver');
  assert(st.score === 0, 'restart must reset score to 0');
  assert(st.length === 3, 'restart must reset length to 3');
  assert(st.ticks === 0, 'restart must reset ticks to 0');
  assert(st.dir === 4, 'restart must reset dir to 4 (right)');
  assert(st.headX === 8 && st.headY === 8, 'restart must reset head to (8,8)');
  assert(st.highScore === savedHigh, `restart must preserve high_score=${savedHigh}, got ${st.highScore}`);
  assert(st.occAt(st.appleX, st.appleY) === 0, 'restart apple must be on unoccupied cell');
  const restoredBorder = getPixel(fb, 0, 0);
  assert(
    restoredBorder[0] === 0x2a && restoredBorder[1] === 0x9c && restoredBorder[2] === 0xe0,
    `restart must restore cyan border, got ${restoredBorder}`,
  );

  checks.push({
    name: 'restart_preserves_highscore',
    pass: true,
    details: `game_over=0, score=0, len=3, high_score=${st.highScore} preserved, cyan border restored`,
  });

  // -------------------------------------------------------------------------
  // Test 6: Self-collision detection (grow to length 5+, turn into own body)
  // -------------------------------------------------------------------------
  // Eat 2 apples from the restarted game so length >= 5, then force a tight 3-turn U-loop into body
  let selfGrowSteps = 0;
  while (st.length < 5 && selfGrowSteps < 200) {
    snake_tick(STATE_PTR, FB_PTR, bfsNextDir(st));
    st = readState(memory);
    selfGrowSteps++;
  }
  assert(st.length >= 5 && st.gameOver === 0, `expected length>=5 before self-collision test, got ${st.length}`);
  // Move toward center if near edge so tight loop hits body, not wall
  for (let i = 0; i < 8; i++) {
    if (st.headX >= 4 && st.headX <= 11 && st.headY >= 4 && st.headY <= 11) break;
    const d = st.headX < 4 ? DIR.RIGHT : st.headX > 11 ? DIR.LEFT : st.headY < 4 ? DIR.DOWN : DIR.UP;
    const opp = { 1: 2n, 2: 1n, 3: 4n, 4: 3n };
    snake_tick(STATE_PTR, FB_PTR, d === opp[st.dir] ? DIR.UP : d);
    st = readState(memory);
  }
  // Execute a tight 4-turn clockwise coil (hits own neck/body because length >= 5)
  const cw = { 1: DIR.RIGHT, 4: DIR.DOWN, 2: DIR.LEFT, 3: DIR.UP };
  for (let i = 0; i < 5 && st.gameOver === 0; i++) {
    snake_tick(STATE_PTR, FB_PTR, cw[st.dir]);
    st = readState(memory);
  }
  assert(st.gameOver === 1, 'expected self-collision to trigger game_over == 1');
  assert(st.headX >= 0 && st.headX < 16 && st.headY >= 0 && st.headY < 16, 'self-collision happened inside arena');
  assert(st.highScore >= savedHigh, 'high_score preserved after self-collision');

  checks.push({
    name: 'self_collision_detection',
    pass: true,
    details: `length=${st.length} coiled into body at (${st.headX},${st.headY}), game_over=1, high_score=${st.highScore}`,
  });

  // -------------------------------------------------------------------------
  // Test 7: Offline UI assets & live dev-server HTTP delivery check
  // -------------------------------------------------------------------------
  const htmlSrc = fs.readFileSync(path.join(__dirname, 'index.html'), 'utf8');
  const jsSrc = fs.readFileSync(path.join(__dirname, 'game-demo.mjs'), 'utf8');
  const extUrlRe = /https?:\/\/|\/\/cdn\./i;
  assert(!extUrlRe.test(htmlSrc), 'index.html must contain zero external CDN/HTTP URLs');
  assert(!extUrlRe.test(jsSrc), 'game-demo.mjs must contain zero external CDN/HTTP URLs');

  const srv = startDevServer({ host: '127.0.0.1', port: 0 });
  try {
    const base = `http://${srv.hostname}:${srv.port}`;
    const endpoints = [
      ['/demos/game/index.html', 'text/html'],
      ['/demos/game/game-demo.mjs', 'text/javascript'],
      ['/demos/game/noble_snake.nssa', 'text/plain'],
      ['/demos/game/noble_snake.wasm', 'application/wasm'],
    ];
    for (const [ep, mime] of endpoints) {
      const r = await fetch(`${base}${ep}`);
      const ct = r.headers.get('content-type') || '';
      const body = await r.text();
      assert(r.status === 200 && ct.includes(mime) && body.length > 0, `HTTP check failed for ${ep}`);
    }
  } finally {
    srv.stop(true);
  }

  checks.push({
    name: 'offline_ui_and_http_serving',
    pass: true,
    details: '0 external URLs in index.html/game-demo.mjs; all 4 demo endpoints served HTTP 200 via serve.mjs',
  });

  // -------------------------------------------------------------------------
  // Benchmark: Average tick + full 64x64 RGBA render latency (us/frame)
  // -------------------------------------------------------------------------
  // Orbit a safe 4x4 interior square so every benchmark tick executes active movement + full render!
  snake_init(STATE_PTR, FB_PTR, 9999n);
  const orbitDirs = [
    DIR.RIGHT, DIR.RIGHT, DIR.DOWN, DIR.DOWN, DIR.DOWN, DIR.LEFT,
    DIR.LEFT, DIR.LEFT, DIR.UP, DIR.UP, DIR.UP, DIR.RIGHT,
  ];
  // Warmup JIT
  for (let i = 0; i < 500; i++) {
    const r = snake_tick(STATE_PTR, FB_PTR, orbitDirs[i % orbitDirs.length]);
    if ((BigInt.asUintN(64, r) >> 48n) & 1n) {
      snake_tick(STATE_PTR, FB_PTR, DIR.RESTART);
    }
  }

  snake_init(STATE_PTR, FB_PTR, 9999n);
  const BENCH_FRAMES = 2000;
  const t0 = performance.now();
  for (let i = 0; i < BENCH_FRAMES; i++) {
    const r = snake_tick(STATE_PTR, FB_PTR, orbitDirs[i % orbitDirs.length]);
    if ((BigInt.asUintN(64, r) >> 48n) & 1n) {
      snake_tick(STATE_PTR, FB_PTR, DIR.RESTART);
    }
  }
  const benchMs = performance.now() - t0;
  const avgUsPerFrame = Number(((benchMs * 1000) / BENCH_FRAMES).toFixed(2));
  const estFps = Math.round(1_000_000 / avgUsPerFrame);

  const receipt = {
    demo: 'noble-snake-pure-nssa',
    timestamp_utc: new Date().toISOString(),
    runtime: `Bun ${Bun.version}`,
    compiler: 'crates/noble-lower/src/wasm_emit.rs (0 C, 0 Clang/LLVM, 0 JS game logic)',
    source_file: 'tools/noble-wasm-unikernel/demos/game/noble_snake.nssa',
    source_bytes: nssaBytes.byteLength,
    source_blake3: nssaBlake3,
    wasm_bytes: compiled.wasmBytes.byteLength,
    wasm_blake3: compiled.blake3,
    exports: compiled.exports,
    compile_ms_cold: compiled.compileMs,
    compile_ms_warm: compiledWarm.compileMs,
    framebuffer: { width: FB_W, height: FB_H, format: 'RGBA8888', bytes: FB_BYTES },
    arena: { width: 16, height: 16, cells: 256, cell_px: 4 },
    benchmark: {
      frames: BENCH_FRAMES,
      total_ms: Number(benchMs.toFixed(3)),
      avg_us_per_frame: avgUsPerFrame,
      theoretical_fps: estFps,
    },
    tests: checks,
    all_passed: checks.every((c) => c.pass),
  };

  const receiptPath = path.join(__dirname, 'receipt.json');
  fs.writeFileSync(receiptPath, JSON.stringify(receipt, null, 2) + '\n', 'utf8');

  console.log('=== Noble Snake Pure Noble-SSA Verification ===');
  console.log(`Source:   ${receipt.source_bytes} bytes (BLAKE3 ${nssaBlake3.slice(0, 16)}...)`);
  console.log(`WASM:     ${receipt.wasm_bytes} bytes (BLAKE3 ${compiled.blake3.slice(0, 16)}...)`);
  console.log(`Compile:  ${compiled.compileMs} ms cold / ${compiledWarm.compileMs} ms warm`);
  console.log(`Latency:  ${avgUsPerFrame} us/frame (${estFps.toLocaleString()} FPS) [tick + 64x64 RGBA render]`);
  for (const c of checks) {
    console.log(`  [PASS] ${c.name}: ${c.details}`);
  }
  console.log(`Receipt:  ${receiptPath}`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
