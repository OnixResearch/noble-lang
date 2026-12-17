/**
 * Noble Snake — Thin Input & <canvas> Blitter Host for Pure Noble SSA WASM
 *
 * ZERO game logic lives in this file!
 * Every rule (state init, steering, 180-degree reversal guard, movement,
 * ring-buffer tail, LCG apple spawning, wall & self collision, scoring, AND
 * 64x64 RGBA pixel rendering) executes inside `noble_snake.nssa`, compiled
 * live in the browser to WebAssembly 1.0 by `../../nssa-to-wasm.mjs`.
 */

import { blake3Bytes, bytesToHex } from '../../blake3.mjs';
import { loadPrecompiledWasm } from '../../studio.mjs';

const STATE_PTR = 0;
const FB_PTR = 8192;
const FB_W = 64;
const FB_H = 64;
const FB_BYTES = FB_W * FB_H * 4;

const DIR_CODE = {
  KEEP: 0n,
  UP: 1n,
  DOWN: 2n,
  LEFT: 3n,
  RIGHT: 4n,
  RESTART: 5n,
};

const DIR_LABEL = {
  1: 'UP',
  2: 'DOWN',
  3: 'LEFT',
  4: 'RIGHT',
};

const KEY_TO_DIR = {
  ArrowUp: DIR_CODE.UP,
  KeyW: DIR_CODE.UP,
  ArrowDown: DIR_CODE.DOWN,
  KeyS: DIR_CODE.DOWN,
  ArrowLeft: DIR_CODE.LEFT,
  KeyA: DIR_CODE.LEFT,
  ArrowRight: DIR_CODE.RIGHT,
  KeyD: DIR_CODE.RIGHT,
};

function $(id) {
  return document.getElementById(id);
}

async function bootNobleSnake() {
  const statusPill = $('status-pill');
  const canvas = $('arcade-canvas');
  const ctx = canvas.getContext('2d');
  const overlayEl = $('canvas-overlay');
  const overlayTitle = $('overlay-title');
  const overlaySub = $('overlay-sub');

  const scoreEl = $('hud-score');
  const highEl = $('hud-high');
  const lenEl = $('hud-len');
  const ticksEl = $('hud-ticks');
  const dirEl = $('hud-dir');
  const latencyEl = $('hud-latency');
  const wasmSizeEl = $('hud-wasm-size');
  const compileMsEl = $('hud-compile-ms');
  const nssaHashEl = $('hud-nssa-hash');
  const wasmHashEl = $('hud-wasm-hash');
  const speedSelect = $('speed-select');
  const pauseBtn = $('btn-pause');
  const restartBtn = $('btn-restart');

  const codeViewer = $('code-viewer');
  const codeMeta = $('code-meta');
  const tabNssa = $('tab-nssa');
  const tabWat = $('tab-wat');
  const copyBtn = $('btn-copy-code');

  // 1. Fetch pure Noble SSA source & compute canonical BLAKE3 digest
  const resp = await fetch('./noble_snake.nssa', { cache: 'no-store' });
  if (!resp.ok) {
    throw new Error(`Failed to fetch noble_snake.nssa (HTTP ${resp.status})`);
  }
  const nssaSrc = await resp.text();
  const nssaBytes = new TextEncoder().encode(nssaSrc);
  const nssaBlake3 = bytesToHex(blake3Bytes(nssaBytes));

  // 2. Compile Noble SSA -> WebAssembly 1.0 live in-browser (0 C, 0 Clang!)
  const compiled = await loadPrecompiledWasm('demos/game/noble_snake.wasm');
  const memory = new WebAssembly.Memory({ initial: 1 });
  const { instance } = await WebAssembly.instantiate(compiled.wasmBytes, {
    env: { memory },
  });
  const { snake_init, snake_tick } = instance.exports;

  // Direct zero-copy views into shared WASM linear memory
  const stateView = new BigInt64Array(memory.buffer, STATE_PTR, 16);
  const wasmFbView = new Uint8ClampedArray(memory.buffer, FB_PTR, FB_BYTES);

  // Populate compiler telemetry & inspector drawer
  wasmSizeEl.textContent = `${compiled.wasmBytes.byteLength.toLocaleString()} B`;
  compileMsEl.textContent = `${compiled.compileMs.toFixed(2)} ms`;
  nssaHashEl.textContent = `${nssaBlake3.slice(0, 16)}…`;
  nssaHashEl.title = `BLAKE3(noble_snake.nssa) = ${nssaBlake3}`;
  wasmHashEl.textContent = `${compiled.blake3.slice(0, 16)}…`;
  wasmHashEl.title = `BLAKE3(noble_snake.wasm) = ${compiled.blake3}`;

  let activeCodeTab = 'nssa';
  function renderInspector() {
    const isNssa = activeCodeTab === 'nssa';
    tabNssa.classList.toggle('active', isNssa);
    tabWat.classList.toggle('active', !isNssa);
    const text = isNssa ? nssaSrc : compiled.wat;
    codeViewer.textContent = text;
    const lines = text.split('\n').length;
    codeMeta.textContent = isNssa
      ? `noble_snake.nssa · ${lines} lines · ${nssaBytes.byteLength.toLocaleString()} bytes · BLAKE3 ${nssaBlake3}`
      : `Compiled WebAssembly Text (WAT) · ${lines} lines · ${compiled.wasmBytes.byteLength.toLocaleString()} bytes .wasm · BLAKE3 ${compiled.blake3}`;
  }
  tabNssa.addEventListener('click', () => {
    activeCodeTab = 'nssa';
    renderInspector();
  });
  tabWat.addEventListener('click', () => {
    activeCodeTab = 'wat';
    renderInspector();
  });
  copyBtn.addEventListener('click', async () => {
    const text = activeCodeTab === 'nssa' ? nssaSrc : compiled.wat;
    try {
      await navigator.clipboard.writeText(text);
      copyBtn.textContent = 'Copied';
      setTimeout(() => { copyBtn.textContent = 'Copy'; }, 1000);
    } catch {
      copyBtn.textContent = 'Select & Copy';
      setTimeout(() => { copyBtn.textContent = 'Copy'; }, 1200);
    }
  });
  renderInspector();

  // Thin input buffer (only holds raw key codes; Noble SSA validates all turns!)
  const inputQueue = [];
  let paused = false;
  let tickMs = Number(speedSelect.value) || 115;
  let smoothedUs = null;

  function blitFramebuffer() {
    ctx.putImageData(new ImageData(wasmFbView, FB_W, FB_H), 0, 0);
  }

  function updateHud(tickUs) {
    const score = Number(stateView[0]);
    const high = Number(stateView[1]);
    const length = Number(stateView[2]);
    const gameOver = Number(stateView[3]);
    const ticks = Number(stateView[4]);
    const dir = Number(stateView[5]);

    scoreEl.textContent = String(score);
    highEl.textContent = String(high);
    lenEl.textContent = `${length} / 256`;
    ticksEl.textContent = String(ticks);
    dirEl.textContent = DIR_LABEL[dir] || '—';

    if (tickUs !== null) {
      smoothedUs = smoothedUs === null ? tickUs : smoothedUs * 0.8 + tickUs * 0.2;
      latencyEl.textContent = `${smoothedUs.toFixed(1)} µs`;
    }

    if (gameOver !== 0) {
      statusPill.textContent = 'GAME OVER';
      statusPill.className = 'pill state-gameover';
      overlayEl.hidden = false;
      overlayTitle.textContent = length >= 256 ? 'ARENA CLEARED' : 'GAME OVER';
      overlaySub.textContent = `Score ${score} · Best ${high} · Press R or click Restart`;
    } else if (paused) {
      statusPill.textContent = 'PAUSED';
      statusPill.className = 'pill state-paused';
      overlayEl.hidden = false;
      overlayTitle.textContent = 'PAUSED';
      overlaySub.textContent = 'Press Space to resume';
    } else {
      statusPill.textContent = 'LIVE · PURE NSSA';
      statusPill.className = 'pill state-live';
      overlayEl.hidden = true;
    }

    pauseBtn.textContent = paused ? 'Resume (Space)' : 'Pause (Space)';
  }

  function stepWasm(inputDir) {
    const t0 = performance.now();
    snake_tick(STATE_PTR, FB_PTR, inputDir);
    const dtUs = (performance.now() - t0) * 1000;
    blitFramebuffer();
    updateHud(dtUs);
  }

  function queueDir(dirCode) {
    if (inputQueue.length < 2 && inputQueue[inputQueue.length - 1] !== dirCode) {
      inputQueue.push(dirCode);
    }
  }

  function triggerRestart() {
    inputQueue.length = 0;
    paused = false;
    stepWasm(DIR_CODE.RESTART);
  }

  function togglePause() {
    if (Number(stateView[3]) !== 0) return;
    paused = !paused;
    updateHud(null);
  }

  // Keyboard controls: Arrows / WASD, Space (pause/resume), R (restart)
  window.addEventListener('keydown', (e) => {
    if (e.code === 'Space') {
      e.preventDefault();
      togglePause();
      return;
    }
    if (e.code === 'KeyR') {
      e.preventDefault();
      triggerRestart();
      return;
    }
    const dir = KEY_TO_DIR[e.code];
    if (dir !== undefined) {
      e.preventDefault();
      if (paused) {
        paused = false;
        updateHud(null);
      }
      queueDir(dir);
    }
  });

  // On-screen tactile D-pad & action buttons (mouse & touch)
  for (const btn of document.querySelectorAll('[data-dir]')) {
    const code = BigInt(btn.getAttribute('data-dir'));
    const fire = (e) => {
      e.preventDefault();
      if (paused) {
        paused = false;
        updateHud(null);
      }
      queueDir(code);
    };
    btn.addEventListener('pointerdown', fire);
  }

  pauseBtn.addEventListener('click', togglePause);
  restartBtn.addEventListener('click', triggerRestart);
  overlayEl.addEventListener('click', () => {
    if (Number(stateView[3]) !== 0) triggerRestart();
    else if (paused) togglePause();
  });

  // Auto-boot immediately: seed from wall-clock ms, call pure Noble SSA `snake_init`
  const bootSeed = BigInt(Date.now()) ^ 0x4e6f626c65535341n;
  const initT0 = performance.now();
  snake_init(STATE_PTR, FB_PTR, bootSeed);
  const initUs = (performance.now() - initT0) * 1000;
  blitFramebuffer();
  updateHud(initUs);

  // Smooth arcade loop driving `snake_tick` at selected speed
  let timer = null;
  function startLoop() {
    if (timer !== null) clearInterval(timer);
    timer = setInterval(() => {
      if (paused) return;
      const nextInput = inputQueue.length > 0 ? inputQueue.shift() : DIR_CODE.KEEP;
      stepWasm(nextInput);
    }, tickMs);
  }

  speedSelect.addEventListener('change', () => {
    tickMs = Number(speedSelect.value) || 115;
    startLoop();
    speedSelect.blur();
  });

  startLoop();
}

bootNobleSnake().catch((err) => {
  const pill = $('status-pill');
  if (pill) {
    pill.textContent = 'BOOT ERROR';
    pill.className = 'pill state-gameover';
  }
  const sub = $('overlay-sub');
  const title = $('overlay-title');
  const ov = $('canvas-overlay');
  if (ov && title && sub) {
    ov.hidden = false;
    title.textContent = 'COMPILE / BOOT ERROR';
    sub.textContent = String(err?.message || err);
  }
  console.error(err);
});
