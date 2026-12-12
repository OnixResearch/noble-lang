#!/usr/bin/env node
// Zero-dependency generator: read report.json, emit one
// self-contained 5:6 animated HTML chart (local JS/CSS, no network requests).
//
// Usage:
//   node verification/levenshtein/balls.mjs REPORT.json > chart.html
//
// Views:
//   chart.html                          local 64-word batch (default)
//   chart.html?workload=all             cycle all 10 local workloads
//   chart.html?workload=6x7             one local workload
//   chart.html?workload=reference       transcribed @t64_bv reference only
//   chart.html?t=4.25                   frozen frame (also window.renderFrame(t))
//
// Scope: presentation of medians from verification/levenshtein/bench.c. This is
// not a proof, certification, or a substitute for the frozen spec dossier.
// Report data is untrusted input: validate it here, then render runtime text
// through textContent only. No writes except stdout.

import { readFileSync } from 'node:fs';

const fail = message => {
  console.error(`balls.mjs: ${message}`);
  process.exit(1);
};

const requireThat = (condition, message) => {
  if (!condition) fail(message);
};

const isPlainObject = value =>
  value !== null && typeof value === 'object' && !Array.isArray(value);

const hasExactKeys = (object, keys) => {
  const actual = Object.keys(object).sort();
  const expected = [...keys].sort();
  return actual.length === expected.length && actual.every((key, index) => key === expected[index]);
};

const text = (value, maximum, field) => {
  requireThat(typeof value === 'string', `${field} must be a string`);
  const cleaned = value.replace(/[\u0000-\u001f\u007f-\u009f]/g, ' ').trim();
  requireThat(cleaned.length > 0 && cleaned.length <= maximum,
    `${field} must be 1..${maximum} printable characters`);
  return cleaned;
};

const digest = (value, field) => {
  requireThat(typeof value === 'string' && /^[0-9a-f]{64}$/.test(value),
    `${field} must be a 64-character lowercase hexadecimal digest`);
  return value;
};

const positiveNumber = (value, field) => {
  requireThat(typeof value === 'number' && Number.isFinite(value) && value > 0 && value <= 1e12,
    `${field} must be a finite positive number`);
  return value;
};

const reportPath = process.argv[2];
if (!reportPath) fail('usage: node verification/levenshtein/balls.mjs REPORT.json > chart.html');

let report;
try {
  report = JSON.parse(readFileSync(reportPath, 'utf8'));
} catch (error) {
  fail(`cannot read or parse ${reportPath}: ${error.message}`);
}
requireThat(isPlainObject(report), 'report must be a JSON object');
requireThat(report.schema === 'noble-levenshtein-measurement/v1',
  `unsupported schema ${JSON.stringify(report.schema)}; expected noble-levenshtein-measurement/v1`);
requireThat(isPlainObject(report.results), 'report.results must be an object');

// The bench plan is fixed. Keeping the workload set exact makes a stale or
// partially written report fail closed instead of producing a misleading chart.
const WORKLOADS = [
  { key: '6x7', title: '6 × 7', batch: false },
  { key: '16x20', title: '16 × 20', batch: false },
  { key: '32x32', title: '32 × 32', batch: false },
  { key: '63x64', title: '63 × 64', batch: false },
  { key: '64x64', title: '64 × 64', batch: false },
  { key: '65x80', title: '65 × 80', batch: false },
  { key: '128x128', title: '128 × 128', batch: false },
  { key: '256x256', title: '256 × 256', batch: false },
  { key: '16x32768', title: '16 × 32,768', batch: false },
  { key: '64_words', title: '64 words', batch: true }
];

const resultKeys = Object.keys(report.results);
requireThat(resultKeys.length === WORKLOADS.length &&
  WORKLOADS.every(workload => Object.prototype.hasOwnProperty.call(report.results, workload.key)),
  `report.results must contain exactly the 10 planned workloads (${WORKLOADS.map(w => w.key).join(', ')})`);

const ARM_ORDER = ['scalar_ra', 'scalar_so', 'myers_ra', 'myers_so', 'paste_scalar', 'paste_simd'];
const ARM_INFO = {
  scalar_ra: { label: 'Scalar · regalloc', mono: 'SR', color: '#4c6ef5', darkText: false },
  scalar_so: { label: 'Scalar · superopt', mono: 'SS', color: '#12b886', darkText: true },
  myers_ra: { label: 'Myers · regalloc', mono: 'MR', color: '#f08c00', darkText: true },
  myers_so: { label: 'Myers · superopt', mono: 'MS', color: '#e64980', darkText: false },
  paste_scalar: { label: 'C · scalar', mono: 'C', color: '#7950f2', darkText: false },
  paste_simd: { label: 'C · AVX-512', mono: 'V', color: '#2f9e44', darkText: false }
};
const REQUIRED_ARMS = ['scalar_ra', 'scalar_so', 'myers_ra', 'myers_so', 'paste_scalar'];

const firstMedians = report.results[WORKLOADS[0].key]?.median_ns_per_pair;
requireThat(isPlainObject(firstMedians), 'first workload is missing median_ns_per_pair');
const armKeys = Object.keys(firstMedians);
requireThat(REQUIRED_ARMS.every(key => armKeys.includes(key)),
  'report must contain the four Noble arms and paste_scalar');
requireThat(armKeys.every(key => Object.prototype.hasOwnProperty.call(ARM_INFO, key)),
  `unknown arm in report: ${armKeys.filter(key => !ARM_INFO[key]).join(', ')}`);
const hasSimd = armKeys.includes('paste_simd');
const arms = ARM_ORDER.filter(key => armKeys.includes(key)).map(key => ({key, ...ARM_INFO[key]}));

const formatCount = value => String(value).replace(/\B(?=(\d{3})+(?!\d))/g, ',');

const workloads = WORKLOADS.map(({key, title, batch}) => {
  const r = report.results[key];
  requireThat(isPlainObject(r), key + ': expected workload');
  const [m, n] = key.split('x').map(Number);
  requireThat(r.pairs === (batch ? 2016 : 1) && r.reps === (batch ? 1 : 1 + Math.floor(250000 / (m*n))),
    key + ': wrong number of pairs or repetitions');
  for (const field of ['median_ns_per_pair', 'paired_speedup_of_myers_so']) {
    const record = r[field];
    requireThat(isPlainObject(record) && hasExactKeys(record, armKeys), key + ': incomplete ' + field);
    for (const arm of arms) positiveNumber(record[arm.key], key + '.' + field + '.' + arm.key);
  }
  const fallback = key === '16x32768' && hasSimd;
  const rows = arms.map(arm => ({...arm, ns: r.median_ns_per_pair[arm.key],
    label: fallback && arm.key === 'paste_simd' ? 'C · fallback' : arm.label}));
  rows.sort((a, b) => a.ns - b.ns);
  const meta = batch ? '2,016 pairs · allocation included' :
    formatCount(r.reps) + (r.reps === 1 ? ' call' : ' calls') + ' per sample';
  return {key, title, meta, fallback, rows};
});

requireThat(report.samples_per_arm === 31 && report.guarded_per_arm === 6000,
  'sample and guard counts must match plan.h');
requireThat(Number.isSafeInteger(report.pinned_logical_cpu) && report.pinned_logical_cpu >= 0,
  'invalid pinned CPU');
const cpu = text(report.cpu, 200, 'cpu');
const samples = digest(report.samples_blake3, 'samples_blake3');

// Labels from https://x.com/t64_bv/status/2131716689989702130, not local measurements.
const REFERENCE = [
  { name: 'Mk SIMD', time: '58.4ms', color: '#00a79d', mono: 'K', darkText: false },
  { name: 'Mk scalar', time: '271.7ms', color: '#3b3bd6', mono: 'K', darkText: false },
  { name: 'Blood', time: '304.9ms', color: '#c8102e', mono: 'Bl', darkText: false },
  { name: 'Zig', time: '379.5ms', color: '#f2a900', mono: 'Z', darkText: true },
  { name: 'C', time: '391.5ms', color: '#5b9bd5', mono: 'C', darkText: true },
  { name: 'Rust', time: '399.3ms', color: '#3a1f1f', mono: 'R', darkText: false },
  { name: 'ObjC', time: '485.3ms', color: '#f2673a', mono: 'O', darkText: true },
  { name: 'Swift', time: '494.7ms', color: '#e87524', mono: 'S', darkText: true },
  { name: 'Go', time: '783.7ms', color: '#4dd0e1', mono: 'Go', darkText: true },
  { name: 'Deno', time: '821.7ms', color: '#000000', mono: 'D', darkText: false },
  { name: 'Node', time: '873.1ms', color: '#00a651', mono: 'N', darkText: false },
  { name: 'Bun Compiled', time: '1.07s', color: '#f7d9c4', mono: 'B', darkText: true },
  { name: 'Bun', time: '1.07s', color: '#e7a6c4', mono: 'B', darkText: true },
  { name: 'PHP JIT', time: '4.98s', color: '#8f8fd0', mono: 'PJ', darkText: true },
  { name: 'PHP', time: '12.39s', color: '#6a5acd', mono: 'P', darkText: false },
  { name: 'Python', time: '24.50s', color: '#f5d547', mono: 'Py', darkText: true },
  { name: 'Ruby', time: '35.90s', color: '#d32f2f', mono: 'Rb', darkText: false }
];

const reference = REFERENCE.map(row => {
  const ms = parseFloat(row.time) * (row.time.endsWith('ms') ? 1 : 1000);
  return {...row, label: row.name, ms};
});
const payload = JSON.stringify({workloads, reference, cpu, pin: report.pinned_logical_cpu, samples, hasSimd})
  .replace(/</g, '\\u003c');

process.stdout.write(String.raw`<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; base-uri 'none'; form-action 'none'">
<title>Byte Levenshtein</title>
<style>
* { box-sizing:border-box }
body { margin:0; background:#fafafa; color:#19191d; font:16px 'Liberation Mono',monospace; overflow:hidden }
main { position:absolute; left:50%; top:50%; width:720px; height:864px; transform-origin:center }
nav { display:flex; justify-content:space-between; padding:14px 28px 0; height:54px }
select,button { align-self:start; cursor:pointer; font:14px monospace; background:white; border:1px solid #bbb; padding:6px 10px; border-radius:7px }
button { min-width:84px }
h1 { text-align:center; font:700 29px 'Courier New',monospace; margin:4px 0 10px }
#subtitle { text-align:center; font-size:14px; color:#55555c; height:34px }
#rows { margin:auto; width:664px; height:562px; background:#ededee; padding:10px; display:grid; grid-auto-rows:1fr; list-style:none }
li { display:grid; align-items:center; grid-template-columns:46px 277px 1fr; gap:10px; min-height:0 }
.icon,.label { display:flex; align-items:center; height:46px; border-radius:3px; color:white; box-shadow:0 2px 6px #0002 }
.icon { justify-content:center; background:var(--color); font:bold 16px monospace; border-radius:7px }
.label { justify-content:space-between; background:#3e3e41; padding:0 10px; font-size:13px }
.label b { color:#fff; font-variant-numeric:tabular-nums }
li:first-child .label b { color:#ffdf73 }
.ball { width:58px; height:58px; background:var(--color); border-radius:50%; box-shadow:0 3px 7px #0003; will-change:transform }
footer { padding:17px 29px; font:15px/1.44 system-ui,sans-serif; color:#46464f }
#legend { font-weight:650; color:#202026 }
#details { margin:7px 0; white-space:pre-line }
#provenance { font:12px monospace; color:#616169 }
.reference #rows { height:696px; padding:9px }
.reference li { grid-template-columns:32px 189px 1fr; gap:10px }
.reference .icon,.reference .label { height:32px; font-size:13px }
.reference .ball { width:52px; height:52px; margin:-6px 0; }
.reference footer { padding:9px 0; font-size:13px; text-align:center }
.reference li:first-child .label b { color:white }
.reference #details,.reference #provenance { display:none }
</style>
<main>
  <nav><select id="workload" aria-label="Workload"></select><button id="play">Pause</button></nav>
  <h1></h1><div id="subtitle"></div>
  <ol id="rows" aria-label="Fastest first"></ol>
  <footer><div id="legend"></div><div id="details"></div><div id="provenance"></div></footer>
</main>
<script type="application/json" id="data">${payload}</script>
<script>
'use strict';
const data = JSON.parse(document.getElementById('data').textContent);
const $ = id => document.getElementById(id);
const stage = document.querySelector('main');
const selector = $('workload');
const play = $('play');
const params = new URLSearchParams(location.search);
const capture = params.has('t') && Number.isFinite(Number(params.get('t')));
const reduced = matchMedia('(prefers-reduced-motion: reduce)').matches;
if (capture) document.querySelector('nav').style.visibility = 'hidden';
selector.add(new Option('All local workloads', 'all'));
for (const w of data.workloads) selector.add(new Option(w.title, w.key));
selector.add(new Option('X reference · @t64_bv', 'reference'));
selector.value = params.get('workload') || '64_words';
if (!selector.value) selector.value = '64_words';
const duration = 16;
const fmt = n => n.toLocaleString('en-US', {minimumFractionDigits:1, maximumFractionDigits:1});
let tracks, current, elapsed, frame, start;

function show(scene) {
  const ref = scene === data.reference;
  current = scene;
  stage.classList.toggle('reference', ref);
  document.title = document.querySelector('h1').textContent = ref ? 'Levenshtein Distance' : 'Noble · Byte Levenshtein';
  $('subtitle').textContent = ref ? 'Reference timings by @t64_bv · not local measurements' : scene.title + ' · ' + scene.meta;
  $('legend').textContent = ref ? 'Source: x.com/t64_bv/status/2131716689989702130 · speed inversely proportional to time' :
    'Median ns per pair · lower is faster. Ball speed tracks pairs per second.';
  if (!ref) {
    const simd = !data.hasSimd ? 'No SIMD run.' : scene.fallback ? 'SIMD falls back to scalar.' : 'AVX-512 BW/VL.';
    $('details').textContent = '31 warm samples each. C rows translate the paste. ' + simd +
      '\n' + data.cpu + ' · logical CPU ' + data.pin + ' · 6,000 guarded cases each.';
    $('provenance').textContent = 'Local benchmark · samples BLAKE3 ' + data.samples.slice(0,16) + ' · not certification';
  }
  $('rows').replaceChildren();
  const entries = ref ? data.reference : scene.rows;
  tracks = entries.map(row => {
    const lane = document.createElement('li');
    lane.style.setProperty('--color', row.color);
    const icon = document.createElement('span');
    icon.className = 'icon';
    icon.setAttribute('aria-hidden','true');
    icon.textContent = row.mono;
    if (row.darkText) icon.style.color = '#151515';
    const label = document.createElement('span');
    label.className = 'label';
    const time = document.createElement('b');
    time.textContent = ref ? row.time : fmt(row.ns);
    label.append(row.label + ' ', time);
    const ball = document.createElement('div');
    ball.className = 'ball';
    lane.append(icon, label, ball);
    $('rows').append(lane);
    // The reference takes two listed durations per track crossing. Scale
    // local nanoseconds uniformly so the fastest ball crosses twice a second.
    return {ball, speed:ref ? 500 / row.ms : 2 * entries[0].ns / row.ns};
  });
  for (const track of tracks) {
    const ball = track.ball;
    track.travel = ball.parentElement.offsetWidth - (ball.offsetLeft - ball.parentElement.offsetLeft) - ball.offsetWidth;
  }
}

function render(t) {
  const all = selector.value === 'all';
  const span = duration / data.workloads.length;
  const i = Math.min(Math.floor(t / span), data.workloads.length - 1);
  const scene = all ? data.workloads[i] : selector.value === 'reference' ? data.reference :
    data.workloads.find(w => w.key === selector.value);
  if (current !== scene) show(scene);
  const time = Math.max(0, all ? t - i * span : t - 0.5);
  // Reflect at each end. No accumulation or frame-rate dependence.
  for (const {ball, speed, travel} of tracks) {
    const x = 1 - Math.abs(1 - (time * speed) % 2);
    ball.style.transform = 'translateX(' + (x * travel) + 'px)';
  }
}
function pause(t) {
  cancelAnimationFrame(frame);
  frame = null;
  elapsed = Math.max(0, Math.min(t, duration));
  render(elapsed);
  play.textContent = elapsed === duration ? 'Replay' : 'Play';
  return elapsed;
}
function tick(now) {
  elapsed = Math.max(0, (now - start) / 1000);
  if (elapsed >= duration) return pause(duration);
  render(elapsed);
  frame = requestAnimationFrame(tick);
}
function toggle() {
  if (frame != null) return pause(elapsed);
  if (elapsed === duration) elapsed = 0;
  start = performance.now() - elapsed * 1000;
  play.textContent = 'Pause';
  frame = requestAnimationFrame(tick);
}
function reset() {
  pause(capture ? Number(params.get('t')) : reduced ? 1 : 0);
  if (!capture && !reduced) toggle();
}
function fit() {
  stage.style.transform = 'translate(-50%, -50%) scale(' + Math.min(innerWidth/720, innerHeight/864) + ')';
}
selector.onchange = reset;
play.onclick = toggle;
document.onkeydown = e => {
  if (e.code === 'Space' && e.target === document.body && !capture) { e.preventDefault(); toggle(); }
};
window.renderFrame = t => Number.isFinite(t) ? pause(t) : false;
window.chartDuration = duration;
window.onresize = fit;
fit();
reset();
</script>
</html>`);
