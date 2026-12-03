import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const U = 0, F = 1, E = 2;
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
function readPuzzle(text) {
const lines = text.trim().split('\n');
const [w, h] = lines[0].split(' ').map(Number);
const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
return { w, h, rows: lines.slice(1, 1 + h).map(clue), cols: lines.slice(1 + h, 1 + h + w).map(clue) };
}
function countUnknown(g) { let n = 0; for (let i = 0; i < g.length; i++) if (g[i] === U) n++; return n; }
function cluesOfGrid(g, W, H) {
const rows = [], cols = [];
for (let y = 0; y < H; y++) { const r = []; let n = 0; for (let x = 0; x < W; x++) { if (g[y * W + x] === F) n++; else if (n) { r.push(n); n = 0; } } if (n) r.push(n); rows.push(r); }
for (let x = 0; x < W; x++) { const r = []; let n = 0; for (let y = 0; y < H; y++) { if (g[y * W + x] === F) n++; else if (n) { r.push(n); n = 0; } } if (n) r.push(n); cols.push(r); }
return { rows, cols };
}
function verify(p, g) {
const { rows, cols } = cluesOfGrid(g, p.w, p.h);
const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
for (let y = 0; y < p.h; y++) if (!same(rows[y], p.rows[y])) return false;
for (let x = 0; x < p.w; x++) if (!same(cols[x], p.cols[x])) return false;
return true;
}
class Solver {
constructor(p) {
this.p = p; this.W = p.w; this.H = p.h;
this.L = Math.max(p.w, p.h);
let K = 0; for (const c of [...p.rows, ...p.cols]) if (c.length > K) K = c.length;
this.K = K;
const L = this.L;
this.fwd = new Float64Array((K + 1) * (L + 1));
this.bwd = new Float64Array((K + 1) * (L + 2));
this.ePre = new Int32Array(L + 1); this.fPre = new Int32Array(L + 1);
this.mark = new Float64Array(L + 1);
this.fillArr = new Float64Array(L);
this.canE = new Uint8Array(L);
this.out = new Int8Array(L);
this.lb = new Int8Array(L);
}
lineStats(line, clue, L) {
const k = clue.length, CAP = 1e15;
const { fwd, bwd, ePre, fPre } = this;
const W1 = L + 1, W2 = L + 2;
ePre[0] = 0; fPre[0] = 0;
for (let i = 0; i < L; i++) { ePre[i + 1] = ePre[i] + (line[i] === E ? 1 : 0); fPre[i + 1] = fPre[i] + (line[i] === F ? 1 : 0); }
const noE = (a, b) => ePre[b] - ePre[a] === 0;
const noF = (a, b) => fPre[b] - fPre[a] === 0;
fwd.fill(0, 0, (k + 1) * W1);
for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
for (let j = 1; j <= k; j++) {
const len = clue[j - 1], base = j * W1, prev = (j - 1) * W1;
for (let i = 1; i <= L; i++) {
let v = line[i - 1] !== F ? fwd[base + i - 1] : 0;
const s = i - len;
if (s >= 0 && noE(s, i)) {
if (j === 1) v += fwd[s];
else if (s >= 1 && line[s - 1] !== F) v += fwd[prev + s - 1];
}
fwd[base + i] = v > CAP ? CAP : v;
}
}
const total = fwd[k * W1 + L];
if (!total) return 0;
bwd.fill(0, 0, (k + 1) * W2);
for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noF(i, L) ? 1 : 0;
for (let j = k - 1; j >= 0; j--) {
const len = clue[j], base = j * W2, next = (j + 1) * W2;
for (let i = L - 1; i >= 0; i--) {
let v = line[i] !== F ? bwd[base + i + 1] : 0;
const e = i + len;
if (e <= L && noE(i, e)) {
if (j === k - 1) v += bwd[k * W2 + e];
else if (e < L && line[e] !== F) v += bwd[next + e + 1];
}
bwd[base + i] = v > CAP ? CAP : v;
}
}
const { mark, canE, fillArr } = this;
const k2 = clue.length, W1b = L + 1, W2b = L + 2;
const noEb = (a, b) => ePre[b] - ePre[a] === 0;
for (let c = 0; c < L; c++) {
if (line[c] === F) { canE[c] = 0; fillArr[c] = total; continue; }
canE[c] = 0;
for (let j = 0; j <= k2; j++) if (fwd[j * W1b + c] && bwd[j * W2b + c + 1]) { canE[c] = 1; break; }
}
mark.fill(0, 0, L + 1);
for (let j = 0; j < k2; j++) {
const len = clue[j];
for (let s = 0; s + len <= L; s++) {
if (!noEb(s, s + len)) continue;
const left = j === 0 ? fwd[s] : s >= 1 && line[s - 1] !== F ? fwd[j * W1b + s - 1] : 0;
if (!left) continue;
const e = s + len;
const right = j === k2 - 1 ? bwd[k2 * W2b + e] : e < L && line[e] !== F ? bwd[(j + 1) * W2b + e + 1] : 0;
if (!right) continue;
const w = left * right;
mark[s] += w; mark[e] -= w;
}
}
let run = 0;
for (let c = 0; c < L; c++) { run += mark[c]; if (line[c] !== F) fillArr[c] = run; }
return total;
}
solveLine(line, clue, L) {
const total = this.lineStats(line, clue, L);
if (!total) return false;
const { canE, out } = this;
for (let c = 0; c < L; c++) {
if (line[c] === F) { out[c] = F; continue; }
const f = this.fillArr[c] > 0, e = canE[c] === 1;
if (!f && !e) return false;
out[c] = f && e ? U : f ? F : E;
}
return true;
}
propagate(g, dr, dc) {
const { p, W, H, lb, out } = this;
const rd = dr || new Uint8Array(H).fill(1);
const cd = dc || new Uint8Array(W).fill(1);
for (let more = true; more;) {
more = false;
for (let y = 0; y < H; y++) {
if (!rd[y]) continue; rd[y] = 0;
let unk = 0;
for (let x = 0; x < W; x++) { lb[x] = g[y * W + x]; if (lb[x] === U) unk++; }
if (!unk) continue;
if (!this.solveLine(lb, p.rows[y], W)) return 'contradiction';
for (let x = 0; x < W; x++) if (out[x] !== lb[x]) { g[y * W + x] = out[x]; cd[x] = 1; more = true; }
}
for (let x = 0; x < W; x++) {
if (!cd[x]) continue; cd[x] = 0;
let unk = 0;
for (let y = 0; y < H; y++) { lb[y] = g[y * W + x]; if (lb[y] === U) unk++; }
if (!unk) continue;
if (!this.solveLine(lb, p.cols[x], H)) return 'contradiction';
for (let y = 0; y < H; y++) if (out[y] !== lb[y]) { g[y * W + x] = out[y]; rd[y] = 1; more = true; }
}
}
for (let i = 0; i < g.length; i++) if (g[i] === U) return 'stuck';
return verify(p, g) ? 'solved' : 'contradiction';
}
}
class BP {
constructor(p) {
this.p = p; this.W = p.w; this.H = p.h;
this.L = Math.max(p.w, p.h);
let K = 0; for (const c of [...p.rows, ...p.cols]) if (c.length > K) K = c.length;
this.K = K;
const L = this.L;
this.fwd = new Float64Array((K + 1) * (L + 1));
this.bwd = new Float64Array((K + 1) * (L + 2));
this.ePre = new Int32Array(L + 1); this.fPre = new Int32Array(L + 1);
this.preF = new Float64Array(L + 1);
this.mark = new Float64Array(L + 1);
this.fill = new Float64Array(L); this.canE = new Float64Array(L);
this.lb = new Int8Array(L);
this.wF = new Float64Array(L); this.wE = new Float64Array(L);
this.rowMsg = new Float64Array(this.W * this.H).fill(0.5);
this.colMsg = new Float64Array(this.W * this.H).fill(0.5);
this.belief = new Float64Array(this.W * this.H);
this.nR = null; this.nC = null;
}
wStats(line, clue, wF, wE, L) {
const k = clue.length, W1 = L + 1, W2 = L + 2;
const { fwd, bwd, ePre, fPre, preF, mark, fill, canE } = this;
ePre[0] = 0; fPre[0] = 0;
for (let i = 0; i < L; i++) { ePre[i + 1] = ePre[i] + (line[i] === E ? 1 : 0); fPre[i + 1] = fPre[i] + (line[i] === F ? 1 : 0); }
const noE = (a, b) => ePre[b] - ePre[a] === 0;
const noF = (a, b) => fPre[b] - fPre[a] === 0;
preF[0] = 1;
for (let i = 0; i < L; i++) preF[i + 1] = preF[i] * wF[i];
fwd.fill(0, 0, (k + 1) * W1);
fwd[0] = 1;
for (let i = 1; i <= L; i++) fwd[i] = line[i - 1] !== F && noF(0, i) ? fwd[i - 1] * wE[i - 1] : 0;
for (let j = 1; j <= k; j++) {
const len = clue[j - 1];
for (let i = 1; i <= L; i++) {
let v = line[i - 1] !== F ? fwd[j * W1 + i - 1] * wE[i - 1] : 0;
const s = i - len;
if (s >= 0 && noE(s, i)) {
const prod = preF[i] / preF[s];
if (j === 1) v += fwd[s] * prod;
else if (s >= 1 && line[s - 1] !== F) v += fwd[(j - 1) * W1 + s - 1] * wE[s - 1] * prod;
}
fwd[j * W1 + i] = v;
}
}
const total = fwd[k * W1 + L];
if (!total || total <= 0) return 0;
bwd.fill(0, 0, (k + 1) * W2);
for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noF(i, L) ? 1 : 0;
for (let i = L - 1; i >= 0; i--) bwd[k * W2 + i] = line[i] !== F ? bwd[k * W2 + i + 1] * wE[i] : 0;
for (let j = k - 1; j >= 0; j--) {
const len = clue[j];
for (let i = L - 1; i >= 0; i--) {
let v = line[i] !== F ? bwd[j * W2 + i + 1] * wE[i] : 0;
const e = i + len;
if (e <= L && noE(i, e)) {
const prod = preF[e] / preF[i];
if (j === k - 1) v += bwd[k * W2 + e] * prod;
else if (e < L && line[e] !== F) v += bwd[(j + 1) * W2 + e + 1] * wE[e] * prod;
}
bwd[j * W2 + i] = v;
}
}
for (let c = 0; c < L; c++) {
if (line[c] === F) { fill[c] = total; canE[c] = 0; continue; }
if (line[c] === E) { fill[c] = 0; canE[c] = total; continue; }
let ce = 0;
for (let j = 0; j <= k; j++) ce += fwd[j * W1 + c] * wE[c] * bwd[j * W2 + c + 1];
canE[c] = ce;
}
mark.fill(0, 0, L + 1);
for (let j = 0; j < k; j++) {
const len = clue[j];
for (let s = 0; s + len <= L; s++) {
if (!noE(s, s + len)) continue;
const left = j === 0 ? fwd[s] : s >= 1 && line[s - 1] !== F ? fwd[j * W1 + s - 1] * wE[s - 1] : 0;
if (!left) continue;
const e = s + len;
const right = j === k - 1 ? bwd[k * W2 + e] : e < L && line[e] !== F ? bwd[(j + 1) * W2 + e + 1] * wE[e] : 0;
if (!right) continue;
const w = left * right * (preF[e] / preF[s]);
mark[s] += w; mark[e] -= w;
}
}
let run = 0;
for (let c = 0; c < L; c++) { run += mark[c]; if (line[c] === U) fill[c] = run; }
return total;
}
run2(known, maxSweeps, tol) {
const { p, W, H, lb, wF, wE, rowMsg, colMsg, belief } = this;
if (!this.nR) { this.nR = new Float64Array(W * H); this.nC = new Float64Array(W * H); }
const nR = this.nR, nC = this.nC;
const clamp = (v) => Math.min(0.999, Math.max(0.001, v));
for (let s = 0; s < maxSweeps; s++) {
let maxCh = 0;
for (let y = 0; y < H; y++) {
for (let x = 0; x < W; x++) { lb[x] = known[y * W + x]; wF[x] = clamp(colMsg[y * W + x]); wE[x] = 1 - wF[x]; }
if (!this.wStats(lb, p.rows[y], wF, wE, W)) return false;
for (let x = 0; x < W; x++) {
if (lb[x] === F) { nR[y * W + x] = 1; continue; }
if (lb[x] === E) { nR[y * W + x] = 0; continue; }
const mf = this.fill[x] / wF[x], me = this.canE[x] / wE[x];
nR[y * W + x] = mf + me > 0 ? mf / (mf + me) : 0.5;
}
}
for (let x = 0; x < W; x++) {
for (let y = 0; y < H; y++) { lb[y] = known[y * W + x]; wF[y] = clamp(rowMsg[y * W + x]); wE[y] = 1 - wF[y]; }
if (!this.wStats(lb, p.cols[x], wF, wE, H)) return false;
for (let y = 0; y < H; y++) {
if (lb[y] === F) { nC[y * W + x] = 1; continue; }
if (lb[y] === E) { nC[y * W + x] = 0; continue; }
const mf = this.fill[y] / wF[y], me = this.canE[y] / wE[y];
nC[y * W + x] = mf + me > 0 ? mf / (mf + me) : 0.5;
}
}
for (let i = 0; i < W * H; i++) {
const nr = 0.3 * rowMsg[i] + 0.7 * nR[i];
const nc = 0.3 * colMsg[i] + 0.7 * nC[i];
const d = Math.max(Math.abs(nr - rowMsg[i]), Math.abs(nc - colMsg[i]));
if (d > maxCh) maxCh = d;
rowMsg[i] = nr; colMsg[i] = nc;
}
if (maxCh < tol) break;
}
for (let i = 0; i < W * H; i++) {
const a = rowMsg[i], b = colMsg[i];
belief[i] = (a * b) / (a * b + (1 - a) * (1 - b) + 1e-300);
}
return true;
}
}
function placements(line, clue, L, cap) {
const out = [];
const cur = new Int8Array(L);
for (let i = 0; i < L; i++) cur[i] = E;
const k = clue.length;
function rec(j, pos) {
if (out.length >= cap) return;
if (j === k) {
for (let i = pos; i < L; i++) if (line[i] === F) return;
out.push(cur.slice());
return;
}
const len = clue[j];
let rem = 0;
for (let q = j + 1; q < k; q++) rem += clue[q] + 1;
const s0 = j === 0 ? pos : pos + 1;
for (let s = s0; s + len + rem <= L; s++) {
if (s > pos) { if (line[s - 1] === F) break; }
let ok = true;
for (let i = 0; i < len; i++) if (line[s + i] === E) { ok = false; break; }
if (!ok) { if (line[s] === F) break; continue; }
for (let i = pos; i < s; i++) if (line[i] === F) { ok = false; break; }
if (!ok) { if (line[s] === F) break; continue; }
for (let i = 0; i < len; i++) cur[s + i] = F;
rec(j + 1, s + len);
for (let i = 0; i < len; i++) cur[s + i] = E;
if (out.length >= cap) return;
if (line[s] === F) break;
}
}
rec(0, 0);
return out.length >= cap ? null : out;
}
const BUDGET = { nodes: 0, maxNodes: 12000, perPuzzle: 5000 };
function solvePuzzle(p) {
const { w: W, h: H } = p;
const T = 0.9999, CORE = 250, MAXROUNDS = 20;
const S = new Solver(p);
const bp = new BP(p);
let nodes = 0, bpRuns = 0, decRounds = 0;
let solved = null;
let lastBeliefs = null;
const g0 = new Int8Array(W * H);
const st0 = S.propagate(g0, null, null);
if (st0 === 'solved') return { grid: g0, ok: true };
if (st0 === 'contradiction') return { grid: fallbackGrid(p, null), ok: false };
const g = g0;
let rm = new Float64Array(W * H).fill(0.5), cm = new Float64Array(W * H).fill(0.5);
for (;;) {
bp.rowMsg.set(rm); bp.colMsg.set(cm);
bpRuns++;
if (!bp.run2(g, bpRuns === 1 ? 25 : 6, 0.01)) return { grid: fallbackGrid(p, bp.belief), ok: false };
rm = bp.rowMsg.slice(); cm = bp.colMsg.slice();
lastBeliefs = bp.belief.slice();
let batch = 0;
for (let i = 0; i < g.length; i++) {
if (g[i] !== U) continue;
const b = bp.belief[i];
if (b >= T || b <= 1 - T) { g[i] = b >= 0.5 ? F : E; batch++; }
}
decRounds++;
if (!batch) break;
if (countUnknown(g) <= CORE) break;
if (decRounds >= MAXROUNDS) break;
const st = S.propagate(g, null, null);
if (st === 'solved') return { grid: g, ok: true };
if (st === 'contradiction') return { grid: fallbackGrid(p, bp.belief), ok: false };
}
const lb = new Int8Array(Math.max(W, H));
let beliefs = null;
function refreshBeliefs(gg) {
bp.rowMsg.set(rm); bp.colMsg.set(cm);
bpRuns++;
if (!bp.run2(gg, 4, 0.05)) return false;
rm = bp.rowMsg.slice(); cm = bp.colMsg.slice();
beliefs = bp.belief.slice();
lastBeliefs = beliefs;
return true;
}
function linePlacements(gg, isRow, idx, cap) {
const L = isRow ? W : H;
for (let i = 0; i < L; i++) lb[i] = isRow ? gg[idx * W + i] : gg[i * W + idx];
return placements(lb, isRow ? p.rows[idx] : p.cols[idx], L, cap);
}
function scorePlacement(pl, isRow, idx) {
let s = 0;
if (isRow) for (let x = 0; x < W; x++) { const b = beliefs[idx * W + x]; s += pl[x] === F ? Math.log(Math.max(b, 1e-9)) : Math.log(Math.max(1 - b, 1e-9)); }
else for (let y = 0; y < H; y++) { const b = beliefs[y * W + idx]; s += pl[y] === F ? Math.log(Math.max(b, 1e-9)) : Math.log(Math.max(1 - b, 1e-9)); }
return s;
}
function dfs(gg) {
nodes++; BUDGET.nodes++;
if (nodes > 5000 || BUDGET.nodes > BUDGET.maxNodes) return false;
const st = S.propagate(gg, null, null);
if (st === 'solved') { solved = gg; return true; }
if (st === 'contradiction') return false;
if (nodes % 32 === 1 || !beliefs) { if (!refreshBeliefs(gg)) return false; }
let best = null;
for (let y = 0; y < H; y++) {
let unk = 0;
for (let x = 0; x < W; x++) if (gg[y * W + x] === U) unk++;
if (!unk) continue;
const pl = linePlacements(gg, true, y, 9);
if (pl === null || pl.length < 2) continue;
if (!best || pl.length < best.pl.length) { best = { isRow: true, idx: y, pl }; if (pl.length === 2) break; }
}
if (!best || best.pl.length > 2) {
for (let x = 0; x < W; x++) {
let unk = 0;
for (let y = 0; y < H; y++) if (gg[y * W + x] === U) unk++;
if (!unk) continue;
const pl = linePlacements(gg, false, x, 9);
if (pl === null || pl.length < 2) continue;
if (!best || pl.length < best.pl.length) { best = { isRow: false, idx: x, pl }; if (pl.length === 2) break; }
}
}
if (!best) {
for (let y = 0; y < H && !best; y++) {
let unk = 0;
for (let x = 0; x < W; x++) if (gg[y * W + x] === U) unk++;
if (!unk) continue;
const pl = linePlacements(gg, true, y, 64);
if (pl && pl.length >= 2 && (!best || pl.length < best.pl.length)) best = { isRow: true, idx: y, pl };
}
if (!best) return false;
}
const scored = best.pl.map((pl) => ({ pl, s: scorePlacement(pl, best.isRow, best.idx) }));
scored.sort((a, b) => b.s - a.s);
for (const { pl } of scored) {
const g2 = gg.slice();
if (best.isRow) for (let x = 0; x < W; x++) g2[best.idx * W + x] = pl[x];
else for (let y = 0; y < H; y++) g2[y * W + best.idx] = pl[y];
if (dfs(g2)) return true;
if (nodes > 5000 || BUDGET.nodes > BUDGET.maxNodes) return false;
}
return false;
}
const ok = dfs(g);
if (ok) return { grid: solved, ok: true };
return { grid: fallbackGrid(p, lastBeliefs), ok: false };
}
function fallbackGrid(p, beliefs) {
const g = new Int8Array(p.w * p.h);
if (beliefs) for (let i = 0; i < g.length; i++) g[i] = beliefs[i] >= 0.5 ? F : E;
else g.fill(E);
return g;
}
function gridToText(p, g) {
const rows = [];
for (let y = 0; y < p.h; y++) {
let s = '';
for (let x = 0; x < p.w; x++) s += g[y * p.w + x] === F ? '#' : '.';
rows.push(s);
}
return rows.join('\n') + '\n';
}
for (const id of readdirSync(I).sort()) {
try {
const p = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
const { grid } = solvePuzzle(p);
mkdirSync(join(O, id), { recursive: true });
writeFileSync(join(O, id, 'solution.txt'), gridToText(p, grid));
} catch {
try {
const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').split('\n');
const [width, height] = lines[0].split(' ').map(Number);
mkdirSync(join(O, id), { recursive: true });
writeFileSync(join(O, id, 'solution.txt'), Array.from({ length: height }, () => '.'.repeat(width)).join('\n') + '\n');
} catch {  }
}
}
