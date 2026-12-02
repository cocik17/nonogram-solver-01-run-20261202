// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Propagation (exact line solving to a fixpoint) + full probing + depth-first
// search branching on the most balanced cell of the most constrained line.
// Deterministic: no clock, no randomness, no environment input. The 60 s wall
// is budgeted by WORK (line solves counted, never the clock), split across the
// set's 10 puzzles by size, smallest first, so a hard puzzle can never starve
// the easy ones. Unsolved puzzles still get a valid grid (unknowns as '.').
import { mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Puzzle input
// ---------------------------------------------------------------------------
function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Solver: one instance, its own scratch buffers (no allocation in the loop).
// ---------------------------------------------------------------------------
class Solver {
  constructor(puzzle) {
    this.p = puzzle;
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.maxL = Math.max(this.W, this.H);
    this.maxK = 0;
    for (const c of [...puzzle.rows, ...puzzle.cols]) if (c.length > this.maxK) this.maxK = c.length;
    const L = this.maxL, K = this.maxK;
    // Line-solve DP scratch.
    this.fwd = new Uint8Array((K + 1) * (L + 1));
    this.bwd = new Uint8Array((K + 1) * (L + 2));
    this.emptyBefore = new Int32Array(L + 1);
    this.filledBefore = new Int32Array(L + 1);
    this.canEmpty = new Uint8Array(L);
    this.fillMark = new Int32Array(L + 1);
    this.lineBuf = new Int8Array(L);
    this.lineOut = new Int8Array(L);
    this.rowDirty = new Uint8Array(this.H);
    this.colDirty = new Uint8Array(this.W);
    // Counting-DP scratch (Float64, counts capped).
    this.cfwd = new Float64Array((K + 1) * (L + 1));
    this.cbwd = new Float64Array((K + 1) * (L + 2));
    this.cfill = new Float64Array(L);
    // Trial scratch: reused dirty flags and changed-cell lists (a trial's
    // propagate records the cells it set, so probing only scans those).
    this.trialRowDirty = new Uint8Array(this.H);
    this.trialColDirty = new Uint8Array(this.W);
    this.chA = [];
    this.chB = [];
    this.work = 0;
    this.budget = 0;
  }

  // One line solved exactly: every placement of `clue` consistent with `line`
  // weighed; cells all placements agree on are written to `out`. False when
  // no placement fits. `line`/`out` are Int8Arrays of length L.
  solveLine(line, clue, out, L) {
    const k = clue.length;
    const { fwd, bwd, emptyBefore, filledBefore, canEmpty, fillMark } = this;
    // Scratch is reused across calls: every cell the DP reads must be written
    // here first (fresh arrays in a one-shot implementation are zero; reused
    // ones carry stale values in the cells the recurrences never assign).
    fwd.fill(0);
    bwd.fill(0);
    canEmpty.fill(0);
    emptyBefore[0] = 0;
    filledBefore[0] = 0;
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
      filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
    const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
    const W1 = L + 1;
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;
    const W2 = L + 2;
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      const next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      canEmpty[c] = 0;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canEmpty[c] = 1; break; }
      }
    }
    for (let i = 0; i <= L; i++) fillMark[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }

  // Line solving to a fixpoint on `grid` (in place). rowDirty/colDirty say
  // which lines to (re)check; null means all. `changed`, when given, collects
  // the indices this call set (each cell at most once: propagation only ever
  // turns UNKNOWN into FILLED or EMPTY). Returns 'solved' | 'stuck' |
  // 'contradiction'. Counts one work unit per line solved.
  propagate(grid, rowDirty, colDirty, changed) {
    const { W, H, p } = this;
    const rd = rowDirty ?? this.rowDirty.fill(1);
    const cd = colDirty ?? this.colDirty.fill(1);
    for (let more = true; more;) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rd[y]) continue;
        rd[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          this.lineBuf[x] = grid[y * W + x];
          if (this.lineBuf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > this.budget) return 'stuck';
        if (!this.solveLine(this.lineBuf, p.rows[y], this.lineOut, W)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (this.lineOut[x] !== this.lineBuf[x]) {
            grid[y * W + x] = this.lineOut[x];
            if (changed) changed.push(y * W + x);
            cd[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!cd[x]) continue;
        cd[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          this.lineBuf[y] = grid[y * W + x];
          if (this.lineBuf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > this.budget) return 'stuck';
        if (!this.solveLine(this.lineBuf, p.cols[x], this.lineOut, H)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (this.lineOut[y] !== this.lineBuf[y]) {
            grid[y * W + x] = this.lineOut[y];
            if (changed) changed.push(y * W + x);
            rd[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return this.verify(grid) ? 'solved' : 'contradiction';
  }

  verify(grid) {
    const { W, H, p } = this;
    const same = (cells, clue) => {
      const got = [];
      let run = 0;
      for (const c of cells) {
        if (c === FILLED) run++;
        else if (run > 0) { got.push(run); run = 0; }
      }
      if (run > 0) got.push(run);
      if (got.length !== clue.length) return false;
      for (let i = 0; i < got.length; i++) if (got[i] !== clue[i]) return false;
      return true;
    };
    for (let y = 0; y < H; y++) {
      let ok = true;
      const row = [];
      for (let x = 0; x < W; x++) row.push(grid[y * W + x]);
      if (!same(row, p.rows[y])) return false;
    }
    for (let x = 0; x < W; x++) {
      const col = [];
      for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
      if (!same(col, p.cols[x])) return false;
    }
    return true;
  }

  // One cell tried one way, on a copy, propagated from that cell's lines.
  // `changed` collects the cells the trial set. Dirty flags are reused.
  trial(grid, cell, value, changed) {
    const { W, H } = this;
    const g = grid.slice();
    g[cell] = value;
    const dr = this.trialRowDirty.fill(0);
    const dc = this.trialColDirty.fill(0);
    dr[(cell / W) | 0] = 1;
    dc[cell % W] = 1;
    const status = this.propagate(g, dr, dc, changed);
    return { grid: g, status };
  }

  // Full probing on `grid` (in place): every unknown cell tried both ways; a
  // value that contradicts is ruled out, cells both trials agree on are set.
  // Repeats until a full pass moves nothing. Agreement is checked only over
  // the cells the two trials actually set.
  probe(grid) {
    let status = this.propagate(grid, null, null, null);
    if (status !== 'stuck' || this.work > this.budget) return status;
    for (let moved = true; moved;) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        this.chA.length = 0;
        const a = this.trial(grid, cell, FILLED, this.chA);
        if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
        this.chB.length = 0;
        const b = this.trial(grid, cell, EMPTY, this.chB);
        if (this.work > this.budget) return 'stuck';
        if (b.status === 'solved' && a.status === 'contradiction') { grid.set(b.grid); return 'solved'; }
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        let changed = false;
        if (a.status === 'contradiction') { grid.set(b.grid); changed = true; }
        else if (b.status === 'contradiction') { grid.set(a.grid); changed = true; }
        else {
          const agree = (i) => {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
              grid[i] = a.grid[i];
              changed = true;
            }
          };
          for (const i of this.chA) agree(i);
          for (const i of this.chB) agree(i);
          if (changed) {
            status = this.propagate(grid, null, null, null);
            if (status !== 'stuck') return status;
          }
        }
        if (changed) moved = true;
      }
    }
    return 'stuck';
  }

  // Placement counts for one line (capped): total, and per-cell filled counts.
  countLine(line, clue, L) {
    const CAP = 1e15;
    const k = clue.length;
    const { cfwd, cbwd, cfill } = this;
    // Same reuse rule as solveLine: zero the DP tables first.
    cfwd.fill(0);
    cbwd.fill(0);
    const W1 = L + 1;
    const noFilled = (a, b) => { for (let i = a; i < b; i++) if (line[i] === FILLED) return false; return true; };
    const noEmpty = (a, b) => { for (let i = a; i < b; i++) if (line[i] === EMPTY) return false; return true; };
    for (let i = 0; i <= L; i++) cfwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      for (let i = 1; i <= L; i++) {
        let v = line[i - 1] !== FILLED ? cfwd[j * W1 + i - 1] : 0;
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) v += cfwd[s];
          else if (s >= 1 && line[s - 1] !== FILLED) v += cfwd[(j - 1) * W1 + s - 1];
        }
        cfwd[j * W1 + i] = Math.min(v, CAP);
      }
    }
    const W2 = L + 2;
    for (let i = 0; i <= L; i++) cbwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      for (let i = L - 1; i >= 0; i--) {
        let v = line[i] !== FILLED ? cbwd[j * W2 + i + 1] : 0;
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) v += cbwd[k * W2 + e];
          else if (e < L && line[e] !== FILLED) v += cbwd[(j + 1) * W2 + e + 1];
        }
        cbwd[j * W2 + i] = Math.min(v, CAP);
      }
    }
    const total = cfwd[k * W1 + L];
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) { cfill[c] = total; continue; }
      if (line[c] === EMPTY) { cfill[c] = 0; continue; }
      let f = 0;
      for (let j = 0; j < k; j++) {
        const len = clue[j];
        for (let s = Math.max(0, c - len + 1); s <= c && s + len <= L; s++) {
          if (!noEmpty(s, s + len)) continue;
          const left = j === 0 ? cfwd[s] : s >= 1 && line[s - 1] !== FILLED ? cfwd[j * W1 + s - 1] : 0;
          if (!left) continue;
          const e2 = s + len;
          const right = j === k - 1 ? cbwd[k * W2 + e2] : e2 < L && line[e2] !== FILLED ? cbwd[(j + 1) * W2 + e2 + 1] : 0;
          f += left * right;
        }
      }
      cfill[c] = Math.min(f, CAP);
    }
    return { total, fill: cfill };
  }

  // Branch cell: the most balanced unknown cell of the most constrained line.
  branchCell(grid) {
    const { W, H, p } = this;
    let best = null, bestN = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0, first = -1;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
      if (n > 0 && n < bestN) { bestN = n; best = { row: true, idx: y, first }; }
    }
    for (let x = 0; x < W; x++) {
      let n = 0, first = -1;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
      if (n > 0 && n < bestN) { bestN = n; best = { row: false, idx: x, first }; }
    }
    if (!best) return null;
    const L = best.row ? W : H;
    const line = new Int8Array(L);
    if (best.row) for (let x = 0; x < W; x++) line[x] = grid[best.idx * W + x];
    else for (let y = 0; y < H; y++) line[y] = grid[y * W + best.idx];
    const c = this.countLine(line, best.row ? p.rows[best.idx] : p.cols[best.idx], L);
    if (!c.total) return null;
    let cell = best.first, score = Infinity, first = FILLED;
    for (let i = 0; i < L; i++) {
      if (line[i] !== UNKNOWN) continue;
      const s = Math.max(c.fill[i], c.total - c.fill[i]) / c.total;
      if (s < score) {
        score = s;
        cell = best.row ? best.idx * W + i : i * W + best.idx;
        first = c.fill[i] >= c.total - c.fill[i] ? FILLED : EMPTY;
      }
    }
    return { cell, first };
  }

  // Depth-first search: probe, then branch. Returns the solved grid, or null
  // when the budget runs out or the tree is exhausted (caller keeps the
  // propagated partial grid it already has).
  dfs(grid) {
    if (this.work > this.budget) return null;
    const g = grid.slice();
    const status = this.probe(g);
    if (this.work > this.budget) return null;
    if (status === 'solved') return g;
    if (status === 'contradiction') return null;
    const b = this.branchCell(g);
    if (!b) return null;
    for (const v of [b.first, b.first === FILLED ? EMPTY : FILLED]) {
      const g2 = g.slice();
      g2[b.cell] = v;
      const s = this.dfs(g2);
      if (s) return s;
      if (this.work > this.budget) return null;
    }
    return null;
  }

  // Solve one puzzle within `budget` work units. {grid, solved}.
  solve(budget) {
    this.work = 0;
    this.budget = budget;
    const grid = new Int8Array(this.W * this.H);
    const partial = grid.slice();
    const ps = this.propagate(partial, null, null);
    if (ps === 'solved') return { grid: partial, solved: true };
    if (ps === 'contradiction') return { grid: partial, solved: false };
    // DFS from the propagated grid, not from empty: the first probe would
    // otherwise redo this propagation from scratch.
    const solved = this.dfs(partial);
    if (solved) return { grid: solved, solved: true };
    return { grid: partial, solved: false };
  }
}

// ---------------------------------------------------------------------------
// Driver: 10 puzzles, one wall, budgeted by work.
// ---------------------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const TOTAL_WORK = 700000;
const ids = readdirSync(I).sort().filter((id) => {
  try { return statSync(join(I, id)).isDirectory(); } catch { return false; }
});
const jobs = ids.map((id) => {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  return { id, puzzle, area: puzzle.width * puzzle.height };
});
jobs.sort((a, b) => a.area - b.area);

let remaining = TOTAL_WORK;
for (const job of jobs) {
  const area = job.area;
  // Caps by tier: small puzzles solve in under a thousand work; medium ones
  // need up to ~450k on a hard draw; big (60-70) puzzles are out of probing
  // reach on every draw tested (16/16 leave >3,000 cells unknown after a full
  // root probe), so they get only a token attempt and never starve the rest.
  const cap = area <= 1000 ? 5000 : area <= 2600 ? 450000 : 60000;
  const budget = Math.min(cap, remaining);
  const solver = new Solver(job.puzzle);
  const { grid } = solver.solve(budget);
  remaining -= solver.work;
  mkdirSync(join(O, job.id), { recursive: true });
  writeFileSync(join(O, job.id, 'solution.txt'), gridText(job.puzzle, grid));
}
