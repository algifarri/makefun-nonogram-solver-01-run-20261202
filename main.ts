// Nonogram solver for make.fun bounty nonogram-solver-01-run-20261202.
// Plain JavaScript (Node 22 runs this .ts as erasable syntax), stdlib only.
//
// Method: exact line solving (forward/backward DP over block clues, iterated
// to a fixed point with dirty-line tracking), then root probing (every unknown
// cell tried both ways; a value that contradicts is ruled out, cells both
// trials agree on are set), then depth-first search: balanced-cell branching
// (most balanced cell of the line with the fewest consistent placements) for
// the 40-50 tier, first-unknown-cell branching elsewhere, FILLED first.
//
// Deterministic: every budget counts work (search nodes, line solves), never
// the wall clock; no randomness. Two runs write identical bytes.
//
// SPDX-License-Identifier: MIT
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return { width, height, rows: lines.slice(1, 1 + height).map(clue), cols: lines.slice(1 + height, 1 + height + width).map(clue) };
}

function gridText(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  const out = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += grid[y * W + x] === FILLED ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

class Solver {
  constructor(puzzle) {
    this.p = puzzle;
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.maxL = Math.max(this.W, this.H);
    this.maxK = 0;
    for (const c of [...puzzle.rows, ...puzzle.cols]) this.maxK = Math.max(this.maxK, c.length);
    // Scratch for solveLine, reused across calls.
    const L = this.maxL, K = this.maxK;
    this.fwd = new Uint8Array((K + 1) * (L + 1));
    this.bwd = new Uint8Array((K + 1) * (L + 2));
    this.emptyBefore = new Int32Array(L + 1);
    this.filledBefore = new Int32Array(L + 1);
    this.canEmpty = new Uint8Array(L);
    this.fillMark = new Int32Array(L + 1);
    this.lineBuf = new Int8Array(L);
    this.lineOut = new Int8Array(L);
    this.cntA = new Float64Array(L + 1);
    this.cntB = new Float64Array(L + 1);
    this.work = 0; // line solves spent
    this.nodes = 0; // search nodes spent
  }

  // Solve one line exactly; writes forced cells into `out` (same length as line).
  // Returns false on contradiction.
  solveLine(line, clue, out) {
    const L = line.length;
    const k = clue.length;
    const { fwd, bwd, emptyBefore, filledBefore, canEmpty, fillMark } = this;
    // Scratch is reused: zero the DP tables (fwd[j][0] and bwd[j][L] are never
    // written by the recurrences below and must read 0, as in a fresh array).
    fwd.fill(0);
    bwd.fill(0);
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
    for (let c = 0; c < L; c++) canEmpty[c] = 0;
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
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

  // Propagate to a fixed point. grid mutated. Returns 'solved' | 'stuck' | 'contradiction'.
  // rowDirty/colDirty optional Uint8Arrays (1 = dirty); all dirty when omitted.
  // changed (optional array) collects the indices of cells set during this call.
  propagate(grid, rowDirty, colDirty, changed) {
    const { W, H, p } = this;
    const rd = rowDirty ?? new Uint8Array(H).fill(1);
    const cd = colDirty ?? new Uint8Array(W).fill(1);
    const rowBuf = this.lineBuf, rowOut = this.lineOut;
    for (let more = true; more;) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rd[y]) continue;
        rd[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) { rowBuf[x] = grid[y * W + x]; if (rowBuf[x] === UNKNOWN) unknown++; }
        if (unknown === 0) continue;
        this.work++;
        if (!this.solveLine(rowBuf.subarray(0, W), p.rows[y], rowOut)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (rowOut[x] !== rowBuf[x]) { grid[y * W + x] = rowOut[x]; if (changed) changed.push(y * W + x); cd[x] = 1; more = true; }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!cd[x]) continue;
        cd[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) { rowBuf[y] = grid[y * W + x]; if (rowBuf[y] === UNKNOWN) unknown++; }
        if (unknown === 0) continue;
        this.work++;
        if (!this.solveLine(rowBuf.subarray(0, H), p.cols[x], rowOut)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (rowOut[y] !== rowBuf[y]) { grid[y * W + x] = rowOut[y]; if (changed) changed.push(y * W + x); rd[y] = 1; more = true; }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return 'solved';
  }

  // Try setting one cell (copy grid, propagate with only its row/col dirty).
  // Returns {status, grid, changed}.
  trial(grid, cell, value) {
    const g = grid.slice();
    g[cell] = value;
    const y = (cell / this.W) | 0, x = cell % this.W;
    const dr = new Uint8Array(this.H);
    const dc = new Uint8Array(this.W);
    dr[y] = 1; dc[x] = 1;
    const changed = [cell];
    const status = this.propagate(g, dr, dc, changed);
    return { status, grid: g, changed };
  }

  // Cell probing on `grid` (mutated): every unknown cell tried both ways with
  // propagation; a value that contradicts is ruled out, cells both trials agree
  // on are set. Cells are probed most-constrained first (fewest unknowns in
  // their row or column). Stops at workBudget line solves. Returns status.
  probe(grid, workBudget) {
    let r = this.propagate(grid);
    if (r !== 'stuck') return r;
    const startWork = this.work;
    const { W, H } = this;
    for (let moved = true; moved;) {
      moved = false;
      const rowUnk = new Int32Array(H);
      const colUnk = new Int32Array(W);
      for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) { rowUnk[y]++; colUnk[x]++; }
      const cells = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const y = (i / W) | 0, x = i % W;
        cells.push({ i, s: Math.min(rowUnk[y], colUnk[x]) });
      }
      cells.sort((a, b) => a.s - b.s || a.i - b.i);
      for (const { i: cell } of cells) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.work - startWork > workBudget) return 'stuck';
        const a = this.trial(grid, cell, FILLED);
        if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
        const b = this.trial(grid, cell, EMPTY);
        if (this.work - startWork > workBudget) return 'stuck';
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          moved = true;
        } else if (b.status === 'contradiction') {
          grid.set(a.grid);
          moved = true;
        } else {
          let changed = false;
          for (const i of a.changed) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) { grid[i] = a.grid[i]; changed = true; }
          }
          for (const i of b.changed) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) { grid[i] = a.grid[i]; changed = true; }
          }
          if (changed) {
            const rr = this.propagate(grid);
            if (rr !== 'stuck') return rr;
            moved = true;
          }
        }
      }
    }
    return 'stuck';
  }

  // Count consistent placements of a line, capped at cap+1 (returns > cap when over).
  countPlacements(line, clue, cap) {
    const L = line.length, k = clue.length;
    const eb = this.emptyBefore, fb = this.filledBefore;
    for (let i = 0; i < L; i++) {
      eb[i + 1] = eb[i] + (line[i] === EMPTY ? 1 : 0);
      fb[i + 1] = fb[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => eb[b] - eb[a] === 0;
    const noFilled = (a, b) => fb[b] - fb[a] === 0;
    const W1 = L + 1;
    let prev = this.cntA.subarray(0, W1);
    let cur = this.cntB.subarray(0, W1);
    for (let i = 0; i <= L; i++) prev[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      cur[0] = 0;
      for (let i = 1; i <= L; i++) {
        let v = line[i - 1] !== FILLED ? cur[i - 1] : 0;
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) v += prev[s];
          else if (s >= 1 && line[s - 1] !== FILLED) v += prev[s - 1];
        }
        cur[i] = v > cap ? cap + 1 : v;
      }
      const tmp = prev; prev = cur; cur = tmp;
    }
    return prev[L];
  }

  // Enumerate consistent placements of a line as rows of 0/1 bytes in a flat
  // Uint8Array (row i starts at i * L). Returns {data, n, complete} — complete
  // false when more than cap exist (then data holds the first cap+1 rows).
  enumPlacements(line, clue, cap) {
    const L = line.length, k = clue.length;
    const data = new Uint8Array((cap + 1) * L);
    let n = 0;
    let over = false;
    const sufMin = new Int32Array(k + 1);
    for (let j = k - 1; j >= 0; j--) sufMin[j] = sufMin[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
    const cur = new Uint8Array(L);
    const rec = (j, pos) => {
      if (over) return;
      if (j === k) {
        for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
        data.set(cur, n * L);
        n++;
        if (n > cap) over = true;
        return;
      }
      const len = clue[j];
      const last = L - sufMin[j];
      for (let s = pos; s <= last; s++) {
        if (s > pos && line[s - 1] === FILLED) break;
        let ok = true;
        for (let t = s; t < s + len; t++) if (line[t] === EMPTY) { ok = false; break; }
        if (!ok) continue;
        if (j + 1 < k && line[s + len] === FILLED) continue;
        let pre = true;
        for (let t = pos; t < s; t++) if (line[t] === FILLED) { pre = false; break; }
        if (!pre) break;
        for (let t = s; t < s + len; t++) cur[t] = 1;
        rec(j + 1, s + len + 1);
        for (let t = s; t < s + len; t++) cur[t] = 0;
        if (over) return;
      }
    };
    rec(0, 0);
    return { data, n, complete: !over };
  }

  // Choose the branching line: among the lines with the fewest unknown cells,
  // the one with the fewest consistent placements (>1). Returns the line plus
  // its enumerated placements (complete when count <= CAP), or null.
  chooseBranchLine(grid) {
    const { W, H, p } = this;
    const CAP = 256;
    const line = new Int8Array(this.maxL);
    const cands = [];
    const scan = (isRow, idx, len, clue) => {
      let unknown = 0;
      for (let i = 0; i < len; i++) {
        const v = isRow ? grid[idx * W + i] : grid[i * W + idx];
        if (v === UNKNOWN) unknown++;
      }
      if (unknown > 0) cands.push({ isRow, idx, len, clue, unknown });
    };
    for (let y = 0; y < H; y++) scan(true, y, W, p.rows[y]);
    for (let x = 0; x < W; x++) scan(false, x, H, p.cols[x]);
    if (cands.length === 0) return null;
    cands.sort((a, b) => a.unknown - b.unknown);
    let best = null;
    let bestCount = Infinity;
    for (const c of cands.slice(0, 12)) {
      for (let i = 0; i < c.len; i++) line[i] = c.isRow ? grid[c.idx * W + i] : grid[i * W + c.idx];
      const n = this.countPlacements(line.subarray(0, c.len), c.clue, CAP);
      if (n > 1 && n < bestCount) { bestCount = n; best = c; }
    }
    if (!best) return { fallback: cands[0] };
    const { isRow, idx, len, clue } = best;
    for (let i = 0; i < len; i++) line[i] = isRow ? grid[idx * W + i] : grid[i * W + idx];
    const { data, n, complete } = this.enumPlacements(line.subarray(0, len), clue, CAP);
    return { isRow, idx, len, clue, data, n, complete, line: line.slice(0, len) };
  }

  // Most balanced unknown cell of a branch line (fill frequency closest to half).
  balancedCell(br) {
    const { isRow, idx, len, data, n, line } = br;
    let bestCell = -1, bestScore = Infinity, bestFreq = 0;
    for (let i = 0; i < len; i++) {
      if (line[i] !== UNKNOWN) continue;
      let f = 0;
      for (let r = 0; r < n; r++) f += data[r * len + i];
      const bal = Math.abs(f - n / 2);
      if (bal < bestScore) { bestScore = bal; bestCell = i; bestFreq = f; }
    }
    if (bestCell < 0) return null;
    return { cell: isRow ? idx * this.W + bestCell : bestCell * this.W + idx, first: bestFreq * 2 >= n ? FILLED : EMPTY };
  }

  // Depth-first search, balanced-cell branching: branch on the most balanced
  // unknown cell of the line with the fewest consistent placements, majority
  // value first.
  dfsCell(grid, nodeBudget, dirtyRow, dirtyCol) {
    this.nodes++;
    if (this.nodes > nodeBudget) return 'budget';
    const st = this.propagate(grid, dirtyRow, dirtyCol);
    if (st === 'solved') return 'solved';
    if (st === 'contradiction') return 'dead';
    const br = this.chooseBranchLine(grid);
    if (!br) return 'dead';
    let bc = null;
    if (br.fallback) {
      const c = br.fallback;
      for (let i = 0; i < c.len; i++) {
        const v = c.isRow ? grid[c.idx * this.W + i] : grid[i * this.W + c.idx];
        if (v === UNKNOWN) { bc = { cell: c.isRow ? c.idx * this.W + i : i * this.W + c.idx, first: FILLED }; break; }
      }
      if (!bc) return 'dead';
    } else if (br.n > 1) {
      bc = this.balancedCell(br);
      if (!bc) return 'dead';
    } else {
      return 'dead';
    }
    const other = bc.first === FILLED ? EMPTY : FILLED;
    const y = (bc.cell / this.W) | 0, x = bc.cell % this.W;
    for (const v of [bc.first, other]) {
      const g2 = grid.slice();
      g2[bc.cell] = v;
      const dr = new Uint8Array(this.H);
      const dc = new Uint8Array(this.W);
      dr[y] = 1; dc[x] = 1;
      const r = this.dfsCell(g2, nodeBudget, dr, dc);
      if (r === 'solved') { grid.set(g2); return 'solved'; }
      if (r === 'budget') return 'budget';
    }
    return 'dead';
  }

  // Depth-first search: branch on the first unknown cell of the line (row or
  // column) with the fewest unknown cells; try FILLED first.
  dfsFast(grid, nodeBudget, dirtyRow, dirtyCol) {
    this.nodes++;
    if (this.nodes > nodeBudget) return 'budget';
    const st = this.propagate(grid, dirtyRow, dirtyCol);
    if (st === 'solved') return 'solved';
    if (st === 'contradiction') return 'dead';
    const { W, H } = this;
    let best = -1, bestCount = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0, first = -1;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
      if (n > 0 && n < bestCount) { bestCount = n; best = first; }
    }
    for (let x = 0; x < W; x++) {
      let n = 0, first = -1;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
      if (n > 0 && n < bestCount) { bestCount = n; best = first; }
    }
    if (best < 0) return 'dead';
    const y = (best / W) | 0, x = best % W;
    for (const v of [FILLED, EMPTY]) {
      const g2 = grid.slice();
      g2[best] = v;
      const dr = new Uint8Array(H);
      const dc = new Uint8Array(W);
      dr[y] = 1; dc[x] = 1;
      const r = this.dfsFast(g2, nodeBudget, dr, dc);
      if (r === 'solved') { grid.set(g2); return 'solved'; }
      if (r === 'budget') return 'budget';
    }
    return 'dead';
  }

  // Solve one puzzle with deterministic work budgets. Returns {grid, solved}.
  // mode 'cell' = balanced-cell branching (stronger, slower per node),
  // 'fast' = first-unknown-cell branching (cheaper per node).
  solve(nodeBudget, probeWork, mode) {
    const grid = new Int8Array(this.W * this.H);
    if (probeWork) {
      const pr = this.probe(grid, probeWork);
      if (pr === 'solved') return { grid, solved: true };
      if (pr === 'contradiction') return { grid, solved: false };
    }
    const r = mode === 'cell' ? this.dfsCell(grid, nodeBudget) : this.dfsFast(grid, nodeBudget);
    return { grid, solved: r === 'solved' };
  }
}

// Budgets by puzzle size (cells): probe work (line solves) and tier.
// Small puzzles solve in a handful of nodes; the 40-50 tier sometimes needs
// tens of thousands of balanced nodes (a hard draw took 32k); the 60-70 tier
// is search-hard, so its node pool is kept small — the time is better spent
// staying safely inside the 60-second wall for the whole set.
function budgets(cells) {
  if (cells <= 800) return { probeWork: 20000, tier: 'small' };
  if (cells <= 1600) return { probeWork: 50000, tier: 'medsmall' };
  if (cells <= 2500) return { probeWork: 100000, tier: 'medium' };
  return { probeWork: 40000, tier: 'large' };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Node pools shared within a tier (deterministic: node counts are deterministic,
// so the split is identical on every run). A puzzle that solves cheaply leaves
// its tier-mates more nodes; a hard puzzle cannot starve the tier past the pool.
const pools = { small: 10000, medsmall: 20000, medium: 40000, large: 12000 };
const caps = { small: 5000, medsmall: 10000, medium: 32000, large: 4000 };
for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(puzzle);
  const { probeWork, tier } = budgets(puzzle.width * puzzle.height);
  const nodeBudget = Math.max(0, Math.min(caps[tier], pools[tier]));
  const mode = tier === 'medium' ? 'cell' : 'fast';
  const { grid } = solver.solve(nodeBudget, probeWork, mode);
  pools[tier] -= solver.nodes;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
