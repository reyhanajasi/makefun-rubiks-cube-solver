import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
// Dev solver for rubiks-cube-solver-01: own implementation of Kociemba two-phase.
// Coordinate definitions follow the standard scheme (twist/flip/FRtoBR/URFtoDLF/URtoDF/URtoUL/UBtoDF).
// All tables are built at runtime; search budgets are node counts, never the clock.

// ---------------------------------------------------------------- combinatorics
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function cnk(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = 0; i < k; i++) { s = (s * (n - i)) / (i + 1); }
  return s;
}
// rank of sorted positions p[0]<...<p[k-1] among n: sum C(p[i], i+1)
function combRank(pos, k) {
  let r = 0;
  for (let i = 0; i < k; i++) r += cnk(pos[i], i + 1);
  return r;
}
// inverse: positions of combination rank r (k positions among n), ascending
function combUnrank(r, n, k) {
  const pos = new Array(k);
  for (let i = k - 1; i >= 0; i--) {
    let p = i; // smallest possible
    // largest p with C(p, i+1) <= r
    while (cnk(p + 1, i + 1) <= r) p++;
    pos[i] = p;
    r -= cnk(p, i + 1);
  }
  return pos;
}
// Lehmer rank of permutation v[0..k-1] of 0..k-1
function permRank(v, k) {
  let r = 0;
  const used = new Array(k).fill(false);
  for (let i = 0; i < k; i++) {
    let c = 0;
    for (let j = 0; j < v[i]; j++) if (!used[j]) c++;
    r += c * FACT[k - 1 - i];
    used[v[i]] = true;
  }
  return r;
}
function permUnrank(r, k) {
  const v = new Array(k);
  const avail = [];
  for (let i = 0; i < k; i++) avail.push(i);
  for (let i = 0; i < k; i++) {
    const f = FACT[k - 1 - i];
    const q = (r / f) | 0;
    r -= q * f;
    v[i] = avail.splice(q, 1)[0];
  }
  return v;
}

// ---------------------------------------------------------------- cube model
// Faces U R F D L B = 0..5. Corners URF UFL ULB UBR DFR DLF DBL DRB = 0..7.
// Edges UR UF UL UB DR DF DL DB FR FL BL BR = 0..11.
const FACES = 'URFDLB';
// Basic quarter-turns: cp[to] = cubie previously at cp[to]; co[to] added mod 3. Same for edges mod 2.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
// compose: apply A then B. out.cp[to] = A.cp[B.cp[to]]; out.co[to] = (A.co[B.cp[to]] + B.co[to]) % 3
function composeMove(A, B) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { const f = B.cp[to]; cp[to] = A.cp[f]; co[to] = (A.co[f] + B.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const f = B.ep[to]; ep[to] = A.ep[f]; eo[to] = (A.eo[f] + B.eo[to]) % 2; }
  return { cp, co, ep, eo };
}
const IDMOVE = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
// 18 moves: m = face*3 + power (0 quarter, 1 half, 2 counter-quarter)
const MOVES = [];
for (let f = 0; f < 6; f++) {
  let cur = IDMOVE;
  for (let p = 0; p < 3; p++) { cur = composeMove(cur, BASIC[f]); MOVES.push(cur); }
}
// inverse position permutations: invCp[m][p] = new position of cubie previously at p
const INVCP = MOVES.map((mv) => { const inv = new Array(8); for (let to = 0; to < 8; to++) inv[mv.cp[to]] = to; return inv; });
const INVEP = MOVES.map((mv) => { const inv = new Array(12); for (let to = 0; to < 12; to++) inv[mv.ep[to]] = to; return inv; });
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Facelet layout (Kociemba order U,R,F,D,L,B, 9 facelets each, row-major as seen from outside).
const fIdx = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fIdx('U', 9), fIdx('R', 1), fIdx('F', 3)], [fIdx('U', 7), fIdx('F', 1), fIdx('L', 3)],
  [fIdx('U', 1), fIdx('L', 1), fIdx('B', 3)], [fIdx('U', 3), fIdx('B', 1), fIdx('R', 3)],
  [fIdx('D', 3), fIdx('F', 9), fIdx('R', 7)], [fIdx('D', 1), fIdx('L', 9), fIdx('F', 7)],
  [fIdx('D', 7), fIdx('B', 9), fIdx('L', 7)], [fIdx('D', 9), fIdx('R', 9), fIdx('B', 7)],
];
const EDGE_FACELET = [
  [fIdx('U', 6), fIdx('R', 2)], [fIdx('U', 8), fIdx('F', 2)], [fIdx('U', 4), fIdx('L', 2)], [fIdx('U', 2), fIdx('B', 2)],
  [fIdx('D', 6), fIdx('R', 8)], [fIdx('D', 2), fIdx('F', 8)], [fIdx('D', 4), fIdx('L', 8)], [fIdx('D', 8), fIdx('B', 8)],
  [fIdx('F', 6), fIdx('R', 4)], [fIdx('F', 4), fIdx('L', 6)], [fIdx('B', 6), fIdx('L', 4)], [fIdx('B', 4), fIdx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

class Cube {
  constructor() {
    this.cp = [0, 1, 2, 3, 4, 5, 6, 7]; this.co = [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]; this.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }
  applyMove(m) {
    const mv = MOVES[m];
    const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
    for (let to = 0; to < 8; to++) { const fr = mv.cp[to]; cp[to] = this.cp[fr]; co[to] = (this.co[fr] + mv.co[to]) % 3; }
    for (let to = 0; to < 12; to++) { const fr = mv.ep[to]; ep[to] = this.ep[fr]; eo[to] = (this.eo[fr] + mv.eo[to]) % 2; }
    this.cp = cp; this.co = co; this.ep = ep; this.eo = eo;
    return this;
  }
  isSolved() {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }
  toFacelets() {
    const out = new Array(54);
    for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
    for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + this.co[i]) % 3]] = CORNER_COLOR[this.cp[i]][n];
    for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + this.eo[i]) % 2]] = EDGE_COLOR[this.ep[i]][n];
    return out.join('');
  }
  static fromFacelets(s) {
    if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
    for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
    const c = new Cube();
    const seenC = new Set();
    for (let i = 0; i < 8; i++) {
      let ori = 0;
      while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
      if (ori === 3) return null;
      const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
      const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
      const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
      if (j < 0 || seenC.has(j)) return null;
      seenC.add(j);
      c.cp[i] = j; c.co[i] = ori;
    }
    const seenE = new Set();
    for (let i = 0; i < 12; i++) {
      const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
      let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
      let o = 0;
      if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
      if (j < 0 || seenE.has(j)) return null;
      seenE.add(j);
      c.ep[i] = j; c.eo[i] = o;
    }
    if (c.toFacelets() !== s) return null;
    return c;
  }
}

// ---------------------------------------------------------------- coordinates
// twist: base-3 of co[0..6]; flip: base-2 of eo[0..10].
function twistOf(co) { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + co[i]; return v; }
function flipOf(eo) { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + eo[i]; return v; }
// generic edge-position coordinate for a set of edge ids [lo..hi] among 12 positions.
function edgePosIndex(ep, lo, hi) {
  const k = hi - lo + 1;
  const pos = [], vals = [];
  for (let p = 0; p < 12; p++) {
    const e = ep[p];
    if (e >= lo && e <= hi) { pos.push(p); vals.push(e - lo); }
  }
  return combRank(pos, k) * FACT[k] + permRank(vals, k);
}
function cornerPosIndex(cp, lo, hi) {
  const k = hi - lo + 1;
  const pos = [], vals = [];
  for (let p = 0; p < 8; p++) {
    const e = cp[p];
    if (e >= lo && e <= hi) { pos.push(p); vals.push(e - lo); }
  }
  return combRank(pos, k) * FACT[k] + permRank(vals, k);
}
// decode an edge-position index into positions + relative values
function edgePosDecode(idx, lo, hi) {
  const k = hi - lo + 1;
  const pr = idx % FACT[k];
  const cr = (idx / FACT[k]) | 0;
  return { pos: combUnrank(cr, 12, k), vals: permUnrank(pr, k) };
}
function cornerPosDecode(idx, lo, hi) {
  const k = hi - lo + 1;
  const pr = idx % FACT[k];
  const cr = (idx / FACT[k]) | 0;
  return { pos: combUnrank(cr, 8, k), vals: permUnrank(pr, k) };
}
function coordsOf(c) {
  return {
    twist: twistOf(c.co),
    flip: flipOf(c.eo),
    frtobr: edgePosIndex(c.ep, 8, 11),
    urftodlf: cornerPosIndex(c.cp, 0, 5),
    urtodf: edgePosIndex(c.ep, 0, 5),
    urtoul: edgePosIndex(c.ep, 0, 2),
    ubtodf: edgePosIndex(c.ep, 3, 5),
    parity: (() => { let s = 0; for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (c.cp[j] > c.cp[i]) s++; return s % 2; })(),
  };
}

// ---------------------------------------------------------------- move tables
const N_TWIST = 2187, N_FLIP = 2048, N_FRTOBR = 11880, N_SLICE = 495, N_SLICE2 = 24;
const N_URFTODLF = 20160, N_URTODF = 20160, N_URTOUL = 1320, N_UBTODF = 1320;
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U U2 U' R2 F2 D D2 D' L2 B2
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
// after a move of face f, allowed next faces: all but f and (f-3 when f>=3)
const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const out = [];
  for (let face = 0; face < 6; face++) if (last === 6 || (face !== last && face !== last - 3)) for (let p = 0; p < 3; p++) out.push(face * 3 + p);
  return out;
});
const NEXT2 = Array.from({ length: 7 }, (_, last) => MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3)));
// parity after a move: quarter turns flip corner parity, half turns keep it
const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];

const T = {};
function buildTables() {
  if (T.ready) return T;
  // twist move table: decode co[0..6], apply move, re-encode
  T.twist = new Uint16Array(N_TWIST * 18);
  {
    const co = new Array(8);
    for (let t = 0; t < N_TWIST; t++) {
      let x = t, sum = 0;
      for (let i = 6; i >= 0; i--) { co[i] = x % 3; sum += co[i]; x = (x / 3) | 0; }
      co[7] = (3 - (sum % 3)) % 3;
      for (let m = 0; m < 18; m++) {
        const mv = MOVES[m];
        let v = 0;
        for (let to = 0; to < 7; to++) v = 3 * v + ((co[mv.cp[to]] + mv.co[to]) % 3);
        T.twist[t * 18 + m] = v;
      }
    }
  }
  // flip move table
  T.flip = new Uint16Array(N_FLIP * 18);
  {
    const eo = new Array(12);
    for (let f = 0; f < N_FLIP; f++) {
      let x = f, sum = 0;
      for (let i = 10; i >= 0; i--) { eo[i] = x % 2; sum += eo[i]; x = (x / 2) | 0; }
      eo[11] = sum % 2;
      for (let m = 0; m < 18; m++) {
        const mv = MOVES[m];
        let v = 0;
        for (let to = 0; to < 11; to++) v = 2 * v + ((eo[mv.ep[to]] + mv.eo[to]) % 2);
        T.flip[f * 18 + m] = v;
      }
    }
  }
  // slice move table (495): positions of the 4 middle edges only
  T.slice = new Uint16Array(N_SLICE * 18);
  for (let s = 0; s < N_SLICE; s++) {
    const pos = combUnrank(s, 12, 4);
    for (let m = 0; m < 18; m++) {
      const np = pos.map((p) => INVEP[m][p]).sort((a, b) => a - b);
      T.slice[s * 18 + m] = combRank(np, 4);
    }
  }
  // slice-perm move table (24): permutation of the 4 middle edges, representative sliceCoord 0
  T.slicePerm = new Uint8Array(N_SLICE2 * 18);
  for (let sp = 0; sp < N_SLICE2; sp++) {
    const vals = permUnrank(sp, 4); // edge values (relative 0..3) in position order, positions 8..11
    for (let m = 0; m < 18; m++) {
      // new position of each of the 4 edges, then sort by new position
      const items = [];
      for (let i = 0; i < 4; i++) items.push([INVEP[m][8 + i], vals[i]]);
      items.sort((a, b) => a[0] - b[0]);
      T.slicePerm[sp * 18 + m] = permRank(items.map((it) => it[1]), 4);
    }
  }
  // FRtoBR move table (11880): positions + permutation of edges 8..11
  T.frtobr = new Uint16Array(N_FRTOBR * 18);
  for (let i = 0; i < N_FRTOBR; i++) {
    const { pos, vals } = edgePosDecode(i, 8, 11);
    for (let m = 0; m < 18; m++) {
      const items = [];
      for (let j = 0; j < 4; j++) items.push([INVEP[m][pos[j]], vals[j]]);
      items.sort((a, b) => a[0] - b[0]);
      T.frtobr[i * 18 + m] = combRank(items.map((it) => it[0]), 4) * 24 + permRank(items.map((it) => it[1]), 4);
    }
  }
  // URFtoDLF move table (20160): positions + permutation of corners 0..5
  T.urftodlf = new Uint16Array(N_URFTODLF * 18);
  for (let i = 0; i < N_URFTODLF; i++) {
    const { pos, vals } = cornerPosDecode(i, 0, 5);
    for (let m = 0; m < 18; m++) {
      const items = [];
      for (let j = 0; j < 6; j++) items.push([INVCP[m][pos[j]], vals[j]]);
      items.sort((a, b) => a[0] - b[0]);
      T.urftodlf[i * 18 + m] = combRank(items.map((it) => it[0]), 6) * 720 + permRank(items.map((it) => it[1]), 6);
    }
  }
  // URtoDF move table (20160 x 10 phase-2 moves): positions + permutation of edges 0..5.
  // Valid only for states after phase 1 (edges 0..5 among positions 0..7) and phase-2 moves.
  T.urtodf = new Uint16Array(N_URTODF * 10);
  for (let i = 0; i < N_URTODF; i++) {
    const { pos, vals } = edgePosDecode(i, 0, 5);
    for (let k = 0; k < 10; k++) {
      const m = MOVES2[k];
      const items = [];
      for (let j = 0; j < 6; j++) items.push([INVEP[m][pos[j]], vals[j]]);
      items.sort((a, b) => a[0] - b[0]);
      T.urtodf[i * 10 + k] = combRank(items.map((it) => it[0]), 6) * 720 + permRank(items.map((it) => it[1]), 6);
    }
  }
  // URtoUL / UBtoDF move tables (1320 x 18)
  T.urtoul = new Uint16Array(N_URTOUL * 18);
  T.ubtodf = new Uint16Array(N_UBTODF * 18);
  for (let i = 0; i < N_URTOUL; i++) {
    const { pos, vals } = edgePosDecode(i, 0, 2);
    for (let m = 0; m < 18; m++) {
      const items = [];
      for (let j = 0; j < 3; j++) items.push([INVEP[m][pos[j]], vals[j]]);
      items.sort((a, b) => a[0] - b[0]);
      T.urtoul[i * 18 + m] = combRank(items.map((it) => it[0]), 3) * 6 + permRank(items.map((it) => it[1]), 3);
    }
  }
  for (let i = 0; i < N_UBTODF; i++) {
    const { pos, vals } = edgePosDecode(i, 3, 5);
    for (let m = 0; m < 18; m++) {
      const items = [];
      for (let j = 0; j < 3; j++) items.push([INVEP[m][pos[j]], vals[j]]);
      items.sort((a, b) => a[0] - b[0]);
      T.ubtodf[i * 18 + m] = combRank(items.map((it) => it[0]), 3) * 6 + permRank(items.map((it) => it[1]), 3);
    }
  }
  // merge table: (urtoul<336, ubtodf<336) -> urtodf index, or -1 on collision
  T.merge = new Int32Array(336 * 336);
  for (let x = 0; x < 336; x++) {
    const a = edgePosDecode(x, 0, 2);
    for (let y = 0; y < 336; y++) {
      const b = edgePosDecode(y, 3, 5);
      const ep = new Array(12).fill(-1);
      let bad = false;
      for (let j = 0; j < 3; j++) { if (ep[a.pos[j]] !== -1) bad = true; ep[a.pos[j]] = a.vals[j]; }
      for (let j = 0; j < 3; j++) { if (ep[b.pos[j]] !== -1) bad = true; ep[b.pos[j]] = b.vals[j] + 3; }
      if (bad) { T.merge[x * 336 + y] = -1; continue; }
      T.merge[x * 336 + y] = edgePosIndex(ep, 0, 5);
    }
  }
  T.ready = true;
  return T;
}

// ---------------------------------------------------------------- pruning tables (BFS)
function bfsPrune(size, moves, next, maxDepth, origin = 0) {
  const table = new Uint8Array(size).fill(255);
  table[origin] = 0;
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  queue[tail++] = origin;
  while (head < tail) {
    const i = queue[head++];
    const d = table[i];
    if (d >= maxDepth) continue;
    for (let k = 0; k < moves.length; k++) {
      const j = next(i, moves[k]);
      if (table[j] === 255) { table[j] = d + 1; queue[tail++] = j; }
    }
  }
  return table;
}
function buildPruning() {
  buildTables();
  if (T.pruningReady) return T;
  const all18 = Array.from({ length: 18 }, (_, m) => m);
  // sliceFlip: index = flip*495 + slice
  // Origin is (flip 0, slice 494): slice 494 = middle edges at positions 8..11, i.e. subgroup G1.
  // (In this encoding combRank({8,9,10,11}) = 494, not 0.)
  T.sliceFlip = bfsPrune(N_FLIP * N_SLICE, all18, (i, m) => {
    const slice = i % N_SLICE, flip = (i / N_SLICE) | 0;
    return T.flip[flip * 18 + m] * N_SLICE + T.slice[slice * 18 + m];
  }, 30, 494);
  // sliceTwist: index = twist*495 + slice
  T.sliceTwist = bfsPrune(N_TWIST * N_SLICE, all18, (i, m) => {
    const slice = i % N_SLICE, twist = (i / N_SLICE) | 0;
    return T.twist[twist * 18 + m] * N_SLICE + T.slice[slice * 18 + m];
  }, 30, 494);
  // phase-2 tables: index = (coord*24 + slicePerm)*2 + parity ; moves = phase-2 (index k into MOVES2)
  T.sliceURtoDFParity = bfsPrune(N_URTODF * N_SLICE2 * 2, MOVES2.map((_, k) => k), (i, k) => {
    const parity = i % 2, slicePerm = ((i / 2) | 0) % N_SLICE2, c = ((i / 2 / N_SLICE2) | 0);
    return (T.urtodf[c * 10 + k] * N_SLICE2 + T.slicePerm[slicePerm * 18 + MOVES2[k]]) * 2 + PARITY_MOVE[parity][MOVES2[k]];
  }, 18);
  T.sliceURFtoDLFParity = bfsPrune(N_URFTODLF * N_SLICE2 * 2, MOVES2.map((_, k) => k), (i, k) => {
    const parity = i % 2, slicePerm = ((i / 2) | 0) % N_SLICE2, c = ((i / 2 / N_SLICE2) | 0);
    return (T.urftodlf[c * 18 + MOVES2[k]] * N_SLICE2 + T.slicePerm[slicePerm * 18 + MOVES2[k]]) * 2 + PARITY_MOVE[parity][MOVES2[k]];
  }, 18);
  T.pruningReady = true;
  return T;
}



// ---------------------------------------------------------------- distances
function dist1Of(flip, twist, slice) {
  const a = T.sliceFlip[flip * N_SLICE + slice];
  const b = T.sliceTwist[twist * N_SLICE + slice];
  return a > b ? a : b;
}
function dist2Of(urtodf, urftodlf, slicePerm, parity) {
  const a = T.sliceURtoDFParity[(urtodf * N_SLICE2 + slicePerm) * 2 + parity];
  const b = T.sliceURFtoDLFParity[(urftodlf * N_SLICE2 + slicePerm) * 2 + parity];
  return a > b ? a : b;
}

// ---------------------------------------------------------------- search v1: interleaved (baseline structure, own code)
// Phase 1 by iterative deepening; for each phase-1 solution found, phase 2 is
// tried immediately for a shorter total. Node-count budgets only, never the clock.
const S = {
  path: new Int8Array(64),
  best: null, bestLen: 99, spent: 0, budget: 0, stop: false,
  stats: { p1nodes: 0, p2nodes: 0, p1sols: 0, p2attempts: 0, p2aborts: 0 },
  flip0: 0, twist0: 0, slice0: 0, urftodlf0: 0, urtoul0: 0, ubtodf0: 0, frtobr0: 0, parity0: 0,
  phase2Cap: 0, targetLen: 0,
};

function phase2(depth, togo, urtodf, urftodlf, slicePerm, parity, last, capLeft) {
  if (++S.spent > S.budget) { S.stop = true; return false; }
  S.stats.p2nodes++;
  if (capLeft !== undefined && --capLeft < 0) { S.stats.p2aborts++; return false; }
  if (togo === 0) return dist2Of(urtodf, urftodlf, slicePerm, parity) === 0;
  if (dist2Of(urtodf, urftodlf, slicePerm, parity) > togo) return false;
  const next = NEXT2[last];
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    S.path[depth] = m;
    if (phase2(depth + 1, togo - 1,
      T.urtodf[urtodf * 10 + MOVES2_IDX[m]],
      T.urftodlf[urftodlf * 18 + m],
      T.slicePerm[slicePerm * 18 + m],
      PARITY_MOVE[parity][m], (m / 3) | 0, capLeft)) return true;
    if (S.stop) return false;
  }
  return false;
}

const MOVES2_IDX = new Int8Array(18).fill(-1);
for (let k = 0; k < 10; k++) MOVES2_IDX[MOVES2[k]] = k;

function startPhase2(d1) {
  let urftodlf = S.urftodlf0, frtobr = S.frtobr0, parity = S.parity0;
  let urtoul = S.urtoul0, ubtodf = S.ubtodf0;
  for (let i = 0; i < d1; i++) {
    const m = S.path[i];
    urftodlf = T.urftodlf[urftodlf * 18 + m];
    frtobr = T.frtobr[frtobr * 18 + m];
    parity = PARITY_MOVE[parity][m];
    urtoul = T.urtoul[urtoul * 18 + m];
    ubtodf = T.ubtodf[ubtodf * 18 + m];
  }
  if (urtoul >= 336 || ubtodf >= 336) return;
  const urtodf = T.merge[urtoul * 336 + ubtodf];
  if (urtodf === undefined || urtodf < 0) return;
  const slicePerm = frtobr % N_SLICE2;
  const last = d1 === 0 ? 6 : (S.path[d1 - 1] / 3) | 0;
  const d2min = dist2Of(urtodf, urftodlf, slicePerm, parity);
  S.stats.p1sols++;
  for (let d2 = d2min; d1 + d2 < S.bestLen; d2++) {
    S.stats.p2attempts++;
    const cap = S.phase2Cap > 0 ? S.phase2Cap : undefined;
    if (phase2(d1, d2, urtodf, urftodlf, slicePerm, parity, last, cap)) {
      S.best = Array.from(S.path.subarray(0, d1 + d2));
      S.bestLen = d1 + d2;
      if (S.bestLen <= S.targetLen) S.stop = true;
      return;
    }
    if (S.stop) return;
  }
}

function phase1(depth, togo, flip, twist, slice, last) {
  if (++S.spent > S.budget) { S.stop = true; return; }
  S.stats.p1nodes++;
  if (togo === 0) {
    if (dist1Of(flip, twist, slice) === 0 && (depth === 0 || !IN_MOVES2[S.path[depth - 1]])) startPhase2(depth);
    return;
  }
  if (dist1Of(flip, twist, slice) > togo) return;
  const next = NEXT1[last];
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    S.path[depth] = m;
    phase1(depth + 1, togo - 1,
      T.flip[flip * 18 + m],
      T.twist[twist * 18 + m],
      T.slice[slice * 18 + m],
      (m / 3) | 0);
    if (S.stop) return;
  }
}

/**
 * Solve one cube. opts: {maxLength, budget (nodes), targetLen, phase2Cap}.
 */
function solveCube(cube, opts = {}) {
  buildTables(); buildPruning();
  const c = coordsOf(cube);
  S.flip0 = c.flip; S.twist0 = c.twist; S.slice0 = (c.frtobr / N_SLICE2) | 0;
  S.urftodlf0 = c.urftodlf; S.urtoul0 = c.urtoul; S.ubtodf0 = c.ubtodf;
  S.frtobr0 = c.frtobr; S.parity0 = c.parity;
  S.best = null; S.bestLen = (opts.maxLength ?? 22) + 1;
  S.spent = 0; S.budget = opts.budget ?? 20000000;
  S.stop = false; S.targetLen = opts.targetLen ?? 0;
  S.phase2Cap = opts.phase2Cap ?? 0;
  S.stats = { p1nodes: 0, p2nodes: 0, p1sols: 0, p2attempts: 0, p2aborts: 0 };
  const d1min = dist1Of(c.flip, c.twist, S.slice0);
  for (let d1 = d1min; d1 < S.bestLen && !S.stop; d1++) {
    phase1(0, d1, c.flip, c.twist, S.slice0, 6);
  }
  return { moves: S.best, nodes: Math.min(S.spent, S.budget), stats: { ...S.stats }, bestLen: S.bestLen };
}


// ---------------------------------------------------------------- driver
// Reads every /input/<id>/cube.txt and writes /output/<id>/solution.txt.
// Budgets are node counts only: one pool for the whole run, each cube gets an
// equal share of what is left, so unused nodes roll over to the harder cubes.
// Deterministic: shares depend only on node counts, never on the clock.
// No randomness, no network, no files outside /input and /output are read.

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildTables();
buildPruning();

const TOTAL_NODES = 200000000;
let pool = TOTAL_NODES;
const ids = readdirSync(I).sort();
let remaining = ids.length;
for (const id of ids) {
  const share = Math.floor(pool / remaining);
  let moves = null;
  try {
    const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    const cube = Cube.fromFacelets(text);
    if (cube !== null) {
      const r = solveCube(cube, { maxLength: 22, budget: share, targetLen: 16 });
      moves = r.moves;
      pool -= Math.min(r.nodes, share);
    }
  } catch {
    moves = null;
  }
  remaining -= 1;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
}
