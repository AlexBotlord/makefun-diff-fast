// A faster drop-in for makefun-diff 1.0.0: the same edit script (Myers's greedy search with make.fun's
// deletion tie-break, common prefix and suffix kept) and the same patch text, computed with typed arrays
// and interned line ids instead of a path object per diagonal.
//
// The search keeps its levels in one Int32Array, reused from one case to the next: level d starts at
// d * (d + 5) / 2 and holds a left guard, the d + 1 diagonals (x + 1, x old lines consumed, or n + 2 for
// "no path") and a right guard. The texts' id arrays end with a sentinel that is equal to no line, so the
// run over equal lines needs no bounds check either. The search stops at the level whose diagonal n - m
// reaches (n, m): that is the only diagonal the end lies on.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const lines = [];
  let start = 0;
  for (;;) {
    const i = text.indexOf('\n', start);
    if (i === -1) break;
    lines.push(text.slice(start, i + 1));
    start = i + 1;
  }
  if (start < text.length) lines.push(text.slice(start));
  return lines;
}

/** A line's hash: its length, its first six characters, its last six and a middle one. */
function hashLine(s) {
  const len = s.length;
  let h = 0x811c9dc5 ^ len;
  const head = len < 6 ? len : 6;
  for (let i = 0; i < head; i++) h = Math.imul(h ^ s.charCodeAt(i), 0x01000193);
  if (len > 6) {
    for (let i = len - 6; i < len; i++) h = Math.imul(h ^ s.charCodeAt(i), 0x01000193);
    if (len > 12) h = Math.imul(h ^ s.charCodeAt(len >> 1), 0x01000193);
  }
  return h;
}

/**
 * Interned ids of both texts' lines, one table per case (nothing is kept from one case to the next).
 * Equal lines get equal ids; each ids array ends with its sentinel, equal to no id.
 */
function internBoth(a, b) {
  const cap = a.length + b.length;
  let size = 1024;
  while (size < cap * 3) size <<= 1;
  const mask = size - 1;
  const table = new Int32Array(size).fill(-1);
  const strings = [];
  const intern = (lines, sentinel) => {
    const len = lines.length;
    const ids = new Int32Array(len + 1);
    for (let i = 0; i < len; i++) {
      const s = lines[i];
      let h = hashLine(s) & mask;
      let idx = table[h];
      while (idx !== -1 && strings[idx] !== s) {
        h = (h + 1) & mask;
        idx = table[h];
      }
      if (idx === -1) {
        idx = strings.length;
        strings.push(s);
        table[h] = idx;
      }
      ids[i] = idx;
    }
    ids[len] = sentinel;
    return ids;
  };
  return [intern(a, -1), intern(b, -2)];
}

/** The levels' one buffer, reused from one case to the next (it only grows). */
let BUF = new Int32Array(1 << 16);

/**
 * The runs of the edit script of A into B, flat [kind, count] pairs, in order. A and B are the ids of
 * the middle lines, each with a sentinel at its end that equals no id (A's and B's sentinels differ).
 */
function editRuns(A, B) {
  const n = A.length - 1;
  const m = B.length - 1;
  const bad = n + 2;
  const n1 = n + 1;
  const m2 = m + 2;
  let buf = BUF;
  buf[0] = bad;
  buf[1] = 1;
  buf[2] = bad;
  if (n === 0 && m === 0) return [];
  const kf = n - m;
  let D = 0;
  search: for (let d = 1; d <= n + m; d++) {
    const off = (d * (d + 5)) >> 1;
    const need = off + d + 3;
    if (need > buf.length) {
      let size = buf.length * 2;
      while (size < need) size *= 2;
      const grown = new Int32Array(size);
      grown.set(buf.subarray(0, off));
      buf = grown;
      BUF = grown;
    }
    const poff = ((d - 1) * (d + 4)) >> 1;
    buf[off] = bad;
    buf[off + d + 2] = bad;
    let k = -d;
    let w = off + 1;
    let j = 0;
    for (; j + 3 <= d; j += 4, k += 8, w += 4) {
      const v0 = buf[poff + j + 0], v1 = buf[poff + j + 1], v2 = buf[poff + j + 2], v3 = buf[poff + j + 3], v4 = buf[poff + j + 4];
      {
        const a = v0 <= n ? v0 : -2;
        const b = v1 <= n1 && v1 - (k) < m2 ? v1 - 1 : -2;
        if (a !== -2 || b !== -2) {
          const mm = (a - b) >> 31;
          let nx = (a & ~mm) | (b & mm);
          let ny = nx - (k);
          if (A[nx] === B[ny]) {
            do {
              nx++;
              ny++;
            } while (A[nx] === B[ny]);
          }
          buf[w] = nx + 1;
        } else buf[w] = bad;
      }
      {
        const a = v1 <= n ? v1 : -2;
        const b = v2 <= n1 && v2 - (k + 2) < m2 ? v2 - 1 : -2;
        if (a !== -2 || b !== -2) {
          const mm = (a - b) >> 31;
          let nx = (a & ~mm) | (b & mm);
          let ny = nx - (k + 2);
          if (A[nx] === B[ny]) {
            do {
              nx++;
              ny++;
            } while (A[nx] === B[ny]);
          }
          buf[w + 1] = nx + 1;
        } else buf[w + 1] = bad;
      }
      {
        const a = v2 <= n ? v2 : -2;
        const b = v3 <= n1 && v3 - (k + 4) < m2 ? v3 - 1 : -2;
        if (a !== -2 || b !== -2) {
          const mm = (a - b) >> 31;
          let nx = (a & ~mm) | (b & mm);
          let ny = nx - (k + 4);
          if (A[nx] === B[ny]) {
            do {
              nx++;
              ny++;
            } while (A[nx] === B[ny]);
          }
          buf[w + 2] = nx + 1;
        } else buf[w + 2] = bad;
      }
      {
        const a = v3 <= n ? v3 : -2;
        const b = v4 <= n1 && v4 - (k + 6) < m2 ? v4 - 1 : -2;
        if (a !== -2 || b !== -2) {
          const mm = (a - b) >> 31;
          let nx = (a & ~mm) | (b & mm);
          let ny = nx - (k + 6);
          if (A[nx] === B[ny]) {
            do {
              nx++;
              ny++;
            } while (A[nx] === B[ny]);
          }
          buf[w + 3] = nx + 1;
        } else buf[w + 3] = bad;
      }
    }
    for (; j <= d; j++, k += 2, w++) {
      const v1 = buf[poff + j];
      const v2 = buf[poff + j + 1];
      const a = v1 <= n ? v1 : -2;
      const b = v2 <= n1 && v2 - k < m2 ? v2 - 1 : -2;
      if (a !== -2 || b !== -2) {
        const mm = (a - b) >> 31;
        let nx = (a & ~mm) | (b & mm);
        let ny = nx - k;
        if (A[nx] === B[ny]) {
          do {
            nx++;
            ny++;
          } while (A[nx] === B[ny]);
        }
        buf[w] = nx + 1;
      } else buf[w] = bad;
    }
    if (((kf + d) & 1) === 0 && kf >= -d && kf <= d) {
      const jf = (kf + d) >> 1;
      if (buf[off + 1 + jf] === n1) {
        D = d;
        break search;
      }
    }
  }
  // Backtrack: the predecessor of the path at level d and diagonal k is the one the same rule picks.
  const rev = [];
  let x = n;
  let y = m;
  for (let d = D; d >= 1; d--) {
    const k = x - y;
    const j = (k + d) >> 1;
    const poff = ((d - 1) * (d + 4)) >> 1;
    const v1 = buf[poff + j];
    const v2 = buf[poff + j + 1];
    const a = v1 <= n ? v1 : -2;
    const b = v2 <= n1 && v2 - k < m2 ? v2 - 1 : -2;
    const del = a >= b;
    const snake = del ? x - a : x - b;
    if (snake > 0) {
      x -= snake;
      y -= snake;
      rev.push(KEEP, snake);
    }
    if (del) {
      x--;
      rev.push(DELETE, 1);
    } else {
      y--;
      rev.push(INSERT, 1);
    }
  }
  if (x > 0) rev.push(KEEP, x);
  const runs = new Int32Array(rev.length);
  for (let i = 0, j = rev.length - 2; i < rev.length; i += 2, j -= 2) {
    runs[i] = rev[j];
    runs[i + 1] = rev[j + 1];
  }
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.charCodeAt(line.length - 1) === 10 ? op + line : op + line + '\n%\n';
}

/** make.fun's own patch of input.old into input.new. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;
  const ids = internBoth(a, b);
  const idsA = ids[0];
  const idsB = ids[1];
  let prefix = 0;
  while (prefix < n && prefix < m && idsA[prefix] === idsB[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && idsA[n - 1 - suffix] === idsB[m - 1 - suffix]) suffix++;
  const midA = new Int32Array(n - suffix - prefix + 1);
  midA.set(idsA.subarray(prefix, n - suffix));
  midA[midA.length - 1] = -1;
  const midB = new Int32Array(m - suffix - prefix + 1);
  midB.set(idsB.subarray(prefix, m - suffix));
  midB[midB.length - 1] = -2;
  return build(a, b, n, m, prefix, suffix, editRuns(midA, midB));
}

/** The patch, from the runs: the prefix, the middle script and the suffix. */
function build(a, b, n, m, prefix, suffix, midRuns) {
  const runs = [];
  if (prefix > 0) runs.push(KEEP, prefix);
  for (let i = 0; i < midRuns.length; i += 2) runs.push(midRuns[i], midRuns[i + 1]);
  if (suffix > 0) runs.push(KEEP, suffix);

  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < runs.length; i += 2) {
    const kind = runs[i];
    const count = runs[i + 1];
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    let c = changes.length > 0 ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DELETE) {
      c.dels += count;
      o += count;
      deleted += count;
    } else {
      c.ins += count;
      p += count;
      inserted += count;
    }
  }

  const hunks = [];
  for (let i = 0; i < changes.length; i++) {
    const c = changes[i];
    const h = hunks.length > 0 ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [FORMAT + ' old=' + n + ' new=' + m + ' hunks=' + hunks.length + ' deleted=' + deleted + ' inserted=' + inserted + '\n'];
  for (let hi = 0; hi < hunks.length; hi++) {
    const h = hunks[hi];
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push('@ ' + (oldStart + 1) + ' ' + (oldEnd - oldStart) + ' ' + (newStart + 1) + ' ' + (newEnd - newStart) + '\n');
    let at = oldStart;
    for (let ci = 0; ci < h.length; ci++) {
      const c = h[ci];
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}
