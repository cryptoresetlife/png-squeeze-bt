// Deflate tables, Huffman code construction, dynamic-block header sizing and the bit writer.

export const LEN_SYM = new Uint16Array(259);
export const LEN_EXTRA = new Uint8Array(259);
export const LEN_BASE = new Uint16Array(29);
export const LEN_EBITS = new Uint8Array(29);
export const DIST_BASE = new Uint16Array(30);
export const DIST_EBITS = new Uint8Array(30);
const DCODE = new Uint8Array(512);
{
  let len = 3;
  for (let s = 0; s < 28; s++) {
    const eb = s < 8 ? 0 : (s - 4) >> 2;
    LEN_BASE[s] = len;
    LEN_EBITS[s] = eb;
    for (let k = 0; k < 1 << eb && len < 258; k++, len++) {
      LEN_SYM[len] = 257 + s;
      LEN_EXTRA[len] = eb;
    }
  }
  LEN_BASE[28] = 258;
  LEN_EBITS[28] = 0;
  LEN_SYM[258] = 285;
  LEN_EXTRA[258] = 0;
  let d = 1;
  for (let s = 0; s < 30; s++) {
    const eb = s < 4 ? 0 : (s - 2) >> 1;
    DIST_BASE[s] = d;
    DIST_EBITS[s] = eb;
    d += 1 << eb;
  }
  for (let s = 0; s < 30; s++) {
    const lo = DIST_BASE[s];
    const hi = lo + (1 << DIST_EBITS[s]);
    for (let v = lo; v < hi; v++) {
      if (v <= 256) DCODE[v - 1] = s;
      else if (((v - 1) & 127) === 0) DCODE[256 + ((v - 1) >> 7)] = s;
    }
  }
}
/** The distance symbol of distance d (1 to 32768). */
export function dsym(d) {
  return d <= 256 ? DCODE[d - 1] : DCODE[256 + ((d - 1) >> 7)];
}
export { DCODE };

const srt = new Int32Array(600);
const nodeW = new Float64Array(600);
const nodeP = new Int32Array(600);
const depthBuf = new Uint8Array(600);

/**
 * Length-limited Huffman code lengths for freq[0, n) into lens[0, n). Symbols of frequency 0 get length 0; a lone
 * used symbol gets length 1.
 */
export function buildLengths(freq, n, limit, lens) {
  let m = 0;
  for (let i = 0; i < n; i++) {
    lens[i] = 0;
    if (freq[i] > 0) srt[m++] = i;
  }
  if (m === 0) return;
  if (m === 1) {
    lens[srt[0]] = 1;
    return;
  }
  // Insertion sort by (freq, index): m is at most 288 and mostly few.
  for (let i = 1; i < m; i++) {
    const v = srt[i];
    const f = freq[v];
    let j = i - 1;
    while (j >= 0 && freq[srt[j]] > f) {
      srt[j + 1] = srt[j];
      j--;
    }
    srt[j + 1] = v;
  }
  // Two-queue Huffman: leaves 0..m-1, internal nodes m..2m-2.
  for (let i = 0; i < m; i++) nodeW[i] = freq[srt[i]];
  let a = 0;
  let b = m;
  let next = m;
  while (next < 2 * m - 1) {
    let x;
    let y;
    if (a < m && (b >= next || nodeW[a] <= nodeW[b])) x = a++;
    else x = b++;
    if (a < m && (b >= next || nodeW[a] <= nodeW[b])) y = a++;
    else y = b++;
    nodeW[next] = nodeW[x] + nodeW[y];
    nodeP[x] = next;
    nodeP[y] = next;
    next++;
  }
  const root = 2 * m - 2;
  depthBuf[root] = 0;
  let over = false;
  for (let i = root - 1; i >= 0; i--) {
    const d = depthBuf[nodeP[i]] + 1;
    depthBuf[i] = d;
    if (i < m) {
      if (d > limit) over = true;
      lens[srt[i]] = d;
    }
  }
  if (!over) return;
  // Clamp, then repair Kraft's sum by lengthening the deepest codes still under the limit.
  let kraft = 0;
  const full = 2 ** limit;
  for (let i = 0; i < m; i++) {
    const s = srt[i];
    if (lens[s] > limit) lens[s] = limit;
    kraft += 2 ** (limit - lens[s]);
  }
  while (kraft > full) {
    // The least frequent symbol with a length under the limit: srt is ascending by frequency.
    let done = false;
    for (let l = limit - 1; l >= 1 && !done; l--) {
      for (let i = 0; i < m; i++) {
        const s = srt[i];
        if (lens[s] === l) {
          lens[s] = l + 1;
          kraft -= 2 ** (limit - l - 1);
          done = true;
          break;
        }
      }
    }
  }
  // Spend exactly what is left, so the code is complete: the deepest codes first (their steps are the smallest),
  // the most frequent of a depth first. What is left is always a multiple of the step at the depth in turn.
  let short = full - kraft;
  for (let l = limit; l >= 2 && short > 0; l--) {
    const step = 2 ** (limit - l);
    for (let i = m - 1; i >= 0 && short >= step; i--) {
      const s = srt[i];
      if (lens[s] === l) {
        lens[s] = l - 1;
        short -= step;
      }
    }
  }
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
const seq = new Uint8Array(320);
const clFreq = new Int32Array(19);
const clLens = new Uint8Array(19);
const rleSym = new Uint8Array(320);
const rleExt = new Uint8Array(320);

/** Run-length encodes seq[0, n) into rleSym/rleExt with the given repeat codes allowed; returns the count. */
function rle(n, use16, use17, use18) {
  let k = 0;
  for (let i = 0; i < n; ) {
    const v = seq[i];
    let run = 1;
    while (i + run < n && seq[i + run] === v) run++;
    i += run;
    if (v === 0) {
      while (run >= 11 && use18) {
        const c = run > 138 ? 138 : run;
        rleSym[k] = 18;
        rleExt[k++] = c - 11;
        run -= c;
      }
      while (run >= 3 && use17) {
        const c = run > 10 ? 10 : run;
        rleSym[k] = 17;
        rleExt[k++] = c - 3;
        run -= c;
      }
    } else if (use16 && run >= 4) {
      rleSym[k] = v;
      rleExt[k++] = 0;
      run--;
      while (run >= 3) {
        const c = run > 6 ? 6 : run;
        rleSym[k] = 16;
        rleExt[k++] = c - 3;
        run -= c;
      }
    }
    while (run-- > 0) {
      rleSym[k] = v;
      rleExt[k++] = 0;
    }
  }
  return k;
}

/** Bits of the dynamic header for these code lengths; with `w`, writes it (after BFINAL and BTYPE). */
export function headerBits(ll, d, w = null, quick = false) {
  let hlit = 286;
  while (hlit > 257 && ll[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && d[hdist - 1] === 0) hdist--;
  const n = hlit + hdist;
  for (let i = 0; i < hlit; i++) seq[i] = ll[i];
  for (let i = 0; i < hdist; i++) seq[hlit + i] = d[i];
  let best = Infinity;
  let bestMode = 0;
  // A quick answer weighs only the form with every repeat code allowed: an estimate, a little high at times.
  for (let mode = quick ? 7 : 0; mode < 8; mode++) {
    const k = rle(n, (mode & 1) !== 0, (mode & 2) !== 0, (mode & 4) !== 0);
    clFreq.fill(0);
    for (let i = 0; i < k; i++) clFreq[rleSym[i]]++;
    buildLengths(clFreq, 19, 7, clLens);
    let hclen = 19;
    while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
    let bits = 14 + hclen * 3;
    for (let s = 0; s < 19; s++) bits += clFreq[s] * clLens[s];
    bits += clFreq[16] * 2 + clFreq[17] * 3 + clFreq[18] * 7;
    if (bits < best) {
      best = bits;
      bestMode = mode;
    }
  }
  if (w === null) return best;
  const k = rle(n, (bestMode & 1) !== 0, (bestMode & 2) !== 0, (bestMode & 4) !== 0);
  clFreq.fill(0);
  for (let i = 0; i < k; i++) clFreq[rleSym[i]]++;
  buildLengths(clFreq, 19, 7, clLens);
  let hclen = 19;
  while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
  const codes = canonical(clLens, 19);
  w.put(hlit - 257, 5);
  w.put(hdist - 1, 5);
  w.put(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) w.put(clLens[CL_ORDER[i]], 3);
  for (let i = 0; i < k; i++) {
    const s = rleSym[i];
    w.put(codes[s], clLens[s]);
    if (s === 16) w.put(rleExt[i], 2);
    else if (s === 17) w.put(rleExt[i], 3);
    else if (s === 18) w.put(rleExt[i], 7);
  }
  return best;
}

/** Canonical codes for lengths, each already bit-reversed for LSB-first output. */
export function canonical(lens, n) {
  const count = new Int32Array(17);
  for (let i = 0; i < n; i++) count[lens[i]]++;
  count[0] = 0;
  const next = new Int32Array(17);
  let code = 0;
  for (let b = 1; b <= 16; b++) {
    code = (code + count[b - 1]) << 1;
    next[b] = code;
  }
  const codes = new Uint16Array(n);
  for (let i = 0; i < n; i++) {
    const l = lens[i];
    if (l === 0) continue;
    let c = next[l]++;
    let r = 0;
    for (let k = 0; k < l; k++) {
      r = (r << 1) | (c & 1);
      c >>= 1;
    }
    codes[i] = r;
  }
  return codes;
}

export class BitWriter {
  constructor(cap) {
    this.buf = new Uint8Array(cap);
    this.at = 0;
    this.acc = 0;
    this.n = 0;
  }
  put(v, bits) {
    this.acc |= v << this.n;
    this.n += bits;
    while (this.n >= 8) {
      if (this.at === this.buf.length) {
        const g = new Uint8Array(this.buf.length * 2);
        g.set(this.buf);
        this.buf = g;
      }
      this.buf[this.at++] = this.acc & 255;
      this.acc >>>= 8;
      this.n -= 8;
    }
  }
  flush() {
    if (this.n > 0) this.put(0, 8 - this.n);
  }
}
