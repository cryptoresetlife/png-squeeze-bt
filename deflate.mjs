// Optimal-parsing deflate: cached hash-chain matches, iterated shortest-path parsing against the block's own
// statistics, block splitting, and the zlib wrapper. All work is bounded by counts, never by the clock.
import { BitWriter, DIST_BASE, DIST_EBITS, DCODE, LEN_BASE, LEN_EBITS, LEN_EXTRA, LEN_SYM, buildLengths, canonical, headerBits } from './huff.mjs';

const llLens = new Uint8Array(288);
const dLens = new Uint8Array(30);

/** Code lengths for a block's histograms, into ll and d (complete enough for zlib's inflate). */
function lengthsOf(llF, dF, ll, d) {
  buildLengths(llF, 286, 15, ll);
  buildLengths(dF, 30, 15, d);
  let any = false;
  for (let i = 0; i < 30; i++) if (d[i] !== 0) any = true;
  if (!any) d[0] = 1;
}

/** Bits of a dynamic block with these histograms (llF counts its end-of-block). */
export function blockBits(llF, dF, quick = false) {
  lengthsOf(llF, dF, llLens, dLens);
  let bits = 3 + headerBits(llLens, dLens, null, quick);
  for (let i = 0; i < 286; i++) bits += llF[i] * llLens[i];
  for (let s = 0; s < 29; s++) bits += llF[257 + s] * LEN_EBITS[s];
  for (let s = 0; s < 30; s++) bits += dF[s] * (dLens[s] + DIST_EBITS[s]);
  return bits;
}

/**
 * Counts smoothed so that their code lengths come in runs the header's run-length code writes cheaply: stretches
 * of near-equal counts take their mean (after zopfli's OptimizeHuffmanForRle). Into out[0, n).
 */
function smoothed(freq, n, out) {
  for (let i = 0; i < n; i++) out[i] = freq[i];
  let length = n;
  while (length > 0 && out[length - 1] === 0) length--;
  if (length === 0) return;
  const good = new Uint8Array(length);
  let symbol = out[0];
  let stride = 0;
  for (let i = 0; i <= length; i++) {
    if (i === length || out[i] !== symbol) {
      if ((symbol === 0 && stride >= 5) || (symbol !== 0 && stride >= 7)) for (let k = 0; k < stride; k++) good[i - k - 1] = 1;
      stride = 1;
      if (i !== length) symbol = out[i];
    } else stride++;
  }
  stride = 0;
  let limit = out[0];
  let sum = 0;
  for (let i = 0; i <= length; i++) {
    if (i === length || good[i] === 1 || Math.abs(out[i] - limit) >= 4) {
      if (stride >= 4 || (stride >= 3 && sum === 0)) {
        let count = Math.floor((sum + (stride >> 1)) / stride);
        if (count < 1) count = 1;
        if (sum === 0) count = 0;
        for (let k = 0; k < stride; k++) out[i - k - 1] = count;
      }
      stride = 0;
      sum = 0;
      if (i < length - 3) limit = (out[i] + out[i + 1] + out[i + 2] + out[i + 3] + 2) >> 2;
      else if (i < length) limit = out[i];
      else limit = 0;
    }
    stride++;
    if (i !== length) sum += out[i];
  }
}

const smLL = new Int32Array(288);
const smD = new Int32Array(30);
const tryLL = new Uint8Array(288);
const tryD = new Uint8Array(30);

/** Bits of a dynamic block under given code lengths. */
function bitsWith(llF, dF, ll, d) {
  let bits = 3 + headerBits(ll, d);
  for (let i = 0; i < 286; i++) bits += llF[i] * ll[i];
  for (let s = 0; s < 29; s++) bits += llF[257 + s] * LEN_EBITS[s];
  for (let s = 0; s < 30; s++) bits += dF[s] * (d[s] + DIST_EBITS[s]);
  return bits;
}

/** The cheapest of the plain and the run-smoothed code lengths for a block, into ll and d; returns its bits. */
function tunedLengths(llF, dF, ll, d) {
  lengthsOf(llF, dF, ll, d);
  let best = bitsWith(llF, dF, ll, d);
  smoothed(llF, 286, smLL);
  smoothed(dF, 30, smD);
  for (let mode = 1; mode < 4; mode++) {
    lengthsOf(mode & 1 ? smLL : llF, mode & 2 ? smD : dF, tryLL, tryD);
    // A smoothed count of 0 for a symbol that occurs would leave it without a code.
    let ok = true;
    for (let i = 0; i < 286 && ok; i++) if (llF[i] > 0 && tryLL[i] === 0) ok = false;
    for (let i = 0; i < 30 && ok; i++) if (dF[i] > 0 && tryD[i] === 0) ok = false;
    if (!ok) continue;
    const bits = bitsWith(llF, dF, tryLL, tryD);
    if (bits < best) {
      best = bits;
      ll.set(tryLL);
      d.set(tryD);
    }
  }
  return best;
}

/** Bits of the same symbols in a fixed-Huffman block. */
function fixedBits(llF, dF) {
  let bits = 3;
  for (let i = 0; i < 144; i++) bits += llF[i] * 8;
  for (let i = 144; i < 256; i++) bits += llF[i] * 9;
  for (let i = 256; i < 280; i++) bits += llF[i] * 7;
  for (let i = 280; i < 286; i++) bits += llF[i] * 8;
  for (let s = 0; s < 29; s++) bits += llF[257 + s] * LEN_EBITS[s];
  for (let s = 0; s < 30; s++) bits += dF[s] * (5 + DIST_EBITS[s]);
  return bits;
}

export class Deflater {
  /** raw: the bytes; cut: tree nodes visited a position; hcDepth: chain steps; probes: ascending fixed distances. */
  constructor(raw, cut = 64, hcDepth = 16, probes = [1], align = 1, skipFull = true) {
    this.skipFull = skipFull;
    this.skipLen = Deflater.skipLen ?? 9999;
    this.work = 0;
    this.align = align;
    this.raw = raw;
    const n = raw.length;
    this.n = n;
    this.findMatches(cut, hcDepth, Int32Array.from(probes));
    this.cost = new Float64Array(n + 1);
    this.plen = new Uint16Array(n + 1);
    this.pdist = new Uint16Array(n + 1);
    this.litC = new Float64Array(256);
    this.lenC = new Float64Array(259);
    this.distC = new Float64Array(30);
    this.llF = new Int32Array(288);
    this.dF = new Int32Array(30);
    this.unseen = 1;
    this.quickSplit = true;
    this.polishSweeps = 0;
    this.prune = true;
    this.tune = true;
    this.resplit = 0;
    this.resplitIters = 1;
    this.scout = 1;
    this.scoutNice = 128;
    this.nice = 999;
    this.basins = [[0.5, 8, 6]];
    this.litAdd = 1;
    this.lenBase = 7;
    this.distBase = 5;
    this.sufC = new Float64Array(32);
    this.sufD = new Int32Array(32);
  }

  findMatches(cut, hcDepth, probes) {
    const raw = this.raw;
    const n = this.n;
    const head = new Int32Array(65536).fill(-1);
    const son = new Int32Array(131072).fill(-1);
    const off = new Int32Array(n + 1);
    let cap = Math.max(4096, n * 2);
    let mlen = new Uint16Array(cap);
    let mdist = new Uint16Array(cap);
    let msym = new Uint8Array(cap);
    const tl = new Int32Array(4096);
    const td = new Int32Array(4096);
    const pe = new Int32Array(probes.length);
    const pm = new Uint8Array(probes.length);
    const np = probes.length;
    const skipFull = this.skipFull;
    const skipLen = this.skipLen;
    const skipMaxD = Deflater.skipMaxD ?? 99999;
    const align = 1;
    const hashLen = this.align;
    // Stretches [start, end) of positions deep inside one-byte runs, each with the lone match (258, 1).
    let deep = new Int32Array(1024);
    let nd = 0;
    let deepEnd = -1;
    let k = 0;
    let slow = 0;
    let steps = 0;
    let runEnd = 0;
    for (let i = 0; i < n; i++) {
      off[i] = k;
      if (k + 600 > cap) {
        cap *= 2;
        const a = new Uint16Array(cap);
        a.set(mlen);
        mlen = a;
        const b = new Uint16Array(cap);
        b.set(mdist);
        mdist = b;
        const c = new Uint8Array(cap);
        c.set(msym);
        msym = c;
      }
      const maxLen = n - i < 258 ? n - i : 258;
      if (maxLen < 3) continue;
      // One tree a hash and a phase within the pixel: its matches are whole pixels apart.
      let h = Math.imul((raw[i] << 16) | (raw[i + 1] << 8) | raw[i + 2], 0x9e3779b1);
      if (hashLen > 3 && maxLen >= hashLen) {
        for (let q = 3; q < hashLen; q++) h = Math.imul(h ^ raw[i + q], 0x85ebca6b) + (h >>> 15);
      }
      h = (h >>> 16) & 0xffff;
      if (i < runEnd - 258 && head[h] === i - align) {
        // Deep inside a run of one byte: the full match at distance 1 is the only one worth keeping.
        mlen[k] = 258;
        msym[k] = 0;
        mdist[k++] = 1;
        if (i !== deepEnd) {
          if (nd + 2 > deep.length) {
            const g = new Int32Array(deep.length * 2);
            g.set(deep);
            deep = g;
          }
          deep[nd++] = i;
          deep[nd++] = i;
        }
        deepEnd = i + 1;
        deep[nd - 1] = deepEnd;
        const pair = ((i - align) & 65535) * 2;
        const cyc = i & 65535;
        son[cyc * 2] = son[pair];
        son[cyc * 2 + 1] = son[pair + 1];
        head[h] = i;
        continue;
      }
      if (i >= runEnd && raw[i + 1] === raw[i] && raw[i + 2] === raw[i]) {
        const v = raw[i];
        let e = i + 3;
        while (e < n && raw[e] === v) e++;
        runEnd = e;
      }
      let m = 0;
      let fullD = 0;
      let longD = 0;
      slow++;
      // Fixed distances: the pixels to the left and the rows above, each measured on its own.
      // pe[p] is how far the bytes are known to equal those d before them; pm[p] whether pe[p] itself differs.
      const lim = i + maxLen;
      for (let p = 0; p < np; p++) {
        const d = probes[p];
        if (d > i) break;
        let e = pe[p];
        if (e <= i) {
          e = i;
          pm[p] = 0;
        }
        if (pm[p] === 0) {
          const e0 = e;
          while (e < lim && raw[e - d] === raw[e]) e++;
          steps += (e - e0) >> 2;
          pe[p] = e;
          if (e < lim) pm[p] = 1;
        }
        const l = e >= lim ? maxLen : e - i;
        if (l < 3) continue;
        tl[m] = l;
        td[m++] = d;
        if (l >= maxLen && fullD === 0) fullD = d;
        if (l >= skipLen) longD = d;
      }
      if (fullD !== 0 && head[h] === i - fullD) {
        // The root of the tree for this hash is a full match the probes found: take its place without a walk.
        const pair = (head[h] & 65535) * 2;
        const cyc = i & 65535;
        son[cyc * 2] = son[pair];
        son[cyc * 2 + 1] = son[pair + 1];
        head[h] = i;
      } else if (((fullD !== 0 && fullD <= skipMaxD) || longD !== 0) && skipFull) {
        // A full-length copy of the rows above: the tree learns nothing it needs from this position.
      } else {
        let cur = head[h];
        head[h] = i;
        const cyc = i & 65535;
        let p0 = cyc * 2 + 1;
        let p1 = cyc * 2;
        let len0 = 0;
        let len1 = 0;
        let bl = 2;
        let c = cut;
        for (;;) {
          const delta = i - cur;
          steps++;
          if (cur < 0 || delta > 32768 || c-- === 0) {
            son[p0] = -1;
            son[p1] = -1;
            break;
          }
          const pair = (cur & 65535) * 2;
          let l = len0 < len1 ? len0 : len1;
          if (raw[cur + l] === raw[i + l]) {
            const l0 = l;
            l++;
            while (l < maxLen && raw[cur + l] === raw[i + l]) l++;
            steps += (l - l0) >> 2;
            if (l > bl) {
              bl = l;
              tl[m] = l;
              td[m++] = delta;
              if (l >= maxLen) {
                son[p1] = son[pair];
                son[p0] = son[pair + 1];
                break;
              }
            }
          }
          if (raw[cur + l] < raw[i + l]) {
            son[p1] = cur;
            p1 = pair + 1;
            cur = son[p1];
            len1 = l;
          } else {
            son[p0] = cur;
            p0 = pair;
            cur = son[p0];
            len0 = l;
          }
        }
      }
      if (m === 0) continue;
      // Keep, for each distance symbol, the longest match (the nearest on a tie), ordered by length.
      let cnt = 0;
      for (let a = 0; a < m; a++) {
        const d = td[a];
        const l = tl[a];
        const sy = d <= 256 ? DCODE[d - 1] : DCODE[256 + ((d - 1) >> 7)];
        let q = k;
        const e = k + cnt;
        while (q < e && msym[q] !== sy) q++;
        if (q < e) {
          if (mlen[q] > l || (mlen[q] === l && mdist[q] <= d)) continue;
          // Better than the one kept for this symbol: take that one out.
          for (; q + 1 < e; q++) {
            mlen[q] = mlen[q + 1];
            mdist[q] = mdist[q + 1];
            msym[q] = msym[q + 1];
          }
          cnt--;
        }
        q = k + cnt;
        while (q > k && (mlen[q - 1] > l || (mlen[q - 1] === l && mdist[q - 1] > d))) {
          mlen[q] = mlen[q - 1];
          mdist[q] = mdist[q - 1];
          msym[q] = msym[q - 1];
          q--;
        }
        mlen[q] = l;
        mdist[q] = d;
        msym[q] = sy;
        cnt++;
      }
      k += cnt;
    }
    off[n] = k;
    // Work done, in counted steps: what the budget is kept by.
    this.work += n + slow * (11 + np * 0.2) + steps * 4;
    this.off = off;
    this.mlen = mlen;
    this.mdist = mdist;
    this.msym = msym;
    this.deep = deep.subarray(0, nd);
  }

  /** Costs before any statistics exist: literals by the bytes' own entropy, matches at flat prices. */
  defaultCosts() {
    const { raw, n, litC } = this;
    const h = new Int32Array(256);
    for (let i = 0; i < n; i++) h[raw[i]]++;
    const t = Math.log2(n || 1);
    for (let i = 0; i < 256; i++) {
      const c = (h[i] > 0 ? t - Math.log2(h[i]) : 14) + this.litAdd;
      litC[i] = c > 14 ? 14 : c;
    }
    for (let l = 3; l <= 258; l++) this.lenC[l] = this.lenBase + LEN_EXTRA[l];
    for (let s = 0; s < 30; s++) this.distC[s] = this.distBase + DIST_EBITS[s];
  }

  /** Costs from histograms, as entropy (fractional bits), unseen symbols priced as if seen a fraction of a time. */
  statCosts(llF, dF) {
    let lt = 0;
    let dt = 0;
    for (let i = 0; i < 286; i++) lt += llF[i];
    for (let i = 0; i < 30; i++) dt += dF[i];
    const ll2 = Math.log2(lt || 1);
    const d2 = Math.log2(dt || 1);
    for (let i = 0; i < 256; i++) this.litC[i] = llF[i] > 0 ? ll2 - Math.log2(llF[i]) : ll2 + this.unseen;
    for (let l = 3; l <= 258; l++) {
      const f = llF[LEN_SYM[l]];
      this.lenC[l] = (f > 0 ? ll2 - Math.log2(f) : ll2 + this.unseen) + LEN_EXTRA[l];
    }
    for (let s = 0; s < 30; s++) this.distC[s] = (dF[s] > 0 ? d2 - Math.log2(dF[s]) : d2 + this.unseen) + DIST_EBITS[s];
  }

  /** Costs from actual code lengths. */
  codeCosts(ll, d) {
    for (let i = 0; i < 256; i++) this.litC[i] = ll[i] || 15;
    for (let l = 3; l <= 258; l++) this.lenC[l] = (ll[LEN_SYM[l]] || 15) + LEN_EXTRA[l];
    for (let s = 0; s < 30; s++) this.distC[s] = (d[s] || 15) + DIST_EBITS[s];
  }

  /** Shortest path over [bs, be) under the current costs; returns the block {bs, be, n, lv, dv}. */
  parse(bs, be) {
    const { raw, cost, plen, pdist, off, mlen, mdist, msym, litC, lenC, distC, sufC, sufD, nice } = this;
    cost.fill(Infinity, bs + 1, be + 1);
    cost[bs] = 0;
    let relax = 0;
    const deep = this.deep;
    const m258 = lenC[258] + distC[0];
    // The next deep stretch at or after the block's start, by bisection.
    let di = 0;
    {
      let lo = 0;
      let hi = deep.length >> 1;
      while (lo < hi) {
        const mid = (lo + hi) >> 1;
        if (deep[mid * 2 + 1] <= bs) lo = mid + 1;
        else hi = mid;
      }
      di = lo * 2;
    }
    let tightAt = di < deep.length ? (deep[di] > bs ? deep[di] : bs) + 258 : -1;
    for (let i = bs; i < be; i++) {
      if (i === tightAt) {
        // Past the first 258 positions of a deep stretch the run's own full-length steps reach everything.
        let hi = deep[di + 1];
        if (hi > be - 258) hi = be - 258;
        if (hi > i) {
          for (let j = i; j < hi; j++) {
            cost[j + 258] = cost[j] + m258;
            plen[j + 258] = 258;
            pdist[j + 258] = 1;
          }
          relax += hi - i;
          i = hi - 1;
          di += 2;
          tightAt = di < deep.length ? deep[di] + 258 : -1;
          continue;
        }
      }
      if (di < deep.length && i >= deep[di + 1]) {
        di += 2;
        tightAt = di < deep.length ? deep[di] + 258 : -1;
        if (tightAt !== -1 && tightAt <= i) tightAt = -1;
      }
      const c = cost[i];
      let nc = c + litC[raw[i]];
      if (nc < cost[i + 1]) {
        cost[i + 1] = nc;
        plen[i + 1] = 1;
      }
      const k0 = off[i];
      const k1 = off[i + 1];
      if (k0 === k1) continue;
      const lim = be - i;
      if (lim >= 259 + 258 && mlen[k1 - 1] === 258 && off[i + 2] > k1 && mlen[off[i + 2] - 1] === 258) {
        // Inside a long run: only the full-length step, by its cheapest distance.
        let bc = Infinity;
        let bd = 0;
        for (let k = k1 - 1; k >= k0 && mlen[k] === 258; k--) {
          const d = mdist[k];
          const x = distC[msym[k]];
          if (x <= bc) {
            bc = x;
            bd = d;
          }
        }
        nc = c + lenC[258] + bc;
        if (nc < cost[i + 258]) {
          cost[i + 258] = nc;
          plen[i + 258] = 258;
          pdist[i + 258] = bd;
        }
        continue;
      }
      // For each length the cheapest distance among the matches at least that long.
      let run = Infinity;
      let rd = 0;
      for (let k = k1 - 1; k >= k0; k--) {
        const d = mdist[k];
        const x = distC[msym[k]];
        if (x <= run) {
          run = x;
          rd = d;
        }
        sufC[k - k0] = run;
        sufD[k - k0] = rd;
      }
      let l = 3;
      if (mlen[k1 - 1] >= nice && mlen[k1 - 1] <= lim) {
        for (let k = k0; k < k1; k++) {
          const L = mlen[k];
          if (L < nice) continue;
          nc = c + sufC[k - k0] + lenC[L];
          if (nc < cost[i + L]) {
            cost[i + L] = nc;
            plen[i + L] = L;
            pdist[i + L] = sufD[k - k0];
          }
        }
        continue;
      }
      // A match that reached here and could have run on makes a fresh start at the same distance pointless:
      // the lengths it still covers are skipped.
      let sameD = 0;
      let reach = 0;
      if (this.prune && i > bs && plen[i] > 1) {
        sameD = pdist[i];
        reach = 258 - plen[i];
      }
      for (let k = k0; k < k1; k++) {
        let L = mlen[k];
        if (L > lim) L = lim;
        if (l > L) continue;
        const d = sufD[k - k0];
        if (d === sameD) {
          if (L <= reach) {
            l = L + 1;
            continue;
          }
          if (l <= reach) l = reach + 1;
        }
        const base = c + sufC[k - k0];
        relax += L - l + 1;
        for (; l <= L; l++) {
          nc = base + lenC[l];
          if (nc < cost[i + l]) {
            cost[i + l] = nc;
            plen[i + l] = l;
            pdist[i + l] = d;
          }
        }
      }
    }
    this.work += (be - bs) * 3 + (off[be] - off[bs]) * 2 + relax;
    let cnt = 0;
    for (let i = be; i > bs; i -= plen[i]) cnt++;
    this.work += cnt * 3;
    const lv = new Uint16Array(cnt);
    const dv = new Uint16Array(cnt);
    let j = cnt;
    for (let i = be; i > bs; ) {
      const l = plen[i];
      j--;
      if (l === 1) {
        lv[j] = raw[i - 1];
        dv[j] = 0;
      } else {
        lv[j] = l;
        dv[j] = pdist[i];
      }
      i -= l;
    }
    return { bs, be, n: cnt, lv, dv };
  }

  /** Histograms of symbols [a, b) of a block into llF/dF (with the end-of-block). */
  hist(blk, a, b, llF, dF) {
    this.work += (b - a) * 3;
    llF.fill(0);
    dF.fill(0);
    const { lv, dv } = blk;
    for (let i = a; i < b; i++) {
      const d = dv[i];
      if (d === 0) llF[lv[i]]++;
      else {
        llF[LEN_SYM[lv[i]]]++;
        dF[d <= 256 ? DCODE[d - 1] : DCODE[256 + ((d - 1) >> 7)]]++;
      }
    }
    llF[256] = 1;
  }

  rangeBits(blk, a, b) {
    this.hist(blk, a, b, this.llF, this.dF);
    return blockBits(this.llF, this.dF);
  }

  /** Cumulative histograms of a parse at every `g` symbols, so any chunk range is priced without a recount. */
  prefix(blk, g) {
    this.work += blk.n * 4;
    const chunks = Math.ceil(blk.n / g);
    const pre = new Int32Array((chunks + 1) * 316);
    const { lv, dv } = blk;
    for (let c = 0; c < chunks; c++) {
      const o = (c + 1) * 316;
      pre.copyWithin(o, o - 316, o);
      const e = Math.min(blk.n, (c + 1) * g);
      for (let i = c * g; i < e; i++) {
        const d = dv[i];
        if (d === 0) pre[o + lv[i]]++;
        else {
          pre[o + LEN_SYM[lv[i]]]++;
          pre[o + 286 + (d <= 256 ? DCODE[d - 1] : DCODE[256 + ((d - 1) >> 7)])]++;
        }
      }
    }
    this.pre = pre;
    this.chunks = chunks;
  }

  /** Bits of the block of chunks [ca, cb). */
  chunkBits(ca, cb) {
    const { pre, llF, dF } = this;
    const x = ca * 316;
    const y = cb * 316;
    for (let i = 0; i < 286; i++) llF[i] = pre[y + i] - pre[x + i];
    for (let i = 0; i < 30; i++) dF[i] = pre[y + 286 + i] - pre[x + 286 + i];
    llF[256] = 1;
    return blockBits(llF, dF, this.quickSplit);
  }

  /** The cheapest place to cut chunks [a, b) in two, each side at least `min`: {p, cost, l, r}, p -1 if none. */
  bestCut(a, b, min) {
    let lo = a + min;
    let hi = b - min;
    let bestP = -1;
    let bestC = Infinity;
    let cl = 0;
    let cr = 0;
    // Sample and narrow.
    for (;;) {
      const span = hi - lo;
      if (span < 0) break;
      const steps = span < 9 ? span : 9;
      let roundP = -1;
      let roundC = Infinity;
      let rl = 0;
      let rr = 0;
      for (let s = 0; s <= steps; s++) {
        const p = steps === 0 ? lo : lo + Math.floor((span * s) / steps);
        const l = this.chunkBits(a, p);
        const r = this.chunkBits(p, b);
        if (l + r < roundC) {
          roundC = l + r;
          roundP = p;
          rl = l;
          rr = r;
        }
      }
      if (roundC < bestC) {
        bestC = roundC;
        bestP = roundP;
        cl = rl;
        cr = rr;
      }
      if (span <= 9) break;
      const step = Math.floor(span / steps);
      lo = Math.max(a + min, roundP - step);
      hi = Math.min(b - min, roundP + step);
    }
    return { p: bestP, cost: bestC, l: cl, r: cr };
  }

  /** Split points (chunk indices) by recursive bisection on block bits, each side at least `min` chunks. */
  split(a, b, whole, out, min) {
    if (b - a < 2 * min) return;
    const c = this.bestCut(a, b, min);
    if (c.p < 0 || c.cost >= whole) return;
    this.split(a, c.p, c.l, out, min);
    out.push(c.p);
    this.split(c.p, b, c.r, out, min);
  }

  /**
   * Bisection never looks back at a cut once made: here each cut in turn is dropped if its two blocks are
   * cheaper as one, or moved to the best place between its neighbours. A few sweeps, in place.
   */
  polish(cuts, min, sweeps) {
    for (let sweep = 0; sweep < sweeps; sweep++) {
      let changed = false;
      for (let i = 0; i < cuts.length; i++) {
        const a = i === 0 ? 0 : cuts[i - 1];
        const b = i + 1 < cuts.length ? cuts[i + 1] : this.chunks;
        const now = this.chunkBits(a, cuts[i]) + this.chunkBits(cuts[i], b);
        if (this.chunkBits(a, b) <= now) {
          cuts.splice(i, 1);
          i--;
          changed = true;
          continue;
        }
        const c = this.bestCut(a, b, min);
        if (c.p >= 0 && c.cost < now && c.p !== cuts[i]) {
          cuts[i] = c.p;
          changed = true;
        }
      }
      if (!changed) break;
    }
  }

  /** Flat-priced matches against literals priced by the entropy of bytes [bs, be). */
  biasCosts(bs, be, litAdd, lenBase, distBase) {
    const { raw, litC } = this;
    const h = new Int32Array(256);
    for (let i = bs; i < be; i++) h[raw[i]]++;
    const t = Math.log2(be - bs || 1);
    for (let i = 0; i < 256; i++) {
      const c = (h[i] > 0 ? t - Math.log2(h[i]) : 14) + litAdd;
      litC[i] = c > 14 ? 14 : c;
    }
    for (let l = 3; l <= 258; l++) this.lenC[l] = lenBase + LEN_EXTRA[l];
    for (let s = 0; s < 30; s++) this.distC[s] = distBase + DIST_EBITS[s];
  }

  /** Iterate a parse of a block against its own statistics, from `cur`; returns the smallest seen. */
  descend(cur, iters) {
    let best = cur;
    let bestBits = this.rangeBits(cur, 0, cur.n);
    for (let it = 0; it < iters; it++) {
      this.hist(cur, 0, cur.n, this.llF, this.dF);
      this.statCosts(this.llF, this.dF);
      cur = this.parse(best.bs, best.be);
      const bits = this.rangeBits(cur, 0, cur.n);
      if (bits < bestBits) {
        bestBits = bits;
        best = cur;
      } else if (bits === bestBits) break;
    }
    best.bits = bestBits;
    return best;
  }

  /**
   * The best parse of a block: each starting point (the global parse's symbols, and each basin's flat prices) is
   * taken `scout` quick steps, and the best of them `iters` full ones.
   */
  refine(blk, iters) {
    const full = this.nice;
    this.nice = this.scoutNice;
    let best = this.descend(blk, this.scout);
    for (const [la, lb, db] of this.basins) {
      this.biasCosts(blk.bs, blk.be, la, lb, db);
      const r = this.descend(this.parse(blk.bs, blk.be), this.scout);
      if (r.bits < best.bits) best = r;
    }
    this.nice = full;
    return this.descend(best, iters);
  }

  /** The whole zlib stream. `iters` re-parses a block; `pre` global passes before splitting. */
  compress(iters = 4, pre = 2, minSyms = 64) {
    const n = this.n;
    const fullNice = this.nice;
    this.nice = this.scoutNice;
    this.defaultCosts();
    const before = this.work;
    let g = this.parse(0, n);
    // The first pass is the measure of what a pass costs: the caller picks the effort from it.
    if (this.chooseTier) iters = this.chooseTier(this.work - before);
    for (let p = 1; p < pre; p++) {
      this.hist(g, 0, g.n, this.llF, this.dF);
      this.statCosts(this.llF, this.dF);
      g = this.parse(0, n);
    }
    this.nice = fullNice;
    let blocks = this.cutUp(g, minSyms).map((first) => this.refine(first, iters));
    // Again on the refined symbols: the cuts move to where the final statistics change, and each block follows.
    for (let round = 0; round < this.resplit; round++) {
      let total = 0;
      let count = 0;
      for (const blk of blocks) {
        total += blk.bits;
        count += blk.n;
      }
      const lv = new Uint16Array(count);
      const dv = new Uint16Array(count);
      let at = 0;
      for (const blk of blocks) {
        lv.set(blk.lv, at);
        dv.set(blk.dv, at);
        at += blk.n;
      }
      const again = this.cutUp({ bs: 0, be: n, n: count, lv, dv }, minSyms).map((first) => this.descend(first, this.resplitIters));
      let t2 = 0;
      for (const blk of again) t2 += blk.bits;
      if (t2 >= total) break;
      blocks = again;
    }
    return this.emit(blocks);
  }

  /** A parse cut into blocks at the splitter's points: each {bs, be, n, lv, dv} a view of the parse's symbols. */
  cutUp(g, minSyms) {
    const n = g.be;
    const cuts = [];
    {
      const gsz = Math.max(8, Math.ceil(g.n / 8192));
      this.prefix(g, gsz);
      const cc = [];
      const least = Math.max(1, Math.ceil(minSyms / gsz));
      this.split(0, this.chunks, this.chunkBits(0, this.chunks), cc, least);
      if (this.polishSweeps > 0) this.polish(cc, least, this.polishSweeps);
      for (const c of cc) cuts.push(c * gsz);
      this.pre = null;
    }
    // Symbol cuts to byte cuts.
    const bytesAt = [0];
    {
      let pos = 0;
      let ci = 0;
      for (let i = 0; i < g.n && ci < cuts.length; i++) {
        if (i === cuts[ci]) {
          bytesAt.push(pos);
          ci++;
        }
        pos += g.dv[i] === 0 ? 1 : g.lv[i];
      }
    }
    bytesAt.push(n);
    const out = [];
    for (let b = 0; b + 1 < bytesAt.length; b++) {
      const x = b === 0 ? 0 : cuts[b - 1];
      const e = b === cuts.length ? g.n : cuts[b];
      out.push({ bs: bytesAt[b], be: bytesAt[b + 1], n: e - x, lv: g.lv.subarray(x, e), dv: g.dv.subarray(x, e) });
    }
    return out;
  }

  emit(blocks) {
    const raw = this.raw;
    let total = 0;
    for (const b of blocks) total += b.bits;
    const w = new BitWriter((total >> 3) + 64);
    w.put(0x78, 8);
    w.put(0xda, 8);
    const ll = new Uint8Array(288);
    const d = new Uint8Array(30);
    for (let bi = 0; bi < blocks.length; bi++) {
      const blk = blocks[bi];
      this.hist(blk, 0, blk.n, this.llF, this.dF);
      const dyn = this.tune ? tunedLengths(this.llF, this.dF, ll, d) : blockBits(this.llF, this.dF);
      const fix = fixedBits(this.llF, this.dF);
      w.put(bi === blocks.length - 1 ? 1 : 0, 1);
      if (fix <= dyn) {
        w.put(1, 2);
        for (let i = 0; i < 288; i++) ll[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
        d.fill(5);
      } else {
        w.put(2, 2);
        if (!this.tune) lengthsOf(this.llF, this.dF, ll, d);
        // A fixed block before this one left lengths for symbols 286 and 287: a dynamic block has none.
        ll[286] = 0;
        ll[287] = 0;
        headerBits(ll, d, w);
      }
      this.work += blk.n * 10;
      const lc = canonical(ll, 288);
      const dc = canonical(d, 30);
      const { lv, dv } = blk;
      for (let i = 0; i < blk.n; i++) {
        const dist = dv[i];
        if (dist === 0) w.put(lc[lv[i]], ll[lv[i]]);
        else {
          const len = lv[i];
          const ls = LEN_SYM[len];
          w.put(lc[ls], ll[ls]);
          if (LEN_EXTRA[len]) w.put(len - LEN_BASE[ls - 257], LEN_EXTRA[len]);
          const ds = dist <= 256 ? DCODE[dist - 1] : DCODE[256 + ((dist - 1) >> 7)];
          w.put(dc[ds], d[ds]);
          if (DIST_EBITS[ds]) w.put(dist - DIST_BASE[ds], DIST_EBITS[ds]);
        }
      }
      w.put(lc[256], ll[256]);
    }
    w.flush();
    let a = 1;
    let b = 0;
    for (let i = 0; i < raw.length; ) {
      const end = Math.min(raw.length, i + 5552);
      for (; i < end; i++) {
        a += raw[i];
        b += a;
      }
      a %= 65521;
      b %= 65521;
    }
    w.put(b >>> 8, 8);
    w.put(b & 255, 8);
    w.put(a >>> 8, 8);
    w.put(a & 255, 8);
    return w.buf.subarray(0, w.at);
  }
}

export function zopf(raw, opts = {}) {
  const d = new Deflater(raw, opts.cut ?? 64, opts.hc ?? 16, opts.probes ?? [1], opts.align ?? 1);
  if (opts.basins) d.basins = opts.basins;
  if (opts.resplit !== undefined) d.resplit = opts.resplit;
  return d.compress(opts.iters ?? 4, opts.pre ?? 2, opts.minSyms ?? 64);
}
