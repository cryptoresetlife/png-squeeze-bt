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
export function blockBits(llF, dF) {
  lengthsOf(llF, dF, llLens, dLens);
  let bits = 3 + headerBits(llLens, dLens);
  for (let i = 0; i < 286; i++) bits += llF[i] * llLens[i];
  for (let s = 0; s < 29; s++) bits += llF[257 + s] * LEN_EBITS[s];
  for (let s = 0; s < 30; s++) bits += dF[s] * (dLens[s] + DIST_EBITS[s]);
  return bits;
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
  constructor(raw, cut = 64, hcDepth = 16, probes = [1]) {
    this.raw = raw;
    const n = raw.length;
    this.n = n;
    this.findMatches(cut, hcDepth, probes);
    this.cost = new Float64Array(n + 1);
    this.plen = new Uint16Array(n + 1);
    this.pdist = new Uint16Array(n + 1);
    this.litC = new Float64Array(256);
    this.lenC = new Float64Array(259);
    this.distC = new Float64Array(30);
    this.llF = new Int32Array(288);
    this.dF = new Int32Array(30);
  }

  findMatches(cut, hcDepth, probes) {
    const raw = this.raw;
    const n = this.n;
    const head = new Int32Array(65536).fill(-1);
    const son = new Int32Array(131072).fill(-1);
    const hhead = new Int32Array(65536).fill(-1);
    const hprev = new Int32Array(hcDepth > 0 ? n : 1);
    const off = new Int32Array(n + 1);
    let cap = Math.max(4096, n * 2);
    let mlen = new Uint16Array(cap);
    let mdist = new Uint16Array(cap);
    const tl = new Int32Array(1024);
    const td = new Int32Array(1024);
    const np = probes.length;
    let k = 0;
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
      }
      const maxLen = n - i < 258 ? n - i : 258;
      if (maxLen < 3) continue;
      const h = (Math.imul((raw[i] << 16) | (raw[i + 1] << 8) | raw[i + 2], 0x9e3779b1) >>> 16) & 0xffff;
      if (i < runEnd - 258 && head[h] === i - 1) {
        // Deep inside a run of one byte: the full match at distance 1 is the only one worth keeping.
        mlen[k] = 258;
        mdist[k++] = 1;
        const pair = ((i - 1) & 65535) * 2;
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
      let full = false;
      // Fixed distances first: the pixel to the left and the rows above.
      let best = 2;
      for (let p = 0; p < np; p++) {
        const d = probes[p];
        if (d > i) break;
        if (raw[i + best - d] !== raw[i + best]) continue;
        let l = 0;
        while (l < maxLen && raw[i + l - d] === raw[i + l]) l++;
        if (l > best) {
          tl[m] = l;
          td[m++] = d;
          best = l;
          if (l >= maxLen) {
            full = true;
            break;
          }
        }
      }
      // The nearest short matches by a shallow chain on three bytes.
      if (hcDepth > 0) {
        if (!full) {
          let hb = 2;
          let cand = hhead[h];
          let depth = hcDepth;
          const lo = i - 32768;
          while (cand >= lo && cand >= 0 && depth-- > 0) {
            if (raw[cand + hb] === raw[i + hb]) {
              let l = 0;
              while (l < maxLen && raw[cand + l] === raw[i + l]) l++;
              if (l > hb) {
                tl[m] = l;
                td[m++] = i - cand;
                hb = l;
                if (l >= maxLen) break;
              }
            }
            cand = hprev[cand];
          }
        }
        hprev[i] = hhead[h];
        hhead[h] = i;
      }
      // The binary tree: always updated, its matches the long ones.
      if (full && head[h] === i - td[m - 1]) {
        // The tree's root for this hash is the full match the probes found: take its place without a walk.
        const pair = (head[h] & 65535) * 2;
        const cyc = i & 65535;
        son[cyc * 2] = son[pair];
        son[cyc * 2 + 1] = son[pair + 1];
        head[h] = i;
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
          if (cur < 0 || delta > 32768 || c-- === 0) {
            son[p0] = -1;
            son[p1] = -1;
            break;
          }
          const pair = (cur & 65535) * 2;
          let l = len0 < len1 ? len0 : len1;
          if (raw[cur + l] === raw[i + l]) {
            l++;
            while (l < maxLen && raw[cur + l] === raw[i + l]) l++;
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
      // Sort by distance, keep the ones that are longer than every nearer one.
      for (let a = 1; a < m; a++) {
        const dd = td[a];
        const ll = tl[a];
        let b = a - 1;
        while (b >= 0 && td[b] > dd) {
          td[b + 1] = td[b];
          tl[b + 1] = tl[b];
          b--;
        }
        td[b + 1] = dd;
        tl[b + 1] = ll;
      }
      let last = 2;
      for (let a = 0; a < m; a++) {
        if (tl[a] > last) {
          last = tl[a];
          mlen[k] = last;
          mdist[k++] = td[a];
        }
      }
    }
    off[n] = k;
    this.off = off;
    this.mlen = mlen;
    this.mdist = mdist;
  }

  /** Default costs before any statistics exist. */
  defaultCosts() {
    this.litC.fill(8.5);
    for (let l = 3; l <= 258; l++) this.lenC[l] = 7 + LEN_EXTRA[l];
    for (let s = 0; s < 30; s++) this.distC[s] = 5 + DIST_EBITS[s];
  }

  /** Costs from histograms, as entropy (fractional bits), unseen symbols priced as if seen a fraction of a time. */
  statCosts(llF, dF) {
    let lt = 0;
    let dt = 0;
    for (let i = 0; i < 286; i++) lt += llF[i];
    for (let i = 0; i < 30; i++) dt += dF[i];
    const ll2 = Math.log2(lt || 1);
    const d2 = Math.log2(dt || 1);
    for (let i = 0; i < 256; i++) this.litC[i] = llF[i] > 0 ? ll2 - Math.log2(llF[i]) : ll2 + 1;
    for (let l = 3; l <= 258; l++) {
      const f = llF[LEN_SYM[l]];
      this.lenC[l] = (f > 0 ? ll2 - Math.log2(f) : ll2 + 1) + LEN_EXTRA[l];
    }
    for (let s = 0; s < 30; s++) this.distC[s] = (dF[s] > 0 ? d2 - Math.log2(dF[s]) : d2 + 1) + DIST_EBITS[s];
  }

  /** Costs from actual code lengths. */
  codeCosts(ll, d) {
    for (let i = 0; i < 256; i++) this.litC[i] = ll[i] || 15;
    for (let l = 3; l <= 258; l++) this.lenC[l] = (ll[LEN_SYM[l]] || 15) + LEN_EXTRA[l];
    for (let s = 0; s < 30; s++) this.distC[s] = (d[s] || 15) + DIST_EBITS[s];
  }

  /** Shortest path over [bs, be) under the current costs; returns the block {bs, be, n, lv, dv}. */
  parse(bs, be) {
    const { raw, cost, plen, pdist, off, mlen, mdist, litC, lenC, distC } = this;
    cost.fill(Infinity, bs + 1, be + 1);
    cost[bs] = 0;
    for (let i = bs; i < be; i++) {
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
        // Inside a long run: only the full-length step.
        const d = mdist[k1 - 1];
        nc = c + lenC[258] + distC[d <= 256 ? DCODE[d - 1] : DCODE[256 + ((d - 1) >> 7)]];
        if (nc < cost[i + 258]) {
          cost[i + 258] = nc;
          plen[i + 258] = 258;
          pdist[i + 258] = d;
        }
        continue;
      }
      let l = 3;
      for (let k = k0; k < k1; k++) {
        let L = mlen[k];
        if (L > lim) L = lim;
        const d = mdist[k];
        const base = c + distC[d <= 256 ? DCODE[d - 1] : DCODE[256 + ((d - 1) >> 7)]];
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
    let cnt = 0;
    for (let i = be; i > bs; i -= plen[i]) cnt++;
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

  /** Split points (symbol indices) of a parse, by recursive bisection on estimated block bits. */
  split(blk, a, b, whole, out, minSyms) {
    if (b - a < 2 * minSyms) return;
    // Sample-and-narrow search for the cheapest split.
    let lo = a + minSyms;
    let hi = b - minSyms;
    let bestP = -1;
    let bestC = Infinity;
    let cl = 0;
    let cr = 0;
    for (;;) {
      const span = hi - lo;
      if (span <= 0) break;
      const steps = span < 9 ? span : 9;
      let roundP = -1;
      let roundC = Infinity;
      let rl = 0;
      let rr = 0;
      for (let s = 0; s <= steps; s++) {
        const p = lo + Math.floor((span * s) / steps);
        const l = this.rangeBits(blk, a, p);
        const r = this.rangeBits(blk, p, b);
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
      lo = Math.max(a + minSyms, roundP - step);
      hi = Math.min(b - minSyms, roundP + step);
    }
    if (bestP < 0 || bestC >= whole) return;
    this.split(blk, a, bestP, cl, out, minSyms);
    out.push(bestP);
    this.split(blk, bestP, b, cr, out, minSyms);
  }

  /** Re-parse a block `iters` times against its own statistics; returns the smallest seen. */
  refine(blk, iters) {
    let best = blk;
    let bestBits = this.rangeBits(blk, 0, blk.n);
    let cur = blk;
    for (let it = 0; it < iters; it++) {
      this.hist(cur, 0, cur.n, this.llF, this.dF);
      this.statCosts(this.llF, this.dF);
      cur = this.parse(blk.bs, blk.be);
      const bits = this.rangeBits(cur, 0, cur.n);
      if (bits < bestBits) {
        bestBits = bits;
        best = cur;
      } else if (bits === bestBits) break;
    }
    best.bits = bestBits;
    return best;
  }

  /** The whole zlib stream. `iters` re-parses a block; `pre` global passes before splitting. */
  compress(iters = 4, pre = 2, minSyms = 64) {
    const n = this.n;
    this.defaultCosts();
    let g = this.parse(0, n);
    for (let p = 1; p < pre; p++) {
      this.hist(g, 0, g.n, this.llF, this.dF);
      this.statCosts(this.llF, this.dF);
      g = this.parse(0, n);
    }
    const cuts = [];
    this.split(g, 0, g.n, this.rangeBits(g, 0, g.n), cuts, minSyms);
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
    const blocks = [];
    for (let b = 0; b + 1 < bytesAt.length; b++) {
      const bs = bytesAt[b];
      const be = bytesAt[b + 1];
      // Start from the global parse's symbols of this range.
      const a = b === 0 ? 0 : cuts[b - 1];
      const e = b === cuts.length ? g.n : cuts[b];
      const first = { bs, be, n: e - a, lv: g.lv.subarray(a, e), dv: g.dv.subarray(a, e) };
      blocks.push(this.refine(first, iters));
    }
    return this.emit(blocks);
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
      const dyn = blockBits(this.llF, this.dF);
      const fix = fixedBits(this.llF, this.dF);
      w.put(bi === blocks.length - 1 ? 1 : 0, 1);
      if (fix <= dyn) {
        w.put(1, 2);
        for (let i = 0; i < 288; i++) ll[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
        d.fill(5);
      } else {
        w.put(2, 2);
        lengthsOf(this.llF, this.dF, ll, d);
        headerBits(ll, d, w);
      }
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
  const d = new Deflater(raw, opts.cut ?? 64, opts.hc ?? 16, opts.probes ?? [1]);
  return d.compress(opts.iters ?? 4, opts.pre ?? 2, opts.minSyms ?? 64);
}
