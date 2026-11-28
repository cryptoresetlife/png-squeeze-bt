// The PNG squeezer: container, colour-type forms, row-filter search, and the final deflate.
import { deflateRawSync, deflateSync, inflateSync } from 'node:zlib';
import { Deflater } from './deflate.mjs';

// ---------------------------------------------------------------- PNG container

const CRC = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  CRC[n] = c;
}
function crc32(b, s, e) {
  let c = -1;
  for (let i = s; i < e; i++) c = CRC[(c ^ b[i]) & 255] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
export function writePng(w, h, ct, plte, trns, idat) {
  const chunks = [];
  const ihdr = new Uint8Array(13);
  const dv = new DataView(ihdr.buffer);
  dv.setUint32(0, w);
  dv.setUint32(4, h);
  ihdr[8] = 8;
  ihdr[9] = ct;
  chunks.push(['IHDR', ihdr]);
  if (plte) chunks.push(['PLTE', plte]);
  if (trns) chunks.push(['tRNS', trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  let size = 8;
  for (const c of chunks) size += 12 + c[1].length;
  const out = new Uint8Array(size);
  const v = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const [t, d] of chunks) {
    v.setUint32(at, d.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = t.charCodeAt(i);
    out.set(d, at + 8);
    v.setUint32(at + 8 + d.length, crc32(out, at + 4, at + 8 + d.length));
    at += 12 + d.length;
  }
  return out;
}

/** Decode any PNG the contest's own decoder accepts into {w, h, rgba}. */
export function readPng(buf) {
  const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  let at = 8;
  let w = 0;
  let h = 0;
  let ct = 6;
  let plte = null;
  let trns = null;
  const idat = [];
  while (at < buf.length) {
    const len = dv.getUint32(at);
    const t = String.fromCharCode(buf[at + 4], buf[at + 5], buf[at + 6], buf[at + 7]);
    const d = buf.subarray(at + 8, at + 8 + len);
    if (t === 'IHDR') {
      w = dv.getUint32(at + 8);
      h = dv.getUint32(at + 12);
      ct = buf[at + 17];
    } else if (t === 'PLTE') plte = d;
    else if (t === 'tRNS') trns = d;
    else if (t === 'IDAT') idat.push(d);
    at += 12 + len;
  }
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const bpp = ct === 0 || ct === 3 ? 1 : ct === 2 ? 3 : ct === 4 ? 2 : 4;
  const stride = w * bpp;
  const s = new Uint8Array(h * stride);
  for (let y = 0; y < h; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? s[o + i - bpp] : 0;
      const b = y > 0 ? s[o + i - stride] : 0;
      const c = y > 0 && i >= bpp ? s[o + i - stride - bpp] : 0;
      let p = 0;
      if (ft === 1) p = a;
      else if (ft === 2) p = b;
      else if (ft === 3) p = (a + b) >> 1;
      else if (ft === 4) {
        const q = a + b - c;
        const pa = Math.abs(q - a);
        const pb = Math.abs(q - b);
        const pc = Math.abs(q - c);
        p = pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
      }
      s[o + i] = raw[src + i] + p;
    }
  }
  const n = w * h;
  const rgba = new Uint8Array(n * 4);
  if (ct === 6) rgba.set(s);
  else
    for (let i = 0; i < n; i++) {
      const d = i * 4;
      if (ct === 2) {
        rgba[d] = s[i * 3];
        rgba[d + 1] = s[i * 3 + 1];
        rgba[d + 2] = s[i * 3 + 2];
        rgba[d + 3] = trns && s[i * 3] === trns[1] && s[i * 3 + 1] === trns[3] && s[i * 3 + 2] === trns[5] ? 0 : 255;
      } else if (ct === 0) {
        rgba[d] = rgba[d + 1] = rgba[d + 2] = s[i];
        rgba[d + 3] = trns && s[i] === trns[1] ? 0 : 255;
      } else if (ct === 4) {
        rgba[d] = rgba[d + 1] = rgba[d + 2] = s[i * 2];
        rgba[d + 3] = s[i * 2 + 1];
      } else {
        const e = s[i];
        rgba[d] = plte[e * 3];
        rgba[d + 1] = plte[e * 3 + 1];
        rgba[d + 2] = plte[e * 3 + 2];
        rgba[d + 3] = trns && e < trns.length ? trns[e] : 255;
      }
    }
  return { w, h, rgba };
}

// ---------------------------------------------------------------- forms (colour types)

export function formsOf(rgba, w, h) {
  const n = w * h;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let grey = true;
  let opaque = true;
  const counts = new Map();
  let many = false;
  for (let i = 0; i < n; i++) {
    const d = i * 4;
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const forms = [];
  if (!many) {
    const cols = [...counts.keys()].map((word) => {
      const b = new Uint8Array(Uint32Array.of(word).buffer);
      return { word, r: b[0], g: b[1], b: b[2], a: b[3], count: counts.get(word) };
    });
    const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
    // The colour most rows start with: as entry 0 it runs on from each row's filter byte 0.
    const edge = new Map();
    for (let y = 0; y < h; y++) {
      edge.set(u32[y * w], (edge.get(u32[y * w]) ?? 0) + 1);
      edge.set(u32[y * w + w - 1], (edge.get(u32[y * w + w - 1]) ?? 0) + 1);
    }
    const byCount = (x, y) => y.count - x.count || x.word - y.word;
    const lead = [...cols].sort((x, y) => (edge.get(y.word) ?? 0) - (edge.get(x.word) ?? 0) || byCount(x, y))[0];
    const transparentFirst = (x, y) => (x.a === 255 ? 1 : 0) - (y.a === 255 ? 1 : 0);
    const orders = [
      // Entry 0 the leading colour, then the transparent ones, then by count.
      [lead, ...cols.filter((c) => c !== lead).sort((x, y) => transparentFirst(x, y) || byCount(x, y))],
      // By luminance: neighbours in tone are neighbours in index, which the filters like.
      [...cols].sort((x, y) => transparentFirst(x, y) || lum(x) - lum(y) || x.a - y.a || x.word - y.word),
    ];
    for (const order of orders) {
      const index = new Map(order.map((c, i) => [c.word, i]));
      const plte = new Uint8Array(order.length * 3);
      let nt = 0;
      order.forEach((c, i) => {
        plte[i * 3] = c.r;
        plte[i * 3 + 1] = c.g;
        plte[i * 3 + 2] = c.b;
        if (c.a !== 255) nt = i + 1;
      });
      const trns = nt ? Uint8Array.from(order.slice(0, nt), (c) => c.a) : null;
      const s = new Uint8Array(n);
      for (let i = 0; i < n; i++) s[i] = index.get(u32[i]);
      forms.push({ ct: 3, bpp: 1, s, plte, trns, extra: 12 + plte.length + (trns ? 12 + trns.length : 0) });
    }
    if (!grey) return forms;
  }
  const ct = grey ? (opaque ? 0 : 4) : opaque ? 2 : 6;
  const bpp = ct === 0 ? 1 : ct === 4 ? 2 : ct === 2 ? 3 : 4;
  let s;
  if (ct === 6) s = rgba;
  else {
    s = new Uint8Array(n * bpp);
    for (let i = 0; i < n; i++) {
      const d = i * 4;
      if (ct === 0) s[i] = rgba[d];
      else if (ct === 4) {
        s[i * 2] = rgba[d];
        s[i * 2 + 1] = rgba[d + 3];
      } else {
        s[i * 3] = rgba[d];
        s[i * 3 + 1] = rgba[d + 1];
        s[i * 3 + 2] = rgba[d + 2];
      }
    }
  }
  forms.push({ ct, bpp, s, plte: null, trns: null, extra: 0 });
  return forms;
}

// ---------------------------------------------------------------- filters

/** All five filterings of every row: F[t] is h rows of stride bytes. */
export function allFilters(s, w, h, bpp) {
  const stride = w * bpp;
  const F = [s, new Uint8Array(h * stride), new Uint8Array(h * stride), new Uint8Array(h * stride), new Uint8Array(h * stride)];
  const f1 = F[1];
  const f2 = F[2];
  const f3 = F[3];
  const f4 = F[4];
  for (let y = 0; y < h; y++) {
    const o = y * stride;
    for (let i = 0; i < stride; i++) {
      const x = s[o + i];
      const a = i >= bpp ? s[o + i - bpp] : 0;
      const b = y > 0 ? s[o + i - stride] : 0;
      const c = y > 0 && i >= bpp ? s[o + i - stride - bpp] : 0;
      f1[o + i] = x - a;
      f2[o + i] = x - b;
      f3[o + i] = x - ((a + b) >> 1);
      const q = a + b - c;
      const pa = q > a ? q - a : a - q;
      const pb = q > b ? q - b : b - q;
      const pc = q > c ? q - c : c - q;
      f4[o + i] = x - (pa <= pb && pa <= pc ? a : pb <= pc ? b : c);
    }
  }
  return F;
}

/** The raw PNG data of rows [y0, y1) with the filter types in `rows`. */
export function assemble(F, rows, stride, y0, y1) {
  const raw = new Uint8Array((y1 - y0) * (stride + 1));
  for (let y = y0; y < y1; y++) {
    const at = (y - y0) * (stride + 1);
    raw[at] = rows[y];
    raw.set(F[rows[y]].subarray(y * stride, (y + 1) * stride), at + 1);
  }
  return raw;
}

function minsumRows(F, stride, h) {
  const rows = new Uint8Array(h);
  for (let y = 0; y < h; y++) {
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      const f = F[t];
      let sum = 0;
      for (let i = y * stride, e = i + stride; i < e; i++) {
        const v = f[i];
        sum += v < 128 ? v : 256 - v;
      }
      if (sum < best) {
        best = sum;
        rows[y] = t;
      }
    }
  }
  return rows;
}

// The zlib level every plan is weighed at: 6, or 1 for an image so noisy that zlib's match search buys nothing.
let ZL = 6;
/** Estimated milliseconds on the reference machine per counted unit of work: the budget's currency. */
const MS = { call: 0.0466, inMB: 1.67, outKB: 0.083, inMBnoisy: 3.14, outKBnoisy: 0.021, unit: 1.6e-6, fixed: 40, perByte: 2.5e-5 };

/** What zlib has been asked to do so far: calls, bytes in, bytes out. The work budget is kept by these counts. */
export const zwork = { calls: 0, in: 0, out: 0, ms: 0 };
const zsize = (raw) => {
  const size = deflateSync(raw, { level: ZL, memLevel: 9 }).length;
  zwork.calls++;
  zwork.in += raw.length;
  zwork.out += size;
  zwork.ms += MS.call + (raw.length / 1e6) * (ZL === 6 ? MS.inMB : MS.inMBnoisy) + (size / 1e3) * (ZL === 6 ? MS.outKB : MS.outKBnoisy);
  return size;
};

/**
 * Greedy band refinement: for each band of `band` rows, try each filter for the whole band and keep the one whose
 * deflate (primed with the 32 KiB before it, followed by `tail` rows after it) is smallest.
 */
export function refineBands(F, rows, stride, h, band, tail, filters = [0, 1, 2, 3, 4]) {
  const line = stride + 1;
  for (let y0 = 0; y0 < h; y0 += band) {
    const y1 = Math.min(h, y0 + band);
    const y2 = Math.min(h, y1 + tail);
    const ctxRows = Math.min(y0, Math.ceil(32768 / line));
    const ctx = ctxRows > 0 ? assemble(F, rows, stride, y0 - ctxRows, y0) : null;
    const dict = ctx === null ? null : ctx.subarray(Math.max(0, ctx.length - 32768));
    const keep = rows.slice(y0, y1);
    let best = Infinity;
    let bestT = -1;
    for (let fi = -1; fi < filters.length; fi++) {
      const t = fi < 0 ? -1 : filters[fi];
      if (t >= 0) {
        let same = true;
        for (let y = y0; y < y1; y++) if (keep[y - y0] !== t) same = false;
        if (same) continue;
        for (let y = y0; y < y1; y++) rows[y] = t;
      }
      const raw = assemble(F, rows, stride, y0, y2);
      const size = deflateSync(raw, dict === null ? { level: ZL, memLevel: 9 } : { level: ZL, memLevel: 9, dictionary: dict }).length;
      zwork.calls++;
      zwork.in += raw.length;
      zwork.out += size;
      zwork.ms += MS.call + (raw.length / 1e6) * (ZL === 6 ? MS.inMB : MS.inMBnoisy) + (size / 1e3) * (ZL === 6 ? MS.outKB : MS.outKBnoisy);
      if (size < best) {
        best = size;
        bestT = t;
      }
      if (t >= 0) rows.set(keep, y0);
    }
    if (bestT >= 0) for (let y = y0; y < y1; y++) rows[y] = bestT;
  }
}

/**
 * A filter plan by dynamic programming over the rows: the state is a row's filter, a step's cost the deflated bytes
 * of the next row after the `keep` rows before it on the best path into that state.
 */
export function viterbiRows(F, stride, h, keep, level, fan = 5) {
  const line = stride + 1;
  const ctxLen = keep * line;
  let ctx = [];
  let cost = new Float64Array(5);
  const back = new Uint8Array(h * 5);
  const row = new Uint8Array(line);
  for (let y = 0; y < h; y++) {
    const nextCost = new Float64Array(5).fill(Infinity);
    const nextCtx = [];
    // A row is stepped to from its own filter and from the `fan` cheapest states so far.
    const from = [0, 1, 2, 3, 4].sort((a, b) => cost[a] - cost[b] || a - b).slice(0, fan);
    for (let t = 0; t < 5; t++) {
      row[0] = t;
      row.set(F[t].subarray(y * stride, (y + 1) * stride), 1);
      let bestS = 0;
      if (y === 0) nextCost[t] = deflateRawSync(row, { level, memLevel: 9 }).length;
      else {
        for (let p = 0; p < 5; p++) {
          if (p !== t && !from.includes(p)) continue;
          const c = cost[p] + deflateRawSync(row, { level, memLevel: 9, dictionary: ctx[p] }).length;
          if (c < nextCost[t]) {
            nextCost[t] = c;
            bestS = p;
          }
        }
      }
      back[y * 5 + t] = bestS;
      const prev = y === 0 ? null : ctx[bestS];
      const have = prev === null ? 0 : prev.length;
      const total = have + line > ctxLen ? ctxLen : have + line;
      const nc = new Uint8Array(total);
      if (have > 0) nc.set(prev.subarray(have - (total - line)), 0);
      nc.set(row, total - line);
      nextCtx.push(nc);
    }
    cost = nextCost;
    ctx = nextCtx;
  }
  const rows = new Uint8Array(h);
  let t = 0;
  for (let k = 1; k < 5; k++) if (cost[k] < cost[t]) t = k;
  for (let y = h - 1; y >= 0; y--) {
    rows[y] = t;
    t = back[y * 5 + t];
  }
  return rows;
}

/** The cheapest whole-image filter plan of a form by zlib: each fixed filter and the minimum-sum heuristic. */
export function screenForm(form, w, h, quick = false) {
  const stride = w * form.bpp;
  const F = allFilters(form.s, w, h, form.bpp);
  const all = [];
  const consider = (rows, fixed) => {
    all.push({ rows, size: zsize(assemble(F, rows, stride, 0, h)), fixed });
  };
  // A noisy image is slow to weigh whole: its fixed filters are ranked on every eighth row first, and only the
  // best two go on to the whole-image weighing.
  let fixed = [0, 1, 2, 3, 4];
  if (quick) {
    const probe = new Uint8Array(Math.floor(h / 8) * stride);
    const sizes = fixed.map((t) => {
      for (let k = 0; k < Math.floor(h / 8); k++) probe.set(F[t].subarray(k * 8 * stride, (k * 8 + 1) * stride), k * stride);
      return deflateSync(probe, { level: 1 }).length;
    });
    fixed = fixed.sort((x, y) => sizes[x] - sizes[y] || x - y).slice(0, 2).sort((x, y) => x - y);
  }
  for (const t of fixed) consider(new Uint8Array(h).fill(t), t);
  consider(minsumRows(F, stride, h), undefined);
  all.sort((x, y) => x.size - y.size);
  const best = all[0];
  return { form, F, stride, rows: best.rows, size: best.size, total: best.size + form.extra, ranked: all };
}

// ---------------------------------------------------------------- main

/**
 * Marks for Up the rows that repeat the row above exactly and change value along the row at least `turns` times:
 * under Up such a row is all zeros, cheaper than copying it from a line's distance or spelling its runs again.
 */
function upRows(sm, stride, bpp, h, rows, turns) {
  for (let y = 1; y < h; y++) {
    const o = y * stride;
    let same = true;
    for (let i = 0; i < stride; i++) {
      if (sm[o + i] !== sm[o + i - stride]) {
        same = false;
        break;
      }
    }
    if (!same) continue;
    let changes = 0;
    for (let i = bpp; i < stride && changes < turns; i++) if (sm[o + i] !== sm[o + i - bpp]) changes++;
    if (changes >= turns) rows[y] = 2;
  }
}

/**
 * Among the rows a plan already filters, each takes the filter (Sub, Up, Average or Paeth) whose bytes are
 * cheapest under the histogram of all the filtered rows: where literals dominate, that is what the block's code
 * will charge. A few rounds, in place.
 */
function entropyRefine(F, stride, h, rows, rounds) {
  const hist = new Float64Array(256);
  const cost = new Float64Array(256);
  for (let round = 0; round < rounds; round++) {
    hist.fill(0);
    let total = 0;
    for (let y = 0; y < h; y++) {
      if (rows[y] === 0) continue;
      const f = F[rows[y]];
      for (let i = y * stride, e = i + stride; i < e; i++) hist[f[i]]++;
      total += stride;
    }
    if (total === 0) return;
    const t = Math.log2(total + 128);
    for (let v = 0; v < 256; v++) cost[v] = t - Math.log2(hist[v] + 0.5);
    let changed = false;
    for (let y = 0; y < h; y++) {
      if (rows[y] === 0) continue;
      let best = Infinity;
      let bt = rows[y];
      for (let ft = 1; ft < 5; ft++) {
        const f = F[ft];
        let c = 0;
        for (let i = y * stride, e = i + stride; i < e; i++) c += cost[f[i]];
        if (c < best) {
          best = c;
          bt = ft;
        }
      }
      if (bt !== rows[y]) {
        rows[y] = bt;
        changed = true;
      }
    }
    if (!changed) return;
  }
}

const zms = () => zwork.ms;

/** A screenshot's pixels and the forms it can be written in: {w, h, forms, n} with n its raw data's bytes. */
export function prepare(buf, cfg = {}) {
  const { w, h, rgba } = readPng(buf);
  let forms = formsOf(rgba, w, h);
  // A colour image of few colours goes by the leading-colour palette alone; a grey one by the luminance palette
  // or as grey samples.
  if (forms.length === 2) forms = cfg.twoFlat ? forms : [forms[0]];
  else if (forms.length === 3) forms = [forms[1], forms[2]];
  // How noisy the image is: the share of its bytes a fast deflate of every eighth Paeth row keeps.
  const f = forms[forms.length - 1];
  const stride = w * f.bpp;
  const probe = new Uint8Array(Math.floor(h / 8) * stride);
  {
    const sm = f.s;
    const bpp = f.bpp;
    for (let k = 0; k < Math.floor(h / 8); k++) {
      const y = k * 8;
      const o = y * stride;
      const q = k * stride;
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? sm[o + i - bpp] : 0;
        const b = y > 0 ? sm[o + i - stride] : 0;
        const c = y > 0 && i >= bpp ? sm[o + i - stride - bpp] : 0;
        const p = a + b - c;
        const pa = p > a ? p - a : a - p;
        const pb = p > b ? p - b : b - p;
        const pc = p > c ? p - c : c - p;
        probe[q + i] = sm[o + i] - (pa <= pb && pa <= pc ? a : pb <= pc ? b : c);
      }
    }
  }
  const noise = deflateSync(probe, { level: 1 }).length / probe.length;
  // A flat image (one palette form) is cheap and gains the most from full effort: it has a fixed claim on the
  // budget. The others weigh in by a fixed part and their raw bytes, a noisy one's counted heavier.
  const lone = forms.length === 1 && forms[0].ct === 3;
  const weight = lone ? 0 : 1350000 + h * (stride + 1) * (noise > 0.1 ? 1.8 : 1);
  return { w, h, forms, n: h * (stride + 1), pixels: rgba.length, noise, weight };
}

/**
 * The image as the smallest PNG the work `share` (estimated milliseconds) allows. The effort of every stage is
 * chosen from counted work alone, so two runs take the same choices. Returns {png, used}.
 */
export function squeezePrepared(prep, cfg = {}) {
  const { w, h, forms } = prep;
  const share = cfg.share ?? Infinity;
  // A noisy image's counted deflate work runs slower than a clean one's.
  const unit = MS.unit * (prep.noise > 0.16 ? 1.45 : prep.noise > 0.1 ? 1.3 : 1);
  // How far the essential steps may overdraw the share.
  const soft = cfg.soft ?? 1.3;
  const z0 = zms();
  const fixed = MS.fixed + prep.pixels * MS.perByte * (1 + forms.length);
  const used = () => fixed + zms() - z0;
  ZL = prep.noise > (cfg.noisy ?? 0.1) ? (cfg.nl ?? 4) : (cfg.zl ?? 6);
  let pick = null;
  for (let fi = 0; fi < forms.length; fi++) {
    if (forms.length === 1 && forms[0].ct === 3) {
      pick = { form: forms[0], F: allFilters(forms[0].s, w, h, 1), stride: w, rows: new Uint8Array(h), size: 0, total: 0, ranked: [{ rows: new Uint8Array(h), fixed: 0 }] };
      break;
    }
    if (cfg.form !== undefined && cfg.form !== fi && cfg.form < forms.length) continue;
    const r = screenForm(forms[fi], w, h, cfg.quick ?? prep.noise > 0.1);
    if (cfg.log) cfg.log('form ' + fi + ' ct ' + forms[fi].ct + ' zlib ' + r.total + ' rows ' + r.rows[0] + '..' + r.rows[h - 1]);
    if (pick === null || r.total < pick.total) pick = r;
  }
  const { form, stride } = pick;
  let F = pick.F;
  const line = stride + 1;
  const n = h * line;
  // The least the final deflate of this image is expected to take.
  // For a noisy image that deflate includes the second starting point and two rounds: they buy more there than
  // the band search does.
  const floor = 100 + (n / 1e6) * (prep.noise > 0.1 ? cfg.noisyFloor ?? 520 : prep.noise > (cfg.grain ?? 0.04) ? 330 : 220);
  // Band refinement, coarse to fine, each level only while the share allows it; then once more from the
  // runner-up plan when the share is ample, zlib choosing between the two results.
  let rows = pick.rows.slice();
  let size = Infinity;
  let levels = 0;
  // Palette indices of a flat image are best left unfiltered: no search there.
  const flat = forms.length === 1 && form.ct === 3 && cfg.flatBands !== true;
  if (flat) {
    rows.fill(0);
    // A row that repeats the row above it, and is not one colour throughout, is all zeros under Up: cheaper
    // than copying the row from a line's distance.
    if (cfg.exactUp !== false) upRows(form.s, stride, 1, h, rows, cfg.turns ?? 1);
  } else {
    const bands = cfg.bands ?? [[64, 8], [16, 4], [4, 2]];
    // The filters a band may take: all five at the coarsest level; after it, those the plan already uses and the
    // whole-image screening's best few.
    let tried = [0, 1, 2, 3, 4];
    const top = pick.ranked.filter((c) => c.fixed !== undefined).slice(0, cfg.nf ?? 2).map((c) => c.fixed);
    const costOf = (band, tail) => {
      const bandsN = Math.ceil(h / band);
      return bandsN * tried.length * MS.call + ((bandsN * tried.length * (band + tail) * line + n) / 1e6) * (ZL === 6 ? MS.inMB : MS.inMBnoisy) * 1.2;
    };
    /** One level of band refinement over a plan, kept only if zlib finds the whole image smaller. */
    const level = (plan, band, tail) => {
      const trial = plan.rows.slice();
      refineBands(F, trial, stride, h, band, tail, tried);
      const z = zsize(assemble(F, trial, stride, 0, h));
      levels++;
      return z < plan.size ? { rows: trial, size: z } : plan;
    };
    let plan = { rows, size: zsize(assemble(F, rows, stride, 0, h)) };
    for (let li = 0; li < bands.length; li++) {
      const [band, tail] = bands[li];
      // The two coarse levels are the best-spent work there is: they may overdraw the share (the images after
      // this one make it up), the finer ones may not.
      if (used() + costOf(band, tail) + floor > (li < 2 ? share * soft : share)) break;
      const before = plan;
      plan = level(plan, band, tail);
      // The coarsest level again from the runner-up plan, where the share allows: band search keeps to the
      // neighbourhood of its start, and the two starts lead to different plans.
      if (li === 0 && pick.ranked.length > 1 && (cfg.starts ?? 2) > 1 && used() + 2.2 * costOf(band, tail) + (cfg.fullMs ?? 2) * floor <= share) {
        const other = pick.ranked[1].rows;
        const second = level({ rows: other, size: zsize(assemble(F, other, stride, 0, h)) }, band, tail);
        if (cfg.log) cfg.log('starts: ' + plan.size + ' and ' + second.size);
        if (second.size < plan.size) plan = second;
      }
      tried = [0, 1, 2, 3, 4].filter((t) => top.includes(t) || plan.rows.includes(t) || before.rows.includes(t));
    }
    rows = plan.rows;
    if (cfg.exactUpAll) upRows(form.s, stride, form.bpp, h, rows, cfg.turnsAll ?? 8);
    if (cfg.entropy && prep.noise > (cfg.entropyAt ?? 0.04)) {
      const trial = rows.slice();
      entropyRefine(F, stride, h, trial, cfg.entropy);
      const z = zsize(assemble(F, trial, stride, 0, h));
      if (cfg.log) cfg.log('entropy refine zlib ' + z + ' vs ' + plan.size);
      if (z < plan.size || cfg.entropyForce) rows = trial;
    }
    size = plan.size;
  }
  const bpp = form.bpp;
  // The fixed distances the match finder always tries: the pixel to the left, the row above and its neighbours.
  // A flat image (one palette form, clean: its rows repeat far up) also gets the pixels further left, the second row
  // above with its neighbours, and every farther row straight up; elsewhere those breed more chance matches
  // than they are worth.
  const set = new Set([1, bpp, line - bpp, line, line + bpp]);
  if (cfg.probes === 'all' || (cfg.probes !== 'few' && forms.length === 1 && form.ct === 3 && !(prep.noise > (cfg.grain ?? 0.04)))) {
    for (const d of [2 * bpp, 3 * bpp, 4 * bpp, 2 * line - bpp, 2 * line + bpp]) set.add(d);
    for (let k = 2; k * line <= 32768; k++) set.add(k * line);
  }
  const probes = [...set].sort((x, y) => x - y);
  const raw = assemble(F, rows, stride, 0, h);
  // The five filterings are done with: let them go before the deflate takes its own memory.
  F = null;
  pick = null;
  // A very noisy image has few matches to find: a shallow tree search there.
  const cut = cfg.cut ?? (prep.noise > (cfg.shallowAt ?? 9) ? 16 : share - used() > 0.6 * floor ? 64 : 24);
  // Under a full-length copy of the rows above, the tree is left alone for images of whole-pixel bytes (it keeps
  // older sources within reach); for one-byte pixels every position is kept.
  const d = new Deflater(raw, cut, 0, probes, 1, bpp >= 3);
  let tier = '';
  let mfMs = 0;
  let passMs = 0;
  d.chooseTier = (passWork) => {
    // How many more passes over the data the share still pays for, and what they are best spent on: a step
    // against the block's own statistics first; for a grainy image the second starting point next; then
    // re-splitting rounds; for a clean image the second starting point last.
    passMs = passWork * unit;
    mfMs = (d.work - passWork) * unit;
    const passes = (share - used() - d.work * unit) / passMs;
    // The first rungs of the ladder may overdraw the share too.
    const lenient = (share * soft - used() - d.work * unit) / passMs;
    const grainy = prep.noise > (cfg.grain ?? 0.04);
    // The ladder, cheapest first: re-splitting rounds (each a pass against the blocks' own statistics); for a
    // grainy image the second starting point as soon as one round is paid; at the top, a scouting step and a
    // full step for every block before the rounds.
    let iters = 0;
    let scout = 0;
    let basin = false;
    let rounds = 0;
    if (grainy) {
      if (passes >= 6.4) [scout, basin, iters, rounds] = [1, true, 1, passes >= 7.5 ? 3 : 2];
      else if (lenient >= 2) [basin, rounds] = [true, passes >= 4.2 ? 3 : passes >= 3.1 ? 2 : 1];
      else if (lenient >= 1.1) rounds = 1;
    } else if (passes >= 6.4) [scout, basin, iters, rounds] = [1, true, 1, passes >= 7.5 ? 3 : 2];
    else rounds = passes >= 4.4 ? 4 : passes >= 3.3 ? 3 : passes >= 2.2 ? 2 : lenient >= 1.1 ? 1 : 0;
    if (cfg.tier !== undefined) [scout, basin, iters, rounds] = cfg.tier;
    d.scout = scout;
    d.basins = basin ? [[0.5, 8, 6]] : [];
    d.resplit = rounds;
    tier = '' + scout + iters + (basin ? 'b' : '-') + rounds;
    return iters;
  };
  let idat = d.compress(1, 1, 64);
  // Never trust a stream unread: if it does not inflate to the very bytes, zlib's own takes its place.
  let sound = false;
  try {
    const back = inflateSync(idat);
    sound = back.length === raw.length && Buffer.compare(back, raw) === 0;
  } catch {
    sound = false;
  }
  if (!sound) idat = deflateSync(raw, { level: 9, memLevel: 9 });
  const total = used() + d.work * unit;
  if (cfg.log) cfg.log('share ' + share.toFixed(0) + ' used ' + total.toFixed(0) + ' bands ' + levels + ' zplan ' + size + ' cut ' + cut + ' tier ' + tier + ' mf ' + mfMs.toFixed(0) + ' pass ' + passMs.toFixed(0) + ' nMB ' + (n / 1e6).toFixed(2));
  return { png: writePng(w, h, form.ct, form.plte, form.trns, idat), used: total };
}

export function squeeze(buf, cfg = {}) {
  return squeezePrepared(prepare(buf), cfg).png;
}

/** The image again as an RGBA PNG by zlib alone, every row unfiltered: the answer of last resort. */
export function plain(buf) {
  const { w, h, rgba } = readPng(buf);
  const stride = w * 4;
  const raw = new Uint8Array(h * (stride + 1));
  for (let y = 0; y < h; y++) raw.set(rgba.subarray(y * stride, (y + 1) * stride), y * (stride + 1) + 1);
  return writePng(w, h, 6, null, null, deflateSync(raw, { level: 9, memLevel: 9 }));
}
