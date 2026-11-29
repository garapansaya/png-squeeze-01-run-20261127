// png-squeeze entry: lossless PNG re-encoder for 1280x720 RGBA screenshots.
//
// Strategy (all from scratch, no third-party code):
//  1. Decode the input PNG to RGBA (own decoder: all filters, colour types
//     0/2/3/4/6 at bit depth 8, single zlib stream).
//  2. Analyse the pixels: opaque? grey? at most 256 distinct RGBA colours?
//     A single fully-transparent colour value that no opaque pixel uses?
//  3. Try the lossless forms that can hold the image exactly and keep the
//     smallest after real compression:
//       - palette (colour type 3, <=256 colours), entries ordered by count
//         and by luminance, transparent entries first so tRNS stays short;
//       - grey (0) / grey+alpha (4) when every pixel is grey;
//       - RGB (2) / RGBA (6), with a tRNS key instead of an alpha channel
//         when the image has exactly one transparent value;
//     For each form, try filter choices per row: fixed 0/1/2/4, the
//     minimum-sum heuristic (PNG spec 12.8), the fewest-distinct-pairs
//     heuristic and an entropy heuristic; each candidate is weighed by
//     its actual zlib level 9 stream (plus PLTE/tRNS chunk bytes), the
//     smallest wins.
//  4. Re-compress the winning filtered data with every encoder and keep
//     the smallest stream: zlib level 9, zlib with the filtered strategy,
//     zlib split into row bands (tables adapt per band), and my own
//     optimal-parse DEFLATE encoder; every non-zlib winner must inflate
//     back to exactly the filtered data, or it is dropped.
//  5. Emit a minimal PNG: IHDR, PLTE, tRNS, one IDAT, IEND only.
//     Deterministic: fixed candidate order, first win on a tie, fixed
//     search caps, no clock, no randomness, no environment input beyond
//     input/output dirs.
//  6. Any failure on an instance falls back to copying the input file, so
//     the instance is still answered in a valid format.
//
// Runs as `node /bot/main.ts` (Node 22, type stripping): this file is plain
// JavaScript in a .ts file, no TypeScript-only syntax, only node: builtins.
import { copyFileSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants as zlibConstants, deflateRawSync, deflateSync, inflateSync } from 'node:zlib';

// ---------------------------------------------------------------- CRC32
const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c >>> 0;
  }
  return t;
})();

function crc32(buf, start, end) {
  let c = 0xffffffff;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

// ---------------------------------------------------------------- PNG out
function chunk(type, data) {
  const out = new Uint8Array(12 + data.length);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, data.length);
  out[4] = type.charCodeAt(0);
  out[5] = type.charCodeAt(1);
  out[6] = type.charCodeAt(2);
  out[7] = type.charCodeAt(3);
  out.set(data, 8);
  dv.setUint32(8 + data.length, crc32(out, 4, 8 + data.length));
  return out;
}

function ihdr(width, height, colourType) {
  const d = new Uint8Array(13);
  const dv = new DataView(d.buffer);
  dv.setUint32(0, width);
  dv.setUint32(4, height);
  d[8] = 8; // bit depth
  d[9] = colourType;
  d[10] = 0; // compression
  d[11] = 0; // filter
  d[12] = 0; // interlace
  return d;
}

function pngOf(width, height, colourType, plte, trns, idat) {
  const parts = [new Uint8Array([137, 80, 78, 71, 13, 10, 26, 10]), chunk('IHDR', ihdr(width, height, colourType))];
  if (plte !== null) parts.push(chunk('PLTE', plte));
  if (trns !== null) parts.push(chunk('tRNS', trns));
  parts.push(chunk('IDAT', idat));
  parts.push(chunk('IEND', new Uint8Array(0)));
  let n = 0;
  for (const p of parts) n += p.length;
  const out = new Uint8Array(n);
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
}

// ---------------------------------------------------------------- PNG in
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}

// Unfilter one row (out) from filtered bytes (inp), given previous raw row.
function unfilterRow(type, inp, prev, bpp, out) {
  const n = inp.length;
  if (type === 0) { out.set(inp); return; }
  if (type === 1) {
    for (let i = 0; i < n; i++) {
      const left = i >= bpp ? out[i - bpp] : 0;
      out[i] = (inp[i] + left) & 0xff;
    }
    return;
  }
  if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = (inp[i] + (prev ? prev[i] : 0)) & 0xff;
    return;
  }
  if (type === 3) {
    for (let i = 0; i < n; i++) {
      const left = i >= bpp ? out[i - bpp] : 0;
      const up = prev ? prev[i] : 0;
      out[i] = (inp[i] + ((left + up) >> 1)) & 0xff;
    }
    return;
  }
  // Paeth
  for (let i = 0; i < n; i++) {
    const left = i >= bpp ? out[i - bpp] : 0;
    const up = prev ? prev[i] : 0;
    const upLeft = i >= bpp && prev ? prev[i - bpp] : 0;
    out[i] = (inp[i] + paeth(left, up, upLeft)) & 0xff;
  }
}

function decodePng(bytes) {
  if (bytes.length < 8 || bytes[0] !== 137 || bytes[1] !== 80 || bytes[2] !== 78 || bytes[3] !== 71) {
    throw new Error('not a PNG');
  }
  let off = 8;
  let width = 0, height = 0, bitDepth = 0, colourType = 0, interlace = 0;
  let plte = null, trns = null;
  const idatParts = [];
  while (off + 8 <= bytes.length) {
    const dv = new DataView(bytes.buffer, bytes.byteOffset + off, 8);
    const len = dv.getUint32(0);
    const type = String.fromCharCode(bytes[off + 4], bytes[off + 5], bytes[off + 6], bytes[off + 7]);
    const data = bytes.subarray(off + 8, off + 8 + len);
    if (type === 'IHDR') {
      const d = new DataView(data.buffer, data.byteOffset, data.length);
      width = d.getUint32(0); height = d.getUint32(4);
      bitDepth = data[8]; colourType = data[9]; interlace = data[12];
    } else if (type === 'PLTE') {
      plte = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idatParts.push(data);
    } else if (type === 'IEND') {
      break;
    }
    off += 12 + len;
  }
  if (bitDepth !== 8) throw new Error('bit depth is not 8');
  if (interlace !== 0) throw new Error('interlaced');
  if (width <= 0 || height <= 0) throw new Error('no IHDR');
  const channels = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[colourType];
  if (channels === undefined) throw new Error('unsupported colour type ' + colourType);
  let total = 0;
  for (const p of idatParts) total += p.length;
  const z = new Uint8Array(total);
  let o = 0;
  for (const p of idatParts) { z.set(p, o); o += p.length; }
  const raw = inflateSync(z);
  const stride = width * channels;
  if (raw.length !== height * (stride + 1)) throw new Error('IDAT length mismatch');
  const samples = new Uint8Array(height * stride);
  let prev = null;
  const rowBuf = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const at = y * (stride + 1);
    const f = raw[at];
    if (f > 4) throw new Error('bad filter ' + f);
    unfilterRow(f, raw.subarray(at + 1, at + 1 + stride), prev, channels, rowBuf);
    samples.set(rowBuf, y * stride);
    prev = samples.subarray(y * stride, (y + 1) * stride);
  }
  // Convert samples to RGBA.
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) {
    rgba.set(samples);
  } else if (colourType === 2) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2]; rgba[d + 3] = 255;
    }
  } else if (colourType === 0) {
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g; rgba[d + 3] = 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      const g = samples[s];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g; rgba[d + 3] = samples[s + 1];
    }
  } else {
    // Palette.
    if (plte === null) throw new Error('palette image without PLTE');
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const idx = samples[i] * 3;
      rgba[d] = plte[idx]; rgba[d + 1] = plte[idx + 1]; rgba[d + 2] = plte[idx + 2];
      rgba[d + 3] = trns && idx / 3 < trns.length ? trns[idx / 3] : 255;
    }
  }
  return { rgba, width, height };
}

// ---------------------------------------------------------------- analysis
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d], g = rgba[d + 1], b = rgba[d + 2], a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      // Arithmetic key, independent of platform byte order.
      const key = ((r * 256 + g) * 256 + b) * 256 + a;
      const k = counts.get(key);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(key, 1);
      } else counts.set(key, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [];
    for (const [key, count] of counts) {
      colours.push({
        r: Math.floor(key / 16777216) & 0xff,
        g: Math.floor(key / 65536) & 0xff,
        b: Math.floor(key / 256) & 0xff,
        a: key & 0xff,
        count,
      });
    }
  }
  return { opaque, grey, colours };
}

// The one fully-transparent value the image may key by tRNS (all other
// pixels opaque, no opaque pixel of that same value). Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

// Palette form: entries ordered transparent-first, then by `order`
// ('count' or 'luminance'); returns { plte, trns, indices }.
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  const entries = [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0, tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.r - y.r || x.g - y.g || x.b - y.b;
    return y.count - x.count || x.r - y.r || x.g - y.g || x.b - y.b;
  });
  const index = new Map();
  entries.forEach((c, i) => index.set(((c.r * 256 + c.g) * 256 + c.b) * 256 + c.a, i));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    indices[i] = index.get(((rgba[d] * 256 + rgba[d + 1]) * 256 + rgba[d + 2]) * 256 + rgba[d + 3]);
  }
  return { plte, trns, indices };
}

// ---------------------------------------------------------------- filters
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] - (i >= bpp ? cur[i - bpp] : 0)) & 0xff;
    return;
  }
  if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] - (prev ? prev[i] : 0)) & 0xff;
    return;
  }
  if (type === 3) {
    for (let i = 0; i < n; i++) {
      const left = i >= bpp ? cur[i - bpp] : 0;
      const up = prev ? prev[i] : 0;
      out[i] = (cur[i] - ((left + up) >> 1)) & 0xff;
    }
    return;
  }
  for (let i = 0; i < n; i++) {
    const left = i >= bpp ? cur[i - bpp] : 0;
    const up = prev ? prev[i] : 0;
    const upLeft = i >= bpp && prev ? prev[i - bpp] : 0;
    out[i] = (cur[i] - paeth(left, up, upLeft)) & 0xff;
  }
}

// Sum of absolute values of the signed bytes (PNG spec 12.8 heuristic).
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// Filter a whole image's samples with one choice per row.
// choice: fixed filter 0..4, 'minsum' (PNG spec 12.8), 'pairs' (fewest
// distinct neighbouring byte pairs) or 'entropy' (lowest sum of -log2 byte
// frequency, frequencies from a first minsum pass).
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) trial.push(new Uint8Array(stride));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  let entropyCost = null;
  if (choice === 'entropy') {
    const first = filtered(samples, width, height, bpp, 'minsum');
    const freq = new Float64Array(256);
    for (let i = 0; i < first.length; i++) freq[first[i]]++;
    entropyCost = new Float64Array(256);
    const total = first.length + 256;
    for (let i = 0; i < 256; i++) entropyCost[i] = -Math.log2((freq[i] + 1) / total);
  }
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t]);
      let cost;
      if (choice === 'minsum') {
        cost = signedSum(trial[t]);
      } else if (choice === 'pairs') {
        stamp++;
        let n = 0;
        const row = trial[t];
        for (let i = 1; i < row.length; i++) {
          const pair = (row[i - 1] << 8) | row[i];
          if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
        }
        cost = n;
      } else {
        let c = 0;
        const row = trial[t];
        for (let i = 0; i < row.length; i++) c += entropyCost[row[i]];
        cost = c;
      }
      if (cost < best) { best = cost; type = t; }
    }
    raw[at] = type;
    raw.set(trial[type], at + 1);
  }
  return raw;
}

// ---------------------------------------------------------------- deflate
// My own DEFLATE encoder (RFC 1951), written from the format itself:
// optimal-parse (shortest-path DP) LZ77 tokenisation, then per-block dynamic
// Huffman coding. It beats zlib level 9 on most of these screenshots (the
// optimal parse finds the long repeated rows and glyph runs zlib's lazy
// matcher misses), but not on all of them, so the screen keeps whichever of
// it and zlib is smaller for the winning filtered data, after checking the
// winner round-trips exactly. Deterministic: fixed search caps, fixed block
// size, no clock, no randomness.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
function lenSymbol(len) {
  let lo = 0, hi = 28;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (LEN_BASE[mid] <= len) lo = mid; else hi = mid - 1; }
  return lo;
}
function distSymbol(d) {
  let lo = 0, hi = 29;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (DIST_BASE[mid] <= d) lo = mid; else hi = mid - 1; }
  return lo;
}

function buildLengths(freq, maxBits) {
  const n = freq.length;
  const len = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return len;
  if (syms.length === 1) { len[syms[0]] = 1; return len; }
  const heap = [];
  const nodeLeft = [];
  const nodeRight = [];
  const push = (f, id) => {
    heap.push([f, id]);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heap[p][0] < heap[i][0] || (heap[p][0] === heap[i][0] && heap[p][1] <= heap[i][1])) break;
      const t = heap[p]; heap[p] = heap[i]; heap[i] = t; i = p;
    }
  };
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1, r = l + 1;
        let m = i;
        if (l < heap.length && (heap[l][0] < heap[m][0] || (heap[l][0] === heap[m][0] && heap[l][1] < heap[m][1]))) m = l;
        if (r < heap.length && (heap[r][0] < heap[m][0] || (heap[r][0] === heap[m][0] && heap[r][1] < heap[m][1]))) m = r;
        if (m === i) break;
        const t = heap[m]; heap[m] = heap[i]; heap[i] = t; i = m;
      }
    }
    return top;
  };
  for (const s of syms) push(freq[s], s);
  let next = n;
  while (heap.length > 1) {
    const a = pop(), b = pop();
    nodeLeft[next] = a[1]; nodeRight[next] = b[1];
    push(a[0] + b[0], next);
    next++;
  }
  const root = pop()[1];
  const depth = new Uint8Array(next);
  const stack = [root];
  depth[root] = 0;
  while (stack.length) {
    const id = stack.pop();
    if (nodeLeft[id] !== undefined) {
      depth[nodeLeft[id]] = depth[id] + 1;
      depth[nodeRight[id]] = depth[id] + 1;
      stack.push(nodeLeft[id], nodeRight[id]);
    }
  }
  for (const s of syms) len[s] = depth[s];
  const blCount = new Uint16Array(maxBits + 2);
  let overflow = 0;
  for (const s of syms) {
    if (len[s] > maxBits) { overflow++; len[s] = maxBits; }
    blCount[len[s]]++;
  }
  if (overflow > 0) {
    do {
      let bits = maxBits - 1;
      while (blCount[bits] === 0) bits--;
      blCount[bits]--;
      blCount[bits + 1] += 2;
      blCount[maxBits]--;
      overflow -= 2;
    } while (overflow > 0);
    const sorted = [...syms].sort((a, b) => freq[b] - freq[a] || a - b);
    let k = 0;
    for (let bits = 1; bits <= maxBits; bits++) {
      for (let j = 0; j < blCount[bits]; j++) len[sorted[k++]] = bits;
    }
  }
  return len;
}

function canonicalCodes(lengths) {
  const n = lengths.length;
  const blCount = new Uint16Array(16);
  for (let i = 0; i < n; i++) blCount[lengths[i]]++;
  blCount[0] = 0;
  const nextCode = new Uint16Array(16);
  let code = 0;
  for (let bits = 1; bits < 16; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint16Array(n);
  for (let i = 0; i < n; i++) {
    const l = lengths[i];
    if (l !== 0) codes[i] = nextCode[l]++;
  }
  return codes;
}

class BitWriter {
  constructor(cap) { this.buf = new Uint8Array(cap); this.pos = 0; this.bitBuf = 0; this.bitCnt = 0; }
  write(code, len) {
    this.bitBuf |= code << this.bitCnt;
    this.bitCnt += len;
    while (this.bitCnt >= 8) {
      this.buf[this.pos++] = this.bitBuf & 0xff;
      this.bitBuf >>>= 8;
      this.bitCnt -= 8;
    }
  }
  writeReversed(code, len) {
    let rev = 0;
    for (let i = 0; i < len; i++) { rev = (rev << 1) | ((code >> i) & 1); }
    this.write(rev, len);
  }
  align() {
    if (this.bitCnt > 0) {
      this.buf[this.pos++] = this.bitBuf & 0xff;
      this.bitBuf = 0; this.bitCnt = 0;
    }
  }
  bytes() { return this.buf.subarray(0, this.pos); }
}

function fixedCosts() {
  const litCost = new Float64Array(286);
  for (let i = 0; i < 144; i++) litCost[i] = 8;
  for (let i = 144; i < 256; i++) litCost[i] = 9;
  for (let i = 256; i < 280; i++) litCost[i] = 7;
  for (let i = 280; i < 286; i++) litCost[i] = 8;
  const distCost = new Float64Array(30).fill(5);
  return { litCost, lenCost: litCost, distCost };
}

function matchLenAt(data, a, b, maxLen) {
  let l = 0;
  const end = Math.min(maxLen, data.length - a, data.length - b);
  while (l + 4 <= end) {
    if (data[a + l] !== data[b + l] || data[a + l + 1] !== data[b + l + 1] ||
        data[a + l + 2] !== data[b + l + 2] || data[a + l + 3] !== data[b + l + 3]) break;
    l += 4;
  }
  while (l < end && data[a + l] === data[b + l]) l++;
  return l;
}

function emitBlock(bw, isFinal, tok, dist, t0, t1, litLen, litCode, distLen, distCode) {
  bw.write(isFinal ? 1 : 0, 1);
  bw.write(2, 2);
  let maxSym = 256;
  for (let i = t0; i < t1; i++) {
    const t = tok[i];
    const s = dist[i] === 0 ? t : 257 + lenSymbol(t);
    if (s > maxSym) maxSym = s;
  }
  const hlit = maxSym + 1 - 257;
  let maxDist = 0;
  for (let i = t0; i < t1; i++) if (dist[i] > 0) { const s = distSymbol(dist[i]); if (s > maxDist) maxDist = s; }
  const hdist = maxDist + 1;
  const seqLen = (257 + hlit) + hdist;
  const seq = new Uint8Array(seqLen);
  for (let i = 0; i < 257 + hlit; i++) seq[i] = litLen[i];
  for (let i = 0; i < hdist; i++) seq[257 + hlit + i] = distLen[i];
  const clFreq = new Float64Array(19);
  const runs = [];
  {
    let i = 0;
    while (i < seq.length) {
      const v = seq[i];
      let run = 1;
      while (i + run < seq.length && seq[i + run] === v) run++;
      if (v === 0) {
        let left = run;
        while (left >= 11) { const take = Math.min(left, 138); runs.push([18, take - 11]); clFreq[18]++; left -= take; }
        if (left >= 3) { runs.push([17, left - 3]); clFreq[17]++; left = 0; }
        while (left > 0) { runs.push([0, 0]); clFreq[0]++; left--; }
      } else {
        runs.push([v, 0]); clFreq[v]++;
        let left = run - 1;
        while (left >= 3) { const take = Math.min(left, 6); runs.push([16, take - 3]); clFreq[16]++; left -= take; }
        while (left > 0) { runs.push([v, 0]); clFreq[v]++; left--; }
      }
      i += run;
    }
  }
  const clLen = buildLengths(clFreq, 7);
  const clCode = canonicalCodes(clLen);
  const ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
  let hclen = 19;
  while (hclen > 4 && clLen[ORDER[hclen - 1]] === 0) hclen--;
  bw.write(hlit, 5);
  bw.write(hdist - 1, 5);
  bw.write(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) bw.write(clLen[ORDER[i]], 3);
  for (const [s, extra] of runs) {
    bw.writeReversed(clCode[s], clLen[s]);
    if (s === 16) bw.write(extra, 2);
    else if (s === 17) bw.write(extra, 3);
    else if (s === 18) bw.write(extra, 7);
  }
  for (let i = t0; i < t1; i++) {
    const t = tok[i];
    if (dist[i] === 0) {
      bw.writeReversed(litCode[t], litLen[t]);
    } else {
      const ls = lenSymbol(t);
      bw.writeReversed(litCode[257 + ls], litLen[257 + ls]);
      if (LEN_EXTRA[ls]) bw.write(t - LEN_BASE[ls], LEN_EXTRA[ls]);
      const d = dist[i];
      const ds = distSymbol(d);
      bw.writeReversed(distCode[ds], distLen[ds]);
      if (DIST_EXTRA[ds]) bw.write(d - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  bw.writeReversed(litCode[256], litLen[256]);
}

// Longest match at every position: an 8-byte hash table finds long matches
// (short chains, high quality), a 3-byte table finds short ones, and a
// position inherits the previous position's match shortened by one as a
// starting lower bound (a valid match there, so the search only needs to
// beat it). Caps are fixed, so the work is a function of the data alone.
// Caps of 64 keep the whole run well inside the 60 s wall on one CPU.
const CHAIN8 = 64;
const CHAIN3 = 64;
function findAllMatches(data) {
  const n = data.length;
  const head3 = new Int32Array(1 << 15).fill(-1);
  const prev3 = new Int32Array(n);
  const head8 = new Int32Array(1 << 16).fill(-1);
  const prev8 = new Int32Array(n);
  const bestLen = new Uint16Array(n);
  const bestDist = new Int32Array(n);
  const hash3 = (i) => (Math.imul(((data[i] << 16) ^ (data[i + 1] << 8) ^ data[i + 2]), 2654435761) >>> 17) & 0x7fff;
  const hash8 = (i) => {
    let h = data[i];
    h = Math.imul(h ^ data[i + 1], 2654435761);
    h = Math.imul(h ^ data[i + 2], 2654435761);
    h = Math.imul(h ^ data[i + 3], 2654435761);
    h = Math.imul(h ^ data[i + 4], 2654435761);
    h = Math.imul(h ^ data[i + 5], 2654435761);
    h = Math.imul(h ^ data[i + 6], 2654435761);
    h = Math.imul(h ^ data[i + 7], 2654435761);
    return (h >>> 16) & 0xffff;
  };
  for (let i = 0; i < n; i++) {
    let bl = 2, bd = 0;
    if (i > 0 && bestLen[i - 1] - 1 >= 3) {
      bl = bestLen[i - 1] - 1;
      bd = bestDist[i - 1];
    }
    if (i + 2 < n) {
      const maxLen = Math.min(258, n - i);
      if (i + 7 < n && bl < maxLen) {
        const h = hash8(i);
        let cand = head8[h];
        let chain = 0;
        while (cand >= 0 && chain < CHAIN8) {
          const d = i - cand;
          if (d > 32768) break;
          if (bl > 7 && data[cand + bl] !== data[i + bl]) { cand = prev8[cand]; chain++; continue; }
          const l = matchLenAt(data, cand, i, maxLen);
          if (l > bl) { bl = l; bd = d; if (l >= maxLen) break; }
          cand = prev8[cand];
          chain++;
        }
      }
      if (bl < 32) {
        const h = hash3(i);
        let cand = head3[h];
        let chain = 0;
        while (cand >= 0 && chain < CHAIN3) {
          const d = i - cand;
          if (d > 32768) break;
          if (bl > 2 && data[cand + bl] !== data[i + bl]) { cand = prev3[cand]; chain++; continue; }
          const l = matchLenAt(data, cand, i, maxLen);
          if (l > bl) { bl = l; bd = d; if (l >= maxLen) break; }
          cand = prev3[cand];
          chain++;
        }
      }
      if (bl >= 3) { bestLen[i] = bl; bestDist[i] = bd; }
    }
    if (i + 2 < n) {
      const h3 = hash3(i);
      prev3[i] = head3[h3];
      head3[h3] = i;
    }
    if (i + 7 < n) {
      const h8 = hash8(i);
      prev8[i] = head8[h8];
      head8[h8] = i;
    }
  }
  return { bestLen, bestDist };
}

function tryLengths(len, out) {
  let k = 0;
  const small = len < 10 ? len : 10;
  for (let l = 3; l <= small; l++) out[k++] = l;
  for (let b = 0; b < 29; b++) {
    const base = LEN_BASE[b];
    if (base > 10 && base < len) out[k++] = base;
  }
  if (len > 10) out[k++] = len;
  return k;
}

// Shortest-path parse of the data with a bit-cost model. `full` tries every
// match length (needed for exact alignment); the coarse set is enough for
// the first pass, whose only job is to seed the cost model.
function dpParse(data, bestLen, bestDist, litCost, lenCost, distCost, full) {
  const n = data.length;
  const cost = new Float64Array(n + 1).fill(Infinity);
  const prevLen = new Uint16Array(n + 1);
  const prevDist = new Int32Array(n + 1);
  cost[0] = 0;
  const lens = new Int32Array(40);
  const lenBitArr = new Float64Array(259);
  for (let L = 3; L <= 258; L++) {
    const ls = lenSymbol(L);
    lenBitArr[L] = lenCost[257 + ls] + LEN_EXTRA[ls];
  }
  for (let i = 0; i < n; i++) {
    const c = cost[i];
    if (c === Infinity) continue;
    const nc = c + litCost[data[i]];
    if (nc < cost[i + 1]) { cost[i + 1] = nc; prevLen[i + 1] = 0; }
    const ml = bestLen[i];
    if (ml >= 3) {
      const d = bestDist[i];
      const ds = distSymbol(d);
      const base = c + distCost[ds] + DIST_EXTRA[ds];
      if (full) {
        for (let L = 3; L <= ml; L++) {
          const total = base + lenBitArr[L];
          if (total < cost[i + L]) { cost[i + L] = total; prevLen[i + L] = L; prevDist[i + L] = d; }
        }
      } else {
        const k = tryLengths(ml, lens);
        for (let j = 0; j < k; j++) {
          const L = lens[j];
          const total = base + lenBitArr[L];
          if (total < cost[i + L]) { cost[i + L] = total; prevLen[i + L] = L; prevDist[i + L] = d; }
        }
      }
    }
  }
  const tok = new Int32Array(n + 1);
  const dist = new Int32Array(n + 1);
  let nTok = 0;
  const litFreq = new Float64Array(286);
  const distFreq = new Float64Array(30);
  let pos = n;
  const rev = [];
  while (pos > 0) {
    const L = prevLen[pos];
    if (L === 0) rev.push([data[pos - 1], 0]);
    else rev.push([L, prevDist[pos]]);
    pos -= L === 0 ? 1 : L;
  }
  for (let i = rev.length - 1; i >= 0; i--) {
    const [t, d] = rev[i];
    tok[nTok] = t; dist[nTok] = d;
    if (d === 0) litFreq[t]++;
    else { litFreq[257 + lenSymbol(t)]++; distFreq[distSymbol(d)]++; }
    nTok++;
  }
  litFreq[256]++;
  return { tok, dist, nTok, litFreq, distFreq };
}

// The custom DEFLATE stream for `data`, or null when it cannot be built.
// Two DP passes: a coarse one under fixed costs seeds the Huffman lengths,
// then a full one under those lengths; tokens are split into ~128 KiB blocks
// with a fresh dynamic Huffman table each.
function deflateCustom(data) {
  const { bestLen, bestDist } = findAllMatches(data);
  const fc = fixedCosts();
  const p1 = dpParse(data, bestLen, bestDist, fc.litCost, fc.lenCost, fc.distCost, false);
  const litLen1 = buildLengths(p1.litFreq, 15);
  const distLen1 = buildLengths(p1.distFreq, 15);
  const litCost2 = new Float64Array(286);
  for (let i = 0; i < 286; i++) litCost2[i] = litLen1[i] || 12;
  const distCost2 = new Float64Array(30);
  for (let i = 0; i < 30; i++) distCost2[i] = distLen1[i] || 8;
  const p2 = dpParse(data, bestLen, bestDist, litCost2, litCost2, distCost2, true);
  const bw = new BitWriter(data.length + 1024);
  bw.buf[bw.pos++] = 0x78; bw.buf[bw.pos++] = 0xda;
  const TARGET = 128 * 1024;
  const bounds = [];
  {
    let acc = 0, start = 0;
    for (let i = 0; i < p2.nTok; i++) {
      acc += p2.dist[i] === 0 ? 1 : p2.tok[i];
      if (acc >= TARGET && i + 1 < p2.nTok) { bounds.push([start, i + 1]); start = i + 1; acc = 0; }
    }
    bounds.push([start, p2.nTok]);
  }
  for (let bi = 0; bi < bounds.length; bi++) {
    const [t0, t1] = bounds[bi];
    const last = bi === bounds.length - 1;
    const lf = new Float64Array(286);
    const df = new Float64Array(30);
    for (let i = t0; i < t1; i++) {
      const t = p2.tok[i];
      if (p2.dist[i] === 0) lf[t]++;
      else { lf[257 + lenSymbol(t)]++; df[distSymbol(p2.dist[i])]++; }
    }
    lf[256] = 1;
    if (df.every((v) => v === 0)) df[0] = 1;
    const ll = buildLengths(lf, 15);
    const dl = buildLengths(df, 15);
    const lc = canonicalCodes(ll);
    const dc = canonicalCodes(dl);
    emitBlock(bw, last, p2.tok, p2.dist, t0, t1, ll, lc, dl, dc);
  }
  bw.align();
  let a = 1, c = 0;
  for (let i = 0; i < data.length; i++) { a = (a + data[i]) % 65521; c = (c + a) % 65521; }
  const adler = ((c << 16) | a) >>> 0;
  bw.buf[bw.pos++] = (adler >>> 24) & 0xff;
  bw.buf[bw.pos++] = (adler >>> 16) & 0xff;
  bw.buf[bw.pos++] = (adler >>> 8) & 0xff;
  bw.buf[bw.pos++] = adler & 0xff;
  return bw.bytes();
}

// zlib's stream split into row bands, each band flushed and the next given
// the previous 32 KiB as dictionary: the Huffman tables adapt to each band
// (text rows vs photo patches) while the stream stays one zlib stream.
function adler32(buf) {
  let a = 1, c = 0;
  for (let i = 0; i < buf.length; i++) { a = (a + buf[i]) % 65521; c = (c + a) % 65521; }
  return ((c << 16) | a) >>> 0;
}
function deflateBanded(data, rowLen, rowsPerBand) {
  const rows = data.length / rowLen;
  const chunks = [];
  let prevTail = null;
  for (let r0 = 0; r0 < rows; r0 += rowsPerBand) {
    const r1 = Math.min(rows, r0 + rowsPerBand);
    const seg = data.subarray(r0 * rowLen, r1 * rowLen);
    const last = r1 === rows;
    const opts = { level: 9, memLevel: 9, finishFlush: last ? zlibConstants.Z_FINISH : zlibConstants.Z_SYNC_FLUSH };
    if (prevTail) opts.dictionary = prevTail;
    chunks.push(deflateRawSync(seg, opts));
    prevTail = seg.subarray(Math.max(0, seg.length - 32768));
  }
  let n = 0;
  for (const c of chunks) n += c.length;
  const raw = new Uint8Array(n);
  let o = 0;
  for (const c of chunks) { raw.set(c, o); o += c.length; }
  const out = new Uint8Array(2 + raw.length + 4);
  out[0] = 0x78; out[1] = 0xda; out.set(raw, 2);
  new DataView(out.buffer).setUint32(2 + raw.length, adler32(data));
  return out;
}

// The smallest zlib stream for `data` among the screening stream, level 9
// with the filtered strategy, and the banded forms. `data` is the winner's
// filtered rows; `rowLen` is one filtered row's length.
function bestZlib(data, rowLen, current) {
  let best = current;
  const filtered = deflateSync(data, { level: 9, memLevel: 9, strategy: zlibConstants.Z_FILTERED });
  if (filtered.length < best.length) best = filtered;
  for (const rpb of [60, 90]) {
    const banded = deflateBanded(data, rowLen, rpb);
    if (banded.length < best.length) best = banded;
  }
  return best;
}

// True when `stream` inflates back to exactly `data`.
function roundTrips(stream, data) {
  try {
    const back = inflateSync(stream);
    if (back.length !== data.length) return false;
    for (let i = 0; i < data.length; i++) if (back[i] !== data[i]) return false;
    return true;
  } catch {
    return false;
  }
}

// ---------------------------------------------------------------- screen
const ZLIB9 = { level: 9, memLevel: 9 };

function screen(rgba, width, height) {
  const { opaque, grey, colours } = analyse(rgba);
  let best = null; // { colourType, plte, trns, data, zlib }
  const consider = (colourType, bpp, samples, plte, trns, choices) => {
    const chunkOverhead = (plte === null ? 0 : 12 + plte.length) + (trns === null ? 0 : 12 + trns.length);
    for (const choice of choices) {
      const data = filtered(samples, width, height, bpp, choice);
      const zlib = deflateSync(data, ZLIB9);
      const bytes = zlib.length + chunkOverhead;
      if (best === null || bytes < best.bytes) {
        best = { bytes, colourType, plte, trns, data, zlib };
      }
    }
  };

  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      consider(3, 1, p.indices, p.plte, p.trns, order === 'count' ? [0, 'minsum', 'entropy'] : [0, 'minsum', 'pairs', 'entropy']);
    }
    if (grey) {
      // A grey palette image can also be written as grey; try it too.
    } else {
      return finishBest(best, width, height);
    }
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  consider(ct, bpp, samplesOf(rgba, ct), null, trns, [0, 1, 2, 4, 'minsum', 'pairs', 'entropy']);
  return finishBest(best, width, height);
}

// Re-compress the winning filtered data with every encoder and keep the
// smallest stream that round-trips exactly; the screening zlib stream is
// always a valid fallback.
function finishBest(best, width, height) {
  const rowLen = best.data.length / height;
  let stream = bestZlib(best.data, rowLen, best.zlib);
  try {
    const custom = deflateCustom(best.data);
    if (custom !== null && custom.length < stream.length && roundTrips(custom, best.data)) {
      stream = custom;
    }
  } catch {
    // The custom encoder is best-effort; zlib already won.
  }
  if (!roundTrips(stream, best.data)) stream = best.zlib;
  return pngOf(width, height, best.colourType, best.plte, best.trns, stream);
}

// ---------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const inPath = join(I, id, 'image.png');
  const outDir = join(O, id);
  mkdirSync(outDir, { recursive: true });
  const outPath = join(outDir, 'image.png');
  try {
    const input = readFileSync(inPath);
    const image = decodePng(new Uint8Array(input));
    const png = screen(image.rgba, image.width, image.height);
    // Never write more than the input: the stored copy is always valid.
    writeFileSync(outPath, png.length <= input.length ? png : input);
  } catch {
    // Fall back to the exact input bytes: still a valid, answered instance.
    copyFileSync(inPath, outPath);
  }
}
