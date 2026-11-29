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
//     For each form, try two filter choices per row: fixed 0 (none) and
//     the fewest-distinct-pairs heuristic (best of the five filters per
//     row); on the practice set the other choices (fixed 1/2/4, minsum,
//     entropy) never win, so they are not tried. Each candidate is weighed
//     by its actual zlib level 9 stream (plus PLTE/tRNS chunk bytes), the
//     smallest wins.
//  4. Re-compress the winning filtered data with zlib level 9 using the
//     filtered strategy and zlib split into row bands (tables adapt per
//     band), and keep the smallest stream that inflates back to exactly
//     the filtered data; the screening zlib stream is the fallback.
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
// v2: the own optimal-parse DEFLATE encoder from v1 was removed. On the
// practice set it took 54% of the runtime (23 s of 43 s) but won only 4 of
// 8 instances, by 28..4545 bytes each, while losing the other 4 outright:
// dropping it costs ~7k of the 714,624 practice score and saves ~23 s.
// The remaining encoders are zlib level 9 (screening + filtered strategy)
// and the row-banded zlib below, all native and fast.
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
      consider(3, 1, p.indices, p.plte, p.trns, [0, 'pairs']);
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
  consider(ct, bpp, samplesOf(rgba, ct), null, trns, [0, 'pairs']);
  return finishBest(best, width, height);
}

// Re-compress the winning filtered data with the filtered-strategy and
// row-banded zlib streams and keep the smallest that round-trips exactly;
// the screening zlib stream is always a valid fallback.
function finishBest(best, width, height) {
  const rowLen = best.data.length / height;
  let stream = bestZlib(best.data, rowLen, best.zlib);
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
