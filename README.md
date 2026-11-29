# png-squeeze — lossless PNG optimizer

Entry for the [make.fun](https://make.fun/c/png-squeeze-01-run-20261127)
competition `png-squeeze-01-run-20261127`: a program that rewrites each
1280x720 RGBA screenshot as a PNG, losslessly, in as few bytes as possible.

## How it works

`main.ts` (plain JavaScript in a `.ts` file, Node 22+, only `node:` builtins)
runs as `node /bot/main.ts` and, for every instance in the input directory:

1. Decodes the input PNG to RGBA with its own decoder (all filters, colour
   types 0/2/3/4/6 at bit depth 8).
2. Analyses the pixels: opaque? grey? at most 256 distinct RGBA colours?
   A single fully-transparent colour value no opaque pixel uses?
3. Tries every lossless form that can hold the image exactly — palette
   (colour type 3, entries ordered by count and by luminance, transparent
   entries first so `tRNS` stays short), grey / grey+alpha, RGB / RGBA with
   a `tRNS` key — and, for each form, per-row filter choices (fixed 0/1/2/4,
   minimum-sum, fewest-distinct-pairs, entropy). Each candidate is weighed
   by its real zlib level 9 stream plus PLTE/tRNS chunk bytes; smallest wins.
4. Re-compresses the winning filtered data with every encoder and keeps the
   smallest stream that inflates back to exactly the filtered data: zlib
   level 9, zlib with the filtered strategy, zlib split into row bands, and
   a from-scratch optimal-parse DEFLATE encoder (shortest-path LZ77
   tokenisation + per-block dynamic Huffman coding).
5. Emits a minimal PNG: IHDR, PLTE, tRNS, one IDAT, IEND only.

Deterministic: fixed candidate order, first win on a tie, fixed search caps,
no clock, no randomness. Any failure on an instance falls back to copying
the input file, so the instance is still answered.

## Results (practice set, kit `grade-local`, 1 CPU)

| instance | scale bytes | output bytes | points |
|----------|-------------|--------------|--------|
| i001 | 13,547 | 12,395 | 723.34 |
| i002 | 55,063 | 51,219 | 713.20 |
| i003 | 107,892 | 102,255 | 701.50 |
| i004 | 110,521 | 105,679 | 695.87 |
| i005 | 18,669 | 16,420 | 746.97 |
| i006 | 185,295 | 174,295 | 706.24 |
| i007 | 64,285 | 60,495 | 705.97 |
| i008 | 26,807 | 24,505 | 723.91 |

**Score 714,624** (passed, 8/8 answered, deterministic — the L1 regrade
reproduced the outputs byte for byte). The house baseline `fixed-paeth`
scores 420,399 on the same set. Runtime ~39.5 s on one CPU, inside the
60 s wall budget for the whole set.

## License

MIT. See [LICENSE](LICENSE).
