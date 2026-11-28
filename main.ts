// Lossless PNG re-encoder for 1280x720 RGBA screenshots (squeeze.mjs): Node built-ins and this repository only.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { squeeze } from './squeeze.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const CFG = { cut: 8, iters: 1, bands: [] };
for (const id of readdirSync(I).sort()) {
  const out = squeeze(readFileSync(join(I, id, 'image.png')), CFG);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), out);
}