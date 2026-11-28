// Lossless PNG re-encoder for 1280x720 RGBA screenshots (squeeze.mjs): Node built-ins and this repository only.
// One work budget is spread over the set: each image's share follows its size, and what an image leaves is passed on.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { prepare, squeezePrepared } from './squeeze.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
/** The whole run's work, in estimated milliseconds on the reference machine. */
const BUDGET = 10000;

const ids = readdirSync(I).sort();
const preps = ids.map((id) => prepare(readFileSync(join(I, id, 'image.png'))));
let left = BUDGET;
// An image's weight in the budget: a fixed part and its raw bytes.
const weight = (p) => 1350000 + p.n * (p.noise > 0.1 ? 1.8 : 1);
let ahead = 0;
for (const p of preps) ahead += weight(p);
for (let k = 0; k < ids.length; k++) {
  const { png, used } = squeezePrepared(preps[k], { share: (left * weight(preps[k])) / ahead });
  left -= used;
  ahead -= weight(preps[k]);
  preps[k] = null;
  mkdirSync(join(O, ids[k]), { recursive: true });
  writeFileSync(join(O, ids[k], 'image.png'), png);
}
