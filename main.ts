// Lossless PNG re-encoder for 1280x720 RGBA screenshots (squeeze.mjs): Node built-ins and this repository only.
// One work budget is spread over the set: each image's share follows its size, and what an image leaves is passed on.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { plain, prepare, squeezePrepared } from './squeeze.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
/** The whole run's work, in estimated milliseconds on the reference machine. */
const BUDGET = 10000;

const ids = readdirSync(I).sort();
// Whatever goes wrong with one image must not cost the others their answers: a failed step falls back to a
// plainer one, down to the input file itself (a valid answer, if a large one).
const files = ids.map((id) => readFileSync(join(I, id, 'image.png')));
const preps = files.map((buf) => {
  try {
    return prepare(buf);
  } catch {
    return { weight: 0, failed: true };
  }
});
let left = BUDGET;
// A flat image's fixed claim on the budget (estimated milliseconds); the rest is shared by weight.
const FLAT = 880;
const weight = (p) => p.weight;
let ahead = 0;
let flats = 0;
for (const p of preps) {
  ahead += weight(p);
  if (weight(p) === 0) flats++;
}
const shareOf = (p) => (weight(p) === 0 ? Math.min(FLAT, left) : ((left - flats * FLAT) * weight(p)) / ahead);
const spend = (p, used) => {
  left -= used;
  ahead -= weight(p);
  if (weight(p) === 0) flats--;
};
for (let k = 0; k < ids.length; k++) {
  let png = null;
  let used = 300;
  try {
    if (preps[k].failed) throw new Error('unprepared');
    ({ png, used } = squeezePrepared(preps[k], { share: shareOf(preps[k]) }));
  } catch {
    try {
      png = plain(files[k]);
    } catch {
      png = files[k];
    }
  }
  spend(preps[k], used);
  preps[k] = null;
  files[k] = null;
  mkdirSync(join(O, ids[k]), { recursive: true });
  writeFileSync(join(O, ids[k], 'image.png'), png);
}
