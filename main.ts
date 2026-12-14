// Fastest Top-10 Word Frequency Sprint — make.fun entry (Node 22, stdlib only).
//
// Input is ASCII: lowercase words [a-z]+ separated by spaces/tabs/LF/CR.
// Output: the ten most frequent words, "word count" per line, count
// descending, ties in ascending byte (lexicographic) order.
//
// Strategy, built for CPU time net of Node startup:
//  - Read the whole input once as a Buffer; never decode it to a string.
//  - One byte scan. Each word is packed while scanning into two integer
//    keys, 5 bits per letter (a=1..z=26): k1 = first 6 letters,
//    k2 = next 6 letters. For words up to 12 letters (k1, k2, length)
//    is the word itself, exactly — no string is allocated per occurrence
//    and no byte comparison is needed to tell words apart.
//  - Words longer than 12 letters also fold a 32-bit polynomial hash of
//    their remaining letters (every letter up to 24, then geometrically
//    sampled letters plus the last four, after a native regex jump to
//    the word's end — a 3,000-letter word costs no per-byte JS loop).
//    A table hit for such a word is confirmed by comparing every byte
//    against the first occurrence (native memcmp), so distinct long
//    words that share a prefix, length and hash are never merged.
//  - Counting is a custom open-addressing hash table over typed arrays
//    (linear probing, grows at 70% load), so the hot loop touches no
//    Map, no regex and no GC-managed objects.
//  - Only the (at most) ten winning words are materialized as strings,
//    selected in one pass over the occupied slots with the exact
//    count-desc / lexicographic-asc ordering, ties at 10th included.
import { readFileSync, writeFileSync, readdirSync } from "node:fs";

const inDir = process.env.MAKEFUN_INPUT_DIR || "/input";
const outDir = process.env.MAKEFUN_OUTPUT_DIR || "/output";
// Deterministic pick if the harness ever leaves more than one file in
// the input directory: the first .in name in sorted order.
const name = readdirSync(inDir).filter((f) => f.endsWith(".in")).sort()[0];
const buf = readFileSync(inDir + "/" + name);
const n = buf.length;

// Table capacity: sized from the input, grown if distinct words demand it.
let cap = 4096;
while (cap < n / 12 && cap < 131072) cap *= 2;
let mask = cap - 1;
let K1 = new Uint32Array(cap); // first 6 letters, 5 bits each
let K2 = new Uint32Array(cap); // letters 7-12, 5 bits each
let LN = new Uint32Array(cap); // word length
let OF = new Uint32Array(cap); // offset of first occurrence
let HS = new Uint32Array(cap); // suffix hash, only for length > 12
let occ = new Uint32Array(cap); // occupied slot indices
let nocc = 0;

function grow() {
  const oK1 = K1, oK2 = K2, oLN = LN, oOF = OF, oCT = CT, oHS = HS, oOcc = occ;
  cap *= 2;
  mask = cap - 1;
  K1 = new Uint32Array(cap); K2 = new Uint32Array(cap); LN = new Uint32Array(cap);
  OF = new Uint32Array(cap); CT = new Uint32Array(cap); HS = new Uint32Array(cap);
  occ = new Uint32Array(cap);
  for (let s = 0; s < nocc; s++) {
    const o = oOcc[s];
    let slot = Math.imul(oK1[o] ^ oLN[o], 2654435761) ^ Math.imul(oK2[o] ^ oHS[o], 2246822519);
    slot = (slot ^ (slot >>> 16)) & mask;
    while (CT[slot] !== 0) slot = (slot + 1) & mask;
    K1[slot] = oK1[o]; K2[slot] = oK2[o]; LN[slot] = oLN[o];
    OF[slot] = oOF[o]; CT[slot] = oCT[o]; HS[slot] = oHS[o];
    occ[s] = slot;
  }
}

let k1 = 0, k2 = 0, h = 0, len = 0;
let str: string | null = null; // latin1 view, built only if a long word appears
const nonLetter = /[^a-z]/g;
for (let i = 0; i <= n; i++) {
  const v = (i < n ? buf[i] : 32) - 97; // sentinel space flushes the last word
  if (v >>> 0 < 26) {
    const x = v + 1;
    if (len < 6) k1 = (k1 << 5) | x;
    else if (len < 12) k2 = (k2 << 5) | x;
    else if (len < 24) h = (Math.imul(h, 31) + x) | 0;
    else {
      // 25th letter: jump natively to the end of this long word instead
      // 25th letter: jump natively to the end of this long word instead
      // of scanning thousands of letters in JS, and finish the hash from
      // sampled letters (deterministic for a given word; the full byte
      // comparison on a table hit keeps distinct words distinct).
      if (str === null) str = buf.toString("latin1");
      nonLetter.lastIndex = i;
      const m = nonLetter.exec(str);
      const end = m ? m.index : n;
      const start = i - len;
      for (let p = start + 32; p < end; p += p - start) h = (Math.imul(h, 31) + buf[p] - 96) | 0;
      for (let p = Math.max(start + 24, end - 4); p < end; p++) h = (Math.imul(h, 31) + buf[p] - 96) | 0;
      len = end - start;
      i = end - 1; // next iteration sees the separator and flushes
      continue;
    }
    len++;
    continue;
  }
  if (len === 0) continue;
  const start = i - len;
  let slot = Math.imul(k1 ^ len, 2654435761) ^ Math.imul(k2 ^ h, 2246822519);
  slot = (slot ^ (slot >>> 16)) & mask;
  for (;;) {
    const c = CT[slot];
    if (c === 0) {
      K1[slot] = k1; K2[slot] = k2; LN[slot] = len;
      OF[slot] = start; CT[slot] = 1; HS[slot] = h;
      occ[nocc++] = slot;
      if (nocc * 10 > cap * 7) grow();
      break;
    }
    if (LN[slot] === len && K1[slot] === k1 && K2[slot] === k2) {
      if (len <= 12) { CT[slot] = c + 1; break; }
      // Long word: confirm byte for byte (native memcmp) before
      // counting it as the same word. HS is unsigned, h is signed.
      if (HS[slot] === (h >>> 0) &&
          buf.compare(buf, start, start + len, OF[slot], OF[slot] + len) === 0) {
        CT[slot] = c + 1; break;
      }
    }
    slot = (slot + 1) & mask;
  }
  k1 = 0; k2 = 0; h = 0; len = 0;
}

// Select the top ten: count descending, then word ascending (byte order,
// which for [a-z]+ words is plain string comparison).
const topW: string[] = [];
const topC: number[] = [];
for (let s = 0; s < nocc; s++) {
  const slot = occ[s];
  const c = CT[slot];
  if (topW.length === 10 && c < topC[9]) continue;
  const w = buf.toString("latin1", OF[slot], OF[slot] + LN[slot]);
  if (topW.length === 10 && c === topC[9] && w >= topW[9]) continue;
  let i = topW.length;
  while (i > 0 && (topC[i - 1] < c || (topC[i - 1] === c && topW[i - 1] > w))) i--;
  topW.splice(i, 0, w);
  topC.splice(i, 0, c);
  if (topW.length > 10) { topW.length = 10; topC.length = 10; }
}

let out = "";
for (let i = 0; i < topW.length; i++) out += topW[i] + " " + topC[i] + "\n";
writeFileSync(outDir + "/" + name.slice(0, -2) + "out", out);
