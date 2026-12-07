import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { Cube, moveName, parseMoves } from './cube.mjs';
import {classic,polish,prepareDomino,finishInDomino} from './domino.mjs';
import { Search } from './min2phase.mjs';
import { solve as baselineSolve } from './twophase.mjs';

const input = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const output = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Count recursive search calls and inspected suffix records across all six
// search frames. Each cube gets an independent, deterministic budget.
const WORK_PER_CUBE = 3_650_000;

function solveCube(facelets) {
  const cube = Cube.fromFacelets(facelets);
  if (!cube) throw new Error('Invalid facelet string');
  if (cube.isSolved()) return {cube, moves: []};

  const engine = new Search();
  engine.dominoDistances = prepareDomino();
  engine.finishInDomino = finishInDomino;
  const result = engine.solution(facelets, 22, WORK_PER_CUBE);
  const moves = result === null ? null : parseMoves(result);
  if (moves && cube.clone().apply(moves).isSolved()) {
    return {cube, engine, moves};
  }

  // Keep an independent replay-checked fallback for a search with no answer.
  const fallback = baselineSolve(cube, { maxLength: 30, nodes: 3_000_000, first: true }).moves;
  if (fallback && cube.clone().apply(fallback).isSolved()) return {cube, moves: fallback};
  throw new Error('Search budgets exhausted without a verified solution');
}

// Divide a fixed batch allowance among the cubes with a long incumbent.
const entries = readdirSync(input).sort().map(id => {
  const facelets = readFileSync(join(input, id, 'cube.txt'), 'utf8').trim();
  return {id, ...solveCube(facelets)};
});
const divisor = Math.max(6, entries.filter(e => e.engine && e.moves.length > 16).length);
for (const entry of entries) {
  if (entry.engine && entry.moves.length > 16) {
    entry.moves = polish(entry.cube, entry.engine, entry.moves, Math.floor(18_000_000/divisor),
      2, Math.max(11,entry.engine.length1));
  }
}
const hard = entries.filter(entry => entry.engine && entry.moves.length > 16);
const weight = moves => Math.max(1, moves.length - 16);
const weights = Math.max(6,hard.reduce((sum,entry)=>sum + weight(entry.moves),0));
const saved = entries.reduce((sum,entry) => sum + (entry.engine
  ? Math.max(0,WORK_PER_CUBE-entry.engine.work) : 0),0);
const pool = 54_000_000 + saved;
let remaining = pool;
for (const entry of hard) {
  const budget = Math.floor(pool * (2 / 3) * weight(entry.moves) / weights);
  entry.moves = classic(entry.cube, entry.engine, entry.moves, budget,
    [[5,7],[5,8],[4,10],[5,9]]);
  remaining -= entry.engine.centerWork;
}
// Re-evaluate difficulty after the balanced joins. Concentrate the deeper
// one-premove pass on boards still above the batch's soft target.
const threshold = hard.some(entry => entry.moves.length > 17) ? 17 : 16;
const pending = hard.filter(entry => entry.moves.length > threshold);
let units = pending.reduce((sum,entry) => sum + entry.moves.length - threshold, 0);
for (const entry of pending) {
  const share = entry.moves.length - threshold;
  const budget = Math.floor(remaining * share / units);
  entry.moves = classic(entry.cube, entry.engine, entry.moves, budget, [[1,13]]);
  remaining -= entry.engine.centerWork;
  units -= share;
}
for (const {id, moves: best} of entries) {
  const dir = join(output, id);
  mkdirSync(dir, { recursive: true });
  writeFileSync(join(dir, 'solution.txt'), best.map(moveName).join(' ') + '\n');
}
