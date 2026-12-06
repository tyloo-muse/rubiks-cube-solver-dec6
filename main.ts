import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { Cube, moveName, parseMoves } from './cube.mjs';
import {centered,polish} from './domino.mjs';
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
for (const {id, cube, engine, moves} of entries) {
  let best = moves;
  if (engine && best.length > 16) {
    best = polish(cube, engine, best, Math.floor(18_000_000 / divisor), 2, 11);
    best = centered(cube, engine, best, Math.floor(54_000_000 / divisor),
      [[4, 10], [5, 9], [5, 8], [5, 7]]);
  }
  const dir = join(output, id);
  mkdirSync(dir, { recursive: true });
  writeFileSync(join(dir, 'solution.txt'), best.map(moveName).join(' ') + '\n');
}
