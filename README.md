# Nonogram Solver — make.fun bounty

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/algifarri/makefun-nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/algifarri/makefun-nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

<!-- SPDX-License-Identifier: MIT -->

A nonogram (paint-by-numbers) solver for the [make.fun bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202): one program (`main.ts`, Node 22, stdlib only) answers all 10 instances of a set in a single run, well inside the 60-second wall budget.

## How it works

- **Exact line solving** — every row and column is solved exactly by a forward/backward dynamic program over its block clues, writing only the cells every consistent placement agrees on, iterated to a fixed point with dirty-line tracking.
- **Probing** — each unknown cell is tried both ways with propagation; a value that contradicts is ruled out, and cells both trials agree on are set. This is what cracks the large (60–70) puzzles that line solving alone cannot finish.
- **Search** — depth-first search over the most constrained line (fewest consistent placements, counted exactly), branching on its most balanced cell (fill frequency closest to half its placements), value order by majority.
- **Deterministic** — all budgets count work (search nodes and line solves), never the wall clock; no randomness. Two runs write identical bytes.

## Local run

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` reads every instance under `$MAKEFUN_INPUT_DIR` (`/input` by default) and writes `$MAKEFUN_OUTPUT_DIR/<id>/solution.txt` (`/output` by default), creating each output directory itself.

## Calibration

On the kit practice set this solver scores **600,000 / 1,000,000** (6/10 puzzles solved and verified), against the house baseline line-guess 1.0.0 at 200,000. On two freshly generated sets (kit generator, own seeds) it scored 600,000 and 700,000. Whole-set runtime is 13–25 s on a single core, inside the 60 s wall. See `BUILD.md` in the build workspace for the per-puzzle numbers and the generated-set calibration.
