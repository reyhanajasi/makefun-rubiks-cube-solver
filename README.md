# Rubik's Cube solver (make.fun rubiks-cube-solver-01-run-20261206)

Own implementation of Kociemba's two-phase algorithm, written from scratch.

- Cubie model (corner/edge permutation + orientation) with the 18 face turns.
- Coordinates: twist (2187), flip (2048), FRtoBR (11880), URFtoDLF (20160),
  URtoDF (20160, via a URtoUL x UBtoDF merge), URtoUL/UBtoDF (1320 each).
- Pruning tables built at runtime by BFS: sliceFlip, sliceTwist (distance to
  subgroup G1), sliceURtoDFParity, sliceURFtoDLFParity (phase-2 distances).
  No tables are shipped; the repository is code only.
- Search: phase 1 by iterative deepening into G1, then phase 2 inside G1;
  the first solution is kept and the search goes on for shorter ones until a
  node budget is spent. Budgets are node counts, never the clock, so two runs
  are byte-identical. One node pool is shared across the set: each cube gets
  an equal share of what is left, so unused nodes roll over to harder cubes.

Run: `node main.ts` reads `/input/<id>/cube.txt` and writes
`/output/<id>/solution.txt` (or `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR`
for local runs, as the kit's starter does).

License: MIT (see LICENSE).
