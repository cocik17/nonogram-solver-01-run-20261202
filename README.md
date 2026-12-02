# Nonogram Solver — make.fun bounty entry

Solver for the [nonogram-solver-01-run-20261202](https://make.fun/bounty/nonogram-solver-01-run-20261202)
bounty ("Build the best nonogram solver, 2 December 2026").

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/cocik17/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/cocik17/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

<sub>Entered on [make.fun](https://make.fun/?ref=ydyxtegc&utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>

## How it works

`main.ts` (Node 22, plain JavaScript, no dependencies) answers all 10 puzzles
of a set in one run, reading `/input/<id>/puzzle.txt` and writing
`/output/<id>/solution.txt` (`#` filled, `.` empty, one line per row).

1. **Exact line solving** — a forward/backward dynamic program over each row
   and column computes the cells every consistent placement agrees on, run to
   a fixpoint over dirty lines only.
2. **Full probing** — every unknown cell is tried both ways; a value that
   contradicts is ruled out, and cells both trials agree on are set. Repeated
   until a full pass moves nothing.
3. **Depth-first search** — branching on the most balanced cell (by placement
   counts from a counting DP) of the most constrained line, most likely value
   first.

## Budgeting

The 60-second wall is budgeted by **work** (line solves counted), never by the
clock, so two executions write identical bytes. Puzzles are solved smallest
first from a shared pool (700,000 work units): small puzzles get a 5,000 cap,
medium ones 450,000, and the 60–70 puzzles — out of probing reach on every
draw tested — a token 60,000, so a hard puzzle can never starve the rest.
A puzzle that exhausts its budget still gets a valid grid (unknowns as `.`).

## Results (practice set, `grade-local --driver process`)

- **Score 600,000** (6/10 puzzles solved) vs the house baseline line-guess
  1.0.0 at 200,000 (2/10). Slowest execution 9.2 s of the 60 s wall.
- On three extra sets drawn from the kit's generator with fresh seeds:
  6/10, 5/10 and 6/10 — the small puzzles solve on every draw.

## License

MIT — see [LICENSE](LICENSE).
