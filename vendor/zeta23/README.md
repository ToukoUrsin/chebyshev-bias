# vendor/zeta23

A subset of **Zeta23** from <https://github.com/anthropics/formal-math> (directory `zeta23/`, commit
`db8472ee0fe3ebea21765160a6e3a04f5eaba4c5`), Copyright 2026 Anthropic, PBC, Apache License 2.0
(`LICENSE` and `NOTICE` in this directory are upstream's, unchanged).

What is here: the 107 Lean files that chebyshev-bias imports, directly or through other files
(upstream has 316). What is not here: the rest of Zeta23, its Challenge/Solution layer, its lakefile
and its documentation. For what Zeta23 itself proves, see upstream.

Changes against upstream:

- 51 of the 107 files were modified to port them from upstream's Lean 4.33.0-rc2 to Lean 4.36.0 and
  Mathlib `fc4f59e5`. Each of them says so directly below its copyright header; most edits are
  marked `Lean 4.36 port` where they occur.
- `Zeta23/Compat/LinearCombinationPrime.lean` is new: a copy of Mathlib's former file
  `Mathlib/Tactic/LinearCombination'.lean` (Copyright (c) 2022 Abby J. Goldberg, Apache License 2.0).
- The files under `Zeta23/FromPNTPlus/` come from PrimeNumberTheoremAnd through Zeta23 and carry
  their own notices.

The vendored code keeps upstream's names, many of them outside any project namespace. A project
that imports chebyshev-bias together with upstream Zeta23 or PrimeNumberTheoremAnd will see name
clashes.
