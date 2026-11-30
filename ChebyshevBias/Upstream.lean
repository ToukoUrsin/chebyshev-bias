/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This file reproduces one definition and two theorem statements from grh-lean
(https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207),
Copyright 2026 Anthropic, PBC, Apache License 2.0:
  * `grh/src/Statements.lean` : the definition `PrimitiveDirichletLZerosOnLine`;
  * `grh/src/Main.lean`       : the names and types of the theorems `riemannHypothesis` and
                                `LFunction_eq_zero_re_of_isPrimitive`.
Modified 2026-11-30 by Touko Ursin: the two theorems are declared here as axioms
(their upstream proofs are not included), and the three declarations are placed in the namespace
`ChebyshevBias`, so that this project can be imported next to grh-lean.
-/
/-
Upstream.lean — the ONLY axioms of this project.

The statements are those of grh-lean, a Lean proof of the Riemann Hypothesis and of GRH for Dirichlet
L-functions based on Levent Alpöge's proof, with Claude (github.com/lsernau/grh-lean @ 72fead1):
  * `grh/src/Statements.lean` : the definition `PrimitiveDirichletLZerosOnLine`
  * `grh/src/Main.lean`       : `theorem riemannHypothesis : RiemannHypothesis`,
                                `theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine`
They are copied token for token, apart from the namespace, and are stated over Mathlib definitions only
(`RiemannHypothesis`, `DirichletCharacter.LFunction`, `DirichletCharacter.IsPrimitive`).
Upstream proves them at Lean 4.35.0 / Mathlib 56a00585; here they are stated at Lean 4.36.0 /
Mathlib fc4f59e5. We do not rebuild or re-verify the upstream proofs here: the two theorems are assumed
as axioms. Nothing else in this project is an axiom.
-/
import Mathlib

namespace ChebyshevBias

/-- Verbatim from upstream `grh/src/Statements.lean`. -/
def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Upstream theorem (`grh/src/Main.lean`), assumed here: the Riemann Hypothesis (Mathlib's statement). -/
axiom riemannHypothesis : RiemannHypothesis

/-- Upstream theorem (`grh/src/Main.lean`), assumed here: GRH for primitive Dirichlet characters. -/
axiom LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine

end ChebyshevBias
