/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Modified 2026-11-29 by Touko Ursin: ported to Lean 4.36.0 / Mathlib fc4f59e5.
Original: https://github.com/anthropics/formal-math, zeta23/Zeta23/GammaFacts/Complete.lean, commit db8472ee.
-/
/-
Zeta23/GammaFacts/Complete.lean — assembly of H-Γ:
All nine fields of Zeta23.GammaFacts ([eq:mufacts] + the Γ-halves of [eq:muints])
are proved: even/smooth (Zeta23/GammaFacts.lean), monotoneOn/mu_zero_le/
neg_one_lt_mu_zero/deriv_bound (Zeta23/GammaFacts/Mu.lean, via the digamma
partial-fraction series), stirling (Zeta23/GammaFacts/StirlingVert.lean, C = 20/2π),
int_mu/int_mu_sq (Zeta23/GammaFacts/IntMu.lean, from stirling + FTC).
-/
import Zeta23.Hypotheses
import Zeta23.GammaFacts
import Zeta23.GammaFacts.Mu
import Zeta23.GammaFacts.IntMu
import Zeta23.GammaFacts.StirlingVert
import Batteries.Tactic.OpenPrivate

-- Lean 4.36 port: Mathlib's `Real` operations are now `@[no_expose] private def`s instead of
-- `irreducible_def`s, and a non-`module` file sees their bodies, so failing defeq checks
-- (e.g. inside `congr`) unfold real arithmetic and time out. Restore irreducibility locally.
open private add mul neg inv' zero one lt le sup inf from Mathlib.Basic.Real.Basic
attribute [local irreducible] add mul neg inv' zero one lt le sup inf

noncomputable section

namespace Zeta23

/-- GammaFacts from any Stirling bound for μ (the only analytically deep field). -/
theorem gammaFacts_of_stirling (hst : MuInts.StirlingHyp) : GammaFacts :=
  ⟨mu_even, mu_smooth, MuFields.mu_monotoneOn, MuFields.mu_zero_le, MuFields.neg_one_lt_mu_zero,
    hst, MuFields.mu_deriv_bound, MuInts.int_mu_of_stirling hst, MuInts.int_mu_sq_of_stirling hst⟩

/-- **H-Γ, unconditionally.** -/
theorem gammaFacts : GammaFacts := gammaFacts_of_stirling StirlingVert.mu_stirling

end Zeta23
