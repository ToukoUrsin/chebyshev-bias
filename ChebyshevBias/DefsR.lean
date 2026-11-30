/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
DefsR.lean — scalar form of B²-approximability.
-/
import ChebyshevBias.Defs

namespace ChebyshevBias

/-- Scalar B²-approximability: `B2Approx` for the one-component vector `y ↦ (F y)`. -/
def B2ApproxR (F : ℝ → ℝ) : Prop := B2Approx (fun y (_ : Fin 1) => F y)

end ChebyshevBias
