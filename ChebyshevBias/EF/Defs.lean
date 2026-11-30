/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
EF/Defs.lean — objects of the smoothed explicit formula.
Test function `testK y δ u = cutLow(u)·e^{u/2}·cutW((u−y)/δ)` for Zeta23's Weil explicit formula.
-/
import Mathlib
import Zeta23.WeilEF.Main
import Zeta23.ThmE.MainChi
import Zeta23.RvM.LocalCount
import Zeta23.ThmE.LocalCountChi
import Zeta23.Statement.SeamClosed

noncomputable section

namespace ChebyshevBias

/-- lower cutoff: 0 on (−∞, 1/4], 1 on [1/2, ∞)  (log 2 > 1/2) -/
def cutLow (u : ℝ) : ℝ := Real.smoothTransition (4 * u - 1)
/-- upper cutoff profile: 1 on (−∞, 0], 0 on [1, ∞) -/
def cutW (v : ℝ) : ℝ := Real.smoothTransition (1 - v)
/-- the Weil test function k_{y,δ}(u) = cutLow(u)·e^{u/2}·W((u−y)/δ) -/
def testK (y δ : ℝ) (u : ℝ) : ℂ := ((cutLow u * Real.exp (u / 2) * cutW ((u - y) / δ) : ℝ) : ℂ)
/-- ω_δ(s) = ∫₀¹ e^{sδv}·(−W'(v)) dv -/
def omega (δ : ℝ) (s : ℂ) : ℂ :=
  ∫ v in (0:ℝ)..1, Complex.exp (s * δ * v) * ((-(deriv cutW v) : ℝ) : ℂ)
/-- κ₀(s) = ∫ cutLow'(u)·e^{su} du -/
def kappa0 (s : ℂ) : ℂ := ∫ u : ℝ, Complex.exp (s * u) * ((deriv cutLow u : ℝ) : ℂ)
/-- smoothed twisted Chebyshev sum Σ Λ(n)·c(n)·W((log n − y)/δ) -/
def smoothPsi (c : ℕ → ℂ) (δ y : ℝ) : ℂ :=
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * c n * ((cutW ((Real.log n - y) / δ) : ℝ) : ℂ)

/-- the archimedean functional of the explicit formula -/
def gammaTerm (κ q : ℕ) (k : ℝ → ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, Zeta23.paperFT k r *
    ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re + Real.log (q / Real.pi) : ℝ)) : ℂ)

/-- Smoothed explicit formula with remainder, for coefficients `c`, zeros `Z`, pole weight `m`. -/
def SmoothEF (c : ℕ → ℂ) (Z : Zeta23.ZeroConfig) (m : ℂ) : Prop :=
  ∃ C : ℝ, ∀ y δ : ℝ, 1 ≤ y → 0 < δ → δ ≤ 1 →
    Summable (fun ρ : Z.carrier =>
      (Z.mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ))) ∧
    ‖smoothPsi c δ y - (m * Real.exp y * omega δ 1
        - ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ)))‖
      ≤ C * (Real.exp (y / 2) / y + y)

/-- all zeros of the configuration are on the critical line -/
def OnLine (Z : Zeta23.ZeroConfig) : Prop := ∀ ρ ∈ Z.carrier, ρ.re = 1 / 2

/-- at most `A₀·log(|t|+3)` zeros (with multiplicity) in every unit window -/
def LogLocalCount (Z : Zeta23.ZeroConfig) : Prop :=
  ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)

end ChebyshevBias
