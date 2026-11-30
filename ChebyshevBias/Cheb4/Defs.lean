/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Cheb4/Defs.lean — Chebyshev's assertion and GRH for L(s, χ₄): frozen definitions AND interface statements.
Every `Stmt…` / `Sanity…` is a `def … : Prop` (a statement, not a proof).
The few `theorem`s at the end are assembly steps (no sorry, no axiom): they show that the interface
statements compose to the headline statements.
-/
import Mathlib
import ChebyshevBias.Upstream
import ChebyshevBias.Race4.Defs

set_option linter.all false

open MeasureTheory Filter Topology ProbabilityTheory

noncomputable section
namespace ChebyshevBias.Cheb4

open ChebyshevBias.Race4 Zeta23 Zeta23.ThmE

/-! ## 0. Definitions -/

/-- χ₄(n) as a real number (0, 1, −1). -/
def chiR (n : ℕ) : ℝ := ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ)

/-- Chebyshev's sum f(x) = Σ_p χ₄(p) e^{-p/x} (all primes; p = 2 contributes 0). -/
def chebSum (x : ℝ) : ℝ := ∑' p : Nat.Primes, chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)

/-- the literal form Σ_{p>2} (−1)^{(p−1)/2} e^{−p/x}. -/
def chebSumLit (x : ℝ) : ℝ :=
  ∑' p : Nat.Primes, if 2 < (p : ℕ) then
    (-1 : ℝ) ^ (((p : ℕ) - 1) / 2) * Real.exp (-((p : ℕ) : ℝ) / x) else 0

/-- **Chebyshev's assertion (1853)**: Σ_{p>2} (−1)^{(p−1)/2} e^{−p/x} → −∞ as x → ∞. -/
def ChebAssertion : Prop := Tendsto chebSum atTop atBot

/-- log-weighted prime sum T(y) = Σ_p χ₄(p) log p e^{−p/y}. -/
def chebT (y : ℝ) : ℝ :=
  ∑' p : Nat.Primes, chiR (p : ℕ) * Real.log ((p : ℕ) : ℝ) * Real.exp (-((p : ℕ) : ℝ) / y)

/-- ψ-type sum Σ_n Λ(n) χ₄(n) e^{−n/y}. -/
def psiExp (y : ℝ) : ℝ :=
  ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * chiR n * Real.exp (-(n : ℝ) / y)

/-- prime-square part Σ_{p>2} log p e^{−p²/y} (χ₄(p²) = 1). -/
def sqLog (y : ℝ) : ℝ :=
  ∑' p : Nat.Primes, if 2 < (p : ℕ) then
    Real.log ((p : ℕ) : ℝ) * Real.exp (-((p : ℕ) : ℝ) ^ 2 / y) else 0

/-- prime Dirichlet series P(s) = Σ_p χ₄(p) p^{−s}. -/
def primeDir (s : ℂ) : ℂ := ∑' p : Nat.Primes, ((chiR (p : ℕ) : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s)

/-! ## 1. Sanity statements -/

def Sanity_chi4 : Prop := ∀ n : ℕ, chi4 (n : ZMod 4) = ((chiR n : ℝ) : ℂ)
def Sanity_summable : Prop := ∀ x : ℝ, 0 < x →
  Summable (fun p : Nat.Primes => chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x))
def Sanity_lit : Prop := ∀ x : ℝ, chebSum x = chebSumLit x
def Sanity_bound : Prop := ∀ x : ℝ, 0 < x → |chebSum x| ≤ x
/-- Chebyshev's original normalisation (e^{−pt}, t → 0+) is the same assertion. -/
def Sanity_zeroForm : Prop :=
  Tendsto (fun t : ℝ => chebSum (1 / t)) (𝓝[>] 0) atBot ↔ ChebAssertion
/-- GRH(χ₄) (strip form, \`Race4.GRHchi4\`) ⇔ no zero with real part > 1/2. -/
def Sanity_GRH : Prop :=
  GRHchi4 ↔ ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction chi4 s ≠ 0

/-! ## 2. Landau's lemma (general; Mathlib \`complexMGF\` / \`integrableExpSet\` form) -/

/-- one Taylor step: an analytic continuation of the transform on a disc around a real point of
convergence forces convergence on the left part of the real diameter. -/
def StmtLandauStep : Prop :=
  ∀ (μ : Measure ℝ) (X : ℝ → ℝ) (z r σ : ℝ) (g : ℂ → ℂ), Measurable X → (∀ y, X y ≤ 0) →
    z ∈ interior (integrableExpSet X μ) → DifferentiableOn ℂ g (Metric.ball (z : ℂ) r) →
    g =ᶠ[𝓝 (z : ℂ)] complexMGF X μ → z - r < σ → σ ≤ z → σ ∈ integrableExpSet X μ

/-- the transform continues analytically across the real point b. -/
def ContinuesAcross (μ : Measure ℝ) (X : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball (b : ℂ) r) ∧
    ∀ s ∈ Metric.ball (b : ℂ) r, b < s.re → g s = complexMGF X μ s

/-- **Landau's lemma**: for X ≤ 0, if the transform converges on (a,∞) and continues across every
real b > c at which it converges on (b,∞), then it converges on (c,∞). -/
def StmtLandau : Prop :=
  ∀ (μ : Measure ℝ) (X : ℝ → ℝ) (c a : ℝ), Measurable X → (∀ y, X y ≤ 0) →
    Set.Ioi a ⊆ integrableExpSet X μ →
    (∀ b : ℝ, c < b → Set.Ioi b ⊆ integrableExpSet X μ → ContinuesAcross μ X b) →
    Set.Ioi c ⊆ integrableExpSet X μ

/-! ## 3. The Mellin side for Chebyshev's sum -/

/-- X(x) = −log(max x 1) ≤ 0, so that exp(s·X(x)) = x^{−s} for x ≥ 1. -/
def lX (x : ℝ) : ℝ := -Real.log (max x 1)

/-- the measure A(x) dx/x on (x₀,∞). -/
def lMeas (A : ℝ → ℝ) (x₀ : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Set.Ioi x₀)).withDensity (fun x => ENNReal.ofReal (A x / x))

def StmtMGF : Prop := ∀ (A : ℝ → ℝ) (x₀ : ℝ) (s : ℂ), 1 ≤ x₀ → Measurable A →
  (∀ x, x₀ < x → 0 ≤ A x) →
  complexMGF lX (lMeas A x₀) s = ∫ x in Set.Ioi x₀, ((A x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)

/-- ∫₀^∞ f(x) x^{−s−1} dx = Γ(s) P(s) for Re s > 1. -/
def StmtMellin : Prop := ∀ s : ℂ, 1 < s.re →
  IntegrableOn (fun x : ℝ => ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi 0) ∧
  ∫ x in Set.Ioi (0 : ℝ), ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) = Complex.Gamma s * primeDir s

/-- the part of the transform over (0, x₀] is entire. -/
def StmtLowEntire : Prop := ∀ x₀ : ℝ, 0 < x₀ →
  Differentiable ℂ (fun s : ℂ => ∫ x in Set.Ioc (0 : ℝ) x₀, ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))

/-- P(s) + R(s) is a logarithm of L(s,χ₄) on Re s > 1, with R analytic on Re s > 1/2. -/
def StmtLogL : Prop := ∃ R : ℂ → ℂ, DifferentiableOn ℂ R {s : ℂ | 1 / 2 < s.re} ∧
  ∀ s : ℂ, 1 < s.re → Complex.exp (primeDir s + R s) = DirichletCharacter.LFunction chi4 s

/-! ## 4. Converse direction: headline statements -/

/-- core: a one-sided bound by x^θ pushes the zero-free region to Re s > max θ (1/2). -/
def StmtNoZero : Prop := ∀ θ : ℝ,
  ((∀ᶠ x in atTop, chebSum x ≤ x ^ θ) ∨ (∀ᶠ x in atTop, -x ^ θ ≤ chebSum x)) →
  ∀ s : ℂ, max θ (1 / 2) < s.re → DirichletCharacter.LFunction chi4 s ≠ 0

/-- **Landau oscillation theorem for Chebyshev's sum**: a zero with real part β > 1/2 forces
f(x) = Ω±(x^θ) for every θ < β. -/
def StmtOscillation : Prop := ∀ ρ : ℂ, DirichletCharacter.LFunction chi4 ρ = 0 → 1 / 2 < ρ.re →
  ∀ θ : ℝ, θ < ρ.re → (∃ᶠ x in atTop, x ^ θ < chebSum x) ∧ (∃ᶠ x in atTop, chebSum x < -x ^ θ)

/-- sign-constancy form: if f is eventually of one sign then GRH(χ₄). -/
def StmtSignConverse : Prop :=
  ((∀ᶠ x in atTop, chebSum x ≤ 0) ∨ (∀ᶠ x in atTop, 0 ≤ chebSum x)) → GRHchi4

/-- **Converse (Hardy–Littlewood 1917 / Landau 1918)**: Chebyshev's assertion ⇒ GRH(χ₄). -/
def StmtConverse : Prop := ChebAssertion → GRHchi4

/-- growth characterisation (optional extra; forward half needs \`Race4.StmtPiPointwise\`). -/
def StmtGrowthIff : Prop :=
  GRHchi4 ↔ ∀ θ : ℝ, 1 / 2 < θ → (fun x : ℝ => chebSum x) =O[atTop] (fun x : ℝ => x ^ θ)

/-! ## 5. Forward direction: interfaces -/

/-- the numeric input: Σ_ρ m_ρ |Γ(ρ)| < √π/2 (finite-subset form). -/
def GammaZeroBound (hprim : chi4.IsPrimitive) : Prop :=
  ∃ θ : ℝ, θ < 1 ∧ ∀ F : Finset (Z4 hprim).carrier,
    ∑ ρ ∈ F, ((Z4 hprim).mult ρ : ℝ) * ‖Complex.Gamma (ρ : ℂ)‖ ≤ θ * (Real.sqrt Real.pi / 2)

/-- Weil explicit formula for C² test functions with exponential decay (rate > 1/2) of k, k', k''. -/
def StmtEFDecay (hprim : chi4.IsPrimitive) : Prop :=
  ∀ k : ℝ → ℂ, ContDiff ℝ 2 k →
    (∃ a C : ℝ, 1 / 2 < a ∧ ∀ u : ℝ, ‖k u‖ ≤ C * Real.exp (-a * |u|) ∧
      ‖deriv k u‖ ≤ C * Real.exp (-a * |u|) ∧ ‖deriv (deriv k) u‖ ≤ C * Real.exp (-a * |u|)) →
    Summable (fun ρ : (Z4 hprim).carrier => ((Z4 hprim).mult ρ : ℂ) * paperFT k (gammaOf ρ)) ∧
    ∑' ρ : (Z4 hprim).carrier, ((Z4 hprim).mult ρ : ℂ) * paperFT k (gammaOf ρ)
      = literatureRHSchi 1 4 (coeff chi4) k

/-- general Barner form of the Γ-term (no support condition; k(0) ≠ 0 allowed). -/
def StmtGammaGen : Prop := ∀ (κ q : ℕ), κ ≤ 1 → 1 ≤ q → ∀ k : ℝ → ℂ, ContDiff ℝ 2 k →
    (∃ a C : ℝ, 1 / 2 < a ∧ ∀ u : ℝ, ‖k u‖ ≤ C * Real.exp (-a * |u|) ∧
      ‖deriv k u‖ ≤ C * Real.exp (-a * |u|) ∧ ‖deriv (deriv k) u‖ ≤ C * Real.exp (-a * |u|)) →
  (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k r
      * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re
            + Real.log (q / Real.pi) : ℝ)) : ℂ)
    = k 0 * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2)).re + Real.log (q / Real.pi) : ℝ)) : ℂ)
      + ∫ u in Set.Ioi (0 : ℝ), (2 * k 0 - k u - k (-u)) * ((Wgam κ u : ℝ) : ℂ)

/-- (F1) under GRH, ψ_exp(y) is bounded by the Γ-weighted zero sum times √y, for ALL y > 0. -/
def StmtPsiExp (hprim : chi4.IsPrimitive) : Prop := GRHchi4 → ∀ θ : ℝ,
  (∀ F : Finset (Z4 hprim).carrier,
    ∑ ρ ∈ F, ((Z4 hprim).mult ρ : ℝ) * ‖Complex.Gamma (ρ : ℂ)‖ ≤ θ) →
  ∃ C : ℝ, ∀ y : ℝ, 0 < y → |psiExp y| ≤ θ * Real.sqrt y + C

/-- (F2) prime squares, from the prime number theorem θ(t) ~ t. -/
def StmtSquaresLog : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ y : ℝ, 0 < y →
  (1 - ε) * (Real.sqrt Real.pi / 2) * Real.sqrt y - C ≤ sqLog y

/-- (F3) prime powers p^k, k ≥ 3. -/
def StmtHigherLog : Prop := ∃ C : ℝ, ∀ y : ℝ, 0 < y →
  |psiExp y - chebT y - sqLog y| ≤ C * (1 + y ^ ((1 : ℝ) / 3))

/-- (F4) T(y) ≤ C − c√y for all y > 0. -/
def StmtChebT (hprim : chi4.IsPrimitive) : Prop := GRHchi4 → GammaZeroBound hprim →
  ∃ c C : ℝ, 0 < c ∧ ∀ y : ℝ, 0 < y → chebT y ≤ C - c * Real.sqrt y

/-- (F5a) positive-kernel identity removing the log weight: 1/log p = ∫₀^∞ p^{−w} dw and
p^{−w} = Γ(w)^{−1} ∫₀^∞ t^{w−1} e^{−pt} dt. -/
def StmtKernelId : Prop := ∀ x : ℝ, 0 < x →
  chebSum x = ∫ w in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
    t ^ (w - 1) / Real.Gamma w * chebT (1 / (t + 1 / x))

/-- (F5) the transfer T → f. -/
def StmtKernel : Prop :=
  (∃ c C : ℝ, 0 < c ∧ ∀ y : ℝ, 0 < y → chebT y ≤ C - c * Real.sqrt y) → ChebAssertion

/-- (N2) |Γ(1/2+iγ)|² = π / cosh(πγ). -/
def StmtGammaNorm : Prop := ∀ γ : ℝ,
  ‖Complex.Gamma (1 / 2 + (γ : ℂ) * Complex.I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * γ)

/-- (N3) the Lorentzian-squared majorant. -/
def StmtMajorant : Prop := ∀ b r : ℝ, 3 / 2 ≤ b →
  1 / Real.sqrt (Real.cosh (Real.pi * r)) ≤ (b ^ 2 / (b ^ 2 + r ^ 2)) ^ 2

/-- the C² test function k_b(u) = (1 + b|u|) e^{−b|u|}, with k̂_b(r) = 4b³/(b²+r²)². -/
def lorK (b u : ℝ) : ℝ := (1 + b * |u|) * Real.exp (-b * |u|)

def StmtLorFT : Prop := ∀ b : ℝ, 0 < b → ∀ r : ℝ,
  paperFT (fun u => ((lorK b u : ℝ) : ℂ)) (r : ℂ) = ((4 * b ^ 3 / (b ^ 2 + r ^ 2) ^ 2 : ℝ) : ℂ)

/-- (N4) the explicit-formula evaluation: Σ_ρ m_ρ (b²/(b²+γ²))² < 1/2 for some b ≥ 3/2. -/
def StmtLorentzSum (hprim : chi4.IsPrimitive) : Prop := GRHchi4 → ∃ b θ : ℝ, 3 / 2 ≤ b ∧ θ < 1 ∧
  ∀ F : Finset (Z4 hprim).carrier,
    ∑ ρ ∈ F, ((Z4 hprim).mult ρ : ℝ) * (b ^ 2 / (b ^ 2 + ((ρ : ℂ).im) ^ 2)) ^ 2 ≤ θ / 2

/-- (N) the numeric input holds under GRH(χ₄) (no zero computations). -/
def StmtGammaZeroBound (hprim : chi4.IsPrimitive) : Prop := GRHchi4 → GammaZeroBound hprim

/-- **Forward (Hardy–Littlewood)**: GRH(χ₄) ⇒ Chebyshev's assertion. -/
def StmtForward : Prop := GRHchi4 → ChebAssertion

/-! ## 6. Headlines -/

/-- **Chebyshev's assertion ⇔ GRH(χ₄)** (Hardy–Littlewood, Landau). -/
def StmtIff : Prop := ChebAssertion ↔ GRHchi4

/-- consequence of the project's upstream axiom. -/
def StmtUncond : Prop := PrimitiveDirichletLZerosOnLine → ChebAssertion

/-! ## 7. Assembly checks (the interfaces compose) -/

theorem oscillation_of_noZero (h : StmtNoZero) : StmtOscillation := by
  intro ρ hρ hre θ hθ
  constructor
  · by_contra hc
    rw [Filter.not_frequently] at hc
    exact h θ (Or.inl (hc.mono fun x hx => not_lt.mp hx)) ρ (max_lt hθ hre) hρ
  · by_contra hc
    rw [Filter.not_frequently] at hc
    exact h θ (Or.inr (hc.mono fun x hx => not_lt.mp hx)) ρ (max_lt hθ hre) hρ

theorem signConverse_of_oscillation (hG : Sanity_GRH) (h : StmtOscillation) : StmtSignConverse := by
  intro hs
  unfold Sanity_GRH at hG
  rw [hG]
  intro s hs2 hz
  obtain ⟨h1, h2⟩ := h s hz hs2 0 (by linarith)
  rcases hs with hs | hs
  · obtain ⟨x, hx1, hx2⟩ := (h1.and_eventually hs).exists
    rw [Real.rpow_zero] at hx1
    linarith
  · obtain ⟨x, hx1, hx2⟩ := (h2.and_eventually hs).exists
    rw [Real.rpow_zero] at hx1
    linarith

theorem converse_of_signConverse (h : StmtSignConverse) : StmtConverse := fun hA =>
  h (Or.inl (hA.eventually (eventually_le_atBot 0)))

theorem forward_of_parts (hprim : chi4.IsPrimitive) (hN : StmtGammaZeroBound hprim)
    (hT : StmtChebT hprim) (hK : StmtKernel) : StmtForward := fun hGRH =>
  hK (hT hGRH (hN hGRH))

theorem iff_of_parts (h1 : StmtConverse) (h2 : StmtForward) : StmtIff := ⟨h1, h2⟩

theorem uncond_of_forward (h : StmtForward) (hχ : chi4.IsPrimitive) : StmtUncond := fun hG =>
  h (hG 4 chi4 hχ)

end ChebyshevBias.Cheb4
