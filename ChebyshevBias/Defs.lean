/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The definition `Nat.primeCountingMod` in this file is copied from Formal Conjectures
(https://github.com/google-deepmind/formal-conjectures, file
FormalConjecturesForMathlib/NumberTheory/PrimesInAP.lean, commit f9b3868d),
Copyright 2026 The Formal Conjectures Authors, Apache License 2.0.
Modified 2026-11-30 by Touko Ursin: the definition is placed in the namespace
`ChebyshevBias` (full name `ChebyshevBias.Nat.primeCountingMod`), so that this project can be
imported next to Formal Conjectures; its body is unchanged.
-/
/-
Defs.lean — the definitions the main statements are written in.

* `HasLimitingDistribution F μ`    : Wintner's notion — the time averages of `f ∘ F` over `[0, Y]`
  converge to `∫ f dμ` for every bounded continuous `f`.
* `HasLimitingLogDistribution F μ` : Rubinstein–Sarnak's notion — the logarithmic averages
  `(1/log X) ∫₂^X f(F x) dx/x` converge to `∫ f dμ` for every bounded continuous `f`.
* `primeCountingMod x q a`         : `π(x; q, a)` for real `x`.
* `raceVector q a x`               : the Rubinstein–Sarnak vector
  `(log x/√x)·(φ(q)·π(x; q, a_i) − π(x))_i`.
* `wintnerFun y`                   : `e^{−y/2}·(ψ(e^y) − e^y)`.
* `trigPoly`, `B2Approx`           : real vector-valued trigonometric polynomials, and approximability
  by them in the Besicovitch `B²` seminorm (interface of the abstract limiting-distribution theorem).
-/
import Mathlib

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace ChebyshevBias

namespace Nat

/-- $\pi(x; q, a)$: the number of primes $p \le x$ satisfying $p \equiv a \pmod q$.
(The definition of `Nat.primeCountingMod` in google-deepmind/formal-conjectures,
`FormalConjecturesForMathlib/NumberTheory/PrimesInAP.lean`, Apache-2.0, copied with the same body;
here its full name is `ChebyshevBias.Nat.primeCountingMod`.) -/
def primeCountingMod (x q : ℕ) (a : ZMod q) : ℕ :=
  ((Finset.range (x + 1)).filter fun p : ℕ => p.Prime ∧ (p : ZMod q) = a).card

end Nat

section Distribution

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- `F : ℝ → E` has the **limiting distribution** `μ` (a Borel probability measure on `E`):
for every bounded continuous `f : E → ℝ`, `(1/Y)·∫₀^Y f(F y) dy → ∫ f dμ` as `Y → ∞`. -/
def HasLimitingDistribution (F : ℝ → E) (μ : ProbabilityMeasure E) : Prop :=
  ∀ f : E →ᵇ ℝ, Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0 : ℝ)..Y, f (F y)) atTop
    (𝓝 (∫ x, f x ∂(μ : Measure E)))

/-- `F : ℝ → E` has the **limiting logarithmic distribution** `μ`: for every bounded continuous
`f : E → ℝ`, `(1/log X)·∫₂^X f(F x) dx/x → ∫ f dμ` as `X → ∞`
(Rubinstein–Sarnak, *Chebyshev's bias*, §1). -/
def HasLimitingLogDistribution (F : ℝ → E) (μ : ProbabilityMeasure E) : Prop :=
  ∀ f : E →ᵇ ℝ, Tendsto (fun X : ℝ => (1 / Real.log X) * ∫ x in (2 : ℝ)..X, f (F x) / x) atTop
    (𝓝 (∫ x, f x ∂(μ : Measure E)))

end Distribution

/-- `π(x; q, a)` for real `x`: the number of primes `p ≤ x` with `p ≡ a (mod q)`
(`Nat.primeCountingMod` at `⌊x⌋`). -/
noncomputable def primeCountingMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℕ :=
  Nat.primeCountingMod ⌊x⌋₊ q a

/-- The Rubinstein–Sarnak vector `E_{q; a₁, …, a_r}(x) = (log x/√x)·(φ(q)·π(x; q, a_i) − π(x))_i`. -/
noncomputable def raceVector (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) (x : ℝ) : Fin r → ℝ :=
  fun i => Real.log x / Real.sqrt x *
    ((q.totient : ℝ) * (primeCountingMod x q (a i) : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ))

/-- Wintner's function `e^{−y/2}·(ψ(e^y) − e^y)`. -/
noncomputable def wintnerFun (y : ℝ) : ℝ :=
  Real.exp (-y / 2) * (Chebyshev.psi (Real.exp y) - Real.exp y)

/-- A real trigonometric polynomial with values in `ℝ^r`:
`y ↦ Σ_k (cos(ω_k y)·a_k + sin(ω_k y)·b_k)`. -/
noncomputable def trigPoly {n r : ℕ} (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) (y : ℝ) :
    Fin r → ℝ :=
  ∑ k, (Real.cos (ω k * y) • a k + Real.sin (ω k * y) • b k)

/-- `F` is approximable by trigonometric polynomials in the Besicovitch `B²` seminorm: for every
`ε > 0` there is a trigonometric polynomial `P` with `(1/Y)·∫₀^Y ‖F − P‖² ≤ ε` for all large `Y`.
(Only meaningful for `F` measurable and locally bounded, which the theorems using it assume.) -/
def B2Approx {r : ℕ} (F : ℝ → (Fin r → ℝ)) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) (Y₀ : ℝ), ∀ Y ≥ Y₀,
    (1 / Y) * ∫ y in (0 : ℝ)..Y, ‖F y - trigPoly ω a b y‖ ^ 2 ≤ ε

end ChebyshevBias
