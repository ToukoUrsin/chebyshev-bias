/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Race4/Defs.lean — theorem (3), the weighted prime race mod 4 (Hayani arXiv:2512.23302 Cor. 1.2 / Thm 1.1 at q = 4,
Sheth arXiv:2405.01512 Cor. A = Cor. 4.3): frozen definitions AND interface statements.
Every `Stmt…` is a `def … : Prop` (a statement, not a proof).
-/
import Mathlib
import ChebyshevBias.EF.Defs
import Zeta23.ThmE.MainChi
import Zeta23.ThmE.LocalCountChi
import Zeta23.ThmE.LGrowth
import Zeta23.WeilEF.ZeroSummability

open MeasureTheory Filter Topology Real

noncomputable section
namespace ChebyshevBias.Race4

/-- π_{1/2}(x;q,a) = Σ_{p ≤ x, p ≡ a (q)} p^{-1/2} (Hayani's convention p ≤ x). -/
def piHalf (x : ℝ) (q : ℕ) (a : ZMod q) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a), (p : ℝ) ^ (-(1 / 2 : ℝ))

/-- Hayani's natural density of A ⊆ [2,∞): lim meas{2 ≤ x ≤ X : x ∈ A}/X. -/
def HasNatDensity (A : Set ℝ) (d : ℝ) : Prop :=
  Tendsto (fun X : ℝ => (volume (A ∩ Set.Icc 2 X)).toReal / X) atTop (𝓝 d)

/-- logarithmic density: lim (1/log X) ∫_{A ∩ [2,X]} dx/x. -/
def HasLogDensity (A : Set ℝ) (d : ℝ) : Prop :=
  Tendsto (fun X : ℝ => (∫⁻ t in A ∩ Set.Icc 2 X, ENNReal.ofReal (1 / t)).toReal / Real.log X) atTop (𝓝 d)

/-- Sheth's logarithmic measure μ^×(S) = ∫_S dt/t, S ⊆ ℝ_{≥2} measurable. -/
def logMeasure (S : Set ℝ) : ENNReal := ∫⁻ t in S, ENNReal.ofReal (1 / t)

def FiniteLogMeasure (S : Set ℝ) : Prop :=
  MeasurableSet S ∧ S ⊆ Set.Ici 2 ∧ logMeasure S < ⊤

/-- the non-principal character mod 4, as in formal-conjectures. -/
def chi4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

def GRHchi4 : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction chi4 s = 0 → s.re = 1 / 2

def biasSet : Set ℝ := {x : ℝ | 2 ≤ x ∧ piHalf x 4 1 < piHalf x 4 3}

def errSet (c K : ℝ) : Set ℝ :=
  {x : ℝ | 2 ≤ x ∧
    K * (Real.log (Real.log x)) ^ 2 / Real.log x
      < |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|}

/-- (A) master statement (Sheth Cor. form, with rate). -/
def StmtA : Prop := GRHchi4 → ∃ c K : ℝ, FiniteLogMeasure (errSet c K)

/-- (B) Hayani Thm 1.1 at q = 4, (a,b) = (3,1), natural-density clause. M(4;3,1) = -1/2. -/
def StmtB : Prop := GRHchi4 → ∃ C : ℝ, ∀ ε : ℝ, 0 < ε →
  HasNatDensity {x : ℝ | 2 ≤ x ∧
    |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|
      ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1

/-- (B') Hayani Thm 1.1 at q = 4, logarithmic-density clause. -/
def StmtB' : Prop := GRHchi4 → ∃ C K : ℝ, 1 < K ∧
  HasLogDensity {x : ℝ | 2 ≤ x ∧
    |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|
      ≤ K * Real.log (Real.log x) / Real.log x} 1

/-- (C) Hayani Cor 1.2. -/
def StmtC : Prop := GRHchi4 → HasNatDensity biasSet 1

/-- (C_ℕ) integer version. -/
def StmtCNat : Prop := GRHchi4 →
  Tendsto (fun N : ℕ => (({n : ℕ | n ≤ N ∧ piHalf n 4 1 < piHalf n 4 3}.ncard : ℝ)) / N) atTop (𝓝 1)

/-! interface statements -/
section iface
open Zeta23 Zeta23.ThmE

def Z4 (hprim : chi4.IsPrimitive) : ZeroConfig := LZeros (LSeam_of (by norm_num) hprim)

/-- weighted prime-power sum Π(x) = Σ_{n ≤ x} Λ(n) χ₄(n) / (√n log n). -/
def PiChi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (ZMod.χ₄ (n : ZMod 4) : ℝ)
      / (Real.sqrt n * Real.log n)

def StmtEF (hprim : chi4.IsPrimitive) : Prop :=
  ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
    Summable (fun ρ : (Z4 hprim).carrier => ((Z4 hprim).mult ρ : ℂ) * paperFT k (gammaOf ρ)) ∧
    ∑' ρ : (Z4 hprim).carrier, ((Z4 hprim).mult ρ : ℂ) * paperFT k (gammaOf ρ)
      = literatureRHSchi 1 4 (coeff chi4) k

example (hprim : chi4.IsPrimitive) (hpar : parity chi4 = 1) : StmtEF hprim := by
  have h := EF_lit_chi_L (χ := chi4) (by norm_num) hprim
  rw [hpar] at h
  exact h

def StmtLocal (hprim : chi4.IsPrimitive) : Prop :=
  ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, ((Z4 hprim).N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)

def StmtHalf : Prop := 0 < (DirichletCharacter.LFunction chi4 (1 / 2)).re ∧
  (DirichletCharacter.LFunction chi4 (1 / 2)).im = 0

example : chi4 ≠ 1 → ∀ s : ℂ, 0 < s.re → DirichletCharacter.LFunction chi4 s
    = s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, chi4 (k : ZMod 4)) * (t : ℂ) ^ (-(s + 1)) :=
  fun h _ hs => LFunction_eq_mul_integral h hs

/-- L² window lemma (weak Gallagher / Montgomery–Vaughan form) for a finite exponential sum;
uses |∫_Y^{Y+1} e^{iθy} dy| ≤ min(1, 2/|θ|) ≤ 4/(1+|θ|) (no division by zero on the diagonal). -/
def StmtL2 : Prop := ∀ (ι : Type) (F : Finset ι) (γ : ι → ℝ) (c : ι → ℂ) (Y : ℝ),
  ∫ y in Set.Icc Y (Y + 1), ‖∑ i ∈ F, c i * Complex.exp (Complex.I * (γ i) * y)‖ ^ 2
    ≤ ∑ i ∈ F, ∑ j ∈ F, ‖c i‖ * ‖c j‖ * (4 / (1 + |γ i - γ j|))

example : (chi4 : DirichletCharacter ℂ 4) (3 : ZMod 4) = -1 := by
  simp [chi4]

example : chi4.Odd := by
  unfold DirichletCharacter.Odd chi4
  have : (-1 : ZMod 4) = 3 := by decide
  rw [this]; simp

example (x : ℝ) : piHalf x 4 3 - piHalf x 4 1 = piHalf x 4 3 - piHalf x 4 1 := rfl

example : Measurable (fun x : ℝ => piHalf x 4 3) :=
  (measurable_from_nat (f := fun n : ℕ => ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ => p.Prime ∧ (p : ZMod 4) = 3), (p : ℝ) ^ (-(1 / 2 : ℝ)))).comp Nat.measurable_floor

example : parity chi4 = 1 := by
  have h : ¬ chi4.Even := by
    unfold DirichletCharacter.Even chi4
    have : (-1 : ZMod 4) = 3 := by decide
    rw [this]; simp; norm_num
  simp [parity, h]

end iface
/-! ## interface statements, round 2 (all as `def … : Prop`; nothing proved here) -/
section iface2
open Zeta23 Zeta23.ThmE

-- `cutLow`, `cutW` are those of ChebyshevBias/EF/Defs.lean.
/-- g(u) = ω(u)/u. -/
def gW (u : ℝ) : ℝ := cutLow u / u
/-- the test function k_{y,δ}(u) = g(u) η((u-y)/δ). -/
def kTest (y δ : ℝ) (u : ℝ) : ℂ := ((gW u * cutW ((u - y) / δ) : ℝ) : ℂ)
/-- a(γ,δ) = -(1/(iγ)) ∫₀¹ η'(t) e^{iγδt} dt  (= `omega δ (I*γ) / (I*γ)`). -/
def aCoef (γ δ : ℝ) : ℂ :=
  -(1 / (Complex.I * γ)) * ∫ t in (0 : ℝ)..1, ((deriv cutW t : ℝ) : ℂ) * Complex.exp (Complex.I * γ * δ * t)
/-- G₁(γ) = ∫ g'(u) e^{iγu} du. -/
def G1 (γ : ℝ) : ℂ := ∫ u : ℝ, ((deriv gW u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)
/-- W_κ(u) = e^{-(1/2+κ)u}/(1-e^{-2u}) = Σ_{j≥0} e^{-(2j+1/2+κ)u}: the trivial-zero kernel. -/
def Wgam (κ : ℕ) (u : ℝ) : ℝ := Real.exp (-((1 / 2 + κ) * u)) / (1 - Real.exp (-2 * u))

/-- (B1) Σ m/|γ| over zeros with 1 ≤ |γ| ≤ T is ≪ log² T. -/
def StmtB1 : Prop := ∀ (Z : ZeroConfig) (A₀ : ℝ), 1 ≤ A₀ →
  (∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) →
  ∃ C : ℝ, ∀ (F : Finset Z.carrier) (T : ℝ), 2 ≤ T →
    (∀ ρ ∈ F, 1 ≤ |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ T) →
    ∑ ρ ∈ F, (Z.mult ρ : ℝ) / |(ρ : ℂ).im| ≤ C * (Real.log T) ^ 2

/-- (B3) Σ m over zeros with U < |γ| ≤ eU is ≪ U log U. -/
def StmtB3 : Prop := ∀ (Z : ZeroConfig) (A₀ : ℝ), 1 ≤ A₀ →
  (∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) →
  ∃ C : ℝ, ∀ (F : Finset Z.carrier) (U : ℝ), 2 ≤ U →
    (∀ ρ ∈ F, U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * U) →
    ∑ ρ ∈ F, (Z.mult ρ : ℝ) ≤ C * U * Real.log U

/-- (B4) Σ m·4/(1+|γ - t|) over zeros with |γ| ≤ T is ≪ log² T, uniformly in t. -/
def StmtB4 : Prop := ∀ (Z : ZeroConfig) (A₀ : ℝ), 1 ≤ A₀ →
  (∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) →
  ∃ C : ℝ, ∀ (F : Finset Z.carrier) (T t : ℝ), 2 ≤ T →
    (∀ ρ ∈ F, |(ρ : ℂ).im| ≤ T) →
    ∑ ρ ∈ F, (Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - t|)) ≤ C * (Real.log T) ^ 2

/-- (D2a) coefficient bounds. -/
def StmtCoef : Prop := ∃ C : ℝ, ∀ γ δ : ℝ, γ ≠ 0 → 0 < δ →
  ‖aCoef γ δ‖ ≤ C / |γ| ∧ ‖aCoef γ δ‖ ≤ C / (γ ^ 2 * δ) ∧ ‖G1 γ‖ ≤ C / |γ|

/-- (D2b) Fourier decomposition of the test function at a real frequency γ ≠ 0. -/
def StmtFourier : Prop := ∃ C : ℝ, ∀ γ y δ : ℝ, γ ≠ 0 → 1 ≤ y → 0 < δ → δ ≤ 1 →
  ‖paperFT (kTest y δ) (γ : ℂ)
      - (-(G1 γ) / (Complex.I * γ) + Complex.exp (Complex.I * γ * y) * aCoef γ δ / y)‖
    ≤ C / (γ ^ 2 * y ^ 2)

/-- (D3) the Γ-term of the Weil explicit formula for a test function supported in (0,∞). -/
def StmtGamma : Prop := ∀ (κ q : ℕ), κ ≤ 1 → 1 ≤ q → ∀ (k : ℝ → ℂ) (u₀ : ℝ), 0 < u₀ →
  ContDiff ℝ 2 k → HasCompactSupport k → (∀ u, u < u₀ → k u = 0) →
  (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r
      * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re + Real.log (q / π) : ℝ)) : ℂ)
    = -∫ u in Set.Ioi (0 : ℝ), k u * (Wgam κ u : ℂ)

/-- smoothed weighted prime-power sum. -/
def PiSm (y δ : ℝ) : ℂ :=
  ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
    * (coeff chi4 n * kTest y δ (Real.log n))

/-- the oscillating zero sum S(y,δ). -/
def Szero (hprim : chi4.IsPrimitive) (y δ : ℝ) : ℂ :=
  ∑' ρ : (Z4 hprim).carrier, ((Z4 hprim).mult ρ : ℂ) * aCoef (ρ : ℂ).im δ
    * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * y)

/-- (E2) explicit formula for the smoothed sum. -/
def StmtE2 (hprim : chi4.IsPrimitive) : Prop := GRHchi4 → ∃ (C₂ : ℂ) (C : ℝ),
  ∀ y δ : ℝ, 1 ≤ y → 0 < δ → δ ≤ 1 → ‖PiSm y δ - C₂ + Szero hprim y δ / y‖ ≤ C / y ^ 2

/-- (E3) unsmoothing. -/
def StmtE3 : Prop := ∀ y δ : ℝ, 1 ≤ y → 0 < δ → δ ≤ 1 →
  ‖PiSm y δ - (PiChi (Real.exp y) : ℂ)‖ ≤ (2 * δ * Real.exp y + 1) * Real.exp (-y / 2)

/-- (F1) Gallagher step on one window, uniform in δ. -/
def StmtF1 (hprim : chi4.IsPrimitive) : Prop := GRHchi4 → ∃ C : ℝ, ∀ Y : ℕ, 2 ≤ Y →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ Set.Icc (Y : ℝ) (Y + 1) ∧
    volume B ≤ ENNReal.ofReal (C * (Real.log Y) ^ 3 / (Y : ℝ) ^ 2) ∧
    ∀ y ∈ Set.Icc (Y : ℝ) (Y + 1), y ∉ B → ‖Szero hprim y δ‖ ≤ C * (Real.log Y) ^ 2

/-- (F2) uniform mean square on unit windows (needed only for the log-density clause B'). -/
def StmtF2 (hprim : chi4.IsPrimitive) : Prop := GRHchi4 → ∃ C : ℝ, ∀ Y : ℕ, 2 ≤ Y →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∫ y in Set.Icc (Y : ℝ) (Y + 1), ‖Szero hprim y δ‖ ^ 2 ≤ C

/-- (F3) pointwise bound (export for theorem (4)). -/
def StmtF3 (hprim : chi4.IsPrimitive) : Prop := GRHchi4 → ∃ C : ℝ, ∀ y δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
  ‖Szero hprim y δ‖ ≤ C * (Real.log (1 / δ)) ^ 2

/-- (G1) Mertens' second theorem with rate. -/
def StmtG1 : Prop := ∃ M C : ℝ, ∀ x : ℝ, 2 ≤ x →
  |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, 1 / (p : ℝ)) - Real.log (Real.log x) - M|
    ≤ C / Real.log x

/-- (G2) prime powers: Π(x) = Σ_{p ≤ x} χ₄(p)/√p + ½ log log x + c₄ + O(1/log x). -/
def StmtG2 : Prop := ∃ c₄ C : ℝ, ∀ x : ℝ, 3 ≤ x →
  |PiChi x - (piHalf x 4 1 - piHalf x 4 3) - (1 / 2) * Real.log (Real.log x) - c₄|
    ≤ C / Real.log x

/-- (I1) Π(e^y) is within K log²y / y of a constant off a set of finite Lebesgue measure. -/
def StmtPi : Prop := GRHchi4 → ∃ (c₂ K : ℝ) (B : Set ℝ), MeasurableSet B ∧ volume B < ⊤ ∧
  ∀ y : ℝ, 3 ≤ y → y ∉ B → |PiChi (Real.exp y) - c₂| ≤ K * (Real.log y) ^ 2 / y

/-- (I2) pointwise: Π(x) = c₂ + O(log x) (gives ψ(x,χ₄) ≪ √x log² x by Abel summation). -/
def StmtPiPointwise : Prop := GRHchi4 → ∃ c₂ K : ℝ, ∀ x : ℝ, 2 ≤ x → |PiChi x - c₂| ≤ K * Real.log x

/-- (H1) logarithmic measure of exp '' B is the Lebesgue measure of B. -/
def StmtH1 : Prop := ∀ B : Set ℝ, MeasurableSet B → logMeasure (Real.exp '' B) = volume B
/-- (H2) Hayani's (nat-density): finite logarithmic measure ⇒ natural density 0. -/
def StmtH2 : Prop := ∀ S : Set ℝ, FiniteLogMeasure S → HasNatDensity S 0
/-- (H3) complement: A ⊇ [x₀,∞) \ S with S of density 0 has density 1 (A need not be measurable). -/
def StmtH3 : Prop := ∀ (S A : Set ℝ) (x₀ : ℝ), HasNatDensity S 0 → Set.Ici x₀ \ S ⊆ A →
  HasNatDensity A 1
/-- (H4) real → integer density for sets that are unions of intervals [n, n+1). -/
def StmtH4 : Prop := ∀ P : ℕ → Prop, HasNatDensity {x : ℝ | 2 ≤ x ∧ P ⌊x⌋₊} 1 →
  Tendsto (fun N : ℕ => (({n : ℕ | n ≤ N ∧ P n}.ncard : ℝ)) / N) atTop (𝓝 1)

end iface2
end ChebyshevBias.Race4
