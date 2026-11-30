/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
EF/GammaTermB.lean — exact evaluation of the Γ-term of the Weil explicit formula for test functions
supported in (0,∞) (Race4.StmtGamma: Γ-term = minus the trivial-zero integral), and the uniform bound
Iface.B_gammaTerm_bound derived from it.

Route (outline §4.4 D3/D4): digamma series on the vertical line (Zeta23 re_digamma_vertical),
Fourier pairing integral_k_mul_weight with the two-sided exponentials e^{-2b|u|}, dominated
convergence on both sides, geometric series.
-/
import Mathlib
import ChebyshevBias.Iface
import ChebyshevBias.Race4.Defs
import Zeta23.ExplicitFormula.Bridge
import Zeta23.ThmE.EFLitChi
import Zeta23.ThmE.GammaFactsChiProof
import Zeta23.GammaFacts.Mu

set_option linter.all false

open MeasureTheory Complex Filter Set
open scoped Real FourierTransform

noncomputable section

namespace ChebyshevBias.GammaTermB

open Zeta23 (paperFT)
open Zeta23.ThmE.GammaChi (absc absc_pos absc_lt_one)

/-! ### 1. The two-sided exponential weight and its Fourier transform -/

/-- two-sided exponential weight E_b(u) = e^{-2b|u|} -/
def expW (b : ℝ) (u : ℝ) : ℂ := ((Real.exp (-(2 * b * |u|)) : ℝ) : ℂ)

/-- Cauchy kernel P_b(r) = b/(b² + (r/2)²), the Fourier transform of E_b -/
def Pc (b : ℝ) (r : ℝ) : ℝ := b / (b ^ 2 + (r / 2) ^ 2)

theorem continuous_expW (b : ℝ) : Continuous (expW b) := by
  unfold expW
  exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    ((continuous_const.mul continuous_abs).neg))

theorem norm_expW (b u : ℝ) : ‖expW b u‖ = Real.exp (-(2 * b * |u|)) := by
  unfold expW
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem re_sub_I (c τ : ℝ) : (((c : ℝ) : ℂ) - I * (τ : ℂ)).re = c := by simp

theorem exp_lt_one' {x : ℝ} (hx : x < 0) : Real.exp x < 1 := by
  have := Real.exp_lt_exp.mpr hx
  rwa [Real.exp_zero] at this

theorem eqOn_Iic (b τ : ℝ) : EqOn (fun u : ℝ => expW b u * cexp (-I * τ * u))
    (fun u : ℝ => cexp ((((2 * b : ℝ) : ℂ) - I * τ) * u)) (Iic 0) := by
  intro u hu
  simp only [mem_Iic] at hu
  simp only [expW, abs_of_nonpos hu, Complex.ofReal_exp, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  push_cast; ring

theorem eqOn_Ioi (b τ : ℝ) : EqOn (fun u : ℝ => expW b u * cexp (-I * τ * u))
    (fun u : ℝ => cexp ((((-(2 * b) : ℝ) : ℂ) - I * τ) * u)) (Ioi 0) := by
  intro u hu
  simp only [mem_Ioi] at hu
  simp only [expW, abs_of_pos hu, Complex.ofReal_exp, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  push_cast; ring

theorem integrable_expW_mul {b : ℝ} (hb : 0 < b) (τ : ℝ) :
    Integrable (fun u : ℝ => expW b u * cexp (-I * τ * u)) := by
  have hre1 : 0 < ((((2 * b : ℝ)) : ℂ) - I * τ).re := by rw [re_sub_I]; positivity
  have hre2 : ((((-(2 * b) : ℝ)) : ℂ) - I * τ).re < 0 := by rw [re_sub_I]; linarith
  have hIic := integrableOn_exp_mul_complex_Iic hre1 0
  have hIoi := integrableOn_exp_mul_complex_Ioi hre2 0
  have := (hIic.congr_fun (eqOn_Iic b τ).symm measurableSet_Iic).union
    (hIoi.congr_fun (eqOn_Ioi b τ).symm measurableSet_Ioi)
  rwa [Iic_union_Ioi, integrableOn_univ] at this

theorem integrable_expW {b : ℝ} (hb : 0 < b) : Integrable (expW b) := by
  have h := integrable_expW_mul hb 0
  have e : (fun u : ℝ => expW b u * cexp (-I * ((0 : ℝ) : ℂ) * u)) = expW b := by
    funext u; simp
  rwa [e] at h

/-- ∫ e^{-2b|u|} e^{-iτu} du = b/(b² + (τ/2)²). -/
theorem integral_expW_mul {b : ℝ} (hb : 0 < b) (τ : ℝ) :
    ∫ u : ℝ, expW b u * cexp (-I * τ * u) = ((Pc b τ : ℝ) : ℂ) := by
  unfold Pc
  have hre1 : 0 < ((((2 * b : ℝ)) : ℂ) - I * τ).re := by rw [re_sub_I]; positivity
  have hre2 : ((((-(2 * b) : ℝ)) : ℂ) - I * τ).re < 0 := by rw [re_sub_I]; linarith
  have hIic := integrableOn_exp_mul_complex_Iic hre1 0
  have hIoi := integrableOn_exp_mul_complex_Ioi hre2 0
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0)
      (hIic.congr_fun (eqOn_Iic b τ).symm measurableSet_Iic)
      (hIoi.congr_fun (eqOn_Ioi b τ).symm measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Iic (eqOn_Iic b τ),
    setIntegral_congr_fun measurableSet_Ioi (eqOn_Ioi b τ),
    integral_exp_mul_complex_Iic hre1 0, integral_exp_mul_complex_Ioi hre2 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have h1 : (((2 * b : ℝ) : ℂ) - I * τ) ≠ 0 := fun h => by rw [h] at hre1; simp at hre1
  have h2 : (((-(2 * b) : ℝ) : ℂ) - I * τ) ≠ 0 := fun h => by rw [h] at hre2; simp at hre2
  have h3 : ((b ^ 2 + (τ / 2) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (b ^ 2 + (τ / 2) ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  rw [Complex.ofReal_div, div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  push_cast
  linear_combination (-(b : ℂ) * (τ : ℂ) ^ 2) * Complex.I_sq

theorem two_pi_cancel (X : ℂ) : (2 * (π : ℂ)) * (1 / (2 * π) * X) = X := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem two_pi_cancel' (X : ℂ) : (1 / (2 * (π : ℂ))) * (-(2 * π) * X) = -X := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-! ### 2. Fourier pairings for a C²_c test function -/

section Generic
variable {k : ℝ → ℂ}

/-- (1/2π)∫ k̂(r) P_b(r) dr = ∫ k(u) e^{-2b|u|} du. -/
theorem integral_paperFT_mul_Pc (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun r : ℝ => paperFT k r * ((Pc b r : ℝ) : ℂ)) ∧
    ∫ r : ℝ, paperFT k r * ((Pc b r : ℝ) : ℂ) = 2 * π * ∫ u : ℝ, k u * expW b u := by
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  have hFk := Zeta23.EF.integrable_fourier_of_contDiff_two hk hkc
  have h := Zeta23.EF.integral_k_mul_weight hk.continuous hki hFk (integrable_expW hb)
  have hi := Zeta23.EF.integrable_paperFT_mul_weightFT hFk (integrable_expW hb)
  simp only [integral_expW_mul hb] at h hi
  refine ⟨hi, ?_⟩
  rw [h, two_pi_cancel]

/-- ∫ k̂(r) dr = 2π k(0). -/
theorem integral_paperFT (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    ∫ r : ℝ, paperFT k r = 2 * π * k 0 := by
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  have hFk := Zeta23.EF.integrable_fourier_of_contDiff_two hk hkc
  have h := Zeta23.EF.paper_inversion hk.continuous hki hFk 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  rw [h, two_pi_cancel]

/-! ### 3. The digamma series on the vertical line -/

/-- n-th term of the real digamma series on Re = a at height r/2 -/
def T (a : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + (r / 2) ^ 2)

/-- sum of the series -/
def fS (a : ℝ) (r : ℝ) : ℝ := ∑' n : ℕ, T a n r

/-- Re ψ(1/4 + κ/2 + i r/2) -/
def Dg (κ : ℕ) (r : ℝ) : ℝ := (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re

theorem T_nonneg {a : ℝ} (ha : 0 < a) (n : ℕ) (r : ℝ) : 0 ≤ T a n r := by
  unfold T
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hma : (0 : ℝ) < (n : ℝ) + 1 + a := by positivity
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hm]
  nlinarith [sq_nonneg (r / 2), mul_pos hma ha]

theorem T_summable {κ : ℕ} (hκ : κ ≤ 1) (r : ℝ) : Summable (fun n : ℕ => T (absc κ) n r) :=
  Zeta23.MuFields.summable_re_terms (absc_pos κ) (absc_lt_one hκ) (r / 2)

theorem fS_nonneg {a : ℝ} (ha : 0 < a) (r : ℝ) : 0 ≤ fS a r :=
  tsum_nonneg fun n => T_nonneg ha n r

theorem Dg_eq {κ : ℕ} (hκ : κ ≤ 1) (r : ℝ) :
    Dg κ r = -Real.eulerMascheroniConstant - Pc (absc κ) r + fS (absc κ) r := by
  have h := Zeta23.MuFields.re_digamma_vertical (absc_pos κ) (absc_lt_one hκ) (r / 2)
  have e : (1 : ℂ) / 4 + (κ : ℂ) / 2 + Complex.I * r / 2
      = ((absc κ : ℝ) : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ) := by
    unfold Zeta23.ThmE.GammaChi.absc; push_cast; ring
  unfold Dg fS Pc T
  rw [e]
  exact h

/-- r-side: Σ_n and ∫dr interchanged by dominated convergence (the terms are ≥ 0 and their sum is
Re ψ + γ + P_a, which is integrable against k̂ by Zeta23's Stirling bound). -/
theorem rside (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) (hk0 : k 0 = 0)
    {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q) :
    HasSum (fun n : ℕ => -(2 * π * ∫ u : ℝ, k u * expW ((n : ℝ) + 1 + absc κ) u))
      ((∫ r : ℝ, paperFT k r * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re
          + Real.log (q / π) : ℝ)) : ℂ)) + 2 * π * ∫ u : ℝ, k u * expW (absc κ) u) := by
  have ha0 : 0 < absc κ := absc_pos κ
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  have hFk := Zeta23.EF.integrable_fourier_of_contDiff_two hk hkc
  have hpf : Integrable (fun r : ℝ => paperFT k r) := Zeta23.EF.integrable_paperFT_ofReal hFk
  have hint0 : ∫ r : ℝ, paperFT k r = 0 := by rw [integral_paperFT hk hkc, hk0, mul_zero]
  obtain ⟨hPa, hPav⟩ := integral_paperFT_mul_Pc hk hkc ha0
  have hμ := Zeta23.ThmE.integrable_paperFT_mul_muq hk hkc
    (Zeta23.ThmE.GammaChi.gammaFactsChi hκ hq) hq
  -- integrability of k̂ · fS
  have hfS_int : Integrable (fun r : ℝ => paperFT k r * ((fS (absc κ) r : ℝ) : ℂ)) := by
    have e : (fun r : ℝ => paperFT k r * ((fS (absc κ) r : ℝ) : ℂ))
        = fun r : ℝ => (2 * π : ℂ) * (paperFT k r * ((Zeta23.ThmE.muq κ q r : ℝ) : ℂ))
          + (((Real.eulerMascheroniConstant - Real.log (q / π) : ℝ)) : ℂ) * paperFT k r
          + paperFT k r * ((Pc (absc κ) r : ℝ) : ℂ) := by
      funext r
      have h2 := Dg_eq hκ r
      have h3 : Zeta23.ThmE.muq κ q r = 1 / (2 * π) * (Real.log (q / π) + Dg κ r) := rfl
      have h4 : 2 * π * (1 / (2 * π) * (Real.log (q / π) + Dg κ r))
          = Real.log (q / π) + Dg κ r := by field_simp
      have h1 : fS (absc κ) r = 2 * π * Zeta23.ThmE.muq κ q r
          + (Real.eulerMascheroniConstant - Real.log (q / π)) + Pc (absc κ) r := by
        rw [h3, h4]; linarith
      rw [h1]; push_cast; ring
    rw [e]
    exact ((hμ.const_mul _).add (hpf.const_mul _)).add hPa
  -- the terms
  have hTe : ∀ n : ℕ, (fun r : ℝ => paperFT k r * ((T (absc κ) n r : ℝ) : ℂ))
      = fun r : ℝ => (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) * paperFT k r
        - paperFT k r * ((Pc ((n : ℝ) + 1 + absc κ) r : ℝ) : ℂ) := by
    intro n; funext r; unfold T Pc; push_cast; ring
  have hF_int : ∀ n : ℕ, Integrable (fun r : ℝ => paperFT k r * ((T (absc κ) n r : ℝ) : ℂ)) := by
    intro n
    have hb : (0 : ℝ) < (n : ℝ) + 1 + absc κ := by positivity
    rw [hTe n]
    exact (hpf.const_mul _).sub (integral_paperFT_mul_Pc hk hkc hb).1
  have hF_val : ∀ n : ℕ, ∫ r : ℝ, paperFT k r * ((T (absc κ) n r : ℝ) : ℂ)
      = -(2 * π * ∫ u : ℝ, k u * expW ((n : ℝ) + 1 + absc κ) u) := by
    intro n
    have hb : (0 : ℝ) < (n : ℝ) + 1 + absc κ := by positivity
    obtain ⟨h1, h1v⟩ := integral_paperFT_mul_Pc hk hkc hb
    rw [hTe n, integral_sub (hpf.const_mul _) h1, integral_const_mul, hint0, mul_zero, zero_sub,
      h1v]
  have hDC : HasSum (fun n : ℕ => ∫ r : ℝ, paperFT k r * ((T (absc κ) n r : ℝ) : ℂ))
      (∫ r : ℝ, paperFT k r * ((fS (absc κ) r : ℝ) : ℂ)) := by
    refine hasSum_integral_of_dominated_convergence
      (fun n r => ‖paperFT k r‖ * T (absc κ) n r)
      (fun n => (hF_int n).aestronglyMeasurable) (fun n => Eventually.of_forall fun r => ?_)
      (Eventually.of_forall fun r => (T_summable hκ r).mul_left _) ?_
      (Eventually.of_forall fun r => ?_)
    · show ‖paperFT k r * ((T (absc κ) n r : ℝ) : ℂ)‖ ≤ ‖paperFT k r‖ * T (absc κ) n r
      refine le_of_eq ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (T_nonneg ha0 n r)]
    · have e : (fun r : ℝ => ∑' n : ℕ, ‖paperFT k r‖ * T (absc κ) n r)
          = fun r : ℝ => ‖paperFT k r * ((fS (absc κ) r : ℝ) : ℂ)‖ := by
        funext r
        have h1 : ∑' n : ℕ, ‖paperFT k r‖ * T (absc κ) n r = ‖paperFT k r‖ * fS (absc κ) r :=
          tsum_mul_left
        rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fS_nonneg ha0 r)]
      rw [e]
      exact hfS_int.norm
    · show HasSum (fun n : ℕ => paperFT k r * ((T (absc κ) n r : ℝ) : ℂ))
        (paperFT k r * ((fS (absc κ) r : ℝ) : ℂ))
      exact ((Complex.hasSum_ofReal).mpr (T_summable hκ r).hasSum).mul_left _
  -- the value of the full integral
  have hA : (∫ r : ℝ, paperFT k r * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re
          + Real.log (q / π) : ℝ)) : ℂ)) + 2 * π * ∫ u : ℝ, k u * expW (absc κ) u
      = ∫ r : ℝ, paperFT k r * ((fS (absc κ) r : ℝ) : ℂ) := by
    have e : (fun r : ℝ => paperFT k r
          * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re
            + Real.log (q / π) : ℝ)) : ℂ))
        = fun r : ℝ => paperFT k r * ((fS (absc κ) r : ℝ) : ℂ)
          + (((Real.log (q / π) - Real.eulerMascheroniConstant : ℝ)) : ℂ) * paperFT k r
          - paperFT k r * ((Pc (absc κ) r : ℝ) : ℂ) := by
      funext r
      have h2 : (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re
          = -Real.eulerMascheroniConstant - Pc (absc κ) r + fS (absc κ) r := Dg_eq hκ r
      rw [h2]; push_cast; ring
    have hadd : Integrable (fun r : ℝ => paperFT k r * ((fS (absc κ) r : ℝ) : ℂ)
          + (((Real.log (q / π) - Real.eulerMascheroniConstant : ℝ)) : ℂ) * paperFT k r) :=
      hfS_int.add (hpf.const_mul _)
    rw [e, integral_sub hadd hPa,
      integral_add hfS_int (hpf.const_mul _), integral_const_mul, hint0, hPav]
    ring
  rw [hA]
  have h := hDC
  simp_rw [hF_val] at h
  exact h

/-! ### 4. The u-side: geometric series -/

/-- G_a(u) = e^{-2a|u|}/(1 − e^{-2|u|}) -/
def G (a u : ℝ) : ℝ := Real.exp (-(2 * a * |u|)) * (1 - Real.exp (-(2 * |u|)))⁻¹

theorem uside (hk : Continuous k) (hki : Integrable k) {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hk0 : ∀ u, u < u₀ → k u = 0) {a : ℝ} (ha : 0 < a) :
    HasSum (fun j : ℕ => ∫ u : ℝ, k u * expW ((j : ℝ) + a) u)
      (∫ u : ℝ, k u * ((G a u : ℝ) : ℂ)) := by
  have hρ0 : 0 ≤ Real.exp (-(2 * u₀)) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-(2 * u₀)) < 1 := exp_lt_one' (by linarith)
  refine hasSum_integral_of_dominated_convergence
    (fun j u => ‖k u‖ * Real.exp (-(2 * u₀)) ^ j)
    (fun j => (hk.mul (continuous_expW _)).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun u => ?_)
    (Eventually.of_forall fun u => (summable_geometric_of_lt_one hρ0 hρ1).mul_left _) ?_
    (Eventually.of_forall fun u => ?_)
  · show ‖k u * expW ((j : ℝ) + a) u‖ ≤ ‖k u‖ * Real.exp (-(2 * u₀)) ^ j
    rw [norm_mul, norm_expW]
    by_cases hku : k u = 0
    · rw [hku, norm_zero, zero_mul, zero_mul]
    · have hu : u₀ ≤ u := not_lt.mp fun h => hku (hk0 u h)
      have hu0 : 0 < u := lt_of_lt_of_le hu₀ hu
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [← Real.exp_nat_mul, Real.exp_le_exp, abs_of_pos hu0]
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith [mul_le_mul_of_nonneg_left hu hj, mul_pos ha hu0]
  · have e : (fun u : ℝ => ∑' j : ℕ, ‖k u‖ * Real.exp (-(2 * u₀)) ^ j)
        = fun u : ℝ => ‖k u‖ * (1 - Real.exp (-(2 * u₀)))⁻¹ := by
      funext u
      rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
    rw [e]
    exact hki.norm.mul_const _
  · show HasSum (fun j : ℕ => k u * expW ((j : ℝ) + a) u) (k u * ((G a u : ℝ) : ℂ))
    by_cases hku : k u = 0
    · rw [hku]; simp only [zero_mul]; exact hasSum_zero
    · have hu : u₀ ≤ u := not_lt.mp fun h => hku (hk0 u h)
      have hu0 : 0 < u := lt_of_lt_of_le hu₀ hu
      refine HasSum.mul_left _ ?_
      unfold expW
      refine (Complex.hasSum_ofReal).mpr ?_
      have hρ : Real.exp (-(2 * |u|)) < 1 := exp_lt_one' (by rw [abs_of_pos hu0]; linarith)
      have hg := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hρ).mul_left
        (Real.exp (-(2 * a * |u|)))
      have e : (fun j : ℕ => Real.exp (-(2 * ((j : ℝ) + a) * |u|)))
          = fun j : ℕ => Real.exp (-(2 * a * |u|)) * Real.exp (-(2 * |u|)) ^ j := by
        funext j
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine congrArg Real.exp ?_
        ring
      rw [e]
      exact hg

end Generic

/-! ### 5. The exact evaluation (Race4.StmtGamma) -/

theorem G_eq_Wgam (κ : ℕ) {u : ℝ} (hu : 0 < u) : G (absc κ) u = Race4.Wgam κ u := by
  have e1 : -(2 * (1 / 4 + (κ : ℝ) / 2) * u) = -((1 / 2 + κ) * u) := by ring
  have e2 : -(2 * u) = -2 * u := by ring
  unfold G Race4.Wgam Zeta23.ThmE.GammaChi.absc
  rw [abs_of_pos hu, e1, e2]
  exact (div_eq_mul_inv _ _).symm

end ChebyshevBias.GammaTermB

namespace ChebyshevBias

open GammaTermB

/-- **Γ-term = trivial zeros** (outline D3): for κ ≤ 1, q ≥ 1 and k ∈ C²_c vanishing on (−∞,u₀), u₀ > 0,
(1/2π)∫ k̂(r)[Re ψ(1/4+κ/2+ir/2) + log(q/π)]dr = −∫_0^∞ k(u) e^{-(1/2+κ)u}/(1−e^{-2u}) du. -/
theorem stmtGamma : Race4.StmtGamma := by
  intro κ q hκ hq k u₀ hu₀ hk hkc hk0
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  have ha0 := Zeta23.ThmE.GammaChi.absc_pos κ
  have hr := rside hk hkc (hk0 0 hu₀) hκ hq
  have hu := uside hk.continuous hki hu₀ hk0 ha0
  have hu1 := (hasSum_nat_add_iff' 1).mpr hu
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at hu1
  have hu2 := hu1.mul_left (-(2 * (π : ℂ)))
  simp only [neg_mul] at hu2
  have hEq := hr.unique hu2
  have hS : ∫ u : ℝ, k u * ((G (Zeta23.ThmE.GammaChi.absc κ) u : ℝ) : ℂ)
      = ∫ u in Set.Ioi (0 : ℝ), k u * ((Race4.Wgam κ u : ℝ) : ℂ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))
      (fun u hu => by
        have h0 : u ≤ 0 := not_lt.mp hu
        rw [hk0 u (lt_of_le_of_lt h0 hu₀), zero_mul])]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    show k u * ((G (Zeta23.ThmE.GammaChi.absc κ) u : ℝ) : ℂ) = k u * ((Race4.Wgam κ u : ℝ) : ℂ)
    rw [G_eq_Wgam κ hu]
  rw [← hS]
  have hA : (∫ r : ℝ, Zeta23.paperFT k r
        * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re
          + Real.log (q / π) : ℝ)) : ℂ))
      = -(2 * π) * ∫ u : ℝ, k u * ((G (Zeta23.ThmE.GammaChi.absc κ) u : ℝ) : ℂ) := by
    linear_combination hEq
  rw [hA]
  exact two_pi_cancel' _

/-- the same, stated with gammaTerm. -/
theorem gammaTerm_eq_neg_integral (κ q : ℕ) (hκ : κ ≤ 1) (hq : 1 ≤ q) (k : ℝ → ℂ) (u₀ : ℝ)
    (hu₀ : 0 < u₀) (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) (hk0 : ∀ u, u < u₀ → k u = 0) :
    gammaTerm κ q k = -∫ u in Set.Ioi (0 : ℝ), k u * ((Race4.Wgam κ u : ℝ) : ℂ) :=
  stmtGamma κ q hκ hq k u₀ hu₀ hk hkc hk0

namespace GammaTermB

/-! ### 6. The bound for testK -/

theorem testK_eq_zero_of_lt (y δ : ℝ) {u : ℝ} (hu : u < 1 / 4) : testK y δ u = 0 := by
  unfold testK cutLow
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

theorem testK_eq_zero_of_gt {y δ : ℝ} (hδ : 0 < δ) {u : ℝ} (hu : y + δ < u) : testK y δ u = 0 := by
  unfold testK cutW
  have h : 1 - (u - y) / δ ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hδ]; linarith
  rw [Real.smoothTransition.zero_of_nonpos h]
  simp

theorem norm_testK_le (y δ u : ℝ) : ‖testK y δ u‖ ≤ Real.exp (u / 2) := by
  unfold testK
  have h1 : 0 ≤ cutLow u := Real.smoothTransition.nonneg _
  have h1' : cutLow u ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 ≤ cutW ((u - y) / δ) := Real.smoothTransition.nonneg _
  have h2' : cutW ((u - y) / δ) ≤ 1 := Real.smoothTransition.le_one _
  have he := Real.exp_pos (u / 2)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h1 he.le) h2)]
  calc cutLow u * Real.exp (u / 2) * cutW ((u - y) / δ)
      ≤ 1 * Real.exp (u / 2) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1' he.le) h2' h2 (by positivity)
    _ = Real.exp (u / 2) := by ring

theorem Wgam_bound (κ : ℕ) {u : ℝ} (hu : 1 / 4 ≤ u) :
    |Race4.Wgam κ u| ≤ Real.exp (-(u / 2)) * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
  unfold Race4.Wgam
  have hc : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by
    have : Real.exp (-(1 / 2 : ℝ)) < 1 := exp_lt_one' (by norm_num)
    linarith
  have hd : 1 - Real.exp (-(1 / 2 : ℝ)) ≤ 1 - Real.exp (-2 * u) := by
    have : Real.exp (-2 * u) ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hn : Real.exp (-((1 / 2 + (κ : ℝ)) * u)) ≤ Real.exp (-(u / 2)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hκ (by linarith : (0 : ℝ) ≤ u)])
  rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le (hc.le.trans hd)), div_eq_mul_inv]
  exact mul_le_mul hn (inv_anti₀ hc hd) (inv_nonneg.mpr (hc.le.trans hd)) (Real.exp_pos _).le

end GammaTermB

/-- Iface.B_gammaTerm_bound, from the exact evaluation. In fact
‖gammaTerm κ q (testK y δ)‖ ≤ (1 − e^{-1/2})⁻¹ · (y + 1). -/
theorem gammaTerm_testK_le (hs : Iface.B_testK_smooth) (κ q : ℕ) (hκ : κ ≤ 1) (hq : 1 ≤ q)
    (y δ : ℝ) (hy : 1 ≤ y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖gammaTerm κ q (testK y δ)‖ ≤ (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ * (y + 1) := by
  obtain ⟨hcd, hcs⟩ := hs y δ hδ
  have hc : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by
    have : Real.exp (-(1 / 2 : ℝ)) < 1 := exp_lt_one' (by norm_num)
    linarith
  have hC0 : 0 ≤ (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := inv_nonneg.mpr hc.le
  rw [gammaTerm_eq_neg_integral κ q hκ hq (testK y δ) (1 / 4) (by norm_num) hcd hcs
    (fun u hu => testK_eq_zero_of_lt y δ hu), norm_neg]
  have hsub : Set.Icc (1 / 4 : ℝ) (y + δ) ⊆ Set.Ioi 0 :=
    fun u hu => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hu.1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub (fun u hu => by
    have hu2 : u ∉ Set.Icc (1 / 4 : ℝ) (y + δ) := hu.2
    by_cases h : u < 1 / 4
    · rw [testK_eq_zero_of_lt y δ h, zero_mul]
    · have h' : y + δ < u := by
        by_contra hcon
        exact hu2 ⟨not_lt.mp h, not_lt.mp hcon⟩
      rw [testK_eq_zero_of_gt hδ h', zero_mul])]
  have hle : (1 / 4 : ℝ) ≤ y + δ := by linarith
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Set.Icc (1 / 4 : ℝ) (y + δ)) (C := (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)
    (f := fun u : ℝ => testK y δ u * ((Race4.Wgam κ u : ℝ) : ℂ))
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) (fun u hu => by
      show ‖testK y δ u * ((Race4.Wgam κ u : ℝ) : ℂ)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖testK y δ u‖ * |Race4.Wgam κ u|
          ≤ Real.exp (u / 2) * (Real.exp (-(u / 2)) * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) :=
            mul_le_mul (norm_testK_le y δ u) (Wgam_bound κ hu.1) (abs_nonneg _)
              (Real.exp_pos _).le
        _ = (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])
  rw [Real.volume_real_Icc_of_le hle] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left (by linarith) hC0)

theorem b_gammaTerm_bound (hs : Iface.B_testK_smooth) : Iface.B_gammaTerm_bound := by
  unfold Iface.B_gammaTerm_bound
  intro κ q hκ hq
  have hc : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by
    have : Real.exp (-(1 / 2 : ℝ)) < 1 := GammaTermB.exp_lt_one' (by norm_num)
    linarith
  have hC0 : 0 ≤ (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := inv_nonneg.mpr hc.le
  refine ⟨8 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹, fun y δ hy hδ hδ1 => ?_⟩
  have h := gammaTerm_testK_le hs κ q hκ hq y δ hy hδ hδ1
  have hy0 : 0 < y := by linarith
  have hexp : y ≤ 8 * (Real.exp (y / 2) / y) := by
    have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ y / 2)
    rw [← mul_div_assoc, le_div_iff₀ hy0]
    nlinarith
  calc ‖gammaTerm κ q (testK y δ)‖ ≤ (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ * (y + 1) := h
    _ ≤ (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ * (8 * (Real.exp (y / 2) / y + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC0
    _ = 8 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ * (Real.exp (y / 2) / y + 1) := by ring

end ChebyshevBias
