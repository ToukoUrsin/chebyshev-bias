/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of the proofs in this file are adapted from Zeta23
(https://github.com/anthropics/formal-math, directory zeta23/, commit db8472ee; files Zeta23/WeilEF/ZeroSummability.lean and Zeta23/ThmE/EFLitChi.lean),
Copyright (c) 2026 Anthropic, PBC, Apache License 2.0.
Adapted and modified 2026-11-29 by Touko Ursin.
-/
/-
Cheb4/GammaGen.lean — the general Barner form of the archimedean term (StmtGammaGen, outline §6 row F0′):
for k ∈ C² with k, k', k'' = O(e^{-a|u|}), a > 1/2 (no support condition, k(0) ≠ 0 allowed),

  (1/2π) ∫ k̂(r) [Re ψ(1/4+κ/2+ir/2) + log(q/π)] dr
     = k(0) [ψ(1/4+κ/2) + log(q/π)] + ∫_0^∞ (2k(0) − k(u) − k(−u)) W_κ(u) du.

Route: the argument of EF/GammaTermB.lean (digamma series on the vertical line, Fourier pairing with
the two-sided exponentials e^{-2b|u|}, dominated convergence on both sides, geometric series) with
the compact-support inputs replaced by Mathlib's quadratic Fourier decay
(Real.one_add_sq_mul_norm_fourier_le), and with k replaced by k(0) − k on the u-side
(|k(0) − k(u)| ≤ C|u| makes the geometric series integrable at 0).  Unconditional: no axiom.
-/
import Mathlib
import ChebyshevBias.Cheb4.Defs
import ChebyshevBias.EF.GammaTermB

set_option linter.all false

open MeasureTheory Complex Filter Set
open scoped Real FourierTransform

noncomputable section

namespace ChebyshevBias.Cheb4
namespace GammaGen

open Zeta23 (paperFT)
open Zeta23.ThmE.GammaChi (absc absc_pos absc_lt_one)
open ChebyshevBias.GammaTermB

/-! ### 1. Exponential decay ⇒ integrability, Fourier decay -/

theorem integrable_of_exp_bound {f : ℝ → ℂ} (hf : Continuous f) {a C : ℝ} (ha : 0 < a)
    (hb : ∀ u, ‖f u‖ ≤ C * Real.exp (-a * |u|)) : Integrable f := by
  have h := ((integrable_expW (b := a / 2) (by positivity)).norm).const_mul C
  refine h.mono' hf.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  show ‖f u‖ ≤ C * ‖expW (a / 2) u‖
  rw [norm_expW]
  have e : -(2 * (a / 2) * |u|) = -a * |u| := by ring
  rw [e]; exact hb u

section Fourier
variable {k : ℝ → ℂ}

/-- (1 + w²)‖𝓕 k w‖ ≤ ‖k‖₁ + ‖k''‖₁/(4π²). -/
theorem fourier_bound (hk : ContDiff ℝ 2 k) (hi0 : Integrable k)
    (hi1 : Integrable (deriv k)) (hi2 : Integrable (deriv (deriv k))) (w : ℝ) :
    (1 + w ^ 2) * ‖𝓕 k w‖ ≤ (∫ v, ‖k v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖deriv (deriv k) v‖ := by
  have e : iteratedDeriv 2 k = deriv (deriv k) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have h'f : ∀ j ≤ 2, Integrable (iteratedDeriv j k) := by
    intro j hj
    interval_cases j
    · rw [iteratedDeriv_zero]; exact hi0
    · rw [iteratedDeriv_one]; exact hi1
    · rw [e]; exact hi2
  have h := Real.one_add_sq_mul_norm_fourier_le hk h'f w
  rwa [e] at h

theorem integrable_fourier (hk : ContDiff ℝ 2 k) (hi0 : Integrable k)
    (hi1 : Integrable (deriv k)) (hi2 : Integrable (deriv (deriv k))) : Integrable (𝓕 k) := by
  have hK := fourier_bound hk hi0 hi1 hi2
  refine ((integrable_inv_one_add_sq.const_mul
      ((∫ v, ‖k v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖deriv (deriv k) v‖)).mono'
    (Zeta23.EF.continuous_fourier_of_integrable hi0).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_))
  show ‖𝓕 k w‖ ≤ ((∫ v, ‖k v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖deriv (deriv k) v‖) * (1 + w ^ 2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hK w

/-- ‖k̂(τ)‖(1+τ²) ≤ 4π²(‖k‖₁ + ‖k''‖₁/(4π²)). -/
theorem paperFT_bound (hk : ContDiff ℝ 2 k) (hi0 : Integrable k)
    (hi1 : Integrable (deriv k)) (hi2 : Integrable (deriv (deriv k))) (τ : ℝ) :
    ‖paperFT k τ‖ * (1 + τ ^ 2)
      ≤ 4 * π ^ 2 * ((∫ v, ‖k v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖deriv (deriv k) v‖) := by
  have h := fourier_bound hk hi0 hi1 hi2 (-τ / (2 * π))
  rw [Zeta23.EF.paperFT_ofReal_eq_fourier]
  set N := ‖𝓕 k (-τ / (2 * π))‖ with hN
  set K := (∫ v, ‖k v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖deriv (deriv k) v‖ with hKdef
  have hN0 : 0 ≤ N := norm_nonneg _
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have h4 : 1 ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
  have e : (1 + (-τ / (2 * π)) ^ 2) * (4 * π ^ 2) = 4 * π ^ 2 + τ ^ 2 := by
    field_simp
    ring
  have h2 : (4 * π ^ 2 + τ ^ 2) * N ≤ 4 * π ^ 2 * K := by
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * π ^ 2)
    calc (4 * π ^ 2 + τ ^ 2) * N = 4 * π ^ 2 * ((1 + (-τ / (2 * π)) ^ 2) * N) := by
          rw [← e]; ring
      _ ≤ 4 * π ^ 2 * K := this
  nlinarith [mul_nonneg hN0 (by linarith : (0 : ℝ) ≤ 4 * π ^ 2 - 1)]

/-- (1/2π)∫ k̂(r) P_b(r) dr = ∫ k(u) e^{-2b|u|} du (no support condition). -/
theorem pairing (hkc : Continuous k) (hki : Integrable k) (hFk : Integrable (𝓕 k))
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun r : ℝ => paperFT k r * ((Pc b r : ℝ) : ℂ)) ∧
    ∫ r : ℝ, paperFT k r * ((Pc b r : ℝ) : ℂ) = 2 * π * ∫ u : ℝ, k u * expW b u := by
  have h := Zeta23.EF.integral_k_mul_weight hkc hki hFk (integrable_expW hb)
  have hi := Zeta23.EF.integrable_paperFT_mul_weightFT hFk (integrable_expW hb)
  simp only [integral_expW_mul hb] at h hi
  refine ⟨hi, ?_⟩
  rw [h, two_pi_cancel]

/-- ∫ k̂(r) dr = 2π k(0). -/
theorem integral_paperFT' (hkc : Continuous k) (hki : Integrable k) (hFk : Integrable (𝓕 k)) :
    ∫ r : ℝ, paperFT k r = 2 * π * k 0 := by
  have h := Zeta23.EF.paper_inversion hkc hki hFk 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  rw [h, two_pi_cancel]

/-- k̂ · μ_χ is integrable as soon as k̂(τ) = O(1/(1+τ²)). -/
theorem integrable_paperFT_mul_muq' (hFk : Integrable (𝓕 k)) {K₁ : ℝ}
    (hK : ∀ τ : ℝ, ‖paperFT k τ‖ * (1 + τ ^ 2) ≤ K₁) {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q) :
    Integrable (fun τ : ℝ => paperFT k τ * ((Zeta23.ThmE.muq κ q τ : ℝ) : ℂ)) := by
  have hΓq := Zeta23.ThmE.GammaChi.gammaFactsChi hκ hq
  obtain ⟨K₂, hK₂, hmu⟩ := Zeta23.ThmE.abs_muq_le_of_gammaFactsChi hΓq hq
  have hK₁nn : 0 ≤ K₁ :=
    le_trans (mul_nonneg (norm_nonneg _) (by positivity)) (hK 0)
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ => paperFT k τ * ((Zeta23.ThmE.muq κ q τ : ℝ) : ℂ)) :=
    (Zeta23.EF.integrable_paperFT_ofReal hFk).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp hΓq.smooth.continuous).aestronglyMeasurable
  have hdom : Integrable (fun τ : ℝ => 2 * K₁ * K₂ * (1 + ‖τ‖) ^ (-(3 / 2) : ℝ)) :=
    (integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)).const_mul _
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun τ => ?_)
  show ‖paperFT k τ * ((Zeta23.ThmE.muq κ q τ : ℝ) : ℂ)‖ ≤ 2 * K₁ * K₂ * (1 + ‖τ‖) ^ (-(3 / 2) : ℝ)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hb : 0 < 1 + |τ| := by linarith [abs_nonneg τ]
  have h1 : ‖paperFT k τ‖ * (1 + τ ^ 2) ≤ K₁ := hK τ
  have h2 : |Zeta23.ThmE.muq κ q τ| ≤ K₂ * (1 + |τ|) ^ (1 / 2 : ℝ) := hmu τ
  have hsq : (1 + |τ|) ^ (2 : ℝ) ≤ 2 * (1 + τ ^ 2) := by
    rw [Real.rpow_two]
    nlinarith [sq_abs τ, sq_nonneg (1 - |τ|)]
  have hr0 : 0 ≤ (1 + |τ|) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hb.le _
  have key : (1 + |τ|) ^ (1 / 2 : ℝ) ≤ 2 * (1 + τ ^ 2) * (1 + |τ|) ^ (-(3 / 2) : ℝ) := by
    rw [show (1 / 2 : ℝ) = 2 + (-(3 / 2)) by norm_num, Real.rpow_add hb]
    exact mul_le_mul_of_nonneg_right hsq hr0
  have hn0 : 0 ≤ ‖paperFT k τ‖ := norm_nonneg _
  calc ‖paperFT k τ‖ * |Zeta23.ThmE.muq κ q τ|
      ≤ ‖paperFT k τ‖ * (K₂ * (1 + |τ|) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h2 hn0
    _ ≤ ‖paperFT k τ‖ * (K₂ * (2 * (1 + τ ^ 2) * (1 + |τ|) ^ (-(3 / 2) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hK₂) hn0
    _ = (‖paperFT k τ‖ * (1 + τ ^ 2)) * (2 * K₂ * (1 + |τ|) ^ (-(3 / 2) : ℝ)) := by ring
    _ ≤ K₁ * (2 * K₂ * (1 + |τ|) ^ (-(3 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * K₁ * K₂ * (1 + |τ|) ^ (-(3 / 2) : ℝ) := by ring

/-! ### 2. The r-side -/

/-- r-side: Σ_n and ∫dr interchanged by dominated convergence, without k(0) = 0. -/
theorem rsideGen (hkc : Continuous k) (hki : Integrable k) (hFk : Integrable (𝓕 k))
    {K₁ : ℝ} (hK : ∀ τ : ℝ, ‖paperFT k τ‖ * (1 + τ ^ 2) ≤ K₁)
    {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q) :
    Integrable (fun r : ℝ => paperFT k r
        * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re
          + Real.log (q / π) : ℝ)) : ℂ)) ∧
    HasSum (fun n : ℕ => 2 * π * ((((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) * k 0
        - ∫ u : ℝ, k u * expW ((n : ℝ) + 1 + absc κ) u))
      ((∫ r : ℝ, paperFT k r * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re
          + Real.log (q / π) : ℝ)) : ℂ)) + 2 * π * (∫ u : ℝ, k u * expW (absc κ) u)
        - (((Real.log (q / π) - Real.eulerMascheroniConstant : ℝ)) : ℂ) * (2 * π * k 0)) := by
  have ha0 : 0 < absc κ := absc_pos κ
  have hpf : Integrable (fun r : ℝ => paperFT k r) := Zeta23.EF.integrable_paperFT_ofReal hFk
  have hint : ∫ r : ℝ, paperFT k r = 2 * π * k 0 := integral_paperFT' hkc hki hFk
  obtain ⟨hPa, hPav⟩ := pairing hkc hki hFk ha0
  have hμ := integrable_paperFT_mul_muq' hFk hK hκ hq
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
  -- the integrand of the statement
  have eD : (fun r : ℝ => paperFT k r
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
  refine ⟨by rw [eD]; exact hadd.sub hPa, ?_⟩
  -- the terms
  have hTe : ∀ n : ℕ, (fun r : ℝ => paperFT k r * ((T (absc κ) n r : ℝ) : ℂ))
      = fun r : ℝ => (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) * paperFT k r
        - paperFT k r * ((Pc ((n : ℝ) + 1 + absc κ) r : ℝ) : ℂ) := by
    intro n; funext r; unfold T Pc; push_cast; ring
  have hbn : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 + absc κ := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hF_int : ∀ n : ℕ, Integrable (fun r : ℝ => paperFT k r * ((T (absc κ) n r : ℝ) : ℂ)) := by
    intro n
    rw [hTe n]
    exact (hpf.const_mul _).sub (pairing hkc hki hFk (hbn n)).1
  have hF_val : ∀ n : ℕ, ∫ r : ℝ, paperFT k r * ((T (absc κ) n r : ℝ) : ℂ)
      = 2 * π * ((((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) * k 0
        - ∫ u : ℝ, k u * expW ((n : ℝ) + 1 + absc κ) u) := by
    intro n
    obtain ⟨h1, h1v⟩ := pairing hkc hki hFk (hbn n)
    rw [hTe n, integral_sub (hpf.const_mul _) h1, integral_const_mul, hint, h1v]
    ring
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
          + Real.log (q / π) : ℝ)) : ℂ)) + 2 * π * (∫ u : ℝ, k u * expW (absc κ) u)
        - (((Real.log (q / π) - Real.eulerMascheroniConstant : ℝ)) : ℂ) * (2 * π * k 0)
      = ∫ r : ℝ, paperFT k r * ((fS (absc κ) r : ℝ) : ℂ) := by
    rw [eD, integral_sub hadd hPa,
      integral_add hfS_int (hpf.const_mul _), integral_const_mul, hint, hPav]
    ring
  rw [hA]
  have h := hDC
  simp_rw [hF_val] at h
  exact h

end Fourier

/-! ### 3. The u-side: geometric series for k(0) − k -/

theorem G_nonneg (a u : ℝ) : 0 ≤ G a u := by
  unfold G
  have h : Real.exp (-(2 * |u|)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [abs_nonneg u])
  exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (by linarith))

theorem measurable_G (a : ℝ) : Measurable (G a) := by
  have h1 : Measurable (fun u : ℝ => Real.exp (-(2 * a * |u|))) :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg)).measurable
  have h2 : Measurable (fun u : ℝ => Real.exp (-(2 * |u|))) :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg)).measurable
  exact h1.mul (measurable_const.sub h2).inv

/-- |u| · G_a(u) ≤ (1/2 + 1/a) e^{-a|u|}. -/
theorem abs_mul_G_le {a : ℝ} (ha : 0 < a) (u : ℝ) :
    |u| * G a u ≤ (1 / 2 + 1 / a) * Real.exp (-(a * |u|)) := by
  unfold G
  have hx0 : 0 ≤ |u| := abs_nonneg u
  generalize |u| = x at hx0 ⊢
  have hA : 0 < 1 / 2 + 1 / a := by positivity
  rcases hx0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact (mul_pos hA (Real.exp_pos _)).le
  · have hE : Real.exp (-(2 * x)) < 1 := exp_lt_one' (by linarith)
    have hD : 0 < 1 - Real.exp (-(2 * x)) := by linarith
    have h1 : x * (1 - Real.exp (-(2 * x)))⁻¹ ≤ 1 / 2 + x := by
      rw [← div_eq_mul_inv, div_le_iff₀ hD]
      have h2 : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h3 : 2 * x + 1 ≤ Real.exp (2 * x) := Real.add_one_le_exp _
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(2 * x))).le
      nlinarith
    have h5 : Real.exp (-(2 * a * x)) = Real.exp (-(a * x)) * Real.exp (-(a * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he := Real.exp_pos (-(a * x))
    have h6 : x * Real.exp (-(a * x)) ≤ 1 / a := by
      rw [le_div_iff₀ ha]
      have h7 : Real.exp (-(a * x)) * Real.exp (a * x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h8 : a * x + 1 ≤ Real.exp (a * x) := Real.add_one_le_exp _
      have h9 := mul_le_mul_of_nonneg_left h8 he.le
      nlinarith
    have h10 : Real.exp (-(a * x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := mul_pos ha hpos; linarith)
    calc x * (Real.exp (-(2 * a * x)) * (1 - Real.exp (-(2 * x)))⁻¹)
        = (x * (1 - Real.exp (-(2 * x)))⁻¹) * (Real.exp (-(a * x)) * Real.exp (-(a * x))) := by
          rw [h5]; ring
      _ ≤ (1 / 2 + x) * (Real.exp (-(a * x)) * Real.exp (-(a * x))) :=
          mul_le_mul_of_nonneg_right h1 (mul_pos he he).le
      _ = (1 / 2 * Real.exp (-(a * x)) + x * Real.exp (-(a * x))) * Real.exp (-(a * x)) := by ring
      _ ≤ (1 / 2 + 1 / a) * Real.exp (-(a * x)) :=
          mul_le_mul_of_nonneg_right (by linarith) he.le

section USide
variable {k : ℝ → ℂ}

/-- u-side for k(0) − k: Σ_j ∫ (k(0) − k(u)) e^{-2(j+a)|u|} du = ∫ (k(0) − k(u)) G_a(u) du. -/
theorem usideGen (hkc : Continuous k) {C : ℝ} (hlip : ∀ u, ‖k 0 - k u‖ ≤ C * |u|)
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => (k 0 - k u) * ((G a u : ℝ) : ℂ)) ∧
    HasSum (fun j : ℕ => ∫ u : ℝ, (k 0 - k u) * expW ((j : ℝ) + a) u)
      (∫ u : ℝ, (k 0 - k u) * ((G a u : ℝ) : ℂ)) := by
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hlip 1)
    rwa [abs_one, mul_one] at h
  have hmeasG : AEStronglyMeasurable (fun u : ℝ => (k 0 - k u) * ((G a u : ℝ) : ℂ)) :=
    (continuous_const.sub hkc).aestronglyMeasurable.mul
      (Complex.measurable_ofReal.comp (measurable_G a)).aestronglyMeasurable
  have hG_int : Integrable (fun u : ℝ => (k 0 - k u) * ((G a u : ℝ) : ℂ)) := by
    have h := ((integrable_expW (b := a / 2) (by positivity)).norm).const_mul (C * (1 / 2 + 1 / a))
    refine h.mono' hmeasG (Eventually.of_forall fun u => ?_)
    show ‖(k 0 - k u) * ((G a u : ℝ) : ℂ)‖ ≤ C * (1 / 2 + 1 / a) * ‖expW (a / 2) u‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (G_nonneg a u), norm_expW]
    have e : -(2 * (a / 2) * |u|) = -(a * |u|) := by ring
    rw [e]
    calc ‖k 0 - k u‖ * G a u ≤ C * |u| * G a u :=
          mul_le_mul_of_nonneg_right (hlip u) (G_nonneg a u)
      _ = C * (|u| * G a u) := by ring
      _ ≤ C * ((1 / 2 + 1 / a) * Real.exp (-(a * |u|))) :=
          mul_le_mul_of_nonneg_left (abs_mul_G_le ha u) hC0
      _ = C * (1 / 2 + 1 / a) * Real.exp (-(a * |u|)) := by ring
  refine ⟨hG_int, ?_⟩
  have hne : ∀ᵐ u : ℝ, u ≠ 0 := by
    have h0 : ({0}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) :=
      compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [h0] with u hu using hu
  have hρ : ∀ u : ℝ, u ≠ 0 → Real.exp (-(2 * |u|)) < 1 := fun u hu =>
    exp_lt_one' (by have := abs_pos.mpr hu; linarith)
  refine hasSum_integral_of_dominated_convergence
    (fun j u => ‖k 0 - k u‖ * (Real.exp (-(2 * a * |u|)) * Real.exp (-(2 * |u|)) ^ j))
    (fun j => ((continuous_const.sub hkc).mul (continuous_expW _)).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun u => ?_) ?_ ?_ ?_
  · show ‖(k 0 - k u) * expW ((j : ℝ) + a) u‖
      ≤ ‖k 0 - k u‖ * (Real.exp (-(2 * a * |u|)) * Real.exp (-(2 * |u|)) ^ j)
    rw [norm_mul, norm_expW]
    refine le_of_eq ?_
    congr 1
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine congrArg Real.exp ?_
    ring
  · filter_upwards [hne] with u hu
    exact ((summable_geometric_of_lt_one (Real.exp_pos _).le (hρ u hu)).mul_left _).mul_left _
  · refine hG_int.norm.congr ?_
    filter_upwards [hne] with u hu
    show ‖(k 0 - k u) * ((G a u : ℝ) : ℂ)‖
      = ∑' j : ℕ, ‖k 0 - k u‖ * (Real.exp (-(2 * a * |u|)) * Real.exp (-(2 * |u|)) ^ j)
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (hρ u hu),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (G_nonneg a u)]
    rfl
  · filter_upwards [hne] with u hu
    show HasSum (fun j : ℕ => (k 0 - k u) * expW ((j : ℝ) + a) u)
      ((k 0 - k u) * ((G a u : ℝ) : ℂ))
    refine HasSum.mul_left _ ?_
    unfold expW G
    refine (Complex.hasSum_ofReal).mpr ?_
    have hg := (hasSum_geometric_of_lt_one (Real.exp_pos _).le (hρ u hu)).mul_left
      (Real.exp (-(2 * a * |u|)))
    have e : (fun j : ℕ => Real.exp (-(2 * ((j : ℝ) + a) * |u|)))
        = fun j : ℕ => Real.exp (-(2 * a * |u|)) * Real.exp (-(2 * |u|)) ^ j := by
      funext j
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine congrArg Real.exp ?_
      ring
    rw [e]
    exact hg

/-- ∫ (k(0) − k(u)) e^{-2b|u|} du = k(0)/b − ∫ k(u) e^{-2b|u|} du. -/
theorem integral_sub_expW (hkc : Continuous k) (hki : Integrable k) {b : ℝ} (hb : 0 < b) :
    ∫ u : ℝ, (k 0 - k u) * expW b u
      = k 0 * ((Pc b 0 : ℝ) : ℂ) - ∫ u : ℝ, k u * expW b u := by
  have hE := integrable_expW hb
  have hkE : Integrable (fun u : ℝ => k u * expW b u) := by
    refine hki.norm.mono' (hkc.mul (continuous_expW b)).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    show ‖k u * expW b u‖ ≤ ‖k u‖
    rw [norm_mul, norm_expW]
    have h1 : Real.exp (-(2 * b * |u|)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := mul_nonneg hb.le (abs_nonneg u); linarith)
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  have hv : ∫ u : ℝ, expW b u = ((Pc b 0 : ℝ) : ℂ) := by
    have h := integral_expW_mul hb 0
    have e : (fun u : ℝ => expW b u * cexp (-I * ((0 : ℝ) : ℂ) * u)) = expW b := by
      funext u; simp
    rw [e] at h
    exact h
  have e : (fun u : ℝ => (k 0 - k u) * expW b u)
      = fun u : ℝ => k 0 * expW b u - k u * expW b u := by
    funext u; ring
  rw [e, integral_sub (hE.const_mul _) hkE, integral_const_mul, hv]

end USide

/-- G_a is even. -/
theorem G_neg (a u : ℝ) : G a (-u) = G a u := by
  unfold G
  rw [abs_neg]

end GammaGen

open GammaGen GammaTermB in
/-- **General Barner form of the Γ-term** (outline F0′): for κ ≤ 1, q ≥ 1 and k ∈ C² with
k, k', k'' = O(e^{-a|u|}), a > 1/2,
(1/2π)∫ k̂(r)[Re ψ(1/4+κ/2+ir/2) + log(q/π)]dr
  = k(0)[ψ(1/4+κ/2) + log(q/π)] + ∫_0^∞ (2k(0) − k(u) − k(−u)) e^{-(1/2+κ)u}/(1−e^{-2u}) du. -/
theorem stmtGammaGen : StmtGammaGen := by
  intro κ q hκ hq k hk hdec
  obtain ⟨a, C, ha, hb⟩ := hdec
  have ha0 : 0 < a := by linarith
  have hκa := Zeta23.ThmE.GammaChi.absc_pos κ
  have hkc : Continuous k := hk.continuous
  have hk1 : ContDiff ℝ 1 (deriv k) := hk.deriv'
  have hd1c : Continuous (deriv k) := hk1.continuous
  have hd2c : Continuous (deriv (deriv k)) := hk1.continuous_deriv le_rfl
  have hi0 : Integrable k := integrable_of_exp_bound hkc ha0 fun u => (hb u).1
  have hi1 : Integrable (deriv k) := integrable_of_exp_bound hd1c ha0 fun u => (hb u).2.1
  have hi2 : Integrable (deriv (deriv k)) :=
    integrable_of_exp_bound hd2c ha0 fun u => (hb u).2.2
  have hFk := integrable_fourier hk hi0 hi1 hi2
  have hK := paperFT_bound hk hi0 hi1 hi2
  -- Lipschitz bound
  have hd : ∀ x : ℝ, ‖deriv k x‖ ≤ |C| := fun x => by
    have h1 : Real.exp (-a * |x|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := mul_nonneg ha0.le (abs_nonneg x); linarith)
    have h2 := Real.exp_pos (-a * |x|)
    calc ‖deriv k x‖ ≤ C * Real.exp (-a * |x|) := (hb x).2.1
      _ ≤ |C| * Real.exp (-a * |x|) := mul_le_mul_of_nonneg_right (le_abs_self C) h2.le
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
      _ = |C| := mul_one _
  have hlip : ∀ u : ℝ, ‖k 0 - k u‖ ≤ |C| * |u| := fun u => by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := k) (s := Set.univ)
      (fun x _ => (hk.differentiable (by norm_num)).differentiableAt) (fun x _ => hd x)
      convex_univ (Set.mem_univ u) (Set.mem_univ 0)
    rwa [zero_sub, norm_neg, Real.norm_eq_abs] at h
  -- the two sides
  obtain ⟨hIint, hr⟩ := rsideGen hkc hi0 hFk hK hκ hq
  obtain ⟨hGi, hu⟩ := usideGen hkc hlip hκa
  have hu1 := (hasSum_nat_add_iff' 1).mpr hu
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at hu1
  have hT : HasSum (fun n : ℕ => ((T (Zeta23.ThmE.GammaChi.absc κ) n 0 : ℝ) : ℂ))
      ((fS (Zeta23.ThmE.GammaChi.absc κ) 0 : ℝ) : ℂ) :=
    (Complex.hasSum_ofReal).mpr (T_summable hκ 0).hasSum
  have hsum := ((hT.mul_right (k 0)).add hu1).mul_left (2 * (π : ℂ))
  have hbn : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 + Zeta23.ThmE.GammaChi.absc κ := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hterm : (fun n : ℕ => 2 * (π : ℂ) * (((T (Zeta23.ThmE.GammaChi.absc κ) n 0 : ℝ) : ℂ) * k 0
        + ∫ u : ℝ, (k 0 - k u) * expW ((n : ℝ) + 1 + Zeta23.ThmE.GammaChi.absc κ) u))
      = fun n : ℕ => 2 * π * ((((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) * k 0
        - ∫ u : ℝ, k u * expW ((n : ℝ) + 1 + Zeta23.ThmE.GammaChi.absc κ) u) := by
    funext n
    have hTn : T (Zeta23.ThmE.GammaChi.absc κ) n 0
        = 1 / ((n : ℝ) + 1) - Pc ((n : ℝ) + 1 + Zeta23.ThmE.GammaChi.absc κ) 0 := rfl
    rw [integral_sub_expW hkc hi0 (hbn n), hTn]
    push_cast
    ring
  rw [hterm] at hsum
  have hEq := hr.unique hsum
  rw [integral_sub_expW hkc hi0 hκa] at hEq
  -- symmetrisation of the u-integral
  have hS : ∫ u : ℝ, (k 0 - k u) * ((G (Zeta23.ThmE.GammaChi.absc κ) u : ℝ) : ℂ)
      = ∫ u in Set.Ioi (0 : ℝ), (2 * k 0 - k u - k (-u)) * ((Race4.Wgam κ u : ℝ) : ℂ) := by
    have h1 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      hGi.integrableOn hGi.integrableOn
    have h2 := integral_comp_neg_Ioi (0 : ℝ)
      (fun u : ℝ => (k 0 - k u) * ((G (Zeta23.ThmE.GammaChi.absc κ) u : ℝ) : ℂ))
    rw [neg_zero] at h2
    have h3 := integral_add (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      hGi.comp_neg.integrableOn hGi.integrableOn
    rw [← h1, ← h2, ← h3]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : (0 : ℝ) < u := hu
    show (k 0 - k (-u)) * ((G (Zeta23.ThmE.GammaChi.absc κ) (-u) : ℝ) : ℂ)
        + (k 0 - k u) * ((G (Zeta23.ThmE.GammaChi.absc κ) u : ℝ) : ℂ)
      = (2 * k 0 - k u - k (-u)) * ((Race4.Wgam κ u : ℝ) : ℂ)
    rw [G_neg, G_eq_Wgam κ hu0]
    ring
  have hD := Dg_eq hκ 0
  have hD0 : Dg κ 0 = (Complex.digamma (1 / 4 + (κ : ℂ) / 2)).re := by
    unfold Dg; simp
  rw [hD0] at hD
  rw [← hS, hD]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (∫ r : ℝ, Zeta23.paperFT k r
        * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re
          + Real.log (q / π) : ℝ)) : ℂ))
      = 2 * π * (k 0 * ((((-Real.eulerMascheroniConstant - Pc (Zeta23.ThmE.GammaChi.absc κ) 0
            + fS (Zeta23.ThmE.GammaChi.absc κ) 0) + Real.log (q / π) : ℝ)) : ℂ)
        + ∫ u : ℝ, (k 0 - k u) * ((G (Zeta23.ThmE.GammaChi.absc κ) u : ℝ) : ℂ)) := by
    push_cast
    push_cast at hEq
    linear_combination hEq
  rw [hI]
  field_simp

end ChebyshevBias.Cheb4

#print axioms ChebyshevBias.Cheb4.stmtGammaGen
