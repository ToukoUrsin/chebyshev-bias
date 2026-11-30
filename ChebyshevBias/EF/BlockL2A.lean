/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of the proofs in this file are adapted from Zeta23
(https://github.com/anthropics/formal-math, directory zeta23/, commit db8472ee; file Zeta23/Tail.lean),
Copyright (c) 2026 Anthropic, PBC, Apache License 2.0.
Adapted and modified 2026-11-29 by Touko Ursin.
-/
/-
EF/BlockL2A.lean — proof of Iface.B_block_L2 (block mean-square bound for zero sums).
Route: majorise 1_{[n,n+1]} by the Gaussian e^{1/4 - (y - n - 1/2)^2}, whose Fourier transform is
again Gaussian (Mathlib's integral_cexp_quadratic); expand the square for a finite set of zeros,
Schur test with the log local count; pass to the full sum by uniform convergence.
-/
import ChebyshevBias.Iface

set_option linter.all false

open MeasureTheory Filter Topology Complex

noncomputable section

namespace ChebyshevBias.BlockL2A

/-- number of distinct zeros with ordinate in (T₁, T₂] is at most N(T₁, T₂). -/
lemma card_le_N (Z : Zeta23.ZeroConfig) (T₁ T₂ : ℝ) (s : Finset Z.carrier)
    (hs : ∀ ρ ∈ s, T₁ < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T₂) : (s.card : ℝ) ≤ (Z.N T₁ T₂ : ℝ) := by
  classical
  have hfin : (Z.window T₁ T₂).Finite := Z.finite_window T₁ T₂
  unfold Zeta23.ZeroConfig.N
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hsub : s.map (Function.Embedding.subtype _) ⊆ hfin.toFinset := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨ρ, hρ, rfl⟩ := hx
    rw [Set.Finite.mem_toFinset]
    exact ⟨ρ.2, hs ρ hρ⟩
  have h1 : ∑ x ∈ s.map (Function.Embedding.subtype _), 1 ≤ ∑ x ∈ hfin.toFinset, Z.mult x := by
    calc ∑ x ∈ s.map (Function.Embedding.subtype _), 1
        ≤ ∑ x ∈ s.map (Function.Embedding.subtype _), Z.mult x :=
          Finset.sum_le_sum (fun x hx => by
            have hx' := hsub hx
            rw [Set.Finite.mem_toFinset] at hx'
            exact Z.one_le_mult x hx'.1)
      _ ≤ _ := Finset.sum_le_sum_of_subset hsub
  simp only [Finset.sum_const, Finset.card_map, smul_eq_mul, mul_one] at h1
  exact_mod_cast h1

/-- the weights of the Schur test -/
def wZ (k : ℤ) : ℝ := (|(k : ℝ)| + 2) * Real.exp (-|(k : ℝ)| / 2)

lemma wZ_nonneg (k : ℤ) : 0 ≤ wZ k := by unfold wZ; positivity

lemma summable_wZ : Summable wZ := by
  have hN : Summable (fun n : ℕ => ((n : ℝ) + 2) * Real.exp (-(n : ℝ) / 2)) := by
    have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 (show (0 : ℝ) < 1 / 2 by norm_num)
    have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 (show (0 : ℝ) < 1 / 2 by norm_num)
    refine (h1.add (h0.mul_left 2)).congr (fun n => ?_)
    simp only [pow_one, pow_zero, one_mul]
    rw [show -(1 / 2 : ℝ) * (n : ℝ) = -(n : ℝ) / 2 by ring]
    ring
  apply Summable.of_nat_of_neg
  · refine hN.congr (fun n => ?_)
    simp [wZ]
  · refine hN.congr (fun n => ?_)
    simp [wZ]

/-- Schur row sums: Σ_{ρ' ∈ F} e^{-|t - γ'|/2} ≪ log(|t| + 3). -/
lemma kernel_sum_le (Z : Zeta23.ZeroConfig) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (F : Finset Z.carrier) (t : ℝ) :
    ∑ ρ ∈ F, Real.exp (-|t - (ρ : ℂ).im| / 2)
      ≤ A₀ * (Real.exp (1 / 2) * ∑' k : ℤ, wZ k) * Real.log (|t| + 3) := by
  classical
  set L := Real.log (|t| + 3) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg t])
  let κ : Z.carrier → ℤ := fun ρ => ⌈(ρ : ℂ).im - t⌉
  have hκ1 : ∀ ρ : Z.carrier, ((κ ρ : ℤ) : ℝ) - 1 < (ρ : ℂ).im - t := fun ρ => by
    have := Int.ceil_lt_add_one ((ρ : ℂ).im - t)
    show ((⌈(ρ : ℂ).im - t⌉ : ℤ) : ℝ) - 1 < (ρ : ℂ).im - t
    linarith
  have hκ2 : ∀ ρ : Z.carrier, (ρ : ℂ).im - t ≤ ((κ ρ : ℤ) : ℝ) := fun ρ => Int.le_ceil _
  have hA : ∀ ρ ∈ F, Real.exp (-|t - (ρ : ℂ).im| / 2)
      ≤ Real.exp (1 / 2) * Real.exp (-|((κ ρ : ℤ) : ℝ)| / 2) := by
    intro ρ _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 := hκ1 ρ
    have h2 := hκ2 ρ
    have h3 : |((κ ρ : ℤ) : ℝ)| ≤ |(ρ : ℂ).im - t| + 1 := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le ((ρ : ℂ).im - t)]
      · linarith [le_abs_self ((ρ : ℂ).im - t)]
    have h4 : |t - (ρ : ℂ).im| = |(ρ : ℂ).im - t| := abs_sub_comm _ _
    linarith
  have hB : ∀ k : ℤ, ((F.filter (fun ρ => κ ρ = k)).card : ℝ) ≤ A₀ * L * (|(k : ℝ)| + 2) := by
    intro k
    have hc := card_le_N Z (t + k - 1) (t + k - 1 + 1) (F.filter (fun ρ => κ ρ = k)) (by
      intro ρ hρ
      have hk : κ ρ = k := (Finset.mem_filter.mp hρ).2
      have h1 := hκ1 ρ
      have h2 := hκ2 ρ
      rw [hk] at h1 h2
      constructor <;> linarith)
    have h3 := hloc (t + k - 1)
    have hk0 := abs_nonneg (k : ℝ)
    have ht0 := abs_nonneg t
    have h4 : Real.log (|t + k - 1| + 3) ≤ L * (|(k : ℝ)| + 2) := by
      have h5 : |t + k - 1| + 3 ≤ (|t| + 3) * (|(k : ℝ)| + 2) := by
        have h6 : |t + k - 1| ≤ |t| + |(k : ℝ)| + 1 := by
          rw [abs_le]
          constructor <;>
            linarith [le_abs_self t, neg_abs_le t, le_abs_self (k : ℝ), neg_abs_le (k : ℝ)]
        nlinarith [mul_nonneg ht0 hk0]
      calc Real.log (|t + k - 1| + 3) ≤ Real.log ((|t| + 3) * (|(k : ℝ)| + 2)) :=
            Real.log_le_log (by positivity) h5
        _ = L + Real.log (|(k : ℝ)| + 2) := by
            rw [Real.log_mul (by positivity) (by positivity)]
        _ ≤ L + (|(k : ℝ)| + 1) := by
            linarith [Real.log_le_sub_one_of_pos (show 0 < |(k : ℝ)| + 2 by positivity)]
        _ ≤ L * (|(k : ℝ)| + 2) := by nlinarith
    calc ((F.filter (fun ρ => κ ρ = k)).card : ℝ) ≤ (Z.N (t + k - 1) (t + k - 1 + 1) : ℝ) := hc
      _ ≤ A₀ * Real.log (|t + k - 1| + 3) := h3
      _ ≤ A₀ * (L * (|(k : ℝ)| + 2)) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = A₀ * L * (|(k : ℝ)| + 2) := by ring
  have hAL : 0 ≤ A₀ * L * Real.exp (1 / 2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
  calc ∑ ρ ∈ F, Real.exp (-|t - (ρ : ℂ).im| / 2)
      ≤ ∑ ρ ∈ F, Real.exp (1 / 2) * Real.exp (-|((κ ρ : ℤ) : ℝ)| / 2) := Finset.sum_le_sum hA
    _ = ∑ k ∈ F.image κ, (F.filter (fun ρ => κ ρ = k)).card •
          (Real.exp (1 / 2) * Real.exp (-|(k : ℝ)| / 2)) :=
        Finset.sum_comp (fun k : ℤ => Real.exp (1 / 2) * Real.exp (-|(k : ℝ)| / 2)) κ
    _ ≤ ∑ k ∈ F.image κ, A₀ * L * Real.exp (1 / 2) * wZ k := by
        apply Finset.sum_le_sum
        intro k _
        rw [nsmul_eq_mul, wZ]
        have he : 0 ≤ Real.exp (1 / 2) * Real.exp (-|(k : ℝ)| / 2) := by positivity
        calc ((F.filter (fun ρ => κ ρ = k)).card : ℝ) * (Real.exp (1 / 2) * Real.exp (-|(k : ℝ)| / 2))
            ≤ A₀ * L * (|(k : ℝ)| + 2) * (Real.exp (1 / 2) * Real.exp (-|(k : ℝ)| / 2)) :=
              mul_le_mul_of_nonneg_right (hB k) he
          _ = _ := by ring
    _ = A₀ * L * Real.exp (1 / 2) * ∑ k ∈ F.image κ, wZ k := by rw [Finset.mul_sum]
    _ ≤ A₀ * L * Real.exp (1 / 2) * ∑' k : ℤ, wZ k :=
        mul_le_mul_of_nonneg_left (summable_wZ.sum_le_tsum _ (fun k _ => wZ_nonneg k)) hAL
    _ = A₀ * (Real.exp (1 / 2) * ∑' k : ℤ, wZ k) * L := by ring

/-- the Gaussian constant -/
def Cpi : ℝ := ‖((Real.pi : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ)‖

/-- Fourier transform of the shifted Gaussian majorant, with exponential decay. -/
lemma kernel_norm_le (c lam : ℝ) :
    ‖∫ y : ℝ, cexp ((-1 : ℂ) * (y : ℂ) ^ 2 + (2 * (c : ℂ) + I * (lam : ℂ)) * (y : ℂ)
        + (1 / 4 - (c : ℂ) ^ 2))‖
      ≤ Cpi * Real.exp (1 / 2) * Real.exp (-|lam| / 2) := by
  rw [integral_cexp_quadratic (by simp : ((-1 : ℂ)).re < 0), norm_mul, Complex.norm_exp]
  have hre : ((1 / 4 - (c : ℂ) ^ 2) - (2 * (c : ℂ) + I * (lam : ℂ)) ^ 2 / (4 * (-1 : ℂ))).re
      = 1 / 4 - lam ^ 2 / 4 := by
    have h : ((1 / 4 - (c : ℂ) ^ 2) - (2 * (c : ℂ) + I * (lam : ℂ)) ^ 2 / (4 * (-1 : ℂ)))
        = ((1 / 4 - lam ^ 2 / 4 : ℝ) : ℂ) + ((c * lam : ℝ) : ℂ) * I := by
      push_cast
      linear_combination ((lam : ℂ) ^ 2 / 4) * Complex.I_sq
    rw [h]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [hre]
  calc ‖((Real.pi : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ)‖ * Real.exp (1 / 4 - lam ^ 2 / 4)
      ≤ Cpi * Real.exp (1 / 2 + -|lam| / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (|lam| - 1), sq_abs lam])) (norm_nonneg _)
    _ = Cpi * Real.exp (1 / 2) * Real.exp (-|lam| / 2) := by rw [Real.exp_add]; ring

lemma term_id (c γ γ' y : ℝ) (a a' : ℂ) :
    ((Real.exp (1 / 4 - (y - c) ^ 2) : ℝ) : ℂ) *
        ((a * cexp (I * (γ : ℂ) * (y : ℂ))) * (starRingEnd ℂ) (a' * cexp (I * (γ' : ℂ) * (y : ℂ))))
      = a * (starRingEnd ℂ) a' * cexp ((-1 : ℂ) * (y : ℂ) ^ 2
          + (2 * (c : ℂ) + I * ((γ - γ' : ℝ) : ℂ)) * (y : ℂ) + (1 / 4 - (c : ℂ) ^ 2)) := by
  have h2 : (starRingEnd ℂ) (cexp (I * (γ' : ℂ) * (y : ℂ))) = cexp (-(I * (γ' : ℂ) * (y : ℂ))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  rw [map_mul, h2, Complex.ofReal_exp]
  have h3 : cexp (((1 / 4 - (y - c) ^ 2 : ℝ) : ℂ)) *
        ((a * cexp (I * (γ : ℂ) * (y : ℂ))) * ((starRingEnd ℂ) a' * cexp (-(I * (γ' : ℂ) * (y : ℂ)))))
      = a * (starRingEnd ℂ) a' * (cexp (((1 / 4 - (y - c) ^ 2 : ℝ) : ℂ)) *
          cexp (I * (γ : ℂ) * (y : ℂ)) * cexp (-(I * (γ' : ℂ) * (y : ℂ)))) := by ring
  rw [h3, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- the block bound for a finite set of zeros -/
lemma finite_block (Z : Zeta23.ZeroConfig) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (a : Z.carrier → ℂ) (F : Finset Z.carrier) (n : ℝ) :
    ∫ y in n..(n + 1), ‖∑ ρ ∈ F, a ρ * cexp (I * (((ρ : ℂ).im : ℝ) : ℂ) * (y : ℂ))‖ ^ 2
      ≤ Cpi * Real.exp (1 / 2) * (A₀ * (Real.exp (1 / 2) * ∑' k : ℤ, wZ k))
          * ∑ ρ ∈ F, ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3) := by
  classical
  set c : ℝ := n + 1 / 2 with hc
  set D : ℝ := Cpi * Real.exp (1 / 2) with hD
  set B : ℝ := A₀ * (Real.exp (1 / 2) * ∑' k : ℤ, wZ k) with hB
  let S : ℝ → ℂ := fun y => ∑ ρ ∈ F, a ρ * cexp (I * (((ρ : ℂ).im : ℝ) : ℂ) * (y : ℂ))
  let h : ℝ → ℝ := fun y => Real.exp (1 / 4 - (y - c) ^ 2) * ‖S y‖ ^ 2
  let E : Z.carrier → Z.carrier → ℝ → ℂ := fun ρ ρ' y =>
    cexp ((-1 : ℂ) * (y : ℂ) ^ 2
      + (2 * (c : ℂ) + I * (((ρ : ℂ).im - (ρ' : ℂ).im : ℝ) : ℂ)) * (y : ℂ) + (1 / 4 - (c : ℂ) ^ 2))
  let e : Z.carrier → Z.carrier → ℝ := fun ρ ρ' => Real.exp (-|(ρ : ℂ).im - (ρ' : ℂ).im| / 2)
  have hpt : ∀ y : ℝ, ((h y : ℝ) : ℂ)
      = ∑ ρ ∈ F, ∑ ρ' ∈ F, a ρ * (starRingEnd ℂ) (a ρ') * E ρ ρ' y := by
    intro y
    show ((Real.exp (1 / 4 - (y - c) ^ 2) * ‖S y‖ ^ 2 : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj' (S y)]
    show _ * ((∑ ρ ∈ F, a ρ * cexp (I * (((ρ : ℂ).im : ℝ) : ℂ) * (y : ℂ))) *
      (starRingEnd ℂ) (∑ ρ ∈ F, a ρ * cexp (I * (((ρ : ℂ).im : ℝ) : ℂ) * (y : ℂ)))) = _
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ρ' _ => ?_)
    exact term_id c _ _ y (a ρ) (a ρ')
  have hEint : ∀ ρ ρ', Integrable (E ρ ρ') := fun ρ ρ' => by
    show Integrable (fun y : ℝ => cexp ((-1 : ℂ) * (y : ℂ) ^ 2
      + (2 * (c : ℂ) + I * (((ρ : ℂ).im - (ρ' : ℂ).im : ℝ) : ℂ)) * (y : ℂ) + (1 / 4 - (c : ℂ) ^ 2)))
    exact integrable_cexp_quadratic' (by simp) _ _
  have hfun : (fun y : ℝ => ((h y : ℝ) : ℂ))
      = fun y => ∑ ρ ∈ F, ∑ ρ' ∈ F, a ρ * (starRingEnd ℂ) (a ρ') * E ρ ρ' y := funext hpt
  have hintC : Integrable (fun y : ℝ => ((h y : ℝ) : ℂ)) := by
    rw [hfun]
    exact integrable_finsetSum _ (fun ρ _ => integrable_finsetSum _
      (fun ρ' _ => (hEint ρ ρ').const_mul _))
  have hnn : ∀ y, 0 ≤ h y := fun y => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hint : Integrable h := by
    refine hintC.norm.congr (Eventually.of_forall fun y => ?_)
    show ‖((h y : ℝ) : ℂ)‖ = h y
    rw [Complex.norm_real, Real.norm_of_nonneg (hnn y)]
  have hScont : Continuous S := by
    refine continuous_finsetSum _ (fun ρ _ => ?_)
    fun_prop
  have h1 : ∫ y in n..(n + 1), ‖S y‖ ^ 2 ≤ ∫ y, h y := by
    calc ∫ y in n..(n + 1), ‖S y‖ ^ 2 ≤ ∫ y in n..(n + 1), h y := by
          apply intervalIntegral.integral_mono_on (by linarith)
            ((hScont.norm.pow 2).intervalIntegrable _ _) hint.intervalIntegrable
          intro y hy
          have hy1 : (y - c) ^ 2 ≤ 1 / 4 := by
            have h1 : -(1 / 2) ≤ y - c := by linarith [hy.1, hc]
            have h2 : y - c ≤ 1 / 2 := by linarith [hy.2, hc]
            nlinarith
          have hg : 1 ≤ Real.exp (1 / 4 - (y - c) ^ 2) := Real.one_le_exp (by linarith)
          exact le_mul_of_one_le_left (sq_nonneg _) hg
      _ = ∫ y in Set.Ioc n (n + 1), h y := intervalIntegral.integral_of_le (by linarith)
      _ ≤ ∫ y, h y := setIntegral_le_integral hint (Eventually.of_forall hnn)
  have h2 : ((∫ y, h y : ℝ) : ℂ)
      = ∑ ρ ∈ F, ∑ ρ' ∈ F, a ρ * (starRingEnd ℂ) (a ρ') * ∫ y, E ρ ρ' y := by
    rw [← integral_complex_ofReal, hfun]
    rw [integral_finsetSum _ (fun ρ _ => integrable_finsetSum _
      (fun ρ' _ => (hEint ρ ρ').const_mul _))]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    rw [integral_finsetSum _ (fun ρ' _ => (hEint ρ ρ').const_mul _)]
    refine Finset.sum_congr rfl (fun ρ' _ => ?_)
    exact integral_const_mul _ _
  have hD0 : 0 ≤ D := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have h3 : ∫ y, h y ≤ ∑ ρ ∈ F, ∑ ρ' ∈ F, ‖a ρ‖ * ‖a ρ'‖ * (D * e ρ ρ') := by
    calc ∫ y, h y ≤ ‖((∫ y, h y : ℝ) : ℂ)‖ :=
          (le_abs_self _).trans_eq (by rw [Complex.norm_real, Real.norm_eq_abs])
      _ = ‖∑ ρ ∈ F, ∑ ρ' ∈ F, a ρ * (starRingEnd ℂ) (a ρ') * ∫ y, E ρ ρ' y‖ := by rw [h2]
      _ ≤ ∑ ρ ∈ F, ‖∑ ρ' ∈ F, a ρ * (starRingEnd ℂ) (a ρ') * ∫ y, E ρ ρ' y‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ F, ∑ ρ' ∈ F, ‖a ρ‖ * ‖a ρ'‖ * (D * e ρ ρ') := by
          refine Finset.sum_le_sum (fun ρ _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum (fun ρ' _ => ?_)))
          rw [norm_mul, norm_mul, RCLike.norm_conj]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact kernel_norm_le c ((ρ : ℂ).im - (ρ' : ℂ).im)
  have hesymm : ∀ ρ ρ', e ρ' ρ = e ρ ρ' := fun ρ ρ' => by
    show Real.exp (-|(ρ' : ℂ).im - (ρ : ℂ).im| / 2) = Real.exp (-|(ρ : ℂ).im - (ρ' : ℂ).im| / 2)
    rw [abs_sub_comm]
  have he0 : ∀ ρ ρ', 0 ≤ e ρ ρ' := fun ρ ρ' => (Real.exp_pos _).le
  have h4 : ∑ ρ ∈ F, ∑ ρ' ∈ F, ‖a ρ‖ * ‖a ρ'‖ * (D * e ρ ρ')
      ≤ D * ∑ ρ ∈ F, ∑ ρ' ∈ F, ‖a ρ‖ ^ 2 * e ρ ρ' := by
    have hterm : ∀ ρ ρ', ‖a ρ‖ * ‖a ρ'‖ * (D * e ρ ρ')
        ≤ D / 2 * (‖a ρ‖ ^ 2 * e ρ ρ') + D / 2 * (‖a ρ'‖ ^ 2 * e ρ' ρ) := by
      intro ρ ρ'
      rw [hesymm ρ ρ']
      have hDe : 0 ≤ D * e ρ ρ' := mul_nonneg hD0 (he0 ρ ρ')
      nlinarith [mul_nonneg hDe (sq_nonneg (‖a ρ‖ - ‖a ρ'‖))]
    have hcomm : ∑ ρ ∈ F, ∑ ρ' ∈ F, ‖a ρ'‖ ^ 2 * e ρ' ρ
        = ∑ ρ ∈ F, ∑ ρ' ∈ F, ‖a ρ‖ ^ 2 * e ρ ρ' := Finset.sum_comm
    calc ∑ ρ ∈ F, ∑ ρ' ∈ F, ‖a ρ‖ * ‖a ρ'‖ * (D * e ρ ρ')
        ≤ ∑ ρ ∈ F, ∑ ρ' ∈ F, (D / 2 * (‖a ρ‖ ^ 2 * e ρ ρ') + D / 2 * (‖a ρ'‖ ^ 2 * e ρ' ρ)) :=
          Finset.sum_le_sum (fun ρ _ => Finset.sum_le_sum (fun ρ' _ => hterm ρ ρ'))
      _ = D / 2 * ∑ ρ ∈ F, ∑ ρ' ∈ F, ‖a ρ‖ ^ 2 * e ρ ρ'
            + D / 2 * ∑ ρ ∈ F, ∑ ρ' ∈ F, ‖a ρ'‖ ^ 2 * e ρ' ρ := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = D * ∑ ρ ∈ F, ∑ ρ' ∈ F, ‖a ρ‖ ^ 2 * e ρ ρ' := by rw [hcomm]; ring
  have h5 : ∑ ρ ∈ F, ∑ ρ' ∈ F, ‖a ρ‖ ^ 2 * e ρ ρ'
      ≤ B * ∑ ρ ∈ F, ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun ρ _ => ?_)
    rw [← Finset.mul_sum]
    have hk : ∑ ρ' ∈ F, e ρ ρ' ≤ B * Real.log (|(ρ : ℂ).im| + 3) :=
      kernel_sum_le Z hA₀ hloc F (ρ : ℂ).im
    calc ‖a ρ‖ ^ 2 * ∑ ρ' ∈ F, e ρ ρ' ≤ ‖a ρ‖ ^ 2 * (B * Real.log (|(ρ : ℂ).im| + 3)) :=
          mul_le_mul_of_nonneg_left hk (sq_nonneg _)
      _ = B * (‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3)) := by ring
  calc ∫ y in n..(n + 1), ‖S y‖ ^ 2 ≤ ∫ y, h y := h1
    _ ≤ ∑ ρ ∈ F, ∑ ρ' ∈ F, ‖a ρ‖ * ‖a ρ'‖ * (D * e ρ ρ') := h3
    _ ≤ D * ∑ ρ ∈ F, ∑ ρ' ∈ F, ‖a ρ‖ ^ 2 * e ρ ρ' := h4
    _ ≤ D * (B * ∑ ρ ∈ F, ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3)) :=
        mul_le_mul_of_nonneg_left h5 hD0
    _ = D * B * ∑ ρ ∈ F, ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3) := by ring

end ChebyshevBias.BlockL2A

namespace ChebyshevBias

open BlockL2A in
/-- Proof of Iface.B_block_L2: block mean-square bound for zero sums. -/
theorem block_L2_A : Iface.B_block_L2 := by
  unfold Iface.B_block_L2
  intro Z hloc
  obtain ⟨A₀, hA₀, hloc⟩ := hloc
  set C₁ : ℝ := Cpi * Real.exp (1 / 2) * (A₀ * (Real.exp (1 / 2) * ∑' k : ℤ, wZ k)) with hC₁
  have hC₁0 : 0 ≤ C₁ :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (by linarith) (mul_nonneg (Real.exp_pos _).le (tsum_nonneg wZ_nonneg)))
  refine ⟨2 * C₁, ?_⟩
  intro a hsum hsum2 n
  set T : ℝ := ∑' ρ : Z.carrier, ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3) with hT
  let f : Z.carrier → ℝ → ℂ := fun ρ y => a ρ * cexp (I * (((ρ : ℂ).im : ℝ) : ℂ) * (y : ℂ))
  have hnorm : ∀ ρ y, ‖f ρ y‖ = ‖a ρ‖ := by
    intro ρ y
    show ‖a ρ * cexp (I * (((ρ : ℂ).im : ℝ) : ℂ) * (y : ℂ))‖ = ‖a ρ‖
    rw [norm_mul, Complex.norm_exp]
    simp
  have hfc : ∀ ρ, Continuous (f ρ) := fun ρ => by
    show Continuous (fun y : ℝ => a ρ * cexp (I * (((ρ : ℂ).im : ℝ) : ℂ) * (y : ℂ)))
    fun_prop
  have hSc : Continuous (fun y : ℝ => ∑' ρ, f ρ y) :=
    continuous_tsum hfc hsum (fun ρ y => (hnorm ρ y).le)
  have hT0 : ∀ ρ : Z.carrier, 0 ≤ ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3) := fun ρ =>
    mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith [abs_nonneg (ρ : ℂ).im]))
  show ∫ y in n..(n + 1), ‖∑' ρ, f ρ y‖ ^ 2 ≤ 2 * C₁ * T
  apply le_of_forall_pos_le_add
  intro ε hε
  set δ : ℝ := min 1 (ε / 2) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / 2 := min_le_right _ _
  obtain ⟨F, hF⟩ := ((tendsto_order.1
    (tendsto_tsum_compl_atTop_zero (fun ρ : Z.carrier => ‖a ρ‖))).2 δ hδ0).exists
  have hdiff : ∀ y, ‖∑' ρ, f ρ y‖ ≤ ‖∑ ρ ∈ F, f ρ y‖ + δ := by
    intro y
    have A : Summable fun ρ => ‖f ρ y‖ := by
      simp_rw [hnorm]
      exact hsum
    have hsplit := A.of_norm.sum_add_tsum_subtype_compl F
    rw [← hsplit]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_tsum_le_tsum_norm (A.subtype _)).trans ?_
    simp_rw [hnorm]
    exact hF.le
  have hFin : ∫ y in n..(n + 1), ‖∑ ρ ∈ F, f ρ y‖ ^ 2
      ≤ C₁ * ∑ ρ ∈ F, ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3) := finite_block Z hA₀ hloc a F n
  have hFsum : ∑ ρ ∈ F, ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3) ≤ T :=
    hsum2.sum_le_tsum F (fun ρ _ => hT0 ρ)
  have hFc : Continuous (fun y : ℝ => ∑ ρ ∈ F, f ρ y) :=
    continuous_finsetSum _ (fun ρ _ => hfc ρ)
  have hpt : ∀ y, ‖∑' ρ, f ρ y‖ ^ 2 ≤ 2 * ‖∑ ρ ∈ F, f ρ y‖ ^ 2 + 2 * δ ^ 2 := by
    intro y
    have h1 := hdiff y
    have h0 := norm_nonneg (∑' ρ, f ρ y)
    nlinarith [sq_nonneg (‖∑ ρ ∈ F, f ρ y‖ - δ), mul_self_le_mul_self h0 h1]
  have hFle : ∫ y in n..(n + 1), ‖∑ ρ ∈ F, f ρ y‖ ^ 2 ≤ C₁ * T :=
    hFin.trans (mul_le_mul_of_nonneg_left hFsum hC₁0)
  have hδsq : δ ^ 2 ≤ δ := by nlinarith
  calc ∫ y in n..(n + 1), ‖∑' ρ, f ρ y‖ ^ 2
      ≤ ∫ y in n..(n + 1), (2 * ‖∑ ρ ∈ F, f ρ y‖ ^ 2 + 2 * δ ^ 2) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((hSc.norm.pow 2).intervalIntegrable _ _)
          ((((hFc.norm.pow 2).const_mul 2).add continuous_const).intervalIntegrable _ _)
          (fun y _ => hpt y)
    _ = 2 * (∫ y in n..(n + 1), ‖∑ ρ ∈ F, f ρ y‖ ^ 2) + 2 * δ ^ 2 := by
        have hI1 : IntervalIntegrable (fun y : ℝ => 2 * ‖∑ ρ ∈ F, f ρ y‖ ^ 2) volume n (n + 1) :=
          ((hFc.norm.pow 2).const_mul 2).intervalIntegrable _ _
        have hI2 : IntervalIntegrable (fun _ : ℝ => 2 * δ ^ 2) volume n (n + 1) :=
          continuous_const.intervalIntegrable _ _
        rw [intervalIntegral.integral_add hI1 hI2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp
    _ ≤ 2 * C₁ * T + ε := by linarith

end ChebyshevBias
