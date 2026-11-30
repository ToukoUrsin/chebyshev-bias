/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of the proofs in this file are adapted from Zeta23
(https://github.com/anthropics/formal-math, directory zeta23/, commit db8472ee; files Zeta23/WeilEF/ZeroSummability.lean and Zeta23/ThmE/EFLitChi.lean),
Copyright (c) 2026 Anthropic, PBC, Apache License 2.0.
Adapted and modified 2026-11-29 by Touko Ursin.
-/
/-
EF/SmoothZeta.lean — the smoothed explicit formula with remainder for ζ:
Iface.B_smoothEF_zeta, from Zeta23's Weil explicit formula EF_lit_zetaZeroConfig at k = testK y δ.
-/
import ChebyshevBias.Iface

set_option linter.all false

open MeasureTheory Filter Topology Complex

noncomputable section

namespace ChebyshevBias.SmoothZeta

/-! ### cutoffs -/

lemma cutLow_nonneg (u : ℝ) : 0 ≤ cutLow u := Real.smoothTransition.nonneg _
lemma cutLow_le_one (u : ℝ) : cutLow u ≤ 1 := Real.smoothTransition.le_one _
lemma cutLow_zero {u : ℝ} (h : u ≤ 1 / 4) : cutLow u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma cutLow_one {u : ℝ} (h : 1 / 2 ≤ u) : cutLow u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma cutW_nonneg (v : ℝ) : 0 ≤ cutW v := Real.smoothTransition.nonneg _
lemma cutW_le_one (v : ℝ) : cutW v ≤ 1 := Real.smoothTransition.le_one _
lemma cutW_zero {v : ℝ} (h : 1 ≤ v) : cutW v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-! ### the two pole arguments -/

lemma gammaOf_one : Zeta23.gammaOf 1 = -I / 2 := by
  unfold Zeta23.gammaOf
  rw [div_eq_iff I_ne_zero]
  linear_combination (1 / 2 : ℂ) * I_sq

lemma gammaOf_zero : Zeta23.gammaOf 0 = I / 2 := by
  unfold Zeta23.gammaOf
  rw [div_eq_iff I_ne_zero]
  linear_combination (-1 / 2 : ℂ) * I_sq

/-- the s = 0 pole term: paperFT k (I/2) = ∫ cutLow(u)·W((u−y)/δ) du ∈ [0, y+1] -/
lemma norm_paperFT_half_le (y δ : ℝ) (hy : 1 ≤ y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖Zeta23.paperFT (testK y δ) (I / 2)‖ ≤ y + 1 := by
  unfold Zeta23.paperFT
  have hint : Integrable (Set.indicator (Set.Icc (0:ℝ) (y + 1)) (1 : ℝ → ℝ)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun u => ?_)).trans ?_
  · have h1 : I * (I / 2) * (u : ℂ) = ((-(u / 2) : ℝ) : ℂ) := by
      push_cast; linear_combination (u / 2 : ℂ) * I_sq
    have h2 : cutLow u * Real.exp (u / 2) * cutW ((u - y) / δ) * Real.exp (-(u / 2))
        = cutLow u * cutW ((u - y) / δ) := by
      have : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by rw [← Real.exp_add]; simp
      linear_combination (cutLow u * cutW ((u - y) / δ)) * this
    rw [h1, testK, ← ofReal_exp, ← ofReal_mul, norm_real, Real.norm_eq_abs, h2,
      abs_of_nonneg (mul_nonneg (cutLow_nonneg _) (cutW_nonneg _))]
    by_cases hu : u ∈ Set.Icc (0:ℝ) (y + 1)
    · rw [Set.indicator_of_mem hu]
      simp only [Pi.one_apply]
      exact mul_le_one₀ (cutLow_le_one _) (cutW_nonneg _) (cutW_le_one _)
    · rw [Set.indicator_of_notMem hu]
      rw [Set.mem_Icc, not_and_or] at hu
      rcases hu with hu | hu
      · rw [cutLow_zero (by linarith), zero_mul]
      · have : 1 ≤ (u - y) / δ := by rw [le_div_iff₀ hδ]; linarith
        rw [cutW_zero this, mul_zero]
  · rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith)]
    linarith

/-! ### arithmetic side -/

lemma primeSide_eq (y δ : ℝ) :
    ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (testK y δ (Real.log n) + testK y δ (-Real.log n))
      = smoothPsi (fun _ => 1) δ y := by
  simp only [smoothPsi]
  refine tsum_congr fun n => ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0:ℝ) < n := by linarith
    have hlog : 1 / 2 ≤ Real.log n := by
      have h1 := Real.log_two_gt_d9
      have h2 := Real.log_le_log (by norm_num) hn'
      norm_num at h1
      linarith
    have hsq : Real.exp (Real.log n / 2) = Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]; congr 1; ring
    have h1 : testK y δ (Real.log n) = ((Real.sqrt n * cutW ((Real.log n - y) / δ) : ℝ) : ℂ) := by
      rw [testK, cutLow_one hlog, one_mul, hsq]
    have h2 : testK y δ (-Real.log n) = 0 := by
      rw [testK, cutLow_zero (by linarith)]; simp
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [h1, h2, add_zero, mul_one, ← ofReal_mul, ← ofReal_mul]
    congr 1
    field_simp

/-! ### Γ-term: Zeta23's bracket is gammaTerm 0 1 -/

lemma gammaTerm_eq (k : ℝ → ℂ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, Zeta23.paperFT k r * (Zeta23.EF.gammaBracket r : ℂ)
      = gammaTerm 0 1 k := by
  unfold gammaTerm Zeta23.EF.gammaBracket
  simp only [Nat.cast_zero, zero_div, add_zero, Nat.cast_one, one_div, Real.log_inv,
    sub_eq_add_neg]

/-! ### the κ₀ zero sum is an absolutely convergent constant -/

lemma summable_kappa0 (h3 : Iface.B_omega_bounds) (Z : Zeta23.ZeroConfig) (hZ : LogLocalCount Z) :
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * (kappa0 (ρ : ℂ) / (ρ : ℂ))) := by
  obtain ⟨C, hC⟩ := h3
  obtain ⟨A₀, hA₀, hloc⟩ := hZ
  have hg := (Zeta23.WeilEF.zero_sum_inv_sq_gen Z hA₀ hloc).mul_left (3 * C)
  refine Summable.of_norm_bounded_eventually hg ?_
  have hfin : (Z.window (-1) 1).Finite := Z.finite_window _ _
  have hSfin : ((fun ρ : Z.carrier => (ρ : ℂ)) ⁻¹' (Z.window (-1) 1)).Finite :=
    hfin.preimage Subtype.val_injective.injOn
  filter_upwards [hSfin.compl_mem_cofinite] with ρ hρ
  simp only [Set.mem_compl_iff, Set.mem_preimage, Zeta23.ZeroConfig.window, Set.mem_inter_iff,
    Set.mem_setOf_eq, not_and, not_le] at hρ
  have hρmem : (ρ : ℂ) ∈ Z.carrier := ρ.2
  have hstrip := Z.strip ρ hρmem
  have hγ : 1 ≤ |(ρ : ℂ).im| := by
    by_cases h : -1 < (ρ : ℂ).im
    · exact (hρ hρmem h).le.trans (le_abs_self _)
    · have h' : (ρ : ℂ).im ≤ -1 := not_lt.mp h
      exact le_trans (by linarith) (neg_le_abs _)
  have hk := (hC 1 one_pos le_rfl ρ hstrip.1 hstrip.2).2.2.2.2
  have hnorm : |(ρ : ℂ).im| ≤ ‖(ρ : ℂ)‖ := Complex.abs_im_le_norm _
  have hpos : 0 < ‖(ρ : ℂ)‖ := by linarith
  have hre : ((1:ℂ) / 2).re = 1 / 2 := by norm_num
  have him : ((1:ℂ) / 2).im = 0 := by norm_num
  have hnsq : Complex.normSq (Zeta23.gammaOf ρ) ≤ 1 / 4 + (ρ : ℂ).im ^ 2 := by
    rw [Zeta23.gammaOf, Complex.normSq_div, Complex.normSq_I, div_one, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, hre, him]
    nlinarith [hstrip.1, hstrip.2]
  have hN0 : 0 ≤ Complex.normSq (Zeta23.gammaOf ρ) := Complex.normSq_nonneg _
  have hγ2 : 1 ≤ (ρ : ℂ).im ^ 2 := by
    have := sq_abs (ρ : ℂ).im
    nlinarith [abs_nonneg (ρ : ℂ).im]
  have hden : (1 + Complex.normSq (Zeta23.gammaOf ρ)) / 3 ≤ (1 + ‖(ρ : ℂ)‖) * ‖(ρ : ℂ)‖ := by
    have h2 : (ρ : ℂ).im ^ 2 ≤ ‖(ρ : ℂ)‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    nlinarith
  have key : ‖kappa0 (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ ≤ 3 * C / (1 + Complex.normSq (Zeta23.gammaOf ρ)) := by
    rw [div_le_div_iff₀ hpos (by linarith)]
    have h5 : ‖kappa0 (ρ : ℂ)‖ * (1 + ‖(ρ : ℂ)‖) * ‖(ρ : ℂ)‖ ≤ C * ‖(ρ : ℂ)‖ :=
      mul_le_mul_of_nonneg_right hk hpos.le
    have h6 := mul_le_mul_of_nonneg_left hden (norm_nonneg (kappa0 (ρ : ℂ)))
    nlinarith [norm_nonneg (kappa0 (ρ : ℂ))]
  have hm : ‖((Z.mult ρ : ℕ) : ℂ)‖ = (Z.mult ρ : ℝ) := by simp
  rw [norm_mul, norm_div, hm]
  calc (Z.mult ρ : ℝ) * (‖kappa0 (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
      ≤ (Z.mult ρ : ℝ) * (3 * C / (1 + Complex.normSq (Zeta23.gammaOf ρ))) :=
        mul_le_mul_of_nonneg_left key (Nat.cast_nonneg _)
    _ = 3 * C * ((Z.mult ρ : ℝ) / (1 + Complex.normSq (Zeta23.gammaOf ρ))) := by ring

end ChebyshevBias.SmoothZeta

namespace ChebyshevBias

open SmoothZeta in
/-- **Smoothed explicit formula for ζ with remainder** (Iface.B_smoothEF_zeta). -/
theorem smoothEF_zeta (h1 : Iface.B_testK_smooth) (h2 : Iface.B_paperFT_testK)
    (h3 : Iface.B_omega_bounds) (h4 : Iface.B_gammaTerm_bound) : Iface.B_smoothEF_zeta := by
  unfold Iface.B_smoothEF_zeta SmoothEF
  obtain ⟨Cγ, hCγ⟩ := h4 0 1 zero_le_one le_rfl
  have hloc : LogLocalCount Zeta23.zetaZeroConfig := Zeta23.RvM.zetaZeroConfig_local_count
  have hK := summable_kappa0 h3 _ hloc
  set K₀ : ℂ := ∑' ρ : Zeta23.zetaZeroConfig.carrier,
    (Zeta23.zetaZeroConfig.mult ρ : ℂ) * (kappa0 (ρ : ℂ) / (ρ : ℂ)) with hK₀
  refine ⟨2 + ‖kappa0 1‖ + |Cγ| + ‖K₀‖, fun y δ hy hδ hδ1 => ?_⟩
  obtain ⟨hk2, hkc⟩ := h1 y δ hδ
  obtain ⟨hsum, heq⟩ := Zeta23.WeilEF.EF_lit_zetaZeroConfig (testK y δ) hk2 hkc
  have hne : ∀ ρ : Zeta23.zetaZeroConfig.carrier, (ρ : ℂ) ≠ 0 := by
    intro ρ h0
    have hz : Zeta23.IsNontrivialZero (ρ : ℂ) := ρ.2
    have hre : 0 < (ρ : ℂ).re := hz.2.1
    rw [h0] at hre
    simp at hre
  have hterm : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zetaZeroConfig.mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ))
        = (Zeta23.zetaZeroConfig.mult ρ : ℂ) * Zeta23.paperFT (testK y δ) (Zeta23.gammaOf ρ)
          + (Zeta23.zetaZeroConfig.mult ρ : ℂ) * (kappa0 (ρ : ℂ) / (ρ : ℂ)) := by
    intro ρ
    rw [h2 y δ hy hδ ρ (hne ρ)]; ring
  have hS : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zetaZeroConfig.mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ))) :=
    (hsum.add hK).congr fun ρ => (hterm ρ).symm
  refine ⟨hS, ?_⟩
  have hm1 : Zeta23.paperFT (testK y δ) (-I / 2) = Complex.exp y * omega δ 1 - kappa0 1 := by
    have h := h2 y δ hy hδ 1 one_ne_zero
    rw [gammaOf_one] at h
    rw [h, one_mul, div_one]
  have hlit : Zeta23.EF.literatureRHS (testK y δ)
      = Zeta23.paperFT (testK y δ) (I / 2) + (Complex.exp y * omega δ 1 - kappa0 1)
        - smoothPsi (fun _ => 1) δ y + gammaTerm 0 1 (testK y δ) := by
    unfold Zeta23.EF.literatureRHS
    rw [primeSide_eq, gammaTerm_eq, hm1]
  have hmain : smoothPsi (fun _ => 1) δ y - (1 * (Real.exp y : ℂ) * omega δ 1
        - ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zetaZeroConfig.mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ)))
      = Zeta23.paperFT (testK y δ) (I / 2) - kappa0 1 + gammaTerm 0 1 (testK y δ) + K₀ := by
    rw [tsum_congr hterm, hsum.tsum_add hK, heq, hlit, ofReal_exp]; ring
  rw [hmain]
  have hb1 := norm_paperFT_half_le y δ hy hδ hδ1
  have hb2 := hCγ y δ hy hδ hδ1
  have hy0 : 0 < y := by linarith
  have hE : 0 ≤ Real.exp (y / 2) / y := by positivity
  have hb2' : ‖gammaTerm 0 1 (testK y δ)‖ ≤ |Cγ| * (Real.exp (y / 2) / y + 1) :=
    hb2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have ha := norm_nonneg (kappa0 1)
  have hd := norm_nonneg K₀
  have hc := abs_nonneg Cγ
  have htri : ‖Zeta23.paperFT (testK y δ) (I / 2) - kappa0 1 + gammaTerm 0 1 (testK y δ) + K₀‖
      ≤ ‖Zeta23.paperFT (testK y δ) (I / 2)‖ + ‖kappa0 1‖ + ‖gammaTerm 0 1 (testK y δ)‖ + ‖K₀‖ := by
    refine (norm_add_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact norm_sub_le _ _
  refine htri.trans ?_
  nlinarith [mul_nonneg ha (by linarith : (0:ℝ) ≤ Real.exp (y / 2) / y + y - 1),
    mul_nonneg hc (by linarith : (0:ℝ) ≤ y - 1),
    mul_nonneg hd (by linarith : (0:ℝ) ≤ Real.exp (y / 2) / y + y - 1)]

end ChebyshevBias
