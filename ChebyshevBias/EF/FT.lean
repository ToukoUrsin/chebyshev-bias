/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
EF/FT.lean — Fourier side of the smoothed explicit formula at the test function testK y δ:
  * Iface.B_paperFT_testK (one integration by parts), special values s = 1, s = 0, s = 1/2 + ir;
  * the arithmetic side of Zeta23's explicit formulas at testK y δ is smoothPsi;
  * Iface.B_smoothPsi_sandwich.
-/
import ChebyshevBias.Iface

set_option linter.all false

noncomputable section

open MeasureTheory

namespace ChebyshevBias.FT

/-! ## The cutoffs -/

theorem cutW_nonneg (v : ℝ) : 0 ≤ cutW v := Real.smoothTransition.nonneg _
theorem cutW_le_one (v : ℝ) : cutW v ≤ 1 := Real.smoothTransition.le_one _
theorem cutW_of_nonpos {v : ℝ} (hv : v ≤ 0) : cutW v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem cutW_of_one_le {v : ℝ} (hv : 1 ≤ v) : cutW v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem cutLow_nonneg (u : ℝ) : 0 ≤ cutLow u := Real.smoothTransition.nonneg _
theorem cutLow_le_one (u : ℝ) : cutLow u ≤ 1 := Real.smoothTransition.le_one _
theorem cutLow_of_le {u : ℝ} (hu : u ≤ 1 / 4) : cutLow u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem cutLow_of_ge {u : ℝ} (hu : 1 / 2 ≤ u) : cutLow u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_smoothTransition_two : ContDiff ℝ 2 Real.smoothTransition := by
  first
    | exact Real.smoothTransition.contDiff (n := 2)
    | exact_mod_cast Real.smoothTransition.contDiff (n := 2)
    | exact (Real.smoothTransition.contDiff (n := ⊤)).of_le
        (by exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤))
    | fun_prop

theorem contDiff_cutW : ContDiff ℝ 2 cutW := by
  show ContDiff ℝ 2 (fun v : ℝ => Real.smoothTransition (1 - v))
  exact contDiff_smoothTransition_two.comp (contDiff_const.sub contDiff_id)

theorem contDiff_cutLow : ContDiff ℝ 2 cutLow := by
  show ContDiff ℝ 2 (fun u : ℝ => Real.smoothTransition (4 * u - 1))
  exact contDiff_smoothTransition_two.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem differentiable_cutW : Differentiable ℝ cutW := contDiff_cutW.differentiable two_ne_zero
theorem differentiable_cutLow : Differentiable ℝ cutLow :=
  contDiff_cutLow.differentiable two_ne_zero
theorem continuous_cutW : Continuous cutW := contDiff_cutW.continuous
theorem continuous_cutLow : Continuous cutLow := contDiff_cutLow.continuous
theorem continuous_deriv_cutW : Continuous (deriv cutW) :=
  contDiff_cutW.continuous_deriv one_le_two
theorem continuous_deriv_cutLow : Continuous (deriv cutLow) :=
  contDiff_cutLow.continuous_deriv one_le_two

theorem deriv_cutW_of_nonpos {v : ℝ} (hv : v ≤ 0) : deriv cutW v = 0 :=
  IsLocalMax.deriv_eq_zero (show IsLocalMax cutW v from
    Filter.Eventually.of_forall fun w => by rw [cutW_of_nonpos hv]; exact cutW_le_one w)
theorem deriv_cutW_of_one_le {v : ℝ} (hv : 1 ≤ v) : deriv cutW v = 0 :=
  IsLocalMin.deriv_eq_zero (show IsLocalMin cutW v from
    Filter.Eventually.of_forall fun w => by rw [cutW_of_one_le hv]; exact cutW_nonneg w)
theorem deriv_cutLow_of_le {u : ℝ} (hu : u ≤ 1 / 4) : deriv cutLow u = 0 :=
  IsLocalMin.deriv_eq_zero (show IsLocalMin cutLow u from
    Filter.Eventually.of_forall fun w => by rw [cutLow_of_le hu]; exact cutLow_nonneg w)
theorem deriv_cutLow_of_ge {u : ℝ} (hu : 1 / 2 ≤ u) : deriv cutLow u = 0 :=
  IsLocalMax.deriv_eq_zero (show IsLocalMax cutLow u from
    Filter.Eventually.of_forall fun w => by rw [cutLow_of_ge hu]; exact cutLow_le_one w)

/-- the product cutLow(u)·W((u−y)/δ) vanishes outside [1/4, y+δ] -/
theorem cut_zero_outside {y δ : ℝ} (hδ : 0 < δ) (u : ℝ) (hu : u ∉ Set.Icc (1 / 4 : ℝ) (y + δ)) :
    cutLow u * cutW ((u - y) / δ) = 0 := by
  by_cases h1 : u ≤ 1 / 4
  · rw [cutLow_of_le h1, zero_mul]
  · have h2 : y + δ < u := by
      by_contra h2
      exact hu ⟨le_of_lt (lt_of_not_ge h1), le_of_not_gt h2⟩
    rw [cutW_of_one_le ((one_le_div hδ).2 (by linarith)), mul_zero]

theorem testK_of_le (y δ : ℝ) {u : ℝ} (hu : u ≤ 1 / 4) : testK y δ u = 0 := by
  unfold testK; rw [cutLow_of_le hu]; simp

theorem testK_of_ge {y δ : ℝ} (hδ : 0 < δ) {u : ℝ} (hu : y + δ ≤ u) : testK y δ u = 0 := by
  unfold testK; rw [cutW_of_one_le ((one_le_div hδ).2 (by linarith))]; simp

/-! ## omega as an integral over ℝ -/

theorem omega_eq_integral (δ : ℝ) (s : ℂ) :
    omega δ s = ∫ v : ℝ, Complex.exp (s * δ * v) * ((-(deriv cutW v) : ℝ) : ℂ) := by
  unfold omega
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv
  have h0 : deriv cutW v = 0 := by
    by_cases h : v ≤ 0
    · exact deriv_cutW_of_nonpos h
    · refine deriv_cutW_of_one_le ?_
      by_contra h1
      exact hv ⟨lt_of_not_ge h, le_of_lt (lt_of_not_ge h1)⟩
  simp [h0]

/-! ## The Fourier transform of testK -/

/-- paperFT (testK y δ) at gammaOf s is the two-sided Laplace transform of cutLow·W((·−y)/δ). -/
theorem paperFT_testK_gammaOf (y δ : ℝ) (s : ℂ) :
    Zeta23.paperFT (testK y δ) (Zeta23.gammaOf s)
      = ∫ u : ℝ, ((cutLow u * cutW ((u - y) / δ) : ℝ) : ℂ) * Complex.exp (s * u) := by
  unfold Zeta23.paperFT Zeta23.gammaOf testK
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hI : Complex.I * ((s - 1 / 2) / Complex.I) = s - 1 / 2 := by
    field_simp
  have h2 : Complex.exp ((u : ℂ) / 2) * Complex.exp ((s - 1 / 2) * u) = Complex.exp (s * u) := by
    rw [← Complex.exp_add]; congr 1; ring
  show ((cutLow u * Real.exp (u / 2) * cutW ((u - y) / δ) : ℝ) : ℂ)
      * Complex.exp (Complex.I * ((s - 1 / 2) / Complex.I) * (u : ℂ))
    = ((cutLow u * cutW ((u - y) / δ) : ℝ) : ℂ) * Complex.exp (s * u)
  rw [hI]
  push_cast
  linear_combination ((cutLow u : ℂ) * (cutW ((u - y) / δ) : ℂ)) * h2

/-- the integration by parts -/
theorem integral_cut_exp (y δ : ℝ) (hy : 1 ≤ y) (hδ : 0 < δ) (s : ℂ) :
    s * ∫ u : ℝ, ((cutLow u * cutW ((u - y) / δ) : ℝ) : ℂ) * Complex.exp (s * u)
      = Complex.exp (s * y) * omega δ s - kappa0 s := by
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  set F : ℝ → ℂ := fun u => ((cutLow u * cutW ((u - y) / δ) : ℝ) : ℂ) * Complex.exp (s * u)
    with hF
  set A : ℝ → ℂ := fun u => Complex.exp (s * u) * ((deriv cutLow u : ℝ) : ℂ) with hA
  set h : ℝ → ℂ := fun v => Complex.exp (s * δ * v) * ((-(deriv cutW v) : ℝ) : ℂ) with hh
  set B : ℝ → ℂ := fun u => (1 / (δ : ℂ)) * (Complex.exp (s * y) * h ((u - y) / δ)) with hB
  -- derivative of the real profile
  have hG : ∀ u, HasDerivAt (fun u : ℝ => cutLow u * cutW ((u - y) / δ))
      (deriv cutLow u + deriv cutW ((u - y) / δ) / δ) u := by
    intro u
    have h1 : HasDerivAt cutLow (deriv cutLow u) u := (differentiable_cutLow u).hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ => (u - y) / δ) (1 / δ) u := by
      simpa using ((hasDerivAt_id u).sub_const y).div_const δ
    have h3 : HasDerivAt (fun u : ℝ => cutW ((u - y) / δ))
        (deriv cutW ((u - y) / δ) * (1 / δ)) u :=
      HasDerivAt.comp (h₂ := cutW) (h := fun u : ℝ => (u - y) / δ) u
        (differentiable_cutW ((u - y) / δ)).hasDerivAt h2
    have h4 := h1.mul h3
    convert h4 using 1
    by_cases hu : u ≤ y
    · have hv : (u - y) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      rw [cutW_of_nonpos hv, deriv_cutW_of_nonpos hv]; ring
    · have hu' : 1 / 2 ≤ u := by linarith
      rw [cutLow_of_ge hu', deriv_cutLow_of_ge hu']; ring
  have hderiv : ∀ u, HasDerivAt F (A u - B u + s * F u) u := by
    intro u
    have hc : HasDerivAt (fun u : ℝ => ((cutLow u * cutW ((u - y) / δ) : ℝ) : ℂ))
        ((deriv cutLow u + deriv cutW ((u - y) / δ) / δ : ℝ) : ℂ) u := (hG u).ofReal_comp
    have he : HasDerivAt (fun u : ℝ => Complex.exp (s * u)) (Complex.exp (s * u) * s) u := by
      have h1 := ((hasDerivAt_id (u : ℂ)).const_mul s).cexp
      simpa using h1.comp_ofReal
    have hexp : Complex.exp (s * y) * Complex.exp (s * δ * (((u - y) / δ : ℝ) : ℂ))
        = Complex.exp (s * u) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
    convert hc.mul he using 1
    show Complex.exp (s * u) * ((deriv cutLow u : ℝ) : ℂ)
        - (1 / (δ : ℂ)) * (Complex.exp (s * y)
            * (Complex.exp (s * δ * (((u - y) / δ : ℝ) : ℂ))
              * ((-(deriv cutW ((u - y) / δ)) : ℝ) : ℂ)))
        + s * (((cutLow u * cutW ((u - y) / δ) : ℝ) : ℂ) * Complex.exp (s * u))
      = ((deriv cutLow u + deriv cutW ((u - y) / δ) / δ : ℝ) : ℂ) * Complex.exp (s * u)
        + ((cutLow u * cutW ((u - y) / δ) : ℝ) : ℂ) * (Complex.exp (s * u) * s)
    rw [← mul_assoc (Complex.exp (s * y)), hexp]
    push_cast
    ring
  -- integrability
  have hlin : Continuous (fun u : ℝ => (u - y) / δ) := by fun_prop
  have hWc : Continuous (fun u : ℝ => cutW ((u - y) / δ)) := continuous_cutW.comp hlin
  have hGc : Continuous (fun u : ℝ => cutLow u * cutW ((u - y) / δ)) := continuous_cutLow.mul hWc
  have hFc : Continuous F :=
    (Complex.continuous_ofReal.comp hGc).mul (by fun_prop)
  have hFs : HasCompactSupport F := by
    refine HasCompactSupport.intro (K := Set.Icc (1 / 4 : ℝ) (y + δ)) isCompact_Icc fun u hu => ?_
    show ((cutLow u * cutW ((u - y) / δ) : ℝ) : ℂ) * Complex.exp (s * u) = 0
    rw [cut_zero_outside hδ u hu]; simp
  have hFint : Integrable F := hFc.integrable_of_hasCompactSupport hFs
  have hAc : Continuous A :=
    (by fun_prop : Continuous fun u : ℝ => Complex.exp (s * u)).mul
      (Complex.continuous_ofReal.comp continuous_deriv_cutLow)
  have hAs : HasCompactSupport A := by
    refine HasCompactSupport.intro (K := Set.Icc (1 / 4 : ℝ) (1 / 2)) isCompact_Icc fun u hu => ?_
    have h0 : deriv cutLow u = 0 := by
      by_cases h1 : u ≤ 1 / 4
      · exact deriv_cutLow_of_le h1
      · refine deriv_cutLow_of_ge ?_
        by_contra h2
        exact hu ⟨le_of_lt (lt_of_not_ge h1), le_of_lt (lt_of_not_ge h2)⟩
    show Complex.exp (s * u) * ((deriv cutLow u : ℝ) : ℂ) = 0
    rw [h0]; simp
  have hAint : Integrable A := hAc.integrable_of_hasCompactSupport hAs
  have hhc : Continuous h :=
    (by fun_prop : Continuous fun v : ℝ => Complex.exp (s * δ * v)).mul
      (Complex.continuous_ofReal.comp continuous_deriv_cutW.neg)
  have hhs : HasCompactSupport h := by
    refine HasCompactSupport.intro (K := Set.Icc (0 : ℝ) 1) isCompact_Icc fun v hv => ?_
    have h0 : deriv cutW v = 0 := by
      by_cases h1 : v ≤ 0
      · exact deriv_cutW_of_nonpos h1
      · refine deriv_cutW_of_one_le ?_
        by_contra h2
        exact hv ⟨le_of_lt (lt_of_not_ge h1), le_of_lt (lt_of_not_ge h2)⟩
    show Complex.exp (s * δ * v) * ((-(deriv cutW v) : ℝ) : ℂ) = 0
    rw [h0]; simp
  have hhint : Integrable h := hhc.integrable_of_hasCompactSupport hhs
  have hh2 : Integrable (fun u : ℝ => h ((u - y) / δ)) :=
    (hhint.comp_div hδ.ne').comp_sub_right y
  have hBint : Integrable B := (hh2.const_mul _).const_mul _
  have i1 : Integrable (fun u => A u - B u) := hAint.sub hBint
  have i2 : Integrable (fun u => s * F u) := hFint.const_mul s
  have h0 : ∫ u, (A u - B u + s * F u) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv (i1.add i2) hFint
  have e1 : ∫ u, (A u - B u + s * F u) = ((∫ u, A u) - ∫ u, B u) + s * ∫ u, F u := by
    rw [integral_add i1 i2, integral_sub hAint hBint]
    congr 1
    exact integral_const_mul s F
  have hsub : ∫ u : ℝ, h ((u - y) / δ) = |δ| • ∫ v : ℝ, h v := by
    rw [← MeasureTheory.Measure.integral_comp_div h δ]
    exact integral_sub_right_eq_self (fun x => h (x / δ)) y
  have hom : omega δ s = ∫ v, h v := omega_eq_integral δ s
  have hBv : ∫ u, B u = Complex.exp (s * y) * omega δ s := by
    have e2 : ∫ u, B u = (1 / (δ : ℂ)) * (Complex.exp (s * y) * ∫ u, h ((u - y) / δ)) :=
      (integral_const_mul (1 / (δ : ℂ)) (fun u => Complex.exp (s * y) * h ((u - y) / δ))).trans
        (congrArg (fun z => (1 / (δ : ℂ)) * z)
          (integral_const_mul (Complex.exp (s * y)) (fun u => h ((u - y) / δ))))
    rw [e2, hsub, hom, abs_of_pos hδ, Complex.real_smul]
    field_simp
  have hk : ∫ u, A u = kappa0 s := rfl
  rw [e1, hBv, hk] at h0
  linear_combination h0

end ChebyshevBias.FT

namespace ChebyshevBias

open FT

/-- **Iface.B_paperFT_testK**: paperFT (testK y δ) (gammaOf s) = (e^{sy}·ω_δ(s) − κ₀(s))/s. -/
theorem paperFT_testK : Iface.B_paperFT_testK := by
  unfold Iface.B_paperFT_testK
  intro y δ hy hδ s hs
  rw [paperFT_testK_gammaOf, eq_div_iff hs, mul_comm]
  exact integral_cut_exp y δ hy hδ s

end ChebyshevBias

namespace ChebyshevBias.FT

/-! ## Special values -/

theorem gammaOf_one : Zeta23.gammaOf 1 = -Complex.I / 2 := by
  unfold Zeta23.gammaOf
  rw [div_eq_iff Complex.I_ne_zero]
  linear_combination (1 / 2 : ℂ) * Complex.I_mul_I

theorem gammaOf_zero : Zeta23.gammaOf 0 = Complex.I / 2 := by
  unfold Zeta23.gammaOf
  rw [div_eq_iff Complex.I_ne_zero]
  linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I

theorem gammaOf_half_add (r : ℂ) : Zeta23.gammaOf (1 / 2 + Complex.I * r) = r := by
  unfold Zeta23.gammaOf
  rw [div_eq_iff Complex.I_ne_zero]
  ring

/-- value at s = 1 (the term paperFT k (-I/2) of Zeta23.EF.literatureRHS) -/
theorem paperFT_testK_one (y δ : ℝ) (hy : 1 ≤ y) (hδ : 0 < δ) :
    Zeta23.paperFT (testK y δ) (-Complex.I / 2) = (Real.exp y : ℂ) * omega δ 1 - kappa0 1 := by
  have h := ChebyshevBias.paperFT_testK
  unfold Iface.B_paperFT_testK at h
  have h1 := h y δ hy hδ 1 one_ne_zero
  rw [gammaOf_one] at h1
  rw [h1]; simp

/-- value on the real line (s = 1/2 + ir) -/
theorem paperFT_testK_real (y δ : ℝ) (hy : 1 ≤ y) (hδ : 0 < δ) (r : ℝ) :
    Zeta23.paperFT (testK y δ) (r : ℂ)
      = (Complex.exp ((1 / 2 + Complex.I * r) * y) * omega δ (1 / 2 + Complex.I * r)
          - kappa0 (1 / 2 + Complex.I * r)) / (1 / 2 + Complex.I * r) := by
  have h := ChebyshevBias.paperFT_testK
  unfold Iface.B_paperFT_testK at h
  have hne : (1 / 2 + Complex.I * r : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
  have h1 := h y δ hy hδ (1 / 2 + Complex.I * r) hne
  rw [gammaOf_half_add] at h1
  exact h1

/-- value at s = 0 (the term paperFT k (I/2) of Zeta23.EF.literatureRHS) -/
theorem paperFT_testK_zero (y δ : ℝ) :
    Zeta23.paperFT (testK y δ) (Complex.I / 2)
      = ((∫ u : ℝ, cutLow u * cutW ((u - y) / δ) : ℝ) : ℂ) := by
  have h := paperFT_testK_gammaOf y δ 0
  rw [gammaOf_zero] at h
  rw [h, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp

theorem norm_paperFT_testK_zero_le (y δ : ℝ) (hy : 1 ≤ y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖Zeta23.paperFT (testK y δ) (Complex.I / 2)‖ ≤ y + 1 := by
  rw [paperFT_testK_zero, Complex.norm_real]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (cut_zero_outside (y := y) hδ)]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (1 / 4 : ℝ) (y + δ))
    (C := 1) (f := fun u => cutLow u * cutW ((u - y) / δ)) measure_Icc_lt_top
    (fun u _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutLow_nonneg u),
        abs_of_nonneg (cutW_nonneg _)]
      exact mul_le_one₀ (cutLow_le_one u) (cutW_nonneg _) (cutW_le_one _))
  rw [Real.volume_real_Icc_of_le (by linarith)] at hb
  linarith

/-! ## Arithmetic side -/

/-- one term of the prime sum of the explicit formula at k = testK y δ -/
theorem arith_term (y δ : ℝ) (n : ℕ) (c : ℂ) :
    ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (c * testK y δ (Real.log n) + (starRingEnd ℂ) c * testK y δ (-Real.log n))
      = (ArithmeticFunction.vonMangoldt n : ℂ) * c * ((cutW ((Real.log n - y) / δ) : ℝ) : ℂ) := by
  have hneg : testK y δ (-Real.log n) = 0 :=
    testK_of_le y δ (by have := Real.log_natCast_nonneg n; linarith)
  rw [hneg, mul_zero, add_zero]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h0 : ArithmeticFunction.vonMangoldt n = 0 := by
      interval_cases n <;> simp
    simp [h0]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog : 1 / 2 ≤ Real.log n := by
      have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      have := Real.log_two_gt_d9
      linarith
    have hsq : Real.exp (Real.log n / 2) = Real.sqrt n := by rw [Real.exp_half, Real.exp_log hn0]
    have hsq0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
    unfold testK
    rw [cutLow_of_ge hlog, hsq, one_mul]
    have key : ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
          * ((Real.sqrt n * cutW ((Real.log n - y) / δ) : ℝ) : ℂ)
        = ((ArithmeticFunction.vonMangoldt n * cutW ((Real.log n - y) / δ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; field_simp
    push_cast at key ⊢
    linear_combination c * key

/-- arithmetic side of Zeta23.ThmE.literatureRHSchi κ q c (testK y δ) -/
theorem arith_side_chi (c : ℕ → ℂ) (y δ : ℝ) :
    ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (c n * testK y δ (Real.log n) + (starRingEnd ℂ) (c n) * testK y δ (-Real.log n))
      = smoothPsi c δ y := by
  unfold smoothPsi
  exact tsum_congr fun n => arith_term y δ n (c n)

/-- arithmetic side of Zeta23.EF.literatureRHS (testK y δ) -/
theorem arith_side_zeta (y δ : ℝ) :
    ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (testK y δ (Real.log n) + testK y δ (-Real.log n))
      = smoothPsi (fun _ => 1) δ y := by
  rw [← arith_side_chi]
  refine tsum_congr fun n => ?_
  simp only [one_mul, map_one]

/-- the gamma weight of gammaTerm 0 1 is Zeta23's gammaBracket -/
theorem gammaWeight_zero_one (r : ℝ) :
    (Complex.digamma (1 / 4 + ((0 : ℕ) : ℂ) / 2 + Complex.I * r / 2)).re
        + Real.log (((1 : ℕ) : ℝ) / Real.pi) = Zeta23.EF.gammaBracket r := by
  unfold Zeta23.EF.gammaBracket
  rw [Nat.cast_zero, zero_div, add_zero, Nat.cast_one,
    Real.log_div one_ne_zero Real.pi_ne_zero, Real.log_one]
  ring

theorem gammaTerm_zero_one (k : ℝ → ℂ) :
    gammaTerm 0 1 k
      = (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, Zeta23.paperFT k r * (Zeta23.EF.gammaBracket r : ℂ) := by
  unfold gammaTerm
  simp only [gammaWeight_zero_one]

/-- **ζ**: the right side of Zeta23.WeilEF.EF_lit_zetaZeroConfig at k = testK y δ. -/
theorem literatureRHS_testK (y δ : ℝ) (hy : 1 ≤ y) (hδ : 0 < δ) :
    Zeta23.EF.literatureRHS (testK y δ)
      = Zeta23.paperFT (testK y δ) (Complex.I / 2)
        + ((Real.exp y : ℂ) * omega δ 1 - kappa0 1)
        - smoothPsi (fun _ => 1) δ y + gammaTerm 0 1 (testK y δ) := by
  unfold Zeta23.EF.literatureRHS
  rw [arith_side_zeta, paperFT_testK_one y δ hy hδ, gammaTerm_zero_one]

/-- **χ**: the right side of Zeta23.ThmE.EF_lit_chi_L at k = testK y δ. -/
theorem literatureRHSchi_testK (κ q : ℕ) (c : ℕ → ℂ) (y δ : ℝ) :
    Zeta23.ThmE.literatureRHSchi κ q c (testK y δ)
      = -smoothPsi c δ y + gammaTerm κ q (testK y δ) := by
  unfold Zeta23.ThmE.literatureRHSchi gammaTerm
  rw [arith_side_chi]

/-! ## Sandwich -/

/-- for real coefficients the smoothed sum is a finite real sum -/
theorem smoothPsi_real_eq (c : ℕ → ℝ) (y δ : ℝ) (hδ : 0 < δ) :
    smoothPsi (fun n => (c n : ℂ)) δ y
      = ((∑ n ∈ Finset.Ioc 0 ⌊Real.exp (y + δ)⌋₊,
          ArithmeticFunction.vonMangoldt n * c n * cutW ((Real.log n - y) / δ) : ℝ) : ℂ) := by
  unfold smoothPsi
  have hzero : ∀ n ∉ Finset.Ioc 0 ⌊Real.exp (y + δ)⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) * (c n : ℂ)
        * ((cutW ((Real.log n - y) / δ) : ℝ) : ℂ) = 0 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have hlt : ⌊Real.exp (y + δ)⌋₊ < n := by
        by_contra h
        exact hn (Finset.mem_Ioc.2 ⟨hpos, not_lt.1 h⟩)
      have h1 : Real.exp (y + δ) < n := Nat.lt_of_floor_lt hlt
      have h2 : y + δ < Real.log n := (Real.lt_log_iff_exp_lt (by exact_mod_cast hpos)).2 h1
      rw [cutW_of_one_le ((one_le_div hδ).2 (by linarith))]; simp
  rw [tsum_eq_sum hzero]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]

end ChebyshevBias.FT

namespace ChebyshevBias

open FT

/-- **Iface.B_smoothPsi_sandwich** -/
theorem smoothPsi_sandwich : Iface.B_smoothPsi_sandwich := by
  unfold Iface.B_smoothPsi_sandwich
  intro c hc y δ hδ
  rw [smoothPsi_real_eq c y δ hδ, Complex.ofReal_re]
  constructor
  · have hsub : Finset.Ioc 0 ⌊Real.exp y⌋₊ ⊆ Finset.Ioc 0 ⌊Real.exp (y + δ)⌋₊ :=
      Finset.Ioc_subset_Ioc_right (Nat.floor_mono (Real.exp_le_exp.2 (by linarith)))
    calc ∑ n ∈ Finset.Ioc 0 ⌊Real.exp y⌋₊, ArithmeticFunction.vonMangoldt n * c n
        = ∑ n ∈ Finset.Ioc 0 ⌊Real.exp y⌋₊,
            ArithmeticFunction.vonMangoldt n * c n * cutW ((Real.log n - y) / δ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn' := Finset.mem_Ioc.1 hn
          have h1 : (n : ℝ) ≤ Real.exp y := (Nat.le_floor_iff (Real.exp_pos y).le).1 hn'.2
          have h2 : Real.log n ≤ y := (Real.log_le_iff_le_exp (by exact_mod_cast hn'.1)).2 h1
          rw [cutW_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), mul_one]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
          mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hc n)) (cutW_nonneg _)
  · refine Finset.sum_le_sum fun n _ => ?_
    exact mul_le_of_le_one_right (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hc n))
      (cutW_le_one _)

end ChebyshevBias
