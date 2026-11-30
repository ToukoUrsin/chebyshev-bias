/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of the proofs in this file are adapted from Zeta23
(https://github.com/anthropics/formal-math, directory zeta23/, commit db8472ee; files Zeta23/WeilEF/ZeroSummability.lean and Zeta23/ThmE/EFLitChi.lean),
Copyright (c) 2026 Anthropic, PBC, Apache License 2.0.
Adapted and modified 2026-11-29 by Touko Ursin.
-/
/-
Race4/EFChi4.lean — outline §4.5 (E): explicit formula for the smoothed weighted sum.
* e3 : Race4.StmtE3 (unsmoothing), unconditional.
* e2 : Race4.StmtE2 hprim, from the Weil explicit formula of Zeta23 (EF_lit_chi_L) at the test function
  kTest y δ, with hypotheses StmtFourier, StmtCoef, StmtGamma, StmtLocal, StmtHalf (interface statements
  owned by other files).
-/
import ChebyshevBias.Race4.Defs

set_option linter.all false

open MeasureTheory Filter Topology Real

noncomputable section
namespace ChebyshevBias.Race4.EFChi4

open Zeta23 Zeta23.ThmE Zeta23.WeilEF

/-! ### cutoffs and the test function -/

lemma cutLow_of_le {u : ℝ} (hu : u ≤ 1 / 4) : cutLow u = 0 := by
  unfold cutLow; exact Real.smoothTransition.zero_of_nonpos (by linarith)
lemma cutLow_of_ge {u : ℝ} (hu : 1 / 2 ≤ u) : cutLow u = 1 := by
  unfold cutLow; exact Real.smoothTransition.one_of_one_le (by linarith)
lemma cutLow_nonneg (u : ℝ) : 0 ≤ cutLow u := by
  unfold cutLow; exact Real.smoothTransition.nonneg _
lemma cutLow_le_one (u : ℝ) : cutLow u ≤ 1 := by
  unfold cutLow; exact Real.smoothTransition.le_one _
lemma cutW_of_nonpos {v : ℝ} (hv : v ≤ 0) : cutW v = 1 := by
  unfold cutW; exact Real.smoothTransition.one_of_one_le (by linarith)
lemma cutW_of_one_le {v : ℝ} (hv : 1 ≤ v) : cutW v = 0 := by
  unfold cutW; exact Real.smoothTransition.zero_of_nonpos (by linarith)
lemma cutW_nonneg (v : ℝ) : 0 ≤ cutW v := by
  unfold cutW; exact Real.smoothTransition.nonneg _
lemma cutW_le_one (v : ℝ) : cutW v ≤ 1 := by
  unfold cutW; exact Real.smoothTransition.le_one _

lemma gW_of_le {u : ℝ} (hu : u ≤ 1 / 4) : gW u = 0 := by
  unfold gW; rw [cutLow_of_le hu, zero_div]
lemma gW_of_ge {u : ℝ} (hu : 1 / 2 ≤ u) : gW u = 1 / u := by
  unfold gW; rw [cutLow_of_ge hu]
lemma abs_gW_le (u : ℝ) : |gW u| ≤ 4 := by
  by_cases hu : u ≤ 1 / 4
  · rw [gW_of_le hu]; norm_num
  · push Not at hu
    have hu0 : (0 : ℝ) < u := by linarith
    unfold gW
    rw [abs_div, abs_of_pos hu0, div_le_iff₀ hu0, abs_of_nonneg (cutLow_nonneg u)]
    linarith [cutLow_le_one u]

lemma kTest_eq (y δ u : ℝ) : kTest y δ u = ((gW u * cutW ((u - y) / δ) : ℝ) : ℂ) := rfl

lemma kTest_of_le {y δ u : ℝ} (hu : u ≤ 1 / 4) : kTest y δ u = 0 := by
  rw [kTest_eq, gW_of_le hu]; simp
lemma kTest_of_ge {y δ u : ℝ} (hδ : 0 < δ) (hu : y + δ ≤ u) : kTest y δ u = 0 := by
  rw [kTest_eq, cutW_of_one_le (by rw [le_div_iff₀ hδ]; linarith)]; simp

lemma abs_kReal_le (y δ u : ℝ) : |gW u * cutW ((u - y) / δ)| ≤ |gW u| := by
  rw [abs_mul, abs_of_nonneg (cutW_nonneg _)]
  calc |gW u| * cutW ((u - y) / δ) ≤ |gW u| * 1 :=
        mul_le_mul_of_nonneg_left (cutW_le_one _) (abs_nonneg _)
    _ = |gW u| := mul_one _

lemma norm_kTest_le (y δ u : ℝ) : ‖kTest y δ u‖ ≤ |gW u| := by
  rw [kTest_eq, Complex.norm_real, Real.norm_eq_abs]; exact abs_kReal_le y δ u

lemma contDiff_cutLow : ContDiff ℝ 2 cutLow := by
  have h : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  unfold cutLow
  exact h.comp (f := fun u : ℝ => 4 * u - 1) (by fun_prop)

lemma contDiff_gW : ContDiff ℝ 2 gW := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    have h0 : gW =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with u hu
      exact gW_of_le (le_of_lt hu)
    exact contDiffAt_const.congr_of_eventuallyEq h0
  · unfold gW
    exact contDiff_cutLow.contDiffAt.div contDiffAt_id hu

lemma contDiff_kReal (y δ : ℝ) : ContDiff ℝ 2 (fun u : ℝ => gW u * cutW ((u - y) / δ)) := by
  have hW : ContDiff ℝ 2 (fun u : ℝ => cutW ((u - y) / δ)) := by
    have h : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
    unfold cutW
    exact h.comp (f := fun u : ℝ => 1 - (u - y) / δ) (by fun_prop)
  exact contDiff_gW.mul hW

lemma contDiff_kTest (y δ : ℝ) : ContDiff ℝ 2 (kTest y δ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_kReal y δ)

lemma hasCompactSupport_kTest {y δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (kTest y δ) := by
  refine HasCompactSupport.intro (K := Set.Icc (1 / 4) (y + δ)) isCompact_Icc ?_
  intro u hu
  rw [Set.mem_Icc, not_and_or] at hu
  rcases hu with h | h
  · exact kTest_of_le (by linarith)
  · exact kTest_of_ge hδ (by linarith)

/-! ### the prime side -/

lemma coeff_chi4 (n : ℕ) : coeff chi4 n = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := by
  simp [coeff, chi4]

/-- summand of PiSm. -/
def T (y δ : ℝ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (coeff chi4 n * kTest y δ (Real.log n))

lemma PiSm_eq (y δ : ℝ) : PiSm y δ = ∑' n : ℕ, T y δ n := rfl

lemma half_le_log {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ Real.log n := by
  have h1 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h2 := Real.log_two_gt_d9
  linarith

lemma T_of_le {y δ : ℝ} {n : ℕ} (hn : 2 ≤ n) (hδ : 0 < δ) (hle : (n : ℝ) ≤ Real.exp y) :
    T y δ n = ((ArithmeticFunction.vonMangoldt n * (ZMod.χ₄ (n : ZMod 4) : ℝ)
      / (Real.sqrt n * Real.log n) : ℝ) : ℂ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : Real.log n ≤ y := by
    rw [← Real.log_exp y]; exact Real.log_le_log hn0 hle
  have hk : kTest y δ (Real.log n) = ((1 / Real.log n : ℝ) : ℂ) := by
    rw [kTest_eq, gW_of_ge (half_le_log hn),
      cutW_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), mul_one]
  unfold T
  rw [coeff_chi4, hk]
  push_cast
  ring

lemma norm_T_le {y δ : ℝ} {n : ℕ} (hn : 2 ≤ n) (hgt : Real.exp y < n) :
    ‖T y δ n‖ ≤ Real.exp (-y / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h12 := half_le_log hn
  have hlogpos : 0 < Real.log n := by linarith
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  unfold T
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hc : ‖coeff chi4 n‖ ≤ 1 := DirichletCharacter.norm_le_one chi4 _
  have hk : ‖kTest y δ (Real.log n)‖ ≤ 1 / Real.log n := by
    refine (norm_kTest_le _ _ _).trans ?_
    rw [gW_of_ge h12, abs_of_pos (by positivity)]
  have hΛ : |ArithmeticFunction.vonMangoldt n / Real.sqrt n| ≤ Real.log n / Real.sqrt n := by
    rw [abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hsq.le)]
    exact div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log hsq.le
  have h1 : ‖coeff chi4 n‖ * ‖kTest y δ (Real.log n)‖ ≤ 1 * (1 / Real.log n) :=
    mul_le_mul hc hk (norm_nonneg _) zero_le_one
  have h2 := mul_le_mul hΛ h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (div_nonneg hlogpos.le hsq.le)
  have h3 : Real.log n / Real.sqrt n * (1 * (1 / Real.log n)) = 1 / Real.sqrt n := by
    field_simp
  have h4 : 1 / Real.sqrt n ≤ Real.exp (-y / 2) := by
    rw [show -y / 2 = -(y / 2) by ring, Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt hgt.le
  linarith

lemma exp_le_one_add_two_mul {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : Real.exp δ ≤ 1 + 2 * δ := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.2 h1) h0
    (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  have he := Real.exp_one_lt_d9
  have h3 := mul_le_mul_of_nonneg_left (show Real.exp 1 ≤ 3 by linarith) h0
  linarith

/-! ### the Γ-kernel -/

lemma Wgam_one_bound {u : ℝ} (hu : 1 / 4 ≤ u) : 0 ≤ Wgam 1 u ∧ Wgam 1 u ≤ 3 * Real.exp (-u) := by
  have hd : (1 : ℝ) / 3 ≤ 1 - Real.exp (-2 * u) := by
    have h1 : Real.exp (-2 * u) ≤ Real.exp (-(1 / 2)) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      have hp : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h3 := Real.add_one_le_exp (1 / 2 : ℝ)
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
    linarith
  have hn : Real.exp (-((1 / 2 + ((1 : ℕ) : ℝ)) * u)) ≤ Real.exp (-u) :=
    Real.exp_le_exp.2 (by push_cast; linarith)
  unfold Wgam
  constructor
  · exact div_nonneg (Real.exp_pos _).le (by linarith)
  · rw [div_le_iff₀ (by linarith)]
    have := mul_nonneg (Real.exp_pos (-u)).le (sub_nonneg.2 hd)
    nlinarith

lemma measurable_Wgam (κ : ℕ) : Measurable (Wgam κ) := by
  unfold Wgam; fun_prop

lemma measurable_gW : Measurable gW := contDiff_gW.continuous.measurable

lemma integrableOn_mul_Wgam {F : ℝ → ℝ} (hF : Measurable F) (hb : ∀ u, |F u| ≤ |gW u|) :
    IntegrableOn (fun u : ℝ => ((F u : ℝ) : ℂ) * ((Wgam 1 u : ℝ) : ℂ)) (Set.Ioi 0) := by
  have hg : IntegrableOn (fun u : ℝ => 12 * Real.exp (-u)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul 12
  refine Integrable.mono' hg ?_ ?_
  · exact ((Complex.measurable_ofReal.comp hF).mul
      (Complex.measurable_ofReal.comp (measurable_Wgam 1))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun u => ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hu : u ≤ 1 / 4
    · have h0 : F u = 0 := by
        have := hb u; rw [gW_of_le hu, abs_zero] at this; exact abs_nonpos_iff.1 this
      rw [h0, abs_zero, zero_mul]; positivity
    · push Not at hu
      obtain ⟨h0, h1⟩ := Wgam_one_bound hu.le
      rw [abs_of_nonneg h0]
      calc |F u| * Wgam 1 u ≤ 4 * (3 * Real.exp (-u)) :=
            mul_le_mul ((hb u).trans (abs_gW_le u)) h1 h0 (by norm_num)
        _ = 12 * Real.exp (-u) := by ring

/-- (D4) the Γ-term of the test function is a constant up to O(1/y²). -/
lemma gamma_diff_bound {y δ : ℝ} (hy : 1 ≤ y) (hδ : 0 < δ) :
    ‖(∫ u in Set.Ioi (0 : ℝ), kTest y δ u * ((Wgam 1 u : ℝ) : ℂ))
        - ∫ u in Set.Ioi (0 : ℝ), ((gW u : ℝ) : ℂ) * ((Wgam 1 u : ℝ) : ℂ)‖ ≤ 6 / y ^ 2 := by
  have hk : IntegrableOn (fun u : ℝ => kTest y δ u * ((Wgam 1 u : ℝ) : ℂ)) (Set.Ioi 0) :=
    integrableOn_mul_Wgam (F := fun u => gW u * cutW ((u - y) / δ))
      (contDiff_kReal y δ).continuous.measurable (abs_kReal_le y δ)
  have hg := integrableOn_mul_Wgam (F := gW) measurable_gW (fun u => le_rfl)
  rw [← integral_sub hk hg]
  have hzero : ∀ u ∈ Set.Ioi (0 : ℝ) \ Set.Ioi y,
      kTest y δ u * ((Wgam 1 u : ℝ) : ℂ) - ((gW u : ℝ) : ℂ) * ((Wgam 1 u : ℝ) : ℂ) = 0 := by
    intro u hu
    have huy : u ≤ y := by simpa using hu.2
    rw [kTest_eq, cutW_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), mul_one,
      sub_self]
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ y)) hzero]
  have hb : ∫ u in Set.Ioi y, 3 * Real.exp (-u) = 3 * Real.exp (-y) := by
    rw [integral_const_mul, integral_exp_neg_Ioi]
  refine (norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi y).const_mul 3) ?_).trans ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun u hu => ?_))
    have hu1 : 1 ≤ u := hy.trans (le_of_lt hu)
    obtain ⟨h0, h1⟩ := Wgam_one_bound (by linarith : (1 / 4 : ℝ) ≤ u)
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, kTest_eq,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hle : |gW u * cutW ((u - y) / δ) - gW u| ≤ 1 := by
      rw [gW_of_ge (by linarith)]
      have c0 := cutW_nonneg ((u - y) / δ)
      have c1 := cutW_le_one ((u - y) / δ)
      have hu0 : 0 < 1 / u := by positivity
      have hu' : 1 / u ≤ 1 := by rw [div_le_one (by linarith)]; exact hu1
      rw [abs_le]; constructor <;> nlinarith
    calc |gW u * cutW ((u - y) / δ) - gW u| * Wgam 1 u ≤ 1 * (3 * Real.exp (-u)) :=
          mul_le_mul hle h1 h0 zero_le_one
      _ = 3 * Real.exp (-u) := one_mul _
  · rw [hb]
    have h := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ y)
    have hy2 : y ^ 2 ≤ 2 * Real.exp y := by nlinarith
    have hpos := Real.exp_pos y
    have hinv : (Real.exp y)⁻¹ * Real.exp y = 1 := inv_mul_cancel₀ hpos.ne'
    rw [le_div_iff₀ (by positivity), Real.exp_neg]
    calc 3 * (Real.exp y)⁻¹ * y ^ 2 ≤ 3 * (Real.exp y)⁻¹ * (2 * Real.exp y) :=
          mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = 6 := by linear_combination 6 * hinv

/-! ### zeros of L(s,χ₄) under GRH -/

section zeros
variable {hprim : chi4.IsPrimitive}

lemma mem_carrier (ρ : (Z4 hprim).carrier) : IsNontrivialZeroL chi4 (ρ : ℂ) := ρ.2

lemma re_eq_half (hGRH : GRHchi4) (ρ : (Z4 hprim).carrier) : (ρ : ℂ).re = 1 / 2 :=
  hGRH _ (mem_carrier ρ).2.1 (mem_carrier ρ).2.2 (mem_carrier ρ).1

lemma gammaOf_eq (hGRH : GRHchi4) (ρ : (Z4 hprim).carrier) :
    gammaOf (ρ : ℂ) = (((ρ : ℂ).im : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [gammaOf_re, Complex.ofReal_re]
  · rw [gammaOf_im, Complex.ofReal_im, re_eq_half hGRH ρ]; norm_num

lemma im_ne_zero (hGRH : GRHchi4) (hhalf : StmtHalf) (ρ : (Z4 hprim).carrier) :
    (ρ : ℂ).im ≠ 0 := by
  intro h
  have hρ : (ρ : ℂ) = 1 / 2 := by
    apply Complex.ext
    · rw [re_eq_half hGRH ρ]; simp
    · rw [h]; simp
  have h1 := (mem_carrier ρ).1
  rw [hρ] at h1
  have h2 := hhalf.1
  rw [h1] at h2
  simp at h2

lemma summable_inv_sq (hGRH : GRHchi4) (hloc : StmtLocal hprim) :
    Summable (fun ρ : (Z4 hprim).carrier => ((Z4 hprim).mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) := by
  obtain ⟨A₀, hA₀, hl⟩ := hloc
  have h := (zero_sum_inv_sq_gen (Z4 hprim) hA₀ hl).mul_left 2
  refine Summable.of_norm_bounded_eventually h ?_
  have hfin : ((Z4 hprim).window (-1) 1).Finite := (Z4 hprim).finite_window _ _
  have hSfin : ((fun ρ : (Z4 hprim).carrier => (ρ : ℂ)) ⁻¹' ((Z4 hprim).window (-1) 1)).Finite :=
    hfin.preimage Subtype.val_injective.injOn
  filter_upwards [hSfin.compl_mem_cofinite] with ρ hρ
  simp only [Set.mem_compl_iff, Set.mem_preimage, ZeroConfig.window, Set.mem_inter_iff,
    Set.mem_setOf_eq, not_and, not_le] at hρ
  have hρ' := hρ ρ.2
  have hγ : 1 ≤ ((ρ : ℂ).im) ^ 2 := by
    by_cases h1 : -1 < (ρ : ℂ).im
    · nlinarith [hρ' h1]
    · push Not at h1; nlinarith
  rw [gammaOf_eq hGRH ρ, Complex.normSq_ofReal, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have e : 1 / ((ρ : ℂ).im) ^ 2 ≤ 2 / (1 + (ρ : ℂ).im * (ρ : ℂ).im) := by
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]; nlinarith
  calc ((Z4 hprim).mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2
      = ((Z4 hprim).mult ρ : ℝ) * (1 / ((ρ : ℂ).im) ^ 2) := by ring
    _ ≤ ((Z4 hprim).mult ρ : ℝ) * (2 / (1 + (ρ : ℂ).im * (ρ : ℂ).im)) :=
        mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)
    _ = 2 * (((Z4 hprim).mult ρ : ℝ) / (1 + (ρ : ℂ).im * (ρ : ℂ).im)) := by ring

end zeros

/-! ### the four families over the zeros -/

section families
variable (hprim : chi4.IsPrimitive)

def fG (ρ : (Z4 hprim).carrier) : ℂ :=
  ((Z4 hprim).mult ρ : ℂ) * (G1 (ρ : ℂ).im / (Complex.I * ((ρ : ℂ).im : ℂ)))
def fA (y δ : ℝ) (ρ : (Z4 hprim).carrier) : ℂ :=
  ((Z4 hprim).mult ρ : ℂ) * aCoef (ρ : ℂ).im δ * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * y)
def fK (y δ : ℝ) (ρ : (Z4 hprim).carrier) : ℂ :=
  ((Z4 hprim).mult ρ : ℂ) * paperFT (kTest y δ) (((ρ : ℂ).im : ℝ) : ℂ)
def fR (y δ : ℝ) (ρ : (Z4 hprim).carrier) : ℂ :=
  ((Z4 hprim).mult ρ : ℂ) * (paperFT (kTest y δ) (((ρ : ℂ).im : ℝ) : ℂ)
    - (-(G1 (ρ : ℂ).im) / (Complex.I * ((ρ : ℂ).im : ℂ))
      + Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * y) * aCoef (ρ : ℂ).im δ / y))

lemma fR_eq (y δ : ℝ) (ρ : (Z4 hprim).carrier) :
    fR hprim y δ ρ = fK hprim y δ ρ + fG hprim ρ - fA hprim y δ ρ / y := by
  unfold fR fK fG fA; ring

lemma Szero_eq (y δ : ℝ) : Szero hprim y δ = ∑' ρ : (Z4 hprim).carrier, fA hprim y δ ρ := rfl

lemma norm_I_mul (γ : ℝ) : ‖Complex.I * (γ : ℂ)‖ = |γ| := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma summable_fG (hGRH : GRHchi4) (hC : StmtCoef) (hloc : StmtLocal hprim) (hhalf : StmtHalf) :
    Summable (fG hprim) := by
  obtain ⟨CC, hCC⟩ := hC
  refine Summable.of_norm_bounded ((summable_inv_sq hGRH hloc).mul_left CC) (fun ρ => ?_)
  have hγ := im_ne_zero hGRH hhalf ρ
  have h1 := (hCC (ρ : ℂ).im 1 hγ one_pos).2.2
  unfold fG
  rw [norm_mul, norm_div, norm_I_mul, Complex.norm_natCast]
  calc ((Z4 hprim).mult ρ : ℝ) * (‖G1 (ρ : ℂ).im‖ / |(ρ : ℂ).im|)
      ≤ ((Z4 hprim).mult ρ : ℝ) * ((CC / |(ρ : ℂ).im|) / |(ρ : ℂ).im|) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (abs_nonneg _)) (Nat.cast_nonneg _)
    _ = CC * (((Z4 hprim).mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) := by
        rw [← sq_abs ((ρ : ℂ).im)]; ring

lemma summable_fA (hGRH : GRHchi4) (hC : StmtCoef) (hloc : StmtLocal hprim) (hhalf : StmtHalf)
    (y : ℝ) {δ : ℝ} (hδ : 0 < δ) : Summable (fA hprim y δ) := by
  obtain ⟨CC, hCC⟩ := hC
  refine Summable.of_norm_bounded ((summable_inv_sq hGRH hloc).mul_left (CC / δ)) (fun ρ => ?_)
  have hγ := im_ne_zero hGRH hhalf ρ
  have h1 := (hCC (ρ : ℂ).im δ hγ hδ).2.1
  have he : Complex.I * (((ρ : ℂ).im : ℝ) : ℂ) * (y : ℂ) = (((ρ : ℂ).im * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  unfold fA
  rw [norm_mul, norm_mul, he, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_natCast]
  calc ((Z4 hprim).mult ρ : ℝ) * ‖aCoef (ρ : ℂ).im δ‖
      ≤ ((Z4 hprim).mult ρ : ℝ) * (CC / ((ρ : ℂ).im ^ 2 * δ)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = CC / δ * (((Z4 hprim).mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) := by ring

lemma rhs_eq (hΓ : StmtGamma) (y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    literatureRHSchi 1 4 (coeff chi4) (kTest y δ)
      = -PiSm y δ + -∫ u in Set.Ioi (0 : ℝ), kTest y δ u * ((Wgam 1 u : ℝ) : ℂ) := by
  have hgam := hΓ 1 4 le_rfl (by norm_num) (kTest y δ) (1 / 4) (by norm_num) (contDiff_kTest y δ)
    (hasCompactSupport_kTest hδ) (fun u hu => kTest_of_le hu.le)
  have hprime : ∀ n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (coeff chi4 n * kTest y δ (Real.log n)
        + (starRingEnd ℂ) (coeff chi4 n) * kTest y δ (-Real.log n)) = T y δ n := by
    intro n
    rw [kTest_of_le (u := -Real.log n) (by linarith [Real.log_natCast_nonneg n]), mul_zero,
      add_zero]
    rfl
  unfold literatureRHSchi
  rw [tsum_congr hprime, hgam]
  rfl

end families

end ChebyshevBias.Race4.EFChi4

namespace ChebyshevBias

open Zeta23 Zeta23.ThmE Zeta23.WeilEF Race4 Race4.EFChi4

/-- (E3) unsmoothing: the smoothed sum differs from Π(e^y) by at most (2δe^y + 1)e^{-y/2}. -/
theorem e3 : Race4.StmtE3 := by
  intro y δ hy hδ hδ1
  have he2 : (2 : ℝ) ≤ Real.exp y := by
    have := Real.add_one_le_exp y; linarith
  have h2N1 : 2 ≤ ⌊Real.exp y⌋₊ := Nat.le_floor (by exact_mod_cast he2)
  have hN12 : ⌊Real.exp y⌋₊ ≤ ⌊Real.exp (y + δ)⌋₊ :=
    Nat.floor_le_floor (Real.exp_le_exp.2 (by linarith))
  have hfin : PiSm y δ = ∑ n ∈ Finset.Icc 2 ⌊Real.exp (y + δ)⌋₊, T y δ n := by
    rw [PiSm_eq]
    refine tsum_eq_sum (fun n hn => ?_)
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with h | h
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp [T]
    · push Not at h
      have h1 : Real.exp (y + δ) < n := Nat.lt_of_floor_lt h
      have h2 : y + δ ≤ Real.log n := by
        rw [← Real.log_exp (y + δ)]; exact Real.log_le_log (Real.exp_pos _) h1.le
      simp [T, kTest_of_ge hδ h2]
  have hsplit : Finset.Icc 2 ⌊Real.exp (y + δ)⌋₊
      = Finset.Icc 2 ⌊Real.exp y⌋₊ ∪ Finset.Ioc ⌊Real.exp y⌋₊ ⌊Real.exp (y + δ)⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 2 ⌊Real.exp y⌋₊)
      (Finset.Ioc ⌊Real.exp y⌋₊ ⌊Real.exp (y + δ)⌋₊) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hfirst : ∑ n ∈ Finset.Icc 2 ⌊Real.exp y⌋₊, T y δ n = (PiChi (Real.exp y) : ℂ) := by
    unfold PiChi
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [Finset.mem_Icc] at hn
    exact T_of_le hn.1 hδ ((Nat.cast_le.2 hn.2).trans (Nat.floor_le (Real.exp_pos _).le))
  rw [hfin, hsplit, Finset.sum_union hdisj, hfirst, add_sub_cancel_left]
  calc ‖∑ n ∈ Finset.Ioc ⌊Real.exp y⌋₊ ⌊Real.exp (y + δ)⌋₊, T y δ n‖
      ≤ ∑ n ∈ Finset.Ioc ⌊Real.exp y⌋₊ ⌊Real.exp (y + δ)⌋₊, ‖T y δ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc ⌊Real.exp y⌋₊ ⌊Real.exp (y + δ)⌋₊, Real.exp (-y / 2) :=
        Finset.sum_le_sum (fun n hn => by
          rw [Finset.mem_Ioc] at hn
          exact norm_T_le (by omega) (Nat.lt_of_floor_lt hn.1))
    _ = ((⌊Real.exp (y + δ)⌋₊ : ℝ) - ⌊Real.exp y⌋₊) * Real.exp (-y / 2) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hN12]
    _ ≤ (2 * δ * Real.exp y + 1) * Real.exp (-y / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have a1 : (⌊Real.exp (y + δ)⌋₊ : ℝ) ≤ Real.exp (y + δ) := Nat.floor_le (Real.exp_pos _).le
        have a2 : Real.exp y < ⌊Real.exp y⌋₊ + 1 := Nat.lt_floor_add_one _
        have a3 : Real.exp δ ≤ 1 + 2 * δ := exp_le_one_add_two_mul hδ.le hδ1
        have a4 := mul_le_mul_of_nonneg_left a3 (Real.exp_pos y).le
        have a1' : (⌊Real.exp (y + δ)⌋₊ : ℝ) ≤ Real.exp y * Real.exp δ := by
          rw [← Real.exp_add]; exact a1
        linarith

/-- (E2) explicit formula for the smoothed sum: under GRH for χ₄,
Π_δ(y) = C₂ − S(y,δ)/y + O(1/y²) uniformly in 0 < δ ≤ 1. -/
theorem e2 (hprim : chi4.IsPrimitive) (hpar : Zeta23.ThmE.parity chi4 = 1)
    (hF : Race4.StmtFourier) (hC : Race4.StmtCoef) (hΓ : Race4.StmtGamma)
    (hloc : Race4.StmtLocal hprim) (hhalf : Race4.StmtHalf) : Race4.StmtE2 hprim := by
  intro hGRH
  obtain ⟨CF, hCF⟩ := hF
  have hEF : StmtEF hprim := by
    have h := EF_lit_chi_L (χ := chi4) (by norm_num) hprim
    rw [hpar] at h
    exact h
  have hS := summable_inv_sq hGRH hloc
  have hfG := summable_fG hprim hGRH hC hloc hhalf
  refine ⟨(∑' ρ : (Z4 hprim).carrier, fG hprim ρ)
      - ∫ u in Set.Ioi (0 : ℝ), ((gW u : ℝ) : ℂ) * ((Wgam 1 u : ℝ) : ℂ),
    CF * (∑' ρ : (Z4 hprim).carrier, ((Z4 hprim).mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) + 6, ?_⟩
  intro y δ hy hδ hδ1
  have hy0 : (0 : ℝ) < y := by linarith
  obtain ⟨hsum, htsum⟩ := hEF (kTest y δ) (contDiff_kTest y δ) (hasCompactSupport_kTest hδ)
  have hfA := summable_fA hprim hGRH hC hloc hhalf y hδ
  have hfK : Summable (fK hprim y δ) :=
    hsum.congr (fun ρ => by unfold fK; rw [gammaOf_eq hGRH ρ])
  have hSK : ∑' ρ : (Z4 hprim).carrier, fK hprim y δ ρ
      = -PiSm y δ + -∫ u in Set.Ioi (0 : ℝ), kTest y δ u * ((Wgam 1 u : ℝ) : ℂ) := by
    rw [← rhs_eq hΓ y hδ, ← htsum]
    exact tsum_congr (fun ρ => by unfold fK; rw [gammaOf_eq hGRH ρ])
  have hSR : ∑' ρ : (Z4 hprim).carrier, fR hprim y δ ρ
      = (∑' ρ : (Z4 hprim).carrier, fK hprim y δ ρ) + (∑' ρ : (Z4 hprim).carrier, fG hprim ρ)
        - (∑' ρ : (Z4 hprim).carrier, fA hprim y δ ρ) / y := by
    have h := ((hfK.hasSum.add hfG.hasSum).sub (hfA.hasSum.div_const (y : ℂ))).tsum_eq
    rw [← h]
    exact tsum_congr (fun ρ => fR_eq hprim y δ ρ)
  have hRb : ‖∑' ρ : (Z4 hprim).carrier, fR hprim y δ ρ‖
      ≤ CF / y ^ 2 * ∑' ρ : (Z4 hprim).carrier, ((Z4 hprim).mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2 := by
    refine tsum_of_norm_bounded (hS.hasSum.mul_left (CF / y ^ 2)) (fun ρ => ?_)
    have h1 := hCF (ρ : ℂ).im y δ (im_ne_zero hGRH hhalf ρ) hy hδ hδ1
    unfold fR
    rw [norm_mul, Complex.norm_natCast]
    calc ((Z4 hprim).mult ρ : ℝ) * _ ≤ ((Z4 hprim).mult ρ : ℝ) * (CF / ((ρ : ℂ).im ^ 2 * y ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = CF / y ^ 2 * (((Z4 hprim).mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) := by ring
  have hΓb := gamma_diff_bound hy hδ (δ := δ)
  have hPi : PiSm y δ = -(∑' ρ : (Z4 hprim).carrier, fK hprim y δ ρ)
      - ∫ u in Set.Ioi (0 : ℝ), kTest y δ u * ((Wgam 1 u : ℝ) : ℂ) := by
    rw [hSK]; ring
  have hkey : PiSm y δ - ((∑' ρ : (Z4 hprim).carrier, fG hprim ρ)
        - ∫ u in Set.Ioi (0 : ℝ), ((gW u : ℝ) : ℂ) * ((Wgam 1 u : ℝ) : ℂ)) + Szero hprim y δ / y
      = -(∑' ρ : (Z4 hprim).carrier, fR hprim y δ ρ)
        - ((∫ u in Set.Ioi (0 : ℝ), kTest y δ u * ((Wgam 1 u : ℝ) : ℂ))
          - ∫ u in Set.Ioi (0 : ℝ), ((gW u : ℝ) : ℂ) * ((Wgam 1 u : ℝ) : ℂ)) := by
    rw [hSR, Szero_eq, hPi]; ring
  rw [hkey]
  calc _ ≤ ‖-(∑' ρ : (Z4 hprim).carrier, fR hprim y δ ρ)‖
        + ‖(∫ u in Set.Ioi (0 : ℝ), kTest y δ u * ((Wgam 1 u : ℝ) : ℂ))
          - ∫ u in Set.Ioi (0 : ℝ), ((gW u : ℝ) : ℂ) * ((Wgam 1 u : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ CF / y ^ 2 * (∑' ρ : (Z4 hprim).carrier, ((Z4 hprim).mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2)
        + 6 / y ^ 2 := by
        rw [norm_neg]; exact add_le_add hRb hΓb
    _ = (CF * (∑' ρ : (Z4 hprim).carrier, ((Z4 hprim).mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) + 6)
        / y ^ 2 := by ring

end ChebyshevBias
