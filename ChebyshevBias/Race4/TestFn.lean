/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Race4/TestFn.lean — theorem (3), outline §4.4, D0 and D1: the test function.

  gW u        = cutLow u / u                       (g = ω(u)/u)
  kTest y δ u = gW u * cutW ((u - y) / δ)  (as ℂ)  (k_{y,δ})
  kR y δ u    = the same real number (defined here; kTest y δ u = ↑(kR y δ u) by rfl)

Everything is proved; nothing here is an interface statement (no Stmt is owned by this file).
Helper namespace: ChebyshevBias.Race4.TestFn.
-/
import ChebyshevBias.Race4.Defs

set_option linter.all false

open MeasureTheory Filter Topology Real Set
open scoped ContDiff

noncomputable section
namespace ChebyshevBias.Race4.TestFn

/-! ### the cutoffs cutLow, cutW (local copies of the facts needed here) -/

theorem cutLow_contDiff : ContDiff ℝ ∞ cutLow := by
  show ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition (4 * u - 1))
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem cutLow_eq_zero {u : ℝ} (hu : u ≤ 1 / 4) : cutLow u = 0 := by
  unfold cutLow
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutLow_eq_one {u : ℝ} (hu : 1 / 2 ≤ u) : cutLow u = 1 := by
  unfold cutLow
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem cutLow_nonneg (u : ℝ) : 0 ≤ cutLow u := by
  unfold cutLow
  exact Real.smoothTransition.nonneg _

theorem cutLow_le_one (u : ℝ) : cutLow u ≤ 1 := by
  unfold cutLow
  exact Real.smoothTransition.le_one _

theorem cutW_contDiff : ContDiff ℝ ∞ cutW := by
  show ContDiff ℝ ∞ (fun v : ℝ => Real.smoothTransition (1 - v))
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem cutW_eq_one {v : ℝ} (hv : v ≤ 0) : cutW v = 1 := by
  unfold cutW
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem cutW_eq_zero {v : ℝ} (hv : 1 ≤ v) : cutW v = 0 := by
  unfold cutW
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutW_nonneg (v : ℝ) : 0 ≤ cutW v := by
  unfold cutW
  exact Real.smoothTransition.nonneg _

theorem cutW_le_one (v : ℝ) : cutW v ≤ 1 := by
  unfold cutW
  exact Real.smoothTransition.le_one _

theorem cutW_antitone : Antitone cutW := by
  intro a b h
  unfold cutW
  exact Real.smoothTransition.monotone (by linarith)

theorem deriv_cutW_of_neg {v : ℝ} (hv : v < 0) : deriv cutW v = 0 := by
  have h : cutW =ᶠ[𝓝 v] fun _ => (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds hv] with w hw
    exact cutW_eq_one (le_of_lt hw)
  rw [h.deriv_eq]; simp

theorem deriv_cutW_of_gt {v : ℝ} (hv : 1 < v) : deriv cutW v = 0 := by
  have h : cutW =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hv] with w hw
    exact cutW_eq_zero (le_of_lt hw)
  rw [h.deriv_eq]; simp

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by
  first
  | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤)
  | simp
  | decide

/-! ### D0: the function gW -/

/-- g = 0 on (-∞, 1/4]. -/
theorem gW_eq_zero {u : ℝ} (hu : u ≤ 1 / 4) : gW u = 0 := by
  unfold gW; rw [cutLow_eq_zero hu, zero_div]

/-- g(u) = 1/u on [1/2, ∞). -/
theorem gW_eq_inv {u : ℝ} (hu : 1 / 2 ≤ u) : gW u = 1 / u := by
  unfold gW; rw [cutLow_eq_one hu]

theorem gW_nonneg (u : ℝ) : 0 ≤ gW u := by
  rcases le_or_gt u (1 / 4) with h | h
  · rw [gW_eq_zero h]
  · unfold gW; exact div_nonneg (cutLow_nonneg u) (by linarith)

theorem gW_le_four (u : ℝ) : gW u ≤ 4 := by
  rcases le_or_gt u (1 / 4) with h | h
  · rw [gW_eq_zero h]; norm_num
  · unfold gW
    have hu : 0 < u := by linarith
    rw [div_le_iff₀ hu]
    nlinarith [cutLow_le_one u]

/-- g(u) ≤ 1/u for u > 0. -/
theorem gW_le_inv {u : ℝ} (hu : 0 < u) : gW u ≤ 1 / u := by
  unfold gW
  rw [div_le_div_iff_of_pos_right hu]
  exact cutLow_le_one u

theorem gW_eventuallyEq_zero {u : ℝ} (hu : u < 1 / 4) : gW =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
  filter_upwards [Iio_mem_nhds hu] with v hv
  exact gW_eq_zero (le_of_lt hv)

theorem gW_eventuallyEq_inv {u : ℝ} (hu : 1 / 2 < u) : gW =ᶠ[𝓝 u] fun v => v⁻¹ := by
  filter_upwards [Ioi_mem_nhds hu] with v hv
  rw [gW_eq_inv (le_of_lt hv), one_div]

/-- g is C^∞ on ℝ (through "g = 0 near 0", not through ContDiff.div at 0). -/
theorem gW_contDiff : ContDiff ℝ ∞ gW := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x (1 / 4) with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq (gW_eventuallyEq_zero h)
  · have hx : x ≠ 0 := (by linarith : (0 : ℝ) < x).ne'
    show ContDiffAt ℝ ∞ (fun u => cutLow u / u) x
    exact cutLow_contDiff.contDiffAt.div contDiffAt_id hx

theorem gW_contDiff_two : ContDiff ℝ 2 gW := gW_contDiff.of_le two_le_infty

theorem gW_continuous : Continuous gW := gW_contDiff.continuous

theorem gW_differentiable : Differentiable ℝ gW := gW_contDiff.differentiable (by simp)

theorem gW_hasDerivAt (u : ℝ) : HasDerivAt gW (deriv gW u) u :=
  gW_differentiable.differentiableAt.hasDerivAt

theorem deriv_gW_contDiff : ContDiff ℝ ∞ (deriv gW) := (contDiff_infty_iff_deriv.mp gW_contDiff).2

theorem deriv_gW_continuous : Continuous (deriv gW) := deriv_gW_contDiff.continuous

theorem deriv_gW_differentiable : Differentiable ℝ (deriv gW) :=
  deriv_gW_contDiff.differentiable (by simp)

theorem deriv_gW_hasDerivAt (u : ℝ) : HasDerivAt (deriv gW) (deriv (deriv gW) u) u :=
  deriv_gW_differentiable.differentiableAt.hasDerivAt

theorem deriv2_gW_contDiff : ContDiff ℝ ∞ (deriv (deriv gW)) :=
  (contDiff_infty_iff_deriv.mp deriv_gW_contDiff).2

theorem deriv2_gW_continuous : Continuous (deriv (deriv gW)) := deriv2_gW_contDiff.continuous

/-- g' = 0 on (-∞, 1/4). -/
theorem deriv_gW_of_lt {u : ℝ} (hu : u < 1 / 4) : deriv gW u = 0 := by
  rw [(gW_eventuallyEq_zero hu).deriv_eq]; simp

/-- g'(u) = -1/u² for u > 1/2. -/
theorem deriv_gW_of_gt {u : ℝ} (hu : 1 / 2 < u) : deriv gW u = -1 / u ^ 2 := by
  have hu0 : u ≠ 0 := (by linarith : (0 : ℝ) < u).ne'
  rw [(gW_eventuallyEq_inv hu).deriv_eq, (hasDerivAt_inv hu0).deriv]
  ring

/-- g'' = 0 on (-∞, 1/4). -/
theorem deriv2_gW_of_lt {u : ℝ} (hu : u < 1 / 4) : deriv (deriv gW) u = 0 := by
  have h : deriv gW =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hu] with v hv
    exact deriv_gW_of_lt hv
  rw [h.deriv_eq]; simp

/-- g''(u) = 2/u³ for u > 1/2. -/
theorem deriv2_gW_of_gt {u : ℝ} (hu : 1 / 2 < u) : deriv (deriv gW) u = 2 / u ^ 3 := by
  have hu0 : u ≠ 0 := (by linarith : (0 : ℝ) < u).ne'
  have h : deriv gW =ᶠ[𝓝 u] fun v => -1 / v ^ 2 := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact deriv_gW_of_gt hv
  rw [h.deriv_eq]
  have h1 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have h2 := (hasDerivAt_const u (-1 : ℝ)).fun_div h1 (pow_ne_zero 2 hu0)
  rw [h2.deriv]
  field_simp
  ring

/-- the closed versions, by continuity. -/
theorem deriv_gW_of_ge {u : ℝ} (hu : 1 / 2 ≤ u) : deriv gW u = -1 / u ^ 2 := by
  have hc : ContinuousOn (fun v : ℝ => -1 / v ^ 2) (Ici (1 / 2)) :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun v hv => pow_ne_zero 2 (by have := mem_Ici.mp hv; linarith : (0 : ℝ) < v).ne')
  have h : EqOn (deriv gW) (fun v : ℝ => -1 / v ^ 2) (Ici (1 / 2)) :=
    Set.EqOn.of_subset_closure (s := Ioi (1 / 2)) (fun v hv => deriv_gW_of_gt (mem_Ioi.mp hv))
      deriv_gW_continuous.continuousOn hc Ioi_subset_Ici_self (by rw [closure_Ioi])
  exact h hu

theorem deriv_gW_of_le {u : ℝ} (hu : u ≤ 1 / 4) : deriv gW u = 0 := by
  have h : EqOn (deriv gW) (fun _ : ℝ => (0 : ℝ)) (Iic (1 / 4)) :=
    Set.EqOn.of_subset_closure (s := Iio (1 / 4)) (fun v hv => deriv_gW_of_lt (mem_Iio.mp hv))
      deriv_gW_continuous.continuousOn continuousOn_const Iio_subset_Iic_self (by rw [closure_Iio])
  exact h hu

theorem deriv2_gW_of_ge {u : ℝ} (hu : 1 / 2 ≤ u) : deriv (deriv gW) u = 2 / u ^ 3 := by
  have hc : ContinuousOn (fun v : ℝ => 2 / v ^ 3) (Ici (1 / 2)) :=
    continuousOn_const.div (continuousOn_id.pow 3)
      (fun v hv => pow_ne_zero 3 (by have := mem_Ici.mp hv; linarith : (0 : ℝ) < v).ne')
  have h : EqOn (deriv (deriv gW)) (fun v : ℝ => 2 / v ^ 3) (Ici (1 / 2)) :=
    Set.EqOn.of_subset_closure (s := Ioi (1 / 2)) (fun v hv => deriv2_gW_of_gt (mem_Ioi.mp hv))
      deriv2_gW_continuous.continuousOn hc Ioi_subset_Ici_self (by rw [closure_Ioi])
  exact h hu

theorem deriv2_gW_of_le {u : ℝ} (hu : u ≤ 1 / 4) : deriv (deriv gW) u = 0 := by
  have h : EqOn (deriv (deriv gW)) (fun _ : ℝ => (0 : ℝ)) (Iic (1 / 4)) :=
    Set.EqOn.of_subset_closure (s := Iio (1 / 4)) (fun v hv => deriv2_gW_of_lt (mem_Iio.mp hv))
      deriv2_gW_continuous.continuousOn continuousOn_const Iio_subset_Iic_self (by rw [closure_Iio])
  exact h hu

/-- |g'(u)| = 1/u² beyond 1/2. -/
theorem abs_deriv_gW_of_ge {u : ℝ} (hu : 1 / 2 ≤ u) : |deriv gW u| = 1 / u ^ 2 := by
  have hu0 : (0 : ℝ) < u := by linarith
  rw [deriv_gW_of_ge hu, neg_div, abs_neg, abs_of_nonneg (by positivity)]

/-- |g''(u)| = 2/u³ beyond 1/2. -/
theorem abs_deriv2_gW_of_ge {u : ℝ} (hu : 1 / 2 ≤ u) : |deriv (deriv gW) u| = 2 / u ^ 3 := by
  have hu0 : (0 : ℝ) < u := by linarith
  rw [deriv2_gW_of_ge hu, abs_of_nonneg (by positivity)]

/-- a continuous function vanishing left of 1/4 and integrable on (1,∞) is integrable. -/
theorem integrable_of_continuous_of_tail {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ u, u < 1 / 4 → f u = 0) (h1 : IntegrableOn f (Ioi 1)) : Integrable f := by
  have hA : IntegrableOn f (Iio (1 / 4)) :=
    (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Iio (1 / 4)) volume).congr_fun
      (fun u hu => (h0 u hu).symm) measurableSet_Iio
  have hB : IntegrableOn f (Icc (1 / 4) 1) := hf.integrableOn_Icc
  have hU : (univ : Set ℝ) = Iio (1 / 4) ∪ Icc (1 / 4) 1 ∪ Ioi 1 := by
    ext u
    simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    rcases lt_or_ge u (1 / 4) with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt u 1 with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr h'
  rw [← integrableOn_univ, hU]
  exact (hA.union hB).union h1

theorem integrableOn_neg_inv_sq : IntegrableOn (fun u : ℝ => -1 / u ^ 2) (Ioi 1) := by
  have h : IntegrableOn (fun u : ℝ => -(u ^ (-2 : ℝ))) (Ioi 1) :=
    Integrable.neg (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)
  refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu0 : (0 : ℝ) < u := lt_trans zero_lt_one hu
  show -(u ^ (-2 : ℝ)) = -1 / u ^ 2
  rw [Real.rpow_neg hu0.le, Real.rpow_two]
  ring

theorem integrableOn_two_inv_cube : IntegrableOn (fun u : ℝ => 2 / u ^ 3) (Ioi 1) := by
  have h : IntegrableOn (fun u : ℝ => 2 * u ^ (-3 : ℝ)) (Ioi 1) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one) 2
  refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu0 : (0 : ℝ) < u := lt_trans zero_lt_one hu
  have h3 : u ^ (3 : ℝ) = u ^ 3 := by exact_mod_cast Real.rpow_natCast u 3
  show 2 * u ^ (-3 : ℝ) = 2 / u ^ 3
  rw [Real.rpow_neg hu0.le, h3]
  ring

/-- g' is integrable on ℝ. -/
theorem integrable_deriv_gW : Integrable (deriv gW) :=
  integrable_of_continuous_of_tail deriv_gW_continuous (fun u hu => deriv_gW_of_lt hu)
    (integrableOn_neg_inv_sq.congr_fun
      (fun u hu => (deriv_gW_of_gt (by have := mem_Ioi.mp hu; linarith)).symm) measurableSet_Ioi)

/-- g'' is integrable on ℝ. -/
theorem integrable_deriv2_gW : Integrable (deriv (deriv gW)) :=
  integrable_of_continuous_of_tail deriv2_gW_continuous (fun u hu => deriv2_gW_of_lt hu)
    (integrableOn_two_inv_cube.congr_fun
      (fun u hu => (deriv2_gW_of_gt (by have := mem_Ioi.mp hu; linarith)).symm) measurableSet_Ioi)

/-! ### D1: the test function kTest y δ and its real form kR y δ -/

/-- the real-valued test function; kTest y δ u = ↑(kR y δ u). -/
def kR (y δ : ℝ) (u : ℝ) : ℝ := gW u * cutW ((u - y) / δ)

theorem kTest_eq_ofReal (y δ u : ℝ) : kTest y δ u = ((kR y δ u : ℝ) : ℂ) := rfl

theorem kTest_eq_ofReal' (y δ : ℝ) : kTest y δ = fun u => ((kR y δ u : ℝ) : ℂ) := rfl

/-- C^∞ for all y, δ (also δ ≤ 0: x/0 = 0 in Lean). -/
theorem kR_contDiff (y δ : ℝ) : ContDiff ℝ ∞ (kR y δ) := by
  show ContDiff ℝ ∞ (fun u : ℝ => gW u * cutW ((u - y) / δ))
  exact gW_contDiff.mul (cutW_contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ))

theorem kTest_contDiff (y δ : ℝ) : ContDiff ℝ ∞ (kTest y δ) := by
  rw [kTest_eq_ofReal']
  exact Complex.ofRealCLM.contDiff.comp (kR_contDiff y δ)

/-- the smoothness the explicit formula StmtEF asks for. -/
theorem kTest_contDiff_two (y δ : ℝ) : ContDiff ℝ 2 (kTest y δ) :=
  (kTest_contDiff y δ).of_le two_le_infty

theorem kR_eq_zero_of_le {y δ u : ℝ} (hu : u ≤ 1 / 4) : kR y δ u = 0 := by
  unfold kR; rw [gW_eq_zero hu, zero_mul]

theorem kR_eq_zero_of_ge {y δ u : ℝ} (hδ : 0 < δ) (hu : y + δ ≤ u) : kR y δ u = 0 := by
  have h : 1 ≤ (u - y) / δ := by rw [le_div_iff₀ hδ]; linarith
  unfold kR; rw [cutW_eq_zero h, mul_zero]

theorem kR_eq_gW {y δ u : ℝ} (hδ : 0 ≤ δ) (hu : u ≤ y) : kR y δ u = gW u := by
  have h : (u - y) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ
  unfold kR; rw [cutW_eq_one h, mul_one]

theorem kR_eq_inv {y δ u : ℝ} (hδ : 0 ≤ δ) (h1 : 1 / 2 ≤ u) (hu : u ≤ y) : kR y δ u = 1 / u := by
  rw [kR_eq_gW hδ hu, gW_eq_inv h1]

theorem kR_nonneg (y δ u : ℝ) : 0 ≤ kR y δ u := mul_nonneg (gW_nonneg u) (cutW_nonneg _)

theorem kR_le_gW (y δ u : ℝ) : kR y δ u ≤ gW u :=
  mul_le_of_le_one_right (gW_nonneg u) (cutW_le_one _)

theorem kR_le_four (y δ u : ℝ) : kR y δ u ≤ 4 := (kR_le_gW y δ u).trans (gW_le_four u)

theorem kR_le_inv (y δ : ℝ) {u : ℝ} (hu : 0 < u) : kR y δ u ≤ 1 / u :=
  (kR_le_gW y δ u).trans (gW_le_inv hu)

/-- k = 0 on (-∞, 1/4]. -/
theorem kTest_eq_zero_of_le {y δ u : ℝ} (hu : u ≤ 1 / 4) : kTest y δ u = 0 := by
  rw [kTest_eq_ofReal, kR_eq_zero_of_le hu, Complex.ofReal_zero]

/-- k = 0 on [y+δ, ∞). -/
theorem kTest_eq_zero_of_ge {y δ u : ℝ} (hδ : 0 < δ) (hu : y + δ ≤ u) : kTest y δ u = 0 := by
  rw [kTest_eq_ofReal, kR_eq_zero_of_ge hδ hu, Complex.ofReal_zero]

/-- k = g on (-∞, y]. -/
theorem kTest_eq_gW {y δ u : ℝ} (hδ : 0 ≤ δ) (hu : u ≤ y) : kTest y δ u = ((gW u : ℝ) : ℂ) := by
  rw [kTest_eq_ofReal, kR_eq_gW hδ hu]

/-- k(u) = 1/u on [1/2, y]. -/
theorem kTest_eq_inv {y δ u : ℝ} (hδ : 0 ≤ δ) (h1 : 1 / 2 ≤ u) (hu : u ≤ y) :
    kTest y δ u = ((1 / u : ℝ) : ℂ) := by
  rw [kTest_eq_ofReal, kR_eq_inv hδ h1 hu]

theorem kTest_zero (y δ : ℝ) : kTest y δ 0 = 0 := kTest_eq_zero_of_le (by norm_num)

theorem kTest_re (y δ u : ℝ) : (kTest y δ u).re = kR y δ u := Complex.ofReal_re _

theorem kTest_im (y δ u : ℝ) : (kTest y δ u).im = 0 := Complex.ofReal_im _

theorem kTest_conj (y δ u : ℝ) : (starRingEnd ℂ) (kTest y δ u) = kTest y δ u :=
  Complex.conj_ofReal _

theorem norm_kTest (y δ u : ℝ) : ‖kTest y δ u‖ = kR y δ u := by
  rw [kTest_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg (kR_nonneg y δ u)]

/-- 0 ≤ k ≤ g (k is real: kTest_im). -/
theorem kTest_re_nonneg (y δ u : ℝ) : 0 ≤ (kTest y δ u).re := by
  rw [kTest_re]; exact kR_nonneg y δ u

theorem kTest_re_le_gW (y δ u : ℝ) : (kTest y δ u).re ≤ gW u := by
  rw [kTest_re]; exact kR_le_gW y δ u

theorem norm_kTest_le_gW (y δ u : ℝ) : ‖kTest y δ u‖ ≤ gW u := by
  rw [norm_kTest]; exact kR_le_gW y δ u

theorem norm_kTest_le_four (y δ u : ℝ) : ‖kTest y δ u‖ ≤ 4 := by
  rw [norm_kTest]; exact kR_le_four y δ u

theorem norm_kTest_le_inv (y δ : ℝ) {u : ℝ} (hu : 0 < u) : ‖kTest y δ u‖ ≤ 1 / u := by
  rw [norm_kTest]; exact kR_le_inv y δ hu

theorem support_kR_subset (y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Function.support (kR y δ) ⊆ Icc (1 / 4) (y + δ) := by
  rw [Function.support_subset_iff']
  intro u hu
  rw [mem_Icc, not_and_or] at hu
  rcases hu with h | h
  · exact kR_eq_zero_of_le (le_of_lt (not_le.mp h))
  · exact kR_eq_zero_of_ge hδ (le_of_lt (not_le.mp h))

theorem support_kTest_subset (y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Function.support (kTest y δ) ⊆ Icc (1 / 4) (y + δ) := by
  rw [Function.support_subset_iff']
  intro u hu
  rw [mem_Icc, not_and_or] at hu
  rcases hu with h | h
  · exact kTest_eq_zero_of_le (le_of_lt (not_le.mp h))
  · exact kTest_eq_zero_of_ge hδ (le_of_lt (not_le.mp h))

theorem tsupport_kTest_subset (y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (kTest y δ) ⊆ Icc (1 / 4) (y + δ) :=
  closure_minimal (support_kTest_subset y hδ) isClosed_Icc

theorem tsupport_kR_subset (y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (kR y δ) ⊆ Icc (1 / 4) (y + δ) :=
  closure_minimal (support_kR_subset y hδ) isClosed_Icc

/-- compact support, ⊆ [1/4, y+δ]. -/
theorem kTest_hasCompactSupport (y : ℝ) {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (kTest y δ) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_kTest_subset y hδ)

theorem kR_hasCompactSupport (y : ℝ) {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (kR y δ) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_kR_subset y hδ)

theorem kTest_continuous (y δ : ℝ) : Continuous (kTest y δ) := (kTest_contDiff y δ).continuous

theorem kTest_integrable (y : ℝ) {δ : ℝ} (hδ : 0 < δ) : Integrable (kTest y δ) :=
  (kTest_continuous y δ).integrable_of_hasCompactSupport (kTest_hasCompactSupport y hδ)

/-- k' = g'·η((·-y)/δ) + g·η'((·-y)/δ)/δ. -/
theorem kR_hasDerivAt (y δ u : ℝ) :
    HasDerivAt (kR y δ)
      (deriv gW u * cutW ((u - y) / δ) + gW u * (deriv cutW ((u - y) / δ) / δ)) u := by
  have hc : HasDerivAt cutW (deriv cutW ((u - y) / δ)) ((u - y) / δ) :=
    (cutW_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
  have hin : HasDerivAt (fun v : ℝ => (v - y) / δ) (1 / δ) u :=
    ((hasDerivAt_id u).sub_const y).div_const δ
  have hcomp : HasDerivAt (fun v : ℝ => cutW ((v - y) / δ)) (deriv cutW ((u - y) / δ) * (1 / δ)) u :=
    HasDerivAt.comp (h₂ := cutW) (h := fun v : ℝ => (v - y) / δ) u hc hin
  have h := (gW_hasDerivAt u).fun_mul hcomp
  exact h.congr_deriv (by ring)

theorem deriv_kR (y δ u : ℝ) :
    deriv (kR y δ) u
      = deriv gW u * cutW ((u - y) / δ) + gW u * (deriv cutW ((u - y) / δ) / δ) :=
  (kR_hasDerivAt y δ u).deriv

theorem kTest_hasDerivAt (y δ u : ℝ) :
    HasDerivAt (kTest y δ)
      (((deriv gW u * cutW ((u - y) / δ) + gW u * (deriv cutW ((u - y) / δ) / δ) : ℝ)) : ℂ) u := by
  rw [kTest_eq_ofReal']
  exact (kR_hasDerivAt y δ u).ofReal_comp

theorem deriv_kTest (y δ u : ℝ) :
    deriv (kTest y δ) u
      = (((deriv gW u * cutW ((u - y) / δ) + gW u * (deriv cutW ((u - y) / δ) / δ) : ℝ)) : ℂ) :=
  (kTest_hasDerivAt y δ u).deriv

/-! ### values at logarithms of integers (the prime side of the explicit formula) -/

theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

theorem half_lt_log_nat {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) < Real.log n :=
  lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

theorem log_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n :=
  lt_trans (by norm_num) (half_lt_log_nat hn)

/-- k(log n) = 1/log n for 2 ≤ n, log n ≤ y. -/
theorem kTest_log_eq {y δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 2 ≤ n) (hy : Real.log n ≤ y) :
    kTest y δ (Real.log n) = ((1 / Real.log n : ℝ) : ℂ) :=
  kTest_eq_inv hδ (half_lt_log_nat hn).le hy

/-- the same with the hypothesis written n ≤ e^y. -/
theorem kTest_log_eq_of_le_exp {y δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 2 ≤ n)
    (hy : (n : ℝ) ≤ Real.exp y) : kTest y δ (Real.log n) = ((1 / Real.log n : ℝ) : ℂ) :=
  kTest_log_eq hδ hn
    ((Real.log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < n))).mpr hy)

/-- k(log n) = 0 for log n ≥ y + δ. -/
theorem kTest_log_eq_zero {y δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hy : y + δ ≤ Real.log n) :
    kTest y δ (Real.log n) = 0 := kTest_eq_zero_of_ge hδ hy

/-- the same with the hypothesis written e^{y+δ} ≤ n. -/
theorem kTest_log_eq_zero_of_exp_le {y δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hy : Real.exp (y + δ) ≤ (n : ℝ)) : kTest y δ (Real.log n) = 0 :=
  kTest_log_eq_zero hδ
    ((Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hy)).mpr hy)

/-- for every n ≥ 2 (in particular e^y < n < e^{y+δ}): k(log n) ∈ [0, 1/log n]. -/
theorem kR_log_le (y δ : ℝ) {n : ℕ} (hn : 2 ≤ n) : kR y δ (Real.log n) ≤ 1 / Real.log n :=
  kR_le_inv y δ (log_nat_pos hn)

theorem norm_kTest_log_le (y δ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ‖kTest y δ (Real.log n)‖ ≤ 1 / Real.log n :=
  norm_kTest_le_inv y δ (log_nat_pos hn)

/-- k(log n) = 0 for n = 0, 1. -/
theorem kTest_log_of_le_one (y δ : ℝ) {n : ℕ} (hn : n ≤ 1) : kTest y δ (Real.log n) = 0 := by
  have h : Real.log n = 0 := by
    interval_cases n <;> simp
  rw [h]; exact kTest_zero y δ

/-- k(-log n) = 0 for every n (the conjugate side of the two-sided prime term). -/
theorem kTest_neg_log (y δ : ℝ) (n : ℕ) : kTest y δ (-Real.log n) = 0 :=
  kTest_eq_zero_of_le (by have := Real.log_natCast_nonneg n; linarith)

end ChebyshevBias.Race4.TestFn
