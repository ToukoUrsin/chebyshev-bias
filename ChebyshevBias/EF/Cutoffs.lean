/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
EF/Cutoffs.lean — the cutoffs cutLow, cutW, the test function testK and the transforms omega, kappa0.
Proves Iface.B_testK_smooth and Iface.B_omega_bounds, plus the derivative bounds used for the Γ-term.
Helper lemmas live in namespace ChebyshevBias.Cutoffs.
-/
import ChebyshevBias.EF.Defs
import ChebyshevBias.Iface

set_option linter.all false

open MeasureTheory Filter Topology Set
open scoped ContDiff Interval

noncomputable section

namespace ChebyshevBias
namespace Cutoffs

/-! ## 1. Basic facts on cutLow, cutW -/

theorem cutLow_contDiff {n : ℕ∞} : ContDiff ℝ n cutLow := by
  show ContDiff ℝ n (fun u : ℝ => Real.smoothTransition (4 * u - 1))
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem cutW_contDiff {n : ℕ∞} : ContDiff ℝ n cutW := by
  show ContDiff ℝ n (fun v : ℝ => Real.smoothTransition (1 - v))
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem cutLow_smooth : ContDiff ℝ ∞ cutLow := cutLow_contDiff (n := ⊤)
theorem cutW_smooth : ContDiff ℝ ∞ cutW := cutW_contDiff (n := ⊤)

theorem cutLow_continuous : Continuous cutLow := cutLow_smooth.continuous
theorem cutW_continuous : Continuous cutW := cutW_smooth.continuous
theorem cutLow_differentiable : Differentiable ℝ cutLow := (contDiff_infty_iff_deriv.mp cutLow_smooth).1
theorem cutW_differentiable : Differentiable ℝ cutW := (contDiff_infty_iff_deriv.mp cutW_smooth).1

theorem cutLow_of_le {u : ℝ} (h : u ≤ 1 / 4) : cutLow u = 0 := by
  unfold cutLow; exact Real.smoothTransition.zero_of_nonpos (by linarith)
theorem cutLow_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : cutLow u = 1 := by
  unfold cutLow; exact Real.smoothTransition.one_of_one_le (by linarith)
theorem cutLow_nonneg (u : ℝ) : 0 ≤ cutLow u := Real.smoothTransition.nonneg _
theorem cutLow_le_one (u : ℝ) : cutLow u ≤ 1 := Real.smoothTransition.le_one _
theorem cutLow_monotone : Monotone cutLow := fun a b h => by
  unfold cutLow; exact Real.smoothTransition.monotone (by linarith)

theorem cutW_of_nonpos {v : ℝ} (h : v ≤ 0) : cutW v = 1 := by
  unfold cutW; exact Real.smoothTransition.one_of_one_le (by linarith)
theorem cutW_of_ge {v : ℝ} (h : 1 ≤ v) : cutW v = 0 := by
  unfold cutW; exact Real.smoothTransition.zero_of_nonpos (by linarith)
theorem cutW_nonneg (v : ℝ) : 0 ≤ cutW v := Real.smoothTransition.nonneg _
theorem cutW_le_one (v : ℝ) : cutW v ≤ 1 := Real.smoothTransition.le_one _
theorem cutW_antitone : Antitone cutW := fun a b h => by
  unfold cutW; exact Real.smoothTransition.monotone (by linarith)

/-! ### generic: derivatives vanish where a smooth function is constant on a closed half-line -/

theorem zero_on_Iic_of_Iio {g : ℝ → ℝ} {a : ℝ} (hg : Continuous g) (h : ∀ x < a, g x = 0) :
    ∀ x ≤ a, g x = 0 := by
  have h' : EqOn g (fun _ => (0:ℝ)) (closure (Iio a)) :=
    Set.EqOn.closure (fun x hx => h x hx) hg continuous_const
  intro x hx
  exact h' (by rw [closure_Iio]; exact hx)

theorem zero_on_Ici_of_Ioi {g : ℝ → ℝ} {a : ℝ} (hg : Continuous g) (h : ∀ x > a, g x = 0) :
    ∀ x ≥ a, g x = 0 := by
  have h' : EqOn g (fun _ => (0:ℝ)) (closure (Ioi a)) :=
    Set.EqOn.closure (fun x hx => h x hx) hg continuous_const
  intro x hx
  exact h' (by rw [closure_Ioi]; exact hx)

theorem deriv_zero_Iic {f : ℝ → ℝ} {a c : ℝ} (hf : Continuous (deriv f)) (h : ∀ x ≤ a, f x = c) :
    ∀ x ≤ a, deriv f x = 0 := by
  refine zero_on_Iic_of_Iio hf fun x hx => ?_
  have he : f =ᶠ[𝓝 x] fun _ => c := by
    filter_upwards [Iio_mem_nhds hx] with z hz using h z (le_of_lt hz)
  rw [he.deriv_eq]; simp

theorem deriv_zero_Ici {f : ℝ → ℝ} {a c : ℝ} (hf : Continuous (deriv f)) (h : ∀ x ≥ a, f x = c) :
    ∀ x ≥ a, deriv f x = 0 := by
  refine zero_on_Ici_of_Ioi hf fun x hx => ?_
  have he : f =ᶠ[𝓝 x] fun _ => c := by
    filter_upwards [Ioi_mem_nhds hx] with z hz using h z (le_of_lt hz)
  rw [he.deriv_eq]; simp

/-! ### derivatives of cutW -/

theorem deriv_cutW_smooth : ContDiff ℝ ∞ (deriv cutW) := (contDiff_infty_iff_deriv.mp cutW_smooth).2
theorem deriv2_cutW_smooth : ContDiff ℝ ∞ (deriv (deriv cutW)) :=
  (contDiff_infty_iff_deriv.mp deriv_cutW_smooth).2
theorem deriv3_cutW_smooth : ContDiff ℝ ∞ (deriv (deriv (deriv cutW))) :=
  (contDiff_infty_iff_deriv.mp deriv2_cutW_smooth).2
theorem deriv_cutW_continuous : Continuous (deriv cutW) := deriv_cutW_smooth.continuous
theorem deriv_cutW_differentiable : Differentiable ℝ (deriv cutW) :=
  (contDiff_infty_iff_deriv.mp deriv_cutW_smooth).1

theorem deriv_cutW_of_nonpos {v : ℝ} (h : v ≤ 0) : deriv cutW v = 0 :=
  deriv_zero_Iic deriv_cutW_continuous (fun x hx => cutW_of_nonpos hx) v h
theorem deriv_cutW_of_ge {v : ℝ} (h : 1 ≤ v) : deriv cutW v = 0 :=
  deriv_zero_Ici deriv_cutW_continuous (fun x hx => cutW_of_ge hx) v h
theorem deriv2_cutW_of_nonpos {v : ℝ} (h : v ≤ 0) : deriv (deriv cutW) v = 0 :=
  deriv_zero_Iic deriv2_cutW_smooth.continuous (fun x hx => deriv_cutW_of_nonpos hx) v h
theorem deriv2_cutW_of_ge {v : ℝ} (h : 1 ≤ v) : deriv (deriv cutW) v = 0 :=
  deriv_zero_Ici deriv2_cutW_smooth.continuous (fun x hx => deriv_cutW_of_ge hx) v h
theorem deriv3_cutW_of_nonpos {v : ℝ} (h : v ≤ 0) : deriv (deriv (deriv cutW)) v = 0 :=
  deriv_zero_Iic deriv3_cutW_smooth.continuous (fun x hx => deriv2_cutW_of_nonpos hx) v h
theorem deriv3_cutW_of_ge {v : ℝ} (h : 1 ≤ v) : deriv (deriv (deriv cutW)) v = 0 :=
  deriv_zero_Ici deriv3_cutW_smooth.continuous (fun x hx => deriv2_cutW_of_ge hx) v h

/-- deriv cutW vanishes outside (0,1). -/
theorem deriv_cutW_eq_zero {v : ℝ} (h : v ∉ Ioo (0:ℝ) 1) : deriv cutW v = 0 := by
  by_cases h0 : v ≤ 0
  · exact deriv_cutW_of_nonpos h0
  · exact deriv_cutW_of_ge (by by_contra h1; exact h ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩)

theorem deriv_cutW_nonpos (v : ℝ) : deriv cutW v ≤ 0 := cutW_antitone.deriv_nonpos
theorem neg_deriv_cutW_nonneg (v : ℝ) : 0 ≤ -(deriv cutW v) := neg_nonneg.mpr (deriv_cutW_nonpos v)

theorem integral_neg_deriv_cutW : ∫ v in (0:ℝ)..1, -(deriv cutW v) = 1 := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
    (fun x _ => cutW_differentiable x) (deriv_cutW_continuous.intervalIntegrable _ _),
    cutW_of_ge le_rfl, cutW_of_nonpos le_rfl]
  norm_num

/-! ### derivatives of cutLow -/

theorem deriv_cutLow_smooth : ContDiff ℝ ∞ (deriv cutLow) := (contDiff_infty_iff_deriv.mp cutLow_smooth).2
theorem deriv2_cutLow_smooth : ContDiff ℝ ∞ (deriv (deriv cutLow)) :=
  (contDiff_infty_iff_deriv.mp deriv_cutLow_smooth).2
theorem deriv_cutLow_continuous : Continuous (deriv cutLow) := deriv_cutLow_smooth.continuous

theorem deriv_cutLow_of_le {u : ℝ} (h : u ≤ 1 / 4) : deriv cutLow u = 0 :=
  deriv_zero_Iic deriv_cutLow_continuous (fun x hx => cutLow_of_le hx) u h
theorem deriv_cutLow_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : deriv cutLow u = 0 :=
  deriv_zero_Ici deriv_cutLow_continuous (fun x hx => cutLow_of_ge hx) u h
theorem deriv2_cutLow_of_le {u : ℝ} (h : u ≤ 1 / 4) : deriv (deriv cutLow) u = 0 :=
  deriv_zero_Iic deriv2_cutLow_smooth.continuous (fun x hx => deriv_cutLow_of_le hx) u h
theorem deriv2_cutLow_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : deriv (deriv cutLow) u = 0 :=
  deriv_zero_Ici deriv2_cutLow_smooth.continuous (fun x hx => deriv_cutLow_of_ge hx) u h

/-- deriv cutLow vanishes outside (1/4,1/2). -/
theorem deriv_cutLow_eq_zero {u : ℝ} (h : u ∉ Ioo (1 / 4 : ℝ) (1 / 2)) : deriv cutLow u = 0 := by
  by_cases h0 : u ≤ 1 / 4
  · exact deriv_cutLow_of_le h0
  · exact deriv_cutLow_of_ge (by by_contra h1; exact h ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩)

theorem deriv_cutLow_nonneg (u : ℝ) : 0 ≤ deriv cutLow u := cutLow_monotone.deriv_nonneg

theorem integral_deriv_cutLow : ∫ u in (0:ℝ)..1, deriv cutLow u = 1 := by
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ => cutLow_differentiable x) (deriv_cutLow_continuous.intervalIntegrable _ _),
    cutLow_of_ge (by norm_num), cutLow_of_le (by norm_num)]
  norm_num

/-! ## 2. The transform J φ c = ∫₀¹ e^{cv} φ(v) dv -/

/-- J φ c = ∫₀¹ e^{cv} φ(v) dv -/
def J (φ : ℝ → ℝ) (c : ℂ) : ℂ := ∫ v in (0:ℝ)..1, Complex.exp (c * v) * ((φ v : ℝ) : ℂ)

/-- the profile −W' -/
def negDW (v : ℝ) : ℝ := -(deriv cutW v)

theorem omega_eq (δ : ℝ) (s : ℂ) : omega δ s = J negDW (s * δ) := rfl

theorem kappa0_eq (s : ℂ) : kappa0 s = J (deriv cutLow) s := by
  unfold kappa0 J
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro u hu
  by_contra hc
  have h0 : deriv cutLow u = 0 := by
    by_cases h : u ≤ 0
    · exact deriv_cutLow_of_le (by linarith)
    · have h1 : 1 < u := by
        by_contra h1
        exact hc ⟨lt_of_not_ge h, le_of_not_gt h1⟩
      exact deriv_cutLow_of_ge (by linarith)
  exact (Function.mem_support.mp hu) (by simp [h0])

theorem cont_integrand {φ : ℝ → ℝ} (hφ : Continuous φ) (c : ℂ) :
    Continuous fun v : ℝ => Complex.exp (c * v) * ((φ v : ℝ) : ℂ) :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
    (Complex.continuous_ofReal.comp hφ)

theorem exists_bound {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ Icc (0:ℝ) 1, |φ v| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ.continuousOn (s := Icc (0:ℝ) 1))
  refine ⟨M, ?_, fun v hv => by simpa using hM v hv⟩
  exact (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)

theorem norm_exp_le {c : ℂ} (hc : c.re ≤ 1) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ‖Complex.exp (c * v)‖ ≤ Real.exp 1 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h : (c * v).re = c.re * v := by simp
  rw [h]
  rcases le_total c.re 0 with h0 | h0
  · nlinarith [mul_nonneg (neg_nonneg.2 h0) hv0]
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 hv1)]

theorem J_norm_le {φ : ℝ → ℝ} {M : ℝ} (hM : ∀ v ∈ Icc (0:ℝ) 1, |φ v| ≤ M) {c : ℂ} (hc : c.re ≤ 1) :
    ‖J φ c‖ ≤ Real.exp 1 * M := by
  have h : ∀ v ∈ Ι (0:ℝ) 1, ‖Complex.exp (c * v) * ((φ v : ℝ) : ℂ)‖ ≤ Real.exp 1 * M := by
    intro v hv
    rw [uIoc_of_le zero_le_one] at hv
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (norm_exp_le hc hv.1.le hv.2) (hM v ⟨hv.1.le, hv.2⟩) (abs_nonneg _)
      (Real.exp_pos 1).le
  calc ‖J φ c‖ ≤ Real.exp 1 * M * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const h
    _ = Real.exp 1 * M := by norm_num

theorem hasDerivAt_exp_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun v : ℝ => Complex.exp (c * v)) (Complex.exp (c * x) * c) x := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (c * z)) (Complex.exp (c * x) * c) (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul c).cexp
  exact h.comp_ofReal

/-- integration by parts: c·J φ c = −J φ' c when φ(0) = φ(1) = 0. -/
theorem J_ibp {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 0) (c : ℂ) :
    c * J φ c = - J (deriv φ) c := by
  have hd : Differentiable ℝ φ := (contDiff_infty_iff_deriv.mp hφ).1
  have hcd : Continuous (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2.continuous
  have key : ∫ v in (0:ℝ)..1, ((φ v : ℝ) : ℂ) * (Complex.exp (c * v) * c)
      = ((φ 1 : ℝ) : ℂ) * Complex.exp (c * (1:ℝ)) - ((φ 0 : ℝ) : ℂ) * Complex.exp (c * (0:ℝ))
        - ∫ v in (0:ℝ)..1, ((deriv φ v : ℝ) : ℂ) * Complex.exp (c * v) :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun v : ℝ => ((φ v : ℝ) : ℂ)) (u' := fun v : ℝ => ((deriv φ v : ℝ) : ℂ))
      (v := fun v : ℝ => Complex.exp (c * v)) (v' := fun v : ℝ => Complex.exp (c * v) * c)
      (fun x _ => (hd x).hasDerivAt.ofReal_comp)
      (fun x _ => hasDerivAt_exp_mul c x)
      ((Complex.continuous_ofReal.comp hcd).intervalIntegrable _ _)
      (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        continuous_const).intervalIntegrable _ _)
  have e1 : c * J φ c = ∫ v in (0:ℝ)..1, ((φ v : ℝ) : ℂ) * (Complex.exp (c * v) * c) := by
    unfold J
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun v _ => by beta_reduce; ring)
  have e2 : ∫ v in (0:ℝ)..1, ((deriv φ v : ℝ) : ℂ) * Complex.exp (c * v) = J (deriv φ) c :=
    intervalIntegral.integral_congr (fun v _ => by beta_reduce; ring)
  rw [e1, key, e2, h0, h1]
  simp

/-- two integrations by parts. -/
theorem J_ibp2 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 0)
    (h0' : deriv φ 0 = 0) (h1' : deriv φ 1 = 0) (c : ℂ) :
    c * (c * J φ c) = J (deriv (deriv φ)) c := by
  rw [J_ibp hφ h0 h1, mul_neg, J_ibp (contDiff_infty_iff_deriv.mp hφ).2 h0' h1', neg_neg]

/-- differentiation under the integral sign. -/
theorem J_hasDerivAt {φ : ℝ → ℝ} (hφ : Continuous φ) (c : ℂ) :
    HasDerivAt (J φ) (J (fun v => v * φ v) c) c := by
  obtain ⟨M, hM0, hM⟩ := exists_bound hφ
  have hφ2 : Continuous fun v : ℝ => v * φ v := continuous_id.mul hφ
  show HasDerivAt (fun z : ℂ => ∫ v in (0:ℝ)..1, Complex.exp (z * v) * ((φ v : ℝ) : ℂ))
    (∫ v in (0:ℝ)..1, Complex.exp (c * v) * ((v * φ v : ℝ) : ℂ)) c
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
    (a := 0) (b := 1)
    (F := fun (z : ℂ) (v : ℝ) => Complex.exp (z * v) * ((φ v : ℝ) : ℂ))
    (F' := fun (z : ℂ) (v : ℝ) => Complex.exp (z * v) * ((v * φ v : ℝ) : ℂ))
    (x₀ := c) (s := Metric.ball c 1) (bound := fun _ => Real.exp (‖c‖ + 1) * M)
    (Metric.ball_mem_nhds c one_pos)
    (Eventually.of_forall fun z => (cont_integrand hφ z).aestronglyMeasurable)
    ((cont_integrand hφ c).intervalIntegrable _ _)
    (cont_integrand hφ2 c).aestronglyMeasurable
    (ae_of_all _ fun v hv z hz => ?_)
    intervalIntegrable_const
    (ae_of_all _ fun v hv z hz => ?_)).2
  · rw [uIoc_of_le zero_le_one] at hv
    have hz' : ‖z‖ ≤ ‖c‖ + 1 := by
      have hzc := mem_ball_iff_norm.mp hz
      calc ‖z‖ = ‖c + (z - c)‖ := by congr 1; ring
        _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
        _ ≤ ‖c‖ + 1 := by linarith
    have h1 : ‖Complex.exp (z * v)‖ ≤ Real.exp (‖c‖ + 1) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc (z * v).re ≤ ‖z * v‖ := Complex.re_le_norm _
        _ = ‖z‖ * v := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv.1]
        _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hv.2 (norm_nonneg _)
        _ ≤ ‖c‖ + 1 := by linarith
    have h2 : ‖((v * φ v : ℝ) : ℂ)‖ ≤ M := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hv.1]
      have h3 := hM v ⟨hv.1.le, hv.2⟩
      calc v * |φ v| ≤ 1 * |φ v| := mul_le_mul_of_nonneg_right hv.2 (abs_nonneg _)
        _ ≤ M := by linarith
    show ‖Complex.exp (z * v) * ((v * φ v : ℝ) : ℂ)‖ ≤ Real.exp (‖c‖ + 1) * M
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
  · have h : HasDerivAt (fun z : ℂ => Complex.exp (z * v)) (Complex.exp (z * v) * v) z := by
      simpa using ((hasDerivAt_id z).mul_const (v:ℂ)).cexp
    have h' := h.mul_const ((φ v : ℝ) : ℂ)
    show HasDerivAt (fun z : ℂ => Complex.exp (z * v) * ((φ v : ℝ) : ℂ))
      (Complex.exp (z * v) * ((v * φ v : ℝ) : ℂ)) z
    convert h' using 1
    push_cast; ring

theorem J_differentiable {φ : ℝ → ℝ} (hφ : Continuous φ) : Differentiable ℂ (J φ) :=
  fun c => (J_hasDerivAt hφ c).differentiableAt

theorem J_continuous {φ : ℝ → ℝ} (hφ : Continuous φ) : Continuous (J φ) :=
  (J_differentiable hφ).continuous

/-- derivative along a line r ↦ a + b·r. -/
theorem J_line_hasDerivAt {φ : ℝ → ℝ} (hφ : Continuous φ) (a b : ℂ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => J φ (a + b * r)) (J (fun v => v * φ v) (a + b * r) * b) r := by
  have h1 := (J_hasDerivAt hφ (a + b * r)).comp (r:ℂ)
    (((hasDerivAt_id (r:ℂ)).const_mul b).const_add a)
  have h2 : HasDerivAt (fun z : ℂ => J φ (a + b * z))
      (J (fun v => v * φ v) (a + b * r) * (b * 1)) (r:ℂ) := h1
  rw [mul_one] at h2
  exact h2.comp_ofReal

theorem norm_exp_sub_one_le_four {z : ℂ} (hz : z.re ≤ 1) : ‖Complex.exp z - 1‖ ≤ 4 * ‖z‖ := by
  rcases le_total ‖z‖ 1 with h | h
  · have h1 := Complex.norm_exp_sub_one_le h
    linarith [norm_nonneg z]
  · have h1 : ‖Complex.exp z‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hz
    have h2 := norm_sub_le (Complex.exp z) 1
    have h3 := Real.exp_one_lt_three
    rw [norm_one] at h2
    linarith

/-- ‖e^{−ct}·J φ c − 1‖ ≤ 4G‖c‖ when ∫₀¹ φ = 1 (used with t = 0 and t = 1). -/
theorem J_shift_sub_le {φ : ℝ → ℝ} (hφ : Continuous φ) {G : ℝ}
    (hG : ∀ v ∈ Icc (0:ℝ) 1, |φ v| ≤ G) (hint : ∫ v in (0:ℝ)..1, φ v = 1) (c : ℂ) (t : ℝ)
    (ht : ∀ v ∈ Icc (0:ℝ) 1, (c * ((v:ℂ) - t)).re ≤ 1 ∧ |v - t| ≤ 1) :
    ‖Complex.exp (-(c * t)) * J φ c - 1‖ ≤ 4 * G * ‖c‖ := by
  have cont1 : Continuous fun v : ℝ => Complex.exp (c * ((v:ℂ) - t)) * ((φ v : ℝ) : ℂ) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.sub continuous_const))).mul (Complex.continuous_ofReal.comp hφ)
  have cont2 : Continuous fun v : ℝ => ((φ v : ℝ) : ℂ) := Complex.continuous_ofReal.comp hφ
  have h1 : (∫ v in (0:ℝ)..1, ((φ v : ℝ) : ℂ)) = 1 := by
    rw [intervalIntegral.integral_ofReal, hint]; simp
  have h2 : Complex.exp (-(c * t)) * J φ c
      = ∫ v in (0:ℝ)..1, Complex.exp (c * ((v:ℂ) - t)) * ((φ v : ℝ) : ℂ) := by
    unfold J
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun v _ => ?_)
    beta_reduce
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have h3 : ∫ v in (0:ℝ)..1, (Complex.exp (c * ((v:ℂ) - t)) - 1) * ((φ v : ℝ) : ℂ)
      = (∫ v in (0:ℝ)..1, Complex.exp (c * ((v:ℂ) - t)) * ((φ v : ℝ) : ℂ))
        - ∫ v in (0:ℝ)..1, ((φ v : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (cont1.intervalIntegrable _ _) (cont2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr (fun v _ => by beta_reduce; ring)
  have hJ : Complex.exp (-(c * t)) * J φ c - 1
      = ∫ v in (0:ℝ)..1, (Complex.exp (c * ((v:ℂ) - t)) - 1) * ((φ v : ℝ) : ℂ) := by
    rw [h3, h1, h2]
  have hb : ∀ v ∈ Ι (0:ℝ) 1,
      ‖(Complex.exp (c * ((v:ℂ) - t)) - 1) * ((φ v : ℝ) : ℂ)‖ ≤ 4 * G * ‖c‖ := by
    intro v hv
    rw [uIoc_of_le zero_le_one] at hv
    have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hv.1.le, hv.2⟩
    obtain ⟨hre, habs⟩ := ht v hv'
    have h4 := norm_exp_sub_one_le_four hre
    have h5 : ‖c * ((v:ℂ) - t)‖ ≤ ‖c‖ := by
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc ‖c‖ * |v - t| ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left habs (norm_nonneg _)
        _ = ‖c‖ := mul_one _
    have h6 := hG v hv'
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖Complex.exp (c * ((v:ℂ) - t)) - 1‖ * |φ v| ≤ (4 * ‖c‖) * G :=
          mul_le_mul (h4.trans (by linarith)) h6 (abs_nonneg _) (by positivity)
      _ = 4 * G * ‖c‖ := by ring
  rw [hJ]
  calc ‖∫ v in (0:ℝ)..1, (Complex.exp (c * ((v:ℂ) - t)) - 1) * ((φ v : ℝ) : ℂ)‖
      ≤ 4 * G * ‖c‖ * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hb
    _ = 4 * G * ‖c‖ := by norm_num

/-! ## 3. The profile negDW = −W' -/

theorem negDW_smooth : ContDiff ℝ ∞ negDW := deriv_cutW_smooth.neg
theorem negDW_continuous : Continuous negDW := negDW_smooth.continuous
theorem negDW_nonneg (v : ℝ) : 0 ≤ negDW v := neg_deriv_cutW_nonneg v
theorem negDW_zero : negDW 0 = 0 := by unfold negDW; rw [deriv_cutW_of_nonpos le_rfl, neg_zero]
theorem negDW_one : negDW 1 = 0 := by unfold negDW; rw [deriv_cutW_of_ge le_rfl, neg_zero]
theorem integral_negDW : ∫ v in (0:ℝ)..1, negDW v = 1 := integral_neg_deriv_cutW
theorem deriv_negDW (v : ℝ) : deriv negDW v = -(deriv (deriv cutW) v) :=
  ((deriv_cutW_differentiable v).hasDerivAt.neg).deriv
theorem deriv_negDW_zero : deriv negDW 0 = 0 := by rw [deriv_negDW, deriv2_cutW_of_nonpos le_rfl, neg_zero]
theorem deriv_negDW_one : deriv negDW 1 = 0 := by rw [deriv_negDW, deriv2_cutW_of_ge le_rfl, neg_zero]

end Cutoffs

open Cutoffs

/-! ## 4. The interface statements -/

theorem testK_smooth : Iface.B_testK_smooth := by
  unfold Iface.B_testK_smooth
  intro y δ hδ
  constructor
  · have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by first | exact_mod_cast (le_top : (2:ℕ∞) ≤ ⊤) | simp | norm_num | decide
    have h1 : ContDiff ℝ 2 cutLow := cutLow_smooth.of_le h2le
    have h2 : ContDiff ℝ 2 cutW := cutW_smooth.of_le h2le
    have h : ContDiff ℝ 2 (fun u : ℝ => cutLow u * Real.exp (u / 2) * cutW ((u - y) / δ)) :=
      (h1.mul (Real.contDiff_exp.comp (contDiff_id.div_const 2))).mul
        (h2.comp ((contDiff_id.sub contDiff_const).div_const δ))
    exact Complex.ofRealCLM.contDiff.comp h
  · apply HasCompactSupport.intro (isCompact_Icc (a := (1 / 4 : ℝ)) (b := y + δ))
    intro u hu
    simp only [mem_Icc, not_and_or, not_le] at hu
    unfold testK
    rcases hu with hu | hu
    · rw [cutLow_of_le hu.le]; simp
    · rw [cutW_of_ge (v := (u - y) / δ) (by rw [le_div_iff₀ hδ]; linarith)]; simp

theorem omega_bounds : Iface.B_omega_bounds := by
  unfold Iface.B_omega_bounds
  obtain ⟨G, hG0, hG⟩ := exists_bound negDW_continuous
  obtain ⟨G1, hG10, hG1⟩ := exists_bound (contDiff_infty_iff_deriv.mp negDW_smooth).2.continuous
  obtain ⟨L1, hL10, hL1⟩ := exists_bound deriv_cutLow_continuous
  obtain ⟨L2, hL20, hL2⟩ := exists_bound deriv2_cutLow_smooth.continuous
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨Real.exp 1 * G + 4 * G + Real.exp 1 * G1 + Real.exp 1 * L1 + Real.exp 1 * L2, ?_⟩
  intro δ hδ hδ1 s hs0 hs1
  set c : ℂ := s * δ with hc
  have hcre : c.re = s.re * δ := by simp [hc]
  have hcre0 : 0 ≤ c.re := by rw [hcre]; exact mul_nonneg hs0 hδ.le
  have hcre1 : c.re ≤ 1 := by rw [hcre]; nlinarith
  have hcn : ‖c‖ = δ * ‖s‖ := by
    rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, mul_comm]
  have hom : omega δ s = J negDW c := rfl
  have hA := mul_nonneg he.le hG0
  have hB := mul_nonneg he.le hG10
  have hC := mul_nonneg he.le hL10
  have hD := mul_nonneg he.le hL20
  have hds : 0 ≤ δ * ‖s‖ := mul_nonneg hδ.le (norm_nonneg _)
  rw [hom]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := J_norm_le hG hcre1
    linarith
  · have h := J_shift_sub_le negDW_continuous hG integral_negDW c 0 (fun v hv => by
      refine ⟨?_, ?_⟩
      · have : (c * ((v:ℂ) - (0:ℝ))).re = c.re * v := by simp
        rw [this]; nlinarith [hv.1, hv.2]
      · rw [sub_zero, abs_of_nonneg hv.1]; exact hv.2)
    have h' : ‖J negDW c - 1‖ ≤ 4 * G * ‖c‖ := by simpa using h
    rw [hcn] at h'
    calc ‖J negDW c - 1‖ ≤ 4 * G * (δ * ‖s‖) := h'
      _ ≤ (Real.exp 1 * G + 4 * G + Real.exp 1 * G1 + Real.exp 1 * L1 + Real.exp 1 * L2)
            * (δ * ‖s‖) := mul_le_mul_of_nonneg_right (by linarith) hds
      _ = _ := by ring
  · have h := J_ibp negDW_smooth negDW_zero negDW_one c
    have h' : ‖J negDW c‖ * (δ * ‖s‖) = ‖J (deriv negDW) c‖ := by
      rw [← hcn, mul_comm, ← norm_mul, h, norm_neg]
    rw [h']
    have := J_norm_le hG1 hcre1
    linarith
  · have h := J_shift_sub_le negDW_continuous hG integral_negDW c 1 (fun v hv => by
      refine ⟨?_, ?_⟩
      · have : (c * ((v:ℂ) - (1:ℝ))).re = c.re * (v - 1) := by simp
        rw [this]; nlinarith [hv.1, hv.2]
      · rw [abs_le]; constructor <;> linarith [hv.1, hv.2])
    have h' : ‖Complex.exp (-c) * J negDW c - 1‖ ≤ 4 * G * ‖c‖ := by simpa using h
    rw [hcn] at h'
    calc ‖Complex.exp (-c) * J negDW c - 1‖ ≤ 4 * G * (δ * ‖s‖) := h'
      _ ≤ (Real.exp 1 * G + 4 * G + Real.exp 1 * G1 + Real.exp 1 * L1 + Real.exp 1 * L2)
            * (δ * ‖s‖) := mul_le_mul_of_nonneg_right (by linarith) hds
      _ = _ := by ring
  · rw [kappa0_eq]
    have h := J_ibp deriv_cutLow_smooth (deriv_cutLow_of_le (by norm_num))
      (deriv_cutLow_of_ge (by norm_num)) s
    have h' : ‖J (deriv cutLow) s‖ * ‖s‖ = ‖J (deriv (deriv cutLow)) s‖ := by
      rw [mul_comm, ← norm_mul, h, norm_neg]
    have h1 := J_norm_le hL1 hs1
    have h2 := J_norm_le hL2 hs1
    rw [mul_add, mul_one, h']
    linarith


/-! ## 5. Extras for the Γ-term and Fourier files -/

namespace Cutoffs

/-- the profile v·(−W'(v)) -/
def vNegDW (v : ℝ) : ℝ := v * negDW v

theorem vNegDW_smooth : ContDiff ℝ ∞ vNegDW := contDiff_id.mul negDW_smooth
theorem vNegDW_zero : vNegDW 0 = 0 := by simp [vNegDW]
theorem vNegDW_one : vNegDW 1 = 0 := by simp [vNegDW, negDW_one]
theorem vNegDW_hasDerivAt (v : ℝ) : HasDerivAt vNegDW (1 * negDW v + v * deriv negDW v) v :=
  (hasDerivAt_id v).mul ((contDiff_infty_iff_deriv.mp negDW_smooth).1 v).hasDerivAt
theorem deriv_vNegDW_zero : deriv vNegDW 0 = 0 := by
  rw [(vNegDW_hasDerivAt 0).deriv, negDW_zero]; ring
theorem deriv_vNegDW_one : deriv vNegDW 1 = 0 := by
  rw [(vNegDW_hasDerivAt 1).deriv, negDW_one, deriv_negDW_one]; ring

/-- the profile u·cutLow'(u) -/
def uDL (u : ℝ) : ℝ := u * deriv cutLow u

theorem uDL_smooth : ContDiff ℝ ∞ uDL := contDiff_id.mul deriv_cutLow_smooth
theorem uDL_zero : uDL 0 = 0 := by simp [uDL]
theorem uDL_one : uDL 1 = 0 := by
  unfold uDL; rw [deriv_cutLow_of_ge (by norm_num), mul_zero]

/-- ω_δ is entire, with derivative ∫₀¹ δv·e^{sδv}(−W'(v)) dv. -/
theorem omega_hasDerivAt (δ : ℝ) (s : ℂ) : HasDerivAt (omega δ) (J vNegDW (s * δ) * δ) s := by
  have h1 := (J_hasDerivAt negDW_continuous (s * δ)).comp s ((hasDerivAt_id s).mul_const (δ:ℂ))
  have h2 : HasDerivAt (omega δ) (J vNegDW (s * δ) * (1 * δ)) s := h1
  rw [one_mul] at h2
  exact h2

theorem omega_differentiable (δ : ℝ) : Differentiable ℂ (omega δ) :=
  fun s => (omega_hasDerivAt δ s).differentiableAt
theorem omega_continuous (δ : ℝ) : Continuous (omega δ) := (omega_differentiable δ).continuous

theorem kappa0_eq' : kappa0 = J (deriv cutLow) := funext kappa0_eq
theorem kappa0_hasDerivAt (s : ℂ) : HasDerivAt kappa0 (J uDL s) s := by
  rw [kappa0_eq']; exact J_hasDerivAt deriv_cutLow_continuous s
theorem kappa0_differentiable : Differentiable ℂ kappa0 :=
  fun s => (kappa0_hasDerivAt s).differentiableAt
theorem kappa0_continuous : Continuous kappa0 := kappa0_differentiable.continuous

theorem omega_zero (δ : ℝ) : omega δ 0 = 1 := by
  have h : omega δ 0 = ∫ v in (0:ℝ)..1, ((negDW v : ℝ) : ℂ) := by
    rw [omega_eq]; unfold J
    exact intervalIntegral.integral_congr (fun v _ => by simp)
  rw [h, intervalIntegral.integral_ofReal, integral_negDW]; simp

theorem omega_one_eq (δ : ℝ) :
    omega δ 1 = ((∫ v in (0:ℝ)..1, Real.exp (δ * v) * negDW v : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal]
  unfold omega
  refine intervalIntegral.integral_congr (fun v _ => ?_)
  simp only [one_mul, negDW, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]

/-- ω_δ(1) is real. -/
theorem omega_one_im (δ : ℝ) : (omega δ 1).im = 0 := by
  rw [omega_one_eq]; exact Complex.ofReal_im _

/-- ω_δ(1) ≥ 1. -/
theorem omega_one_re_ge {δ : ℝ} (hδ : 0 ≤ δ) : 1 ≤ (omega δ 1).re := by
  rw [omega_one_eq, Complex.ofReal_re]
  calc (1:ℝ) = ∫ v in (0:ℝ)..1, negDW v := integral_negDW.symm
    _ ≤ ∫ v in (0:ℝ)..1, Real.exp (δ * v) * negDW v := by
      apply intervalIntegral.integral_mono_on zero_le_one (negDW_continuous.intervalIntegrable _ _)
        ((Continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
          negDW_continuous).intervalIntegrable _ _)
      intro v hv
      have h1 : 1 ≤ Real.exp (δ * v) := Real.one_le_exp (mul_nonneg hδ hv.1)
      show negDW v ≤ Real.exp (δ * v) * negDW v
      nlinarith [negDW_nonneg v]

/-- r-derivative of ω_δ(σ + ir): bounded by C·δ and by C/(δ r²), uniformly in 0 < δ ≤ 1, 0 ≤ σ ≤ 1. -/
theorem omega_line_deriv : ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ r : ℝ,
    ∃ D : ℂ, HasDerivAt (fun r : ℝ => omega δ ((σ:ℂ) + Complex.I * r)) D r ∧
      ‖D‖ ≤ C * δ ∧ ‖D‖ * (δ * r ^ 2) ≤ C := by
  obtain ⟨H0, hH00, hH0⟩ := exists_bound vNegDW_smooth.continuous
  obtain ⟨H2, hH20, hH2⟩ := exists_bound
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp vNegDW_smooth).2).2.continuous
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hA := mul_nonneg he.le hH00
  have hB := mul_nonneg he.le hH20
  refine ⟨Real.exp 1 * H0 + Real.exp 1 * H2, ?_⟩
  intro δ hδ hδ1 σ hσ0 hσ1 r
  have hfun : (fun r : ℝ => omega δ ((σ:ℂ) + Complex.I * r))
      = fun r : ℝ => J negDW ((σ:ℂ) * δ + Complex.I * δ * r) := by
    funext r; rw [omega_eq]; congr 1; ring
  have hD := J_line_hasDerivAt negDW_continuous ((σ:ℂ) * δ) (Complex.I * δ) r
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (σ:ℂ) * δ + Complex.I * δ * r := ⟨_, rfl⟩
  rw [← hc] at hD
  have hre : c.re = σ * δ := by simp [hc]
  have him : c.im = δ * r := by simp [hc]
  have hcre1 : c.re ≤ 1 := by
    rw [hre]
    have := mul_le_mul hσ1 hδ1 hδ.le zero_le_one
    linarith
  have hJ0 := norm_nonneg (J vNegDW c)
  have hn : ‖J vNegDW c * (Complex.I * δ)‖ = ‖J vNegDW c‖ * δ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hδ]
  have hb0 := J_norm_le hH0 hcre1 (φ := vNegDW)
  refine ⟨J vNegDW c * (Complex.I * δ), ?_, ?_, ?_⟩
  · rw [hfun]; exact hD
  · rw [hn]
    exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
  · rw [hn]
    have hsq : (δ * r) ^ 2 ≤ ‖c‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      nlinarith [mul_self_nonneg (σ * δ)]
    have hk := J_ibp2 vNegDW_smooth vNegDW_zero vNegDW_one deriv_vNegDW_zero deriv_vNegDW_one c
    have hk' : ‖c‖ ^ 2 * ‖J vNegDW c‖ = ‖J (deriv (deriv vNegDW)) c‖ := by
      rw [← hk, norm_mul, norm_mul]; ring
    have hb := J_norm_le hH2 hcre1
    calc ‖J vNegDW c‖ * δ * (δ * r ^ 2) = (δ * r) ^ 2 * ‖J vNegDW c‖ := by ring
      _ ≤ ‖c‖ ^ 2 * ‖J vNegDW c‖ := mul_le_mul_of_nonneg_right hsq hJ0
      _ = ‖J (deriv (deriv vNegDW)) c‖ := hk'
      _ ≤ Real.exp 1 * H0 + Real.exp 1 * H2 := by linarith

/-- the case σ = 1/2, in the form used for the Γ-term. -/
theorem omega_half_line_deriv : ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ r : ℝ,
    ∃ D : ℂ, HasDerivAt (fun r : ℝ => omega δ (1 / 2 + Complex.I * r)) D r ∧
      ‖D‖ ≤ C * δ ∧ ‖D‖ * (δ * r ^ 2) ≤ C := by
  obtain ⟨C, hC⟩ := omega_line_deriv
  refine ⟨C, fun δ hδ hδ1 r => ?_⟩
  have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [e]
  exact hC δ hδ hδ1 (1 / 2) (by norm_num) (by norm_num) r

/-- κ₀(σ + ir) and its r-derivative are ≤ C/(1+|r|), uniformly in 0 ≤ σ ≤ 1. -/
theorem kappa0_line : ∃ C : ℝ, ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ r : ℝ,
    ‖kappa0 ((σ:ℂ) + Complex.I * r)‖ * (1 + |r|) ≤ C ∧
    ∃ D : ℂ, HasDerivAt (fun r : ℝ => kappa0 ((σ:ℂ) + Complex.I * r)) D r ∧
      ‖D‖ * (1 + |r|) ≤ C := by
  obtain ⟨C0, hC0⟩ := omega_bounds
  obtain ⟨K0, hK00, hK0⟩ := exists_bound uDL_smooth.continuous
  obtain ⟨K1, hK10, hK1⟩ := exists_bound (contDiff_infty_iff_deriv.mp uDL_smooth).2.continuous
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hA := mul_nonneg he.le hK00
  have hB := mul_nonneg he.le hK10
  refine ⟨|C0| + Real.exp 1 * K0 + Real.exp 1 * K1, ?_⟩
  intro σ hσ0 hσ1 r
  have hD := J_line_hasDerivAt deriv_cutLow_continuous (σ:ℂ) Complex.I r
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (σ:ℂ) + Complex.I * r := ⟨_, rfl⟩
  rw [← hs] at hD ⊢
  have hre : s.re = σ := by simp [hs]
  have him : s.im = r := by simp [hs]
  have hr : |r| ≤ ‖s‖ := by rw [← him]; exact Complex.abs_im_le_norm s
  constructor
  · have h := (hC0 1 one_pos le_rfl s (by rw [hre]; exact hσ0) (by rw [hre]; exact hσ1)).2.2.2.2
    have h0 := norm_nonneg (kappa0 s)
    calc ‖kappa0 s‖ * (1 + |r|) ≤ ‖kappa0 s‖ * (1 + ‖s‖) :=
          mul_le_mul_of_nonneg_left (by linarith) h0
      _ ≤ C0 := h
      _ ≤ |C0| + Real.exp 1 * K0 + Real.exp 1 * K1 := by linarith [le_abs_self C0]
  · refine ⟨J uDL s * Complex.I, ?_, ?_⟩
    · rw [kappa0_eq', hs]; exact (hs ▸ hD)
    · rw [norm_mul, Complex.norm_I, mul_one]
      have hk := J_ibp uDL_smooth uDL_zero uDL_one s
      have hk' : ‖J uDL s‖ * ‖s‖ = ‖J (deriv uDL) s‖ := by
        rw [mul_comm, ← norm_mul, hk, norm_neg]
      have h1 := J_norm_le hK0 (by rw [hre]; exact hσ1 : s.re ≤ 1)
      have h2 := J_norm_le hK1 (by rw [hre]; exact hσ1 : s.re ≤ 1)
      have h0 := norm_nonneg (J uDL s)
      calc ‖J uDL s‖ * (1 + |r|) ≤ ‖J uDL s‖ * (1 + ‖s‖) :=
            mul_le_mul_of_nonneg_left (by linarith) h0
        _ = ‖J uDL s‖ + ‖J (deriv uDL) s‖ := by rw [mul_add, mul_one, hk']
        _ ≤ |C0| + Real.exp 1 * K0 + Real.exp 1 * K1 := by linarith [abs_nonneg C0]

/-- the case σ = 1/2. -/
theorem kappa0_half_line : ∃ C : ℝ, ∀ r : ℝ,
    ‖kappa0 (1 / 2 + Complex.I * r)‖ * (1 + |r|) ≤ C ∧
    ∃ D : ℂ, HasDerivAt (fun r : ℝ => kappa0 (1 / 2 + Complex.I * r)) D r ∧
      ‖D‖ * (1 + |r|) ≤ C := by
  obtain ⟨C, hC⟩ := kappa0_line
  refine ⟨C, fun r => ?_⟩
  have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [e]
  exact hC (1 / 2) (by norm_num) (by norm_num) r

end Cutoffs

end ChebyshevBias
