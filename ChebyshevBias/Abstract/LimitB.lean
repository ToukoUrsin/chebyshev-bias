/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
LimitB.lean — abstract limiting-distribution theorem, route B:
tightness + uniqueness of cluster points through bounded Lipschitz test functions
(no characteristic functions).

Main result: ChebyshevBias.hasLimitingDistribution_of_b2Approx.
-/
import ChebyshevBias.Defs

set_option linter.all false

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

namespace ChebyshevBias
namespace LimitB

/-- If m is within ε (eventually) of a convergent function for every ε > 0, then m converges. -/
lemma exists_tendsto_of_approx {m : ℝ → ℝ}
    (h : ∀ ε > 0, ∃ (g : ℝ → ℝ) (L : ℝ), Tendsto g atTop (𝓝 L) ∧
      ∀ᶠ Y in atTop, |m Y - g Y| ≤ ε) :
    ∃ L, Tendsto m atTop (𝓝 L) := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨g, L, hg, hmg⟩ := h (ε / 5) (by positivity)
  have h1 : ∀ᶠ Y in atTop, |g Y - L| < ε / 5 := by
    have := (Metric.tendsto_nhds.mp hg) (ε / 5) (by positivity)
    simpa [Real.dist_eq] using this
  refine ⟨m '' {Y | |m Y - g Y| ≤ ε / 5 ∧ |g Y - L| < ε / 5}, image_mem_map (hmg.and h1), ?_⟩
  rintro _ ⟨Y, ⟨a1, a2⟩, rfl⟩ _ ⟨Y', ⟨b1, b2⟩, rfl⟩
  rw [Real.dist_eq, abs_lt]
  rw [abs_le] at a1 b1
  rw [abs_lt] at a2 b2
  constructor <;> linarith

/-! ### Complex trigonometric polynomials on the real line and their means -/

/-- The character y ↦ e^{i l y}. -/
noncomputable def ee (l : ℝ) : ℝ → ℂ := fun y => Complex.exp ((l : ℂ) * Complex.I * (y : ℂ))

lemma ee_mul (l m : ℝ) : ee l * ee m = ee (l + m) := by
  funext y
  simp only [ee, Pi.mul_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ee_zero : ee 0 = 1 := by
  funext y
  simp [ee]

/-- Complex trigonometric polynomials: the span of the characters. -/
noncomputable abbrev TP : Submodule ℂ (ℝ → ℂ) := Submodule.span ℂ (Set.range ee)

lemma TP_mul {f g : ℝ → ℂ} (hf : f ∈ TP) (hg : g ∈ TP) : f * g ∈ TP := by
  have h : f * g ∈ TP * TP := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨l, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
  exact ⟨l + m, (ee_mul l m).symm⟩

lemma mean_ee (l : ℝ) : ∃ L : ℂ,
    Tendsto (fun Y : ℝ => (1 / (Y : ℂ)) * ∫ y in (0:ℝ)..Y, ee l y) atTop (𝓝 L) := by
  by_cases hl : l = 0
  · refine ⟨1, ?_⟩
    subst hl
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with Y hY
    have : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    simp [ee, this]
  · refine ⟨0, ?_⟩
    have hc : (l : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hl) Complex.I_ne_zero
    have hlpos : 0 < |l| := abs_pos.mpr hl
    have hn : ∀ t : ℝ, ‖Complex.exp ((l : ℂ) * Complex.I * (t : ℂ))‖ = 1 := fun t => by
      have : (l : ℂ) * Complex.I * (t : ℂ) = ((l * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun Y : ℝ => 2 / |l| * Y⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 / |l|)).mul tendsto_inv_atTop_zero
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [eventually_gt_atTop 0] with Y hY
    simp only [ee]
    rw [integral_exp_mul_complex hc]
    have hAB : ‖Complex.exp ((l : ℂ) * Complex.I * (Y : ℂ)) -
        Complex.exp ((l : ℂ) * Complex.I * ((0 : ℝ) : ℂ))‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [hn, hn]; norm_num
    simp only [norm_mul, norm_div, norm_one, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hY]
    calc 1 / Y * (‖Complex.exp ((l : ℂ) * Complex.I * (Y : ℂ)) -
          Complex.exp ((l : ℂ) * Complex.I * ((0 : ℝ) : ℂ))‖ / |l|) ≤ 1 / Y * (2 / |l|) := by
          gcongr
      _ = 2 / |l| * Y⁻¹ := by ring

lemma mean_TP {g : ℝ → ℂ} (hg : g ∈ TP) : Continuous g ∧ ∃ L : ℂ,
    Tendsto (fun Y : ℝ => (1 / (Y : ℂ)) * ∫ y in (0:ℝ)..Y, g y) atTop (𝓝 L) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨l, rfl⟩ := hg
    exact ⟨by unfold ee; fun_prop, mean_ee l⟩
  | zero => exact ⟨continuous_const, 0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨cf, Lf, hLf⟩ := hf
    obtain ⟨cg, Lg, hLg⟩ := hg
    refine ⟨cf.add cg, Lf + Lg, ?_⟩
    refine (hLf.add hLg).congr fun Y => ?_
    simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
      mul_add]
  | smul c f _ hf =>
    obtain ⟨cf, Lf, hLf⟩ := hf
    refine ⟨cf.const_smul c, c * Lf, ?_⟩
    refine (hLf.const_mul c).congr fun Y => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul]
    ring

lemma mean_real_of_TP {g : ℝ → ℝ} (hg : (fun y => ((g y : ℝ) : ℂ)) ∈ TP) :
    ∃ L : ℝ, Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0:ℝ)..Y, g y) atTop (𝓝 L) := by
  obtain ⟨-, L, hL⟩ := mean_TP hg
  refine ⟨L.re, ?_⟩
  refine ((Complex.continuous_re.tendsto L).comp hL).congr fun Y => ?_
  simp only [Function.comp_apply]
  rw [intervalIntegral.integral_ofReal]
  generalize (∫ y in (0:ℝ)..Y, g y) = J
  rw [show (1 / (Y : ℂ)) * (J : ℂ) = ((1 / Y * J : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]

lemma cos_mem (w : ℝ) : (fun y : ℝ => ((Real.cos (w * y) : ℝ) : ℂ)) ∈ TP := by
  have : (fun y : ℝ => ((Real.cos (w * y) : ℝ) : ℂ)) = (1 / 2 : ℂ) • ee w + (1 / 2 : ℂ) • ee (-w) := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ee, Complex.ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨-w, rfl⟩))

lemma sin_mem (w : ℝ) : (fun y : ℝ => ((Real.sin (w * y) : ℝ) : ℂ)) ∈ TP := by
  have : (fun y : ℝ => ((Real.sin (w * y) : ℝ) : ℂ)) =
      (-Complex.I / 2 : ℂ) • ee w + (Complex.I / 2 : ℂ) • ee (-w) := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ee, Complex.ofReal_sin, Complex.sin]
    push_cast
    ring_nf
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨-w, rfl⟩))

/-! ### Real vector-valued trigonometric polynomials -/

lemma trigPoly_coord_mem {n r : ℕ} (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) (i : Fin r) :
    (fun y : ℝ => ((trigPoly ω a b y i : ℝ) : ℂ)) ∈ TP := by
  have : (fun y : ℝ => ((trigPoly ω a b y i : ℝ) : ℂ)) =
      ∑ k, (((a k i : ℝ) : ℂ) • (fun y : ℝ => ((Real.cos (ω k * y) : ℝ) : ℂ)) +
        ((b k i : ℝ) : ℂ) • (fun y : ℝ => ((Real.sin (ω k * y) : ℝ) : ℂ))) := by
    funext y
    simp only [trigPoly, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]
  exact Submodule.sum_mem _ fun k _ =>
    add_mem (Submodule.smul_mem _ _ (cos_mem _)) (Submodule.smul_mem _ _ (sin_mem _))

lemma trigPoly_continuous {n r : ℕ} (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) :
    Continuous (trigPoly ω a b) := by
  have : trigPoly ω a b =
      fun y => ∑ k, (Real.cos (ω k * y) • a k + Real.sin (ω k * y) • b k) := by
    funext y; rfl
  rw [this]
  fun_prop

lemma trigPoly_norm_le {n r : ℕ} (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) (y : ℝ) :
    ‖trigPoly ω a b y‖ ≤ ∑ k, (‖a k‖ + ‖b k‖) := by
  unfold trigPoly
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((Real.norm_eq_abs _).le.trans (Real.abs_cos_le_one _))
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((Real.norm_eq_abs _).le.trans (Real.abs_sin_le_one _))

/-- The mean of a continuous function of a trigonometric polynomial exists
(Stone–Weierstrass on a closed ball containing the range). -/
lemma mean_comp_trigPoly {n r : ℕ} (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ))
    {f : (Fin r → ℝ) → ℝ} (hf : Continuous f) :
    ∃ L : ℝ, Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0:ℝ)..Y, f (trigPoly ω a b y))
      atTop (𝓝 L) := by
  have hPc : Continuous (trigPoly ω a b) := trigPoly_continuous ω a b
  have hPn : ∀ y, trigPoly ω a b y ∈
      Metric.closedBall (0 : Fin r → ℝ) (∑ k, (‖a k‖ + ‖b k‖)) := fun y => by
    simpa using trigPoly_norm_le ω a b y
  haveI : CompactSpace (Metric.closedBall (0 : Fin r → ℝ) (∑ k, (‖a k‖ + ‖b k‖))) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let X := Metric.closedBall (0 : Fin r → ℝ) (∑ k, (‖a k‖ + ‖b k‖))
  let Q : ℝ → X := fun y => ⟨trigPoly ω a b y, hPn y⟩
  have hQc : Continuous Q := hPc.subtype_mk _
  let A : Subalgebra ℝ C(X, ℝ) :=
    { carrier := {s | (fun y : ℝ => ((s (Q y) : ℝ) : ℂ)) ∈ TP}
      mul_mem' := fun {s t} hs ht => by
        have := TP_mul hs ht
        show (fun y : ℝ => (((s * t) (Q y) : ℝ) : ℂ)) ∈ TP
        convert this using 1
        funext y
        simp
      add_mem' := fun {s t} hs ht => by
        have := Submodule.add_mem TP (show (fun y : ℝ => ((s (Q y) : ℝ) : ℂ)) ∈ TP from hs)
          (show (fun y : ℝ => ((t (Q y) : ℝ) : ℂ)) ∈ TP from ht)
        show (fun y : ℝ => (((s + t) (Q y) : ℝ) : ℂ)) ∈ TP
        convert this using 1
        funext y
        simp
      algebraMap_mem' := fun c => by
        have : (fun y : ℝ => (((algebraMap ℝ C(X, ℝ) c) (Q y) : ℝ) : ℂ)) = (c : ℂ) • ee 0 := by
          funext y
          simp [ee_zero]
        show (fun y : ℝ => (((algebraMap ℝ C(X, ℝ) c) (Q y) : ℝ) : ℂ)) ∈ TP
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩) }
  have hA : A.SeparatesPoints := by
    intro x y hxy
    have : ∃ i, x.1 i ≠ y.1 i := by
      by_contra hcon
      push Not at hcon
      exact hxy (Subtype.ext (funext hcon))
    obtain ⟨i, hi⟩ := this
    let s : C(X, ℝ) := ⟨fun x => x.1 i, (continuous_apply i).comp continuous_subtype_val⟩
    refine ⟨s, ⟨s, ?_, rfl⟩, hi⟩
    show (fun y : ℝ => ((s (Q y) : ℝ) : ℂ)) ∈ TP
    exact trigPoly_coord_mem ω a b i
  apply exists_tendsto_of_approx
  intro ε hε
  obtain ⟨⟨s, hs⟩, hsf⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hA
      (fun x : X => f x.1) (hf.comp continuous_subtype_val) ε hε
  obtain ⟨L, hL⟩ := mean_real_of_TP (g := fun y => s (Q y)) hs
  refine ⟨_, L, hL, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with Y hY
  have hc1 : Continuous fun y => f (trigPoly ω a b y) := hf.comp hPc
  have hc2 : Continuous fun y => s (Q y) := s.continuous.comp hQc
  rw [← mul_sub, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / Y)]
  have hb : ‖∫ y in (0:ℝ)..Y, (f (trigPoly ω a b y) - s (Q y))‖ ≤ ε * |Y - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => ?_
    calc ‖f (trigPoly ω a b y) - s (Q y)‖ = ‖s (Q y) - f (trigPoly ω a b y)‖ := norm_sub_rev _ _
      _ ≤ ε := (hsf (Q y)).le
  rw [sub_zero, abs_of_pos hY, Real.norm_eq_abs] at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  field_simp

/-! ### Bounded Lipschitz test functions along F -/

lemma intervalIntegrable_of_bound {g : ℝ → ℝ} {Y C : ℝ} (hY : 0 ≤ Y) (hg : Measurable g)
    (hb : ∀ y ∈ Set.Icc (0:ℝ) Y, ‖g y‖ ≤ C) : IntervalIntegrable g volume 0 Y := by
  refine (intervalIntegrable_const (c := C)).mono_fun' hg.aestronglyMeasurable ?_
  rw [Set.uIoc_of_le hY]
  exact (ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall fun y hy => hb y (Set.Ioc_subset_Icc_self hy))

section
variable {r : ℕ} {F : ℝ → (Fin r → ℝ)}

lemma sq_sub_intervalIntegrable (hF : Measurable F)
    (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C) {n : ℕ}
    (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) {Y : ℝ} (hY : 0 ≤ Y) :
    IntervalIntegrable (fun y => ‖F y - trigPoly ω a b y‖ ^ 2) volume 0 Y := by
  obtain ⟨C, hC⟩ := hloc Y
  refine intervalIntegrable_of_bound hY
    ((hF.sub (trigPoly_continuous ω a b).measurable).norm.pow_const 2)
    (C := (C + ∑ k, (‖a k‖ + ‖b k‖)) ^ 2) fun y hy => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (hC y hy) (trigPoly_norm_le ω a b y))) 2

lemma sq_intervalIntegrable (hF : Measurable F)
    (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C) {Y : ℝ} (hY : 0 ≤ Y) :
    IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume 0 Y := by
  obtain ⟨C, hC⟩ := hloc Y
  refine intervalIntegrable_of_bound hY (hF.norm.pow_const 2) (C := C ^ 2) fun y hy => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC y hy) 2

/-- The means of a bounded Lipschitz function along a B²-approximable F converge. -/
lemma mean_lipschitz (hF : Measurable F)
    (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C) (h : B2Approx F)
    (f : (Fin r → ℝ) →ᵇ ℝ) {K : NNReal} (hK : LipschitzWith K f) :
    ∃ L : ℝ, Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0:ℝ)..Y, f (F y)) atTop (𝓝 L) := by
  apply exists_tendsto_of_approx
  intro ε hε
  have hK0 : (0:ℝ) ≤ K := K.coe_nonneg
  obtain ⟨η, hηpos, hKη⟩ : ∃ η : ℝ, 0 < η ∧ (K:ℝ) * η ≤ ε := by
    refine ⟨ε / (K + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨n, ω, a, b, Y₀, hY₀⟩ := h (η ^ 2) (by positivity)
  obtain ⟨L, hL⟩ := mean_comp_trigPoly ω a b f.continuous
  refine ⟨_, L, hL, ?_⟩
  filter_upwards [eventually_ge_atTop Y₀, eventually_gt_atTop 0] with Y hY hYpos
  have hPc : Continuous (trigPoly ω a b) := trigPoly_continuous ω a b
  have hfF : IntervalIntegrable (fun y => f (F y)) volume 0 Y :=
    intervalIntegrable_of_bound hYpos.le (f.continuous.measurable.comp hF) (C := ‖f‖)
      fun y _ => f.norm_coe_le_norm _
  have hfP : IntervalIntegrable (fun y => f (trigPoly ω a b y)) volume 0 Y :=
    (f.continuous.comp hPc).intervalIntegrable _ _
  have hsq := sq_sub_intervalIntegrable hF hloc ω a b hYpos.le
  have hmain : ‖∫ y in (0:ℝ)..Y, (f (F y) - f (trigPoly ω a b y))‖ ≤
      ∫ y in (0:ℝ)..Y, ((K:ℝ) * (η / 2 + ‖F y - trigPoly ω a b y‖ ^ 2 / (2 * η))) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hYpos.le
      (Eventually.of_forall fun y _ => ?_)
      ((intervalIntegrable_const.add (hsq.div_const _)).const_mul _)
    have h1 : ‖f (F y) - f (trigPoly ω a b y)‖ ≤ K * ‖F y - trigPoly ω a b y‖ := by
      simpa [dist_eq_norm] using hK.dist_le_mul (F y) (trigPoly ω a b y)
    have h2 : ‖F y - trigPoly ω a b y‖ ≤ η / 2 + ‖F y - trigPoly ω a b y‖ ^ 2 / (2 * η) := by
      have h3 := sq_nonneg (‖F y - trigPoly ω a b y‖ - η)
      have e : η / 2 + ‖F y - trigPoly ω a b y‖ ^ 2 / (2 * η) =
          (η ^ 2 + ‖F y - trigPoly ω a b y‖ ^ 2) / (2 * η) := by field_simp
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK0)
  have hint : ∫ y in (0:ℝ)..Y, ((K:ℝ) * (η / 2 + ‖F y - trigPoly ω a b y‖ ^ 2 / (2 * η))) =
      K * (η / 2 * Y + (∫ y in (0:ℝ)..Y, ‖F y - trigPoly ω a b y‖ ^ 2) / (2 * η)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hsq.div_const _),
      intervalIntegral.integral_const, intervalIntegral.integral_div]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hB := hY₀ Y hY
  rw [one_div, inv_mul_le_iff₀ hYpos] at hB
  rw [← mul_sub, ← intervalIntegral.integral_sub hfF hfP, abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 1 / Y)]
  rw [Real.norm_eq_abs, hint] at hmain
  have h3 : (K:ℝ) * (η / 2 * Y + (∫ y in (0:ℝ)..Y, ‖F y - trigPoly ω a b y‖ ^ 2) / (2 * η)) ≤
      K * (η * Y) := by
    refine mul_le_mul_of_nonneg_left ?_ hK0
    have h4 : (∫ y in (0:ℝ)..Y, ‖F y - trigPoly ω a b y‖ ^ 2) / (2 * η) ≤
        (Y * η ^ 2) / (2 * η) := by gcongr
    have e : (Y * η ^ 2) / (2 * η) = η / 2 * Y := by field_simp
    linarith
  refine (mul_le_mul_of_nonneg_left (hmain.trans h3) (by positivity)).trans ?_
  have e : 1 / Y * ((K:ℝ) * (η * Y)) = K * η := by field_simp
  rw [e]
  exact hKη

/-! ### Empirical measures and tightness -/

/-- The uniform probability measure on (0, Y]. -/
noncomputable def bm (Y : ℝ) : Measure ℝ :=
  (volume (Set.Ioc (0:ℝ) Y))⁻¹ • volume.restrict (Set.Ioc (0:ℝ) Y)

lemma bm_isProb {Y : ℝ} (hY : 0 < Y) : IsProbabilityMeasure (bm Y) := by
  constructor
  simp only [bm, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_eq_mul]
  rw [Real.volume_Ioc, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hY).ne' ENNReal.ofReal_ne_top

/-- The empirical measure of F on (0, Y]. -/
noncomputable def emp (F : ℝ → (Fin r → ℝ)) (Y : ℝ) : Measure (Fin r → ℝ) := (bm Y).map F

lemma emp_isProb (hF : Measurable F) {Y : ℝ} (hY : 0 < Y) : IsProbabilityMeasure (emp F Y) := by
  haveI := bm_isProb hY
  exact (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance

lemma integral_emp (hF : Measurable F) {Y : ℝ} (hY : 0 < Y) {g : (Fin r → ℝ) → ℝ}
    (hg : Measurable g) :
    ∫ x, g x ∂(emp F Y) = (1 / Y) * ∫ y in (0:ℝ)..Y, g (F y) := by
  unfold emp bm
  rw [integral_map hF.aemeasurable hg.aestronglyMeasurable, integral_smul_measure,
    intervalIntegral.integral_of_le hY.le, Real.volume_Ioc, sub_zero, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hY.le, smul_eq_mul, one_div]

lemma mean_sq_bound (hF : Measurable F)
    (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C) (h : B2Approx F) :
    ∃ (M Y₁ : ℝ), 0 < Y₁ ∧ ∀ Y ≥ Y₁, (1 / Y) * ∫ y in (0:ℝ)..Y, ‖F y‖ ^ 2 ≤ M := by
  obtain ⟨n, ω, a, b, Y₀, hY₀⟩ := h 1 one_pos
  refine ⟨2 + 2 * (∑ k, (‖a k‖ + ‖b k‖)) ^ 2, max Y₀ 1, lt_max_of_lt_right one_pos,
    fun Y hY => ?_⟩
  have hYpos : 0 < Y := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hY)
  have hB := hY₀ Y ((le_max_left _ _).trans hY)
  have hsq := sq_sub_intervalIntegrable hF hloc ω a b hYpos.le
  have hR : 0 ≤ ∑ k, (‖a k‖ + ‖b k‖) := Finset.sum_nonneg fun k _ => by positivity
  have hle : ∫ y in (0:ℝ)..Y, ‖F y‖ ^ 2 ≤ ∫ y in (0:ℝ)..Y,
      (2 * ‖F y - trigPoly ω a b y‖ ^ 2 + 2 * (∑ k, (‖a k‖ + ‖b k‖)) ^ 2) := by
    refine intervalIntegral.integral_mono_on hYpos.le (sq_intervalIntegrable hF hloc hYpos.le)
      ((hsq.const_mul 2).add intervalIntegrable_const) fun y _ => ?_
    have h1 : ‖F y‖ ≤ ‖F y - trigPoly ω a b y‖ + ∑ k, (‖a k‖ + ‖b k‖) := by
      calc ‖F y‖ = ‖(F y - trigPoly ω a b y) + trigPoly ω a b y‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (trigPoly_norm_le ω a b y))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖F y - trigPoly ω a b y‖ - ∑ k, (‖a k‖ + ‖b k‖))]
  rw [intervalIntegral.integral_add (hsq.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hle
  have h5 := mul_le_mul_of_nonneg_left hle (by positivity : (0:ℝ) ≤ 1 / Y)
  refine h5.trans ?_
  have e : 1 / Y * (2 * (∫ y in (0:ℝ)..Y, ‖F y - trigPoly ω a b y‖ ^ 2) +
      Y * (2 * (∑ k, (‖a k‖ + ‖b k‖)) ^ 2)) =
      2 * (1 / Y * ∫ y in (0:ℝ)..Y, ‖F y - trigPoly ω a b y‖ ^ 2) +
        2 * (∑ k, (‖a k‖ + ‖b k‖)) ^ 2 := by field_simp
  rw [e]
  linarith

lemma emp_tail (hF : Measurable F)
    (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C) {Y M R : ℝ} (hY : 0 < Y)
    (hR : 0 < R) (hM : (1 / Y) * ∫ y in (0:ℝ)..Y, ‖F y‖ ^ 2 ≤ M) :
    emp F Y (Metric.closedBall 0 R)ᶜ ≤ ENNReal.ofReal (M / R ^ 2) := by
  haveI := bm_isProb hY
  haveI := emp_isProb hF hY
  have hmeas : Measurable fun x : Fin r → ℝ => ‖x‖ ^ 2 := measurable_norm.pow_const 2
  have hint : Integrable (fun x : Fin r → ℝ => ‖x‖ ^ 2) (emp F Y) := by
    unfold emp
    rw [integrable_map_measure hmeas.aestronglyMeasurable hF.aemeasurable]
    obtain ⟨C, hC⟩ := hloc Y
    refine Integrable.of_bound (hmeas.comp hF).aestronglyMeasurable (C ^ 2) ?_
    unfold bm
    refine Measure.ae_smul_measure ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun y hy => ?_)) _
    simp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC y (Set.Ioc_subset_Icc_self hy)) 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := emp F Y)
    (f := fun x : Fin r → ℝ => ‖x‖ ^ 2) (Eventually.of_forall fun x => by positivity) hint (R ^ 2)
  rw [integral_emp hF hY hmeas] at hmarkov
  have hsub : (Metric.closedBall (0 : Fin r → ℝ) R)ᶜ ⊆ {x | R ^ 2 ≤ ‖x‖ ^ 2} := fun x hx => by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact pow_le_pow_left₀ hR.le hx.le 2
  calc emp F Y (Metric.closedBall 0 R)ᶜ ≤ emp F Y {x | R ^ 2 ≤ ‖x‖ ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal ((emp F Y).real {x | R ^ 2 ≤ ‖x‖ ^ 2}) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (M / R ^ 2) := ENNReal.ofReal_le_ofReal (by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hmarkov.trans hM)

end

end LimitB

/-- **Abstract limiting-distribution theorem.** A measurable, locally bounded F : ℝ → ℝ^r which is
approximable by trigonometric polynomials in the Besicovitch B² seminorm has a limiting
distribution. (Route: tightness + Prokhorov + uniqueness of the cluster point through bounded
Lipschitz test functions.) -/
theorem hasLimitingDistribution_of_b2Approx {r : ℕ} {F : ℝ → (Fin r → ℝ)} (hF : Measurable F)
    (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C) (h : B2Approx F) :
    ∃ μ : MeasureTheory.ProbabilityMeasure (Fin r → ℝ), HasLimitingDistribution F μ := by
  obtain ⟨M, Y₁, hY₁, hM⟩ := LimitB.mean_sq_bound hF hloc h
  have hpos : ∀ Y : ℝ, 0 < max Y Y₁ := fun Y => lt_max_of_lt_right hY₁
  let ν : ℝ → ProbabilityMeasure (Fin r → ℝ) := fun Y =>
    ⟨LimitB.emp F (max Y Y₁), LimitB.emp_isProb hF (hpos Y)⟩
  have hν : ∀ (g : (Fin r → ℝ) →ᵇ ℝ), ∀ᶠ Y in atTop,
      ∫ x, g x ∂(ν Y : Measure (Fin r → ℝ)) = (1 / Y) * ∫ y in (0:ℝ)..Y, g (F y) := by
    intro g
    filter_upwards [eventually_ge_atTop Y₁] with Y hY
    show ∫ x, g x ∂(LimitB.emp F (max Y Y₁)) = _
    rw [max_eq_left hY]
    exact LimitB.integral_emp hF (hY₁.trans_le hY) g.continuous.measurable
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (Fin r → ℝ)) : Measure (Fin r → ℝ)) | μ ∈ Set.range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hεt : ε = ⊤
    · exact ⟨∅, isCompact_empty, fun μ _ => hεt ▸ le_top⟩
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    obtain ⟨R, hR, hRM⟩ : ∃ R : ℝ, 0 < R ∧ M / R ^ 2 ≤ ε.toReal := by
      have hR1 : (1:ℝ) ≤ (|M| + 1) / ε.toReal + 1 := by
        have : 0 ≤ (|M| + 1) / ε.toReal := by positivity
        linarith
      have hRpos : (0:ℝ) < (|M| + 1) / ε.toReal + 1 := by positivity
      refine ⟨(|M| + 1) / ε.toReal + 1, hRpos, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have e : ε.toReal * ((|M| + 1) / ε.toReal + 1) = |M| + 1 + ε.toReal := by field_simp
      nlinarith [le_abs_self M, mul_nonneg (mul_nonneg hεr.le hRpos.le) (sub_nonneg.mpr hR1)]
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨_, ⟨Y, rfl⟩, rfl⟩
    exact (LimitB.emp_tail hF hloc (hpos Y) hR (hM _ (le_max_right _ _))).trans
      (ENNReal.ofReal_le_of_le_toReal hRM)
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨μ₀, -, hμ₀⟩ := hcomp (show map ν atTop ≤ 𝓟 (closure (Set.range ν)) from
    le_principal_iff.mpr (mem_map.mpr (univ_mem' fun Y => subset_closure (mem_range_self Y))))
  have hlim : ∀ f : (Fin r → ℝ) →ᵇ ℝ, (∃ L, LipschitzWith L f) →
      Tendsto (fun Y => ∫ x, f x ∂(ν Y : Measure (Fin r → ℝ))) atTop
        (𝓝 (∫ x, f x ∂(μ₀ : Measure (Fin r → ℝ)))) := by
    rintro f ⟨K, hK⟩
    obtain ⟨L, hL⟩ := LimitB.mean_lipschitz hF hloc h f hK
    have hL' : Tendsto (fun Y => ∫ x, f x ∂(ν Y : Measure (Fin r → ℝ))) atTop (𝓝 L) :=
      hL.congr' ((hν f).mono fun Y hY => hY.symm)
    have hcl : ClusterPt (∫ x, f x ∂(μ₀ : Measure (Fin r → ℝ)))
        (map (fun Y => ∫ x, f x ∂(ν Y : Measure (Fin r → ℝ))) atTop) := by
      have := hμ₀.map
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).continuousAt
        tendsto_map
      rw [Filter.map_map] at this
      exact this
    have e : ∫ x, f x ∂(μ₀ : Measure (Fin r → ℝ)) = L := eq_of_nhds_neBot (hcl.mono hL')
    rw [e]
    exact hL'
  have hconv : Tendsto ν atTop (𝓝 μ₀) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    intro f hfb hfl
    exact hlim { toFun := f, continuous_toFun := hfl.choose_spec.continuous, map_bounded' := hfb }
      hfl
  refine ⟨μ₀, fun f => ?_⟩
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv f).congr' (hν f)

end ChebyshevBias
