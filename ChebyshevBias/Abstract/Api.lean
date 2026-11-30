/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Api.lean — basic API and sanity lemmas for the fixed definitions of `ChebyshevBias/Defs.lean`:
`HasLimitingDistribution`, `HasLimitingLogDistribution`, `trigPoly`, `B2Approx`, and the concrete
functions `wintnerFun`, `raceVector`, `primeCountingMod`.
-/
import ChebyshevBias.Defs

set_option linter.all false

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

namespace ChebyshevBias

/-! ## 0. Helpers on means `(1/Y)·∫₀^Y` -/

/-- `F` is bounded on every interval `[0, Y]`.  (Definitionally the plain statement
`∀ Y, ∃ C, ∀ y ∈ Set.Icc 0 Y, ‖F y‖ ≤ C`, so such a hypothesis can be passed directly.) -/
def LocBdd {V : Type*} [Norm V] (F : ℝ → V) : Prop :=
  ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Icc (0 : ℝ) Y, ‖F y‖ ≤ C

theorem locBdd_iff {V : Type*} [Norm V] (F : ℝ → V) :
    LocBdd F ↔ ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Icc (0 : ℝ) Y, ‖F y‖ ≤ C := Iff.rfl

/-- A function that is a.e.-strongly measurable and bounded on `[a, b]` is interval integrable. -/
theorem intervalIntegrable_of_bdd {V : Type*} [NormedAddCommGroup V] {h : ℝ → V} {a b : ℝ}
    (hab : a ≤ b) (hm : AEStronglyMeasurable h volume) {C : ℝ}
    (hC : ∀ y ∈ Icc a b, ‖h y‖ ≤ C) : IntervalIntegrable h volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hm ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2
    (ae_of_all _ fun y hy => hC y (Ioc_subset_Icc_self hy))

/-- A measurable, globally bounded real function is interval integrable on every interval. -/
theorem intervalIntegrable_of_measurable_bdd {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ y, |h y| ≤ C) (a b : ℝ) : IntervalIntegrable h volume a b := by
  refine ⟨?_, ?_⟩ <;>
  exact Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hm.aestronglyMeasurable
    (ae_of_all _ fun y => by simpa using hC y)

section bcf
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

theorem measurable_bcf_comp (f : E →ᵇ ℝ) {F : ℝ → E} (hF : Measurable F) :
    Measurable fun y => f (F y) := f.continuous.measurable.comp hF

/-- `y ↦ f (F y)` is interval integrable for `f` bounded continuous and `F` measurable. -/
theorem intervalIntegrable_bcf_comp (f : E →ᵇ ℝ) {F : ℝ → E} (hF : Measurable F) (a b : ℝ) :
    IntervalIntegrable (fun y => f (F y)) volume a b :=
  intervalIntegrable_of_measurable_bdd (measurable_bcf_comp f hF) (C := ‖f‖)
    (fun y => f.norm_coe_le_norm _) a b

theorem measurable_abs_bcf_sub (f : E →ᵇ ℝ) {F G : ℝ → E} (hF : Measurable F) (hG : Measurable G) :
    Measurable fun y => |f (F y) - f (G y)| :=
  ((measurable_bcf_comp f hF).sub (measurable_bcf_comp f hG)).norm

theorem abs_bcf_sub_le (f : E →ᵇ ℝ) (x y : E) : |f x - f y| ≤ 2 * ‖f‖ := by
  have h1 := abs_le.1 (f.norm_coe_le_norm x)
  have h2 := abs_le.1 (f.norm_coe_le_norm y)
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end bcf

/-- Monotonicity of the mean of a nonnegative function (no integrability needed on the left). -/
theorem mean_le_of_le {p g : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y) (hp : ∀ y ∈ Ioc 0 Y, 0 ≤ p y)
    (hg : IntervalIntegrable g volume 0 Y) (h : ∀ y ∈ Ioc 0 Y, p y ≤ g y) :
    (1 / Y) * ∫ y in (0 : ℝ)..Y, p y ≤ (1 / Y) * ∫ y in (0 : ℝ)..Y, g y := by
  have h1 : 0 ≤ 1 / Y := by positivity
  refine mul_le_mul_of_nonneg_left ?_ h1
  rw [intervalIntegral.integral_of_le hY.le, intervalIntegral.integral_of_le hY.le]
  refine integral_mono_of_nonneg ?_ ((intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le).1 hg) ?_
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hp)
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ h)

theorem mean_nonneg {p : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y) (hp : ∀ y, 0 ≤ p y) :
    0 ≤ (1 / Y) * ∫ y in (0 : ℝ)..Y, p y :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg_of_forall hY.le hp)

/-- `x ≤ p + q` and `0 ≤ x` give `x² ≤ 2p² + 2q²`. -/
theorem sq_le_two_mul_add {x p q : ℝ} (hx : 0 ≤ x) (h : x ≤ p + q) :
    x ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by
  nlinarith [sq_nonneg (p - q), mul_self_le_mul_self hx h]

/-- Mean-square triangle inequality: if `0 ≤ p ≤ u + v` pointwise then
`mean p² ≤ 2·mean u² + 2·mean v²`. -/
theorem mean_sq_le_of_le_add {p u v : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y) (hp : ∀ y, 0 ≤ p y)
    (hu : IntervalIntegrable (fun y => u y ^ 2) volume 0 Y)
    (hv : IntervalIntegrable (fun y => v y ^ 2) volume 0 Y) (h : ∀ y, p y ≤ u y + v y) :
    (1 / Y) * ∫ y in (0 : ℝ)..Y, p y ^ 2 ≤
      2 * ((1 / Y) * ∫ y in (0 : ℝ)..Y, u y ^ 2) + 2 * ((1 / Y) * ∫ y in (0 : ℝ)..Y, v y ^ 2) := by
  have := mean_le_of_le (p := fun y => p y ^ 2) (g := fun y => 2 * u y ^ 2 + 2 * v y ^ 2) hY
    (fun y _ => sq_nonneg _) ((hu.const_mul 2).add (hv.const_mul 2))
    (fun y _ => sq_le_two_mul_add (hp y) (h y))
  rw [intervalIntegral.integral_add (hu.const_mul 2) (hv.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at this
  linarith

/-- Cesàro: a bounded measurable function tending to `0` has mean tending to `0`. -/
theorem tendsto_mean_zero_of_tendsto_zero {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ y, |h y| ≤ C) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0 : ℝ)..Y, h y) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h0 ⊢
  intro ε hε
  obtain ⟨Y₁, hY₁⟩ := h0 (ε / 2) (by positivity)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hA0 : 0 ≤ max Y₁ 0 := le_max_right _ _
  refine ⟨max (max Y₁ 0 + 1) (2 * C * max Y₁ 0 / ε + 1), fun Y hY => ?_⟩
  have hYA : max Y₁ 0 + 1 ≤ Y := (le_max_left _ _).trans hY
  have hY2 : 2 * C * max Y₁ 0 / ε + 1 ≤ Y := (le_max_right _ _).trans hY
  have hYpos : 0 < Y := by linarith
  have hint : ∀ a b : ℝ, IntervalIntegrable h volume a b :=
    fun a b => intervalIntegrable_of_measurable_bdd hm hC a b
  have hsplit : ∫ y in (0 : ℝ)..Y, h y
      = (∫ y in (0 : ℝ)..max Y₁ 0, h y) + ∫ y in (max Y₁ 0)..Y, h y :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 _) (hint _ Y)).symm
  have h1 : |∫ y in (0 : ℝ)..max Y₁ 0, h y| ≤ C * max Y₁ 0 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := max Y₁ 0) (C := C)
      (f := h) (fun x _ => by simpa using hC x)
    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hA0] at this
  have h2 : |∫ y in (max Y₁ 0)..Y, h y| ≤ ε / 2 * Y := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := max Y₁ 0) (b := Y)
      (C := ε / 2) (f := h) (fun x hx => by
        rw [uIoc_of_le (by linarith)] at hx
        have := hY₁ x ((le_max_left _ _).trans hx.1.le)
        rw [Real.dist_eq, sub_zero] at this
        simpa using this.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Y - max Y₁ 0)] at this
    nlinarith
  have h3 : |(∫ y in (0 : ℝ)..max Y₁ 0, h y) + ∫ y in (max Y₁ 0)..Y, h y|
      ≤ C * max Y₁ 0 + ε / 2 * Y := (abs_add_le _ _).trans (add_le_add h1 h2)
  have h4 : C * max Y₁ 0 < ε / 2 * Y := by
    have : 2 * C * max Y₁ 0 / ε < Y := by linarith
    rw [div_lt_iff₀ hε] at this
    linarith
  rw [Real.dist_eq, sub_zero, hsplit, abs_mul, abs_of_pos (by positivity : 0 < 1 / Y)]
  calc 1 / Y * |(∫ y in (0 : ℝ)..max Y₁ 0, h y) + ∫ y in (max Y₁ 0)..Y, h y|
      ≤ 1 / Y * (C * max Y₁ 0 + ε / 2 * Y) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ < 1 / Y * (ε * Y) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = ε := by field_simp

/-- If the mean of `|u - v|` tends to `0`, the means of `u` and `v` have the same limit. -/
theorem tendsto_mean_of_abs_sub {u v : ℝ → ℝ}
    (hu : ∀ Y, 0 ≤ Y → IntervalIntegrable u volume 0 Y)
    (hv : ∀ Y, 0 ≤ Y → IntervalIntegrable v volume 0 Y) {L : ℝ}
    (hd : Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0 : ℝ)..Y, |u y - v y|) atTop (𝓝 0))
    (hL : Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0 : ℝ)..Y, u y) atTop (𝓝 L)) :
    Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0 : ℝ)..Y, v y) atTop (𝓝 L) := by
  have hz : Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0 : ℝ)..Y, (u y - v y)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hd
    filter_upwards [eventually_gt_atTop 0] with Y hY
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / Y)]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hY.le)
      (by positivity)
  have := hL.sub hz
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with Y hY
  rw [intervalIntegral.integral_sub (hu Y hY) (hv Y hY)]
  ring

/-! ## 4. Change of variables `x = e^y`: logarithmic distribution ↔ distribution -/

/-- Substitution `x = e^y`: `∫_{e^a}^{e^b} h(x) dx/x = ∫_a^b h(e^y) dy` (no assumption on `h`). -/
theorem integral_div_comp_exp (h : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in (Real.exp a)..(Real.exp b), h x / x = ∫ y in a..b, h (Real.exp y) := by
  rw [intervalIntegral.integral_of_le (Real.exp_le_exp.2 hab), intervalIntegral.integral_of_le hab]
  have himg : Real.exp '' Ioc a b = Ioc (Real.exp a) (Real.exp b) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨Real.exp_lt_exp.2 hy.1, Real.exp_le_exp.2 hy.2⟩
    · intro hx
      have hx0 : 0 < x := (Real.exp_pos a).trans hx.1
      refine ⟨Real.log x, ⟨?_, ?_⟩, Real.exp_log hx0⟩
      · rw [Real.lt_log_iff_exp_lt hx0]; exact hx.1
      · rw [Real.log_le_iff_le_exp hx0]; exact hx.2
  rw [← himg, integral_image_eq_integral_abs_deriv_smul (f' := Real.exp) measurableSet_Ioc
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos y)]
  field_simp

section logdist
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Change of variables**, general form: `F` has limiting logarithmic distribution `μ` iff
`y ↦ F (e^y)` has limiting distribution `μ`.  The only hypothesis is that the test integrands
`y ↦ f (F (e^y))` are interval integrable on `[0, Y]` (automatic for measurable `F`, see
`hasLimitingLogDistribution_iff`). -/
theorem hasLimitingLogDistribution_iff_of_integrable {F : ℝ → E} {μ : ProbabilityMeasure E}
    (hF : ∀ f : E →ᵇ ℝ, ∀ Y : ℝ, 0 ≤ Y →
      IntervalIntegrable (fun y => f (F (Real.exp y))) volume 0 Y) :
    HasLimitingLogDistribution F μ ↔ HasLimitingDistribution (fun y => F (Real.exp y)) μ := by
  refine forall_congr' fun f => ?_
  rw [← Real.tendsto_comp_exp_atTop]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : (fun y : ℝ => (1 / Real.log (Real.exp y)) * ∫ x in (2 : ℝ)..Real.exp y, f (F x) / x)
      =ᶠ[atTop] fun Y => (1 / Y) * (∫ y in (0 : ℝ)..Y, f (F (Real.exp y)))
        - (1 / Y) * ∫ y in (0 : ℝ)..Real.log 2, f (F (Real.exp y)) := by
    filter_upwards [eventually_ge_atTop (Real.log 2)] with Y hY
    have h1 := integral_div_comp_exp (fun x => f (F x)) hY
    rw [Real.exp_log (by norm_num)] at h1
    rw [Real.log_exp, h1, ← intervalIntegral.integral_interval_sub_left
      (hF f Y (by linarith)) (hF f (Real.log 2) hlog2.le)]
    ring
  rw [tendsto_congr' key]
  have hc0 : Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0 : ℝ)..Real.log 2, f (F (Real.exp y)))
      atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := ∫ y in (0 : ℝ)..Real.log 2, f (F (Real.exp y)))).div_atTop
      tendsto_id
    refine this.congr fun Y => ?_
    simp only [id]; ring
  constructor
  · intro H; simpa using H.add hc0
  · intro H; simpa using H.sub hc0

/-- **Change of variables** `x = e^y`: for measurable `F`, `F` has limiting logarithmic
distribution `μ` iff `y ↦ F (e^y)` has limiting distribution `μ`. -/
theorem hasLimitingLogDistribution_iff {F : ℝ → E} (hF : Measurable F)
    {μ : ProbabilityMeasure E} :
    HasLimitingLogDistribution F μ ↔ HasLimitingDistribution (fun y => F (Real.exp y)) μ :=
  hasLimitingLogDistribution_iff_of_integrable fun f Y _ =>
    intervalIntegrable_bcf_comp f (hF.comp Real.measurable_exp) 0 Y

/-- If `G` (measurable) has limiting distribution `μ` then `x ↦ G (log x)` has limiting
logarithmic distribution `μ`. -/
theorem HasLimitingDistribution.comp_log {G : ℝ → E} (hG : Measurable G)
    {μ : ProbabilityMeasure E} (h : HasLimitingDistribution G μ) :
    HasLimitingLogDistribution (fun x => G (Real.log x)) μ := by
  refine (hasLimitingLogDistribution_iff (F := fun x => G (Real.log x))
    (hG.comp Real.measurable_log)).2 ?_
  simpa only [Real.log_exp] using h

end logdist

/-! ## 3. Empirical measures, Lipschitz test functions, perturbation -/

section empirical
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The empirical measure of `F` on `[0, Y]`: the push-forward under `F` of the normalised
Lebesgue measure `(1/Y)·dy` on `(0, Y]`. -/
noncomputable def empiricalMeasure (F : ℝ → E) (Y : ℝ) : Measure E :=
  ENNReal.ofReal (1 / Y) • (volume.restrict (Ioc 0 Y)).map F

theorem isProbabilityMeasure_empiricalMeasure {F : ℝ → E} (hF : Measurable F) {Y : ℝ}
    (hY : 0 < Y) : IsProbabilityMeasure (empiricalMeasure F Y) := by
  constructor
  rw [empiricalMeasure, Measure.smul_apply, Measure.map_apply hF MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hY.ne', ENNReal.ofReal_one]

theorem integral_empiricalMeasure {F : ℝ → E} (hF : Measurable F) {Y : ℝ} (hY : 0 ≤ Y)
    {f : E → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(empiricalMeasure F Y) = (1 / Y) * ∫ y in (0 : ℝ)..Y, f (F y) := by
  rw [empiricalMeasure, integral_smul_measure,
    integral_map hF.aemeasurable hf.measurable.aestronglyMeasurable,
    intervalIntegral.integral_of_le hY, ENNReal.toReal_ofReal (one_div_nonneg.2 hY), smul_eq_mul]

/-- The empirical measures as probability measures (junk value `δ_{F 0}` for `Y ≤ 0`). -/
noncomputable def empiricalProb (F : ℝ → E) (hF : Measurable F) (Y : ℝ) : ProbabilityMeasure E :=
  if h : 0 < Y then ⟨empiricalMeasure F Y, isProbabilityMeasure_empiricalMeasure hF h⟩
  else diracProba (F 0)

theorem empiricalProb_coe {F : ℝ → E} (hF : Measurable F) {Y : ℝ} (hY : 0 < Y) :
    ((empiricalProb F hF Y : ProbabilityMeasure E) : Measure E) = empiricalMeasure F Y := by
  simp [empiricalProb, hY]

/-- `HasLimitingDistribution F μ` is weak convergence of the empirical measures of `F` to `μ`. -/
theorem hasLimitingDistribution_iff_tendsto {F : ℝ → E} (hF : Measurable F)
    {μ : ProbabilityMeasure E} :
    HasLimitingDistribution F μ ↔ Tendsto (empiricalProb F hF) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine forall_congr' fun f => tendsto_congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Y hY
  rw [empiricalProb_coe hF hY, integral_empiricalMeasure hF hY.le f.continuous]

end empirical

section lipschitz
variable {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- It suffices to test `HasLimitingDistribution` on bounded **Lipschitz** functions. -/
theorem hasLimitingDistribution_of_lipschitz {F : ℝ → E} (hF : Measurable F)
    {μ : ProbabilityMeasure E}
    (H : ∀ f : E →ᵇ ℝ, (∃ K, LipschitzWith K f) →
      Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0 : ℝ)..Y, f (F y)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure E)))) :
    HasLimitingDistribution F μ := by
  rw [hasLimitingDistribution_iff_tendsto hF, tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨K, hK⟩
  have := H (BoundedContinuousFunction.mkOfBound ⟨f, hK.continuous⟩ C hC) ⟨K, hK⟩
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Y hY
  rw [empiricalProb_coe hF hY, integral_empiricalMeasure hF hY.le hK.continuous]
  rfl

/-- Transfer principle: if for every bounded Lipschitz `f` the mean of `|f ∘ F - f ∘ G|` tends to
`0`, then a limiting distribution of `F` is one of `G`. -/
theorem HasLimitingDistribution.of_lipschitz_mean {F G : ℝ → E} (hF : Measurable F)
    (hG : Measurable G) {μ : ProbabilityMeasure E}
    (hd : ∀ f : E →ᵇ ℝ, (∃ K, LipschitzWith K f) →
      Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0 : ℝ)..Y, |f (F y) - f (G y)|) atTop (𝓝 0))
    (h : HasLimitingDistribution F μ) : HasLimitingDistribution G μ :=
  hasLimitingDistribution_of_lipschitz hG fun f hf =>
    tendsto_mean_of_abs_sub (fun Y _ => intervalIntegrable_bcf_comp f hF 0 Y)
      (fun Y _ => intervalIntegrable_bcf_comp f hG 0 Y) (hd f hf) (h f)

end lipschitz

section perturb
variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Asymptotic perturbation.**  If `dist (F y) (G y) → 0` as `y → ∞` (both measurable), a
limiting distribution of `F` is a limiting distribution of `G`. -/
theorem HasLimitingDistribution.of_tendsto_dist {F G : ℝ → E} (hF : Measurable F)
    (hG : Measurable G) {μ : ProbabilityMeasure E}
    (hd : Tendsto (fun y => dist (F y) (G y)) atTop (𝓝 0))
    (h : HasLimitingDistribution F μ) : HasLimitingDistribution G μ := by
  refine h.of_lipschitz_mean hF hG fun f ⟨K, hK⟩ => ?_
  refine tendsto_mean_zero_of_tendsto_zero (C := 2 * ‖f‖) (measurable_abs_bcf_sub f hF hG)
    (fun y => by rw [abs_abs]; exact abs_bcf_sub_le f _ _) ?_
  refine squeeze_zero (fun y => abs_nonneg _) (fun y => ?_) (by simpa using hd.const_mul (K : ℝ))
  have := hK.dist_le_mul (F y) (G y)
  rwa [Real.dist_eq] at this

/-- Changing a measurable `F` on a bounded set (i.e. `F = G` eventually) does not change the
limiting distribution.  (No metric needed.) -/
theorem HasLimitingDistribution.congr_eventually {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {F G : ℝ → E} (hF : Measurable F)
    (hG : Measurable G) {μ : ProbabilityMeasure E} (hFG : ∀ᶠ y in atTop, F y = G y)
    (h : HasLimitingDistribution F μ) : HasLimitingDistribution G μ := by
  intro f
  refine tendsto_mean_of_abs_sub (fun Y _ => intervalIntegrable_bcf_comp f hF 0 Y)
    (fun Y _ => intervalIntegrable_bcf_comp f hG 0 Y) ?_ (h f)
  refine tendsto_mean_zero_of_tendsto_zero (C := 2 * ‖f‖) (measurable_abs_bcf_sub f hF hG)
    (fun y => by rw [abs_abs]; exact abs_bcf_sub_le f _ _) ?_
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
  filter_upwards [hFG] with y hy
  simp [hy]

theorem hasLimitingDistribution_congr_eventually {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {F G : ℝ → E} (hF : Measurable F)
    (hG : Measurable G) {μ : ProbabilityMeasure E} (hFG : ∀ᶠ y in atTop, F y = G y) :
    HasLimitingDistribution F μ ↔ HasLimitingDistribution G μ :=
  ⟨fun h => h.congr_eventually hF hG hFG,
    fun h => h.congr_eventually hG hF (hFG.mono fun _ h => h.symm)⟩

/-- `HasLimitingDistribution F μ` only depends on `F` on `(0, ∞)` (no measurability needed). -/
theorem hasLimitingDistribution_congr_of_pos {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {F G : ℝ → E} {μ : ProbabilityMeasure E}
    (hFG : ∀ y, 0 < y → F y = G y) :
    HasLimitingDistribution F μ ↔ HasLimitingDistribution G μ := by
  refine forall_congr' fun f => tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop 0] with Y hY
  rw [intervalIntegral.integral_of_le hY, intervalIntegral.integral_of_le hY]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by simp only [hFG y hy.1]

/-- **Mean-square perturbation.**  If the mean of `dist (F y) (G y)²` over `[0, Y]` tends to `0`
(stated as: eventually `≤ ε` for every `ε > 0`), a limiting distribution of `F` is one of `G`. -/
theorem HasLimitingDistribution.of_meanSquare {F G : ℝ → E} (hF : Measurable F)
    (hG : Measurable G) {μ : ProbabilityMeasure E}
    (hint : ∀ Y : ℝ, 0 ≤ Y → IntervalIntegrable (fun y => dist (F y) (G y) ^ 2) volume 0 Y)
    (hd : ∀ ε > 0, ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, (1 / Y) * ∫ y in (0 : ℝ)..Y, dist (F y) (G y) ^ 2 ≤ ε)
    (h : HasLimitingDistribution F μ) : HasLimitingDistribution G μ := by
  refine h.of_lipschitz_mean hF hG fun f ⟨K, hK⟩ => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 + 1 := by positivity
  obtain ⟨Y₀, hY₀⟩ := hd (ε ^ 2 / (4 * ((K : ℝ) ^ 2 + 1))) (by positivity)
  refine ⟨max Y₀ 1, fun Y hY => ?_⟩
  have hY0 : Y₀ ≤ Y := (le_max_left _ _).trans hY
  have hYpos : 0 < Y := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hY)
  -- pointwise: |f(F y) - f(G y)| ≤ ε/2 + (2K²/ε)·dist²
  have hpt : ∀ y, |f (F y) - f (G y)| ≤ ε / 2 + (2 * (K : ℝ) ^ 2 / ε) * dist (F y) (G y) ^ 2 := by
    intro y
    have h1 := hK.dist_le_mul (F y) (G y)
    rw [Real.dist_eq] at h1
    have hd0 : 0 ≤ dist (F y) (G y) := dist_nonneg
    have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
    have h2 : (K : ℝ) * dist (F y) (G y)
        ≤ ε / 2 + (2 * (K : ℝ) ^ 2 / ε) * dist (F y) (G y) ^ 2 := by
      have h3 : (2 * (K : ℝ) ^ 2 / ε) * dist (F y) (G y) ^ 2
          = 2 * ((K : ℝ) * dist (F y) (G y)) ^ 2 / ε := by ring
      rw [h3]
      have h4 : (K : ℝ) * dist (F y) (G y) - ε / 2
          ≤ 2 * ((K : ℝ) * dist (F y) (G y)) ^ 2 / ε := by
        rw [le_div_iff₀ hε]
        nlinarith [sq_nonneg (ε - (K : ℝ) * dist (F y) (G y)),
          sq_nonneg ((K : ℝ) * dist (F y) (G y))]
      linarith
    exact h1.trans h2
  have hmean := mean_le_of_le (p := fun y => |f (F y) - f (G y)|)
    (g := fun y => ε / 2 + (2 * (K : ℝ) ^ 2 / ε) * dist (F y) (G y) ^ 2) hYpos
    (fun y _ => abs_nonneg _)
    ((intervalIntegrable_const).add ((hint Y hYpos.le).const_mul _)) (fun y _ => hpt y)
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hint Y hYpos.le).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
    smul_eq_mul] at hmean
  have hb := hY₀ Y hY0
  have hnn : 0 ≤ (1 / Y) * ∫ y in (0 : ℝ)..Y, |f (F y) - f (G y)| :=
    mean_nonneg hYpos fun y => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have e1 : 1 / Y * (Y * (ε / 2) + 2 * (K : ℝ) ^ 2 / ε * ∫ y in (0 : ℝ)..Y, dist (F y) (G y) ^ 2)
      = ε / 2 + 2 * (K : ℝ) ^ 2 / ε * ((1 / Y) * ∫ y in (0 : ℝ)..Y, dist (F y) (G y) ^ 2) := by
    field_simp
  rw [e1] at hmean
  have e2 : 2 * (K : ℝ) ^ 2 / ε * (ε ^ 2 / (4 * ((K : ℝ) ^ 2 + 1))) < ε / 2 := by
    have : 2 * (K : ℝ) ^ 2 / ε * (ε ^ 2 / (4 * ((K : ℝ) ^ 2 + 1)))
        = ε / 2 * ((K : ℝ) ^ 2 / ((K : ℝ) ^ 2 + 1)) := by field_simp; ring
    rw [this]
    have : (K : ℝ) ^ 2 / ((K : ℝ) ^ 2 + 1) < 1 := by rw [div_lt_one hK2]; linarith
    nlinarith
  have e3 : 2 * (K : ℝ) ^ 2 / ε * ((1 / Y) * ∫ y in (0 : ℝ)..Y, dist (F y) (G y) ^ 2)
      ≤ 2 * (K : ℝ) ^ 2 / ε * (ε ^ 2 / (4 * ((K : ℝ) ^ 2 + 1))) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  linarith

end perturb

section perturbNormed
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [OpensMeasurableSpace V]

/-- **Asymptotic perturbation**, normed form: `‖F y - G y‖ → 0` transfers the limiting
distribution from `F` to `G`. -/
theorem HasLimitingDistribution.of_tendsto_norm_sub {F G : ℝ → V} (hF : Measurable F)
    (hG : Measurable G) {μ : ProbabilityMeasure V}
    (hd : Tendsto (fun y => ‖F y - G y‖) atTop (𝓝 0))
    (h : HasLimitingDistribution F μ) : HasLimitingDistribution G μ :=
  h.of_tendsto_dist hF hG (by simpa only [dist_eq_norm] using hd)

/-- **Mean-square perturbation**, normed form. -/
theorem HasLimitingDistribution.of_meanSquare_norm {F G : ℝ → V} (hF : Measurable F)
    (hG : Measurable G) {μ : ProbabilityMeasure V}
    (hint : ∀ Y : ℝ, 0 ≤ Y → IntervalIntegrable (fun y => ‖F y - G y‖ ^ 2) volume 0 Y)
    (hd : ∀ ε > 0, ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, (1 / Y) * ∫ y in (0 : ℝ)..Y, ‖F y - G y‖ ^ 2 ≤ ε)
    (h : HasLimitingDistribution F μ) : HasLimitingDistribution G μ :=
  h.of_meanSquare hF hG (by simpa only [dist_eq_norm] using hint)
    (by simpa only [dist_eq_norm] using hd)

/-- **Asymptotic perturbation**, logarithmic version: `‖F x - G x‖ → 0` as `x → ∞` transfers the
limiting logarithmic distribution from `F` to `G`. -/
theorem HasLimitingLogDistribution.of_tendsto_norm_sub {F G : ℝ → V} (hF : Measurable F)
    (hG : Measurable G) {μ : ProbabilityMeasure V}
    (hd : Tendsto (fun x => ‖F x - G x‖) atTop (𝓝 0))
    (h : HasLimitingLogDistribution F μ) : HasLimitingLogDistribution G μ := by
  rw [hasLimitingLogDistribution_iff hF] at h
  rw [hasLimitingLogDistribution_iff hG]
  exact h.of_tendsto_norm_sub (hF.comp Real.measurable_exp) (hG.comp Real.measurable_exp)
    (hd.comp Real.tendsto_exp_atTop)

end perturbNormed

/-! ## 5. Local boundedness, `trigPoly`, `B2Approx` -/

section locbdd
variable {V : Type*} [NormedAddCommGroup V]

theorem LocBdd.of_bdd {F : ℝ → V} {C : ℝ} (h : ∀ y, ‖F y‖ ≤ C) : LocBdd F :=
  fun _ => ⟨C, fun y _ => h y⟩

theorem locBdd_const (v : V) : LocBdd (fun _ : ℝ => v) :=
  LocBdd.of_bdd (C := ‖v‖) fun _ => le_rfl

theorem LocBdd.add {F G : ℝ → V} (hF : LocBdd F) (hG : LocBdd G) :
    LocBdd (fun y => F y + G y) := fun Y => by
  obtain ⟨C, hC⟩ := hF Y
  obtain ⟨D, hD⟩ := hG Y
  exact ⟨C + D, fun y hy => (norm_add_le _ _).trans (add_le_add (hC y hy) (hD y hy))⟩

theorem LocBdd.sub {F G : ℝ → V} (hF : LocBdd F) (hG : LocBdd G) :
    LocBdd (fun y => F y - G y) := fun Y => by
  obtain ⟨C, hC⟩ := hF Y
  obtain ⟨D, hD⟩ := hG Y
  exact ⟨C + D, fun y hy => (norm_sub_le _ _).trans (add_le_add (hC y hy) (hD y hy))⟩

theorem LocBdd.neg {F : ℝ → V} (hF : LocBdd F) : LocBdd (fun y => -F y) := fun Y => by
  obtain ⟨C, hC⟩ := hF Y
  exact ⟨C, fun y hy => by rw [norm_neg]; exact hC y hy⟩

theorem LocBdd.clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ V] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {F : ℝ → V} (hF : LocBdd F) : LocBdd (fun y => L (F y)) := fun Y => by
  obtain ⟨C, hC⟩ := hF Y
  exact ⟨‖L‖ * C, fun y hy =>
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _))⟩

theorem LocBdd.smul [NormedSpace ℝ V] (c : ℝ) {F : ℝ → V} (hF : LocBdd F) :
    LocBdd (fun y => c • F y) := fun Y => by
  obtain ⟨C, hC⟩ := hF Y
  exact ⟨‖c‖ * C, fun y hy => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _)⟩

theorem LocBdd.of_continuous {F : ℝ → V} (hF : Continuous F) : LocBdd F := fun Y => by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Y)).exists_bound_of_continuousOn
    hF.continuousOn
  exact ⟨C, hC⟩

theorem measurable_toFin1 {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun y (_ : Fin 1) => g y) := measurable_pi_iff.2 fun _ => hg

theorem LocBdd.toFin1 {F : ℝ → ℝ} (hF : LocBdd F) : LocBdd (fun y (_ : Fin 1) => F y) :=
  fun Y => by
    obtain ⟨C, hC⟩ := hF Y
    exact ⟨C, fun y hy => by rw [pi_norm_const]; exact hC y hy⟩

theorem locBdd_pi_iff {r : ℕ} {F : ℝ → Fin r → ℝ} :
    LocBdd F ↔ ∀ i, LocBdd (fun y => F y i) := by
  constructor
  · intro h i Y
    obtain ⟨C, hC⟩ := h Y
    exact ⟨C, fun y hy => (norm_le_pi_norm (F y) i).trans (hC y hy)⟩
  · intro h Y
    choose C hC using fun i => h i Y
    refine ⟨∑ i, |C i|, fun y hy => ?_⟩
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    intro i
    exact ((hC i y hy).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))

/-- `‖F - G‖²` is interval integrable on `[0, Y]` for measurable, locally bounded `F`, `G`. -/
theorem intervalIntegrable_sq_norm_sub [MeasurableSpace V] [OpensMeasurableSpace V]
    [MeasurableSub₂ V] {F G : ℝ → V} (hF : Measurable F) (hFb : LocBdd F) (hG : Measurable G)
    (hGb : LocBdd G) {Y : ℝ} (hY : 0 ≤ Y) :
    IntervalIntegrable (fun y => ‖F y - G y‖ ^ 2) volume 0 Y := by
  obtain ⟨C, hC⟩ := hFb Y
  obtain ⟨D, hD⟩ := hGb Y
  refine intervalIntegrable_of_bdd hY ((hF.sub hG).norm.pow_const 2).aestronglyMeasurable
    (C := (C + D) ^ 2) fun y hy => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (hC y hy) (hD y hy))) 2

end locbdd

/-- Cesàro, local form: a measurable function, bounded on every `[0, Y]` and tending to `0`, has
mean tending to `0`. -/
theorem tendsto_mean_zero_of_tendsto_zero' {h : ℝ → ℝ} (hm : Measurable h) (hb : LocBdd h)
    (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0 : ℝ)..Y, h y) atTop (𝓝 0) := by
  -- modify `h` on a bounded set to make it globally bounded
  obtain ⟨Y₁, hY₁⟩ := (Metric.tendsto_atTop.1 h0) 1 one_pos
  obtain ⟨C, hC⟩ := hb (max Y₁ 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, le_max_right _ _⟩)
  set g : ℝ → ℝ := fun y => if 0 ≤ y then h y else 0 with hg
  have hgm : Measurable g := Measurable.ite measurableSet_Ici hm measurable_const
  have hgb : ∀ y, |g y| ≤ C + 1 := by
    intro y
    simp only [hg]
    split_ifs with hy
    · rcases le_total y (max Y₁ 0) with h1 | h1
      · have := hC y ⟨hy, h1⟩
        rw [Real.norm_eq_abs] at this
        linarith
      · have := hY₁ y ((le_max_left _ _).trans h1)
        rw [Real.dist_eq, sub_zero] at this
        linarith
    · simp only [abs_zero]; linarith
  have hg0 : Tendsto g atTop (𝓝 0) := by
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with y hy
    simp only [hg, if_pos hy]
  refine (tendsto_mean_zero_of_tendsto_zero hgm hgb hg0).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with Y hY
  rw [intervalIntegral.integral_of_le hY, intervalIntegral.integral_of_le hY]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by
    simp only [hg, if_pos hy.1.le]

section trig
variable {n r : ℕ}

theorem trigPoly_apply (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) (y : ℝ) :
    trigPoly ω a b y = ∑ k, (Real.cos (ω k * y) • a k + Real.sin (ω k * y) • b k) := rfl

/-- A trigonometric polynomial is continuous. -/
theorem continuous_trigPoly (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) :
    Continuous (trigPoly ω a b) := by
  show Continuous fun y => ∑ k, (Real.cos (ω k * y) • a k + Real.sin (ω k * y) • b k)
  exact continuous_finsetSum _ fun k _ =>
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul continuous_const).add
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul continuous_const)

theorem measurable_trigPoly (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) :
    Measurable (trigPoly ω a b) := (continuous_trigPoly ω a b).measurable

/-- A trigonometric polynomial is bounded by `Σ_k (‖a_k‖ + ‖b_k‖)`. -/
theorem norm_trigPoly_le (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) (y : ℝ) :
    ‖trigPoly ω a b y‖ ≤ ∑ k, (‖a k‖ + ‖b k‖) := by
  rw [trigPoly_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

theorem locBdd_trigPoly (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) : LocBdd (trigPoly ω a b) :=
  LocBdd.of_bdd (norm_trigPoly_le ω a b)

/-- The sum of two trigonometric polynomials is one (concatenate the frequency lists). -/
theorem trigPoly_append {m : ℕ} (ω : Fin n → ℝ) (ω' : Fin m → ℝ) (a b : Fin n → (Fin r → ℝ))
    (a' b' : Fin m → (Fin r → ℝ)) (y : ℝ) :
    trigPoly (Fin.append ω ω') (Fin.append a a') (Fin.append b b') y
      = trigPoly ω a b y + trigPoly ω' a' b' y := by
  simp only [trigPoly, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem smul_trigPoly (c : ℝ) (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) (y : ℝ) :
    c • trigPoly ω a b y = trigPoly ω (fun k => c • a k) (fun k => c • b k) y := by
  simp only [trigPoly, Finset.smul_sum, smul_add]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_comm c, smul_comm c]

/-- The image of a trigonometric polynomial under a linear map is one. -/
theorem map_trigPoly {s : ℕ} (L : (Fin r → ℝ) →L[ℝ] (Fin s → ℝ)) (ω : Fin n → ℝ)
    (a b : Fin n → (Fin r → ℝ)) (y : ℝ) :
    L (trigPoly ω a b y) = trigPoly ω (fun k => L (a k)) (fun k => L (b k)) y := by
  simp only [trigPoly, map_sum, map_add, map_smul]

/-- A constant is a trigonometric polynomial (frequency `0`). -/
theorem trigPoly_const (v : Fin r → ℝ) (y : ℝ) :
    trigPoly (fun _ : Fin 1 => (0 : ℝ)) (fun _ => v) (fun _ => 0) y = v := by
  simp [trigPoly]

/-- **Complex-exponential form**: the real part of `Σ_k c_k·exp(i·ω_k·y)` (vector coefficients
`c_k ∈ ℂ^r`) is the trigonometric polynomial with `a_k = Re c_k`, `b_k = -Im c_k`. -/
theorem re_sum_mul_exp_eq_trigPoly (c : Fin n → Fin r → ℂ) (ω : Fin n → ℝ) (y : ℝ) :
    (fun i => (∑ k, c k i * Complex.exp (Complex.I * ω k * y)).re)
      = trigPoly ω (fun k i => (c k i).re) (fun k i => -(c k i).im) y := by
  funext i
  simp only [trigPoly, Complex.re_sum, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hexp : Complex.exp (Complex.I * ω k * y)
      = ((Real.cos (ω k * y) : ℝ) : ℂ) + ((Real.sin (ω k * y) : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * (ω k : ℂ) * (y : ℂ) = ((ω k * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- Finite sums `Re Σ_{k ∈ S} c_k·exp(i·γ_k·y)` over an arbitrary finset are trigonometric
polynomials. -/
theorem exists_trigPoly_eq_re_sum_exp {ι : Type*} (S : Finset ι) (c : ι → Fin r → ℂ) (γ : ι → ℝ) :
    ∃ (n : ℕ) (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)), ∀ y : ℝ,
      trigPoly ω a b y = fun i => (∑ k ∈ S, c k i * Complex.exp (Complex.I * γ k * y)).re := by
  refine ⟨S.card, fun j => γ (S.equivFin.symm j), fun j i => (c (S.equivFin.symm j) i).re,
    fun j i => -(c (S.equivFin.symm j) i).im, fun y => ?_⟩
  rw [← re_sum_mul_exp_eq_trigPoly (fun j i => c (S.equivFin.symm j) i)
    (fun j => γ (S.equivFin.symm j)) y]
  funext i
  congr 1
  rw [← Finset.sum_coe_sort S (fun k => c k i * Complex.exp (Complex.I * γ k * y))]
  exact Equiv.sum_comp S.equivFin.symm (fun k : S => c k i * Complex.exp (Complex.I * γ k * y))

end trig

section b2
variable {r : ℕ}

/-- Every trigonometric polynomial is `B2Approx`. -/
theorem b2Approx_trigPoly {n : ℕ} (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) :
    B2Approx (trigPoly ω a b) :=
  fun ε hε => ⟨n, ω, a, b, 0, fun Y _ => by simp [hε.le]⟩

/-- A function that is pointwise equal to a trigonometric polynomial is `B2Approx`. -/
theorem b2Approx_of_eq_trigPoly {F : ℝ → Fin r → ℝ} {n : ℕ} (ω : Fin n → ℝ)
    (a b : Fin n → (Fin r → ℝ)) (h : ∀ y, trigPoly ω a b y = F y) : B2Approx F := by
  have := b2Approx_trigPoly ω a b
  rwa [funext h] at this

theorem b2Approx_const (v : Fin r → ℝ) : B2Approx (fun _ : ℝ => v) :=
  b2Approx_of_eq_trigPoly _ _ _ (trigPoly_const v)

/-- `Re Σ_k c_k·exp(i·ω_k·y)` is `B2Approx`. -/
theorem b2Approx_re_sum_exp {n : ℕ} (c : Fin n → Fin r → ℂ) (ω : Fin n → ℝ) :
    B2Approx (fun y i => (∑ k, c k i * Complex.exp (Complex.I * ω k * y)).re) :=
  b2Approx_of_eq_trigPoly ω _ _ fun y => (re_sum_mul_exp_eq_trigPoly c ω y).symm

/-- `Re Σ_{k ∈ S} c_k·exp(i·γ_k·y)` is `B2Approx`, for any finset `S`. -/
theorem b2Approx_re_finset_sum_exp {ι : Type*} (S : Finset ι) (c : ι → Fin r → ℂ) (γ : ι → ℝ) :
    B2Approx (fun y i => (∑ k ∈ S, c k i * Complex.exp (Complex.I * γ k * y)).re) := by
  obtain ⟨n, ω, a, b, h⟩ := exists_trigPoly_eq_re_sum_exp S c γ
  exact b2Approx_of_eq_trigPoly ω a b h

/-- `B2Approx` is closed under addition. -/
theorem B2Approx.add {F G : ℝ → Fin r → ℝ} (hF : Measurable F) (hFb : LocBdd F)
    (hG : Measurable G) (hGb : LocBdd G) (h₁ : B2Approx F) (h₂ : B2Approx G) :
    B2Approx (fun y => F y + G y) := by
  intro ε hε
  obtain ⟨n, ω, a, b, Y₀, h⟩ := h₁ (ε / 4) (by positivity)
  obtain ⟨n', ω', a', b', Y₁, h'⟩ := h₂ (ε / 4) (by positivity)
  refine ⟨n + n', Fin.append ω ω', Fin.append a a', Fin.append b b', max (max Y₀ Y₁) 1,
    fun Y hY => ?_⟩
  have hY0 : Y₀ ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hY)
  have hY1 : Y₁ ≤ Y := (le_max_right _ _).trans ((le_max_left _ _).trans hY)
  have hYpos : 0 < Y := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hY)
  have i1 := intervalIntegrable_sq_norm_sub hF hFb (measurable_trigPoly ω a b)
    (locBdd_trigPoly ω a b) hYpos.le
  have i2 := intervalIntegrable_sq_norm_sub hG hGb (measurable_trigPoly ω' a' b')
    (locBdd_trigPoly ω' a' b') hYpos.le
  have key := mean_sq_le_of_le_add
    (p := fun y => ‖F y + G y - trigPoly (Fin.append ω ω') (Fin.append a a') (Fin.append b b') y‖)
    (u := fun y => ‖F y - trigPoly ω a b y‖) (v := fun y => ‖G y - trigPoly ω' a' b' y‖) hYpos
    (fun y => norm_nonneg _) i1 i2
    (fun y => by rw [trigPoly_append, add_sub_add_comm]; exact norm_add_le _ _)
  linarith [h Y hY0, h' Y hY1]

/-- `B2Approx` is closed under continuous linear maps `ℝ^r → ℝ^s`. -/
theorem B2Approx.clm_comp {s : ℕ} (L : (Fin r → ℝ) →L[ℝ] (Fin s → ℝ)) {F : ℝ → Fin r → ℝ}
    (hF : Measurable F) (hFb : LocBdd F) (h : B2Approx F) : B2Approx (fun y => L (F y)) := by
  intro ε hε
  have hL : (0 : ℝ) < ‖L‖ ^ 2 + 1 := by positivity
  obtain ⟨n, ω, a, b, Y₀, h⟩ := h (ε / (‖L‖ ^ 2 + 1)) (by positivity)
  refine ⟨n, ω, fun k => L (a k), fun k => L (b k), max Y₀ 1, fun Y hY => ?_⟩
  have hY0 : Y₀ ≤ Y := (le_max_left _ _).trans hY
  have hYpos : 0 < Y := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hY)
  have i1 := intervalIntegrable_sq_norm_sub hF hFb (measurable_trigPoly ω a b)
    (locBdd_trigPoly ω a b) hYpos.le
  have key := mean_le_of_le
    (p := fun y => ‖L (F y) - trigPoly ω (fun k => L (a k)) (fun k => L (b k)) y‖ ^ 2)
    (g := fun y => ‖L‖ ^ 2 * ‖F y - trigPoly ω a b y‖ ^ 2) hYpos (fun y _ => sq_nonneg _)
    (i1.const_mul _)
    (fun y _ => by
      rw [← map_trigPoly, ← map_sub, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2)
  rw [intervalIntegral.integral_const_mul, mul_left_comm] at key
  have h1 := h Y hY0
  have h2 : ‖L‖ ^ 2 * (ε / (‖L‖ ^ 2 + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hL]; nlinarith [sq_nonneg ‖L‖]
  have h3 : ‖L‖ ^ 2 * ((1 / Y) * ∫ y in (0 : ℝ)..Y, ‖F y - trigPoly ω a b y‖ ^ 2)
      ≤ ‖L‖ ^ 2 * (ε / (‖L‖ ^ 2 + 1)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  linarith

/-- `B2Approx` is closed under scalar multiples. -/
theorem B2Approx.smul (c : ℝ) {F : ℝ → Fin r → ℝ} (hF : Measurable F) (hFb : LocBdd F)
    (h : B2Approx F) : B2Approx (fun y => c • F y) :=
  h.clm_comp (c • ContinuousLinearMap.id ℝ (Fin r → ℝ)) hF hFb

theorem B2Approx.neg {F : ℝ → Fin r → ℝ} (hF : Measurable F) (hFb : LocBdd F)
    (h : B2Approx F) : B2Approx (fun y => -F y) :=
  h.clm_comp (-ContinuousLinearMap.id ℝ (Fin r → ℝ)) hF hFb

theorem B2Approx.sub {F G : ℝ → Fin r → ℝ} (hF : Measurable F) (hFb : LocBdd F)
    (hG : Measurable G) (hGb : LocBdd G) (h₁ : B2Approx F) (h₂ : B2Approx G) :
    B2Approx (fun y => F y - G y) := by
  have := B2Approx.add (G := fun y => -G y) hF hFb hG.neg hGb.neg h₁ (h₂.neg hG hGb)
  simpa only [← sub_eq_add_neg] using this

/-- `B2Approx` is closed under constant shifts. -/
theorem B2Approx.add_const {F : ℝ → Fin r → ℝ} (hF : Measurable F) (hFb : LocBdd F)
    (h : B2Approx F) (v : Fin r → ℝ) : B2Approx (fun y => F y + v) :=
  h.add hF hFb measurable_const (locBdd_const v) (b2Approx_const v)

/-- `B2Approx` is closed under finite sums. -/
theorem B2Approx.sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → Fin r → ℝ}
    (hF : ∀ i ∈ s, Measurable (F i)) (hFb : ∀ i ∈ s, LocBdd (F i))
    (h : ∀ i ∈ s, B2Approx (F i)) : B2Approx (fun y => ∑ i ∈ s, F i y) := by
  classical
  suffices H : Measurable (fun y => ∑ i ∈ s, F i y) ∧ LocBdd (fun y => ∑ i ∈ s, F i y) ∧
      B2Approx (fun y => ∑ i ∈ s, F i y) from H.2.2
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨measurable_const, locBdd_const 0, b2Approx_const 0⟩
  | insert i s hi ih =>
    obtain ⟨m, lb, b2⟩ := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
      (fun j hj => hFb j (Finset.mem_insert_of_mem hj))
      (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hi1 := hF i (Finset.mem_insert_self i s)
    have hi2 := hFb i (Finset.mem_insert_self i s)
    have hi3 := h i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi]
    exact ⟨hi1.add m, hi2.add lb, hi3.add hi1 hi2 m lb b2⟩

/-- **Mean-square perturbation**: if the mean of `‖F - G‖²` over `[0, Y]` is eventually `≤ ε`
for every `ε > 0`, then `B2Approx F` implies `B2Approx G`. -/
theorem B2Approx.of_meanSquare {F G : ℝ → Fin r → ℝ} (hF : Measurable F) (hFb : LocBdd F)
    (hG : Measurable G) (hGb : LocBdd G)
    (hd : ∀ ε > 0, ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, (1 / Y) * ∫ y in (0 : ℝ)..Y, ‖F y - G y‖ ^ 2 ≤ ε)
    (h : B2Approx F) : B2Approx G := by
  intro ε hε
  obtain ⟨n, ω, a, b, Y₀, h⟩ := h (ε / 4) (by positivity)
  obtain ⟨Y₁, h'⟩ := hd (ε / 4) (by positivity)
  refine ⟨n, ω, a, b, max (max Y₀ Y₁) 1, fun Y hY => ?_⟩
  have hY0 : Y₀ ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hY)
  have hY1 : Y₁ ≤ Y := (le_max_right _ _).trans ((le_max_left _ _).trans hY)
  have hYpos : 0 < Y := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hY)
  have i1 := intervalIntegrable_sq_norm_sub hF hFb hG hGb hYpos.le
  have i2 := intervalIntegrable_sq_norm_sub hF hFb (measurable_trigPoly ω a b)
    (locBdd_trigPoly ω a b) hYpos.le
  have key := mean_sq_le_of_le_add (p := fun y => ‖G y - trigPoly ω a b y‖)
    (u := fun y => ‖F y - G y‖) (v := fun y => ‖F y - trigPoly ω a b y‖) hYpos
    (fun y => norm_nonneg _) i1 i2
    (fun y => by
      have e : G y - trigPoly ω a b y = -(F y - G y) + (F y - trigPoly ω a b y) := by abel
      rw [e]
      exact (norm_add_le _ _).trans (by rw [norm_neg]))
  linarith [h Y hY0, h' Y hY1]

/-- **Asymptotic perturbation** for `B2Approx`: `‖F y - G y‖ → 0` transfers `B2Approx`. -/
theorem B2Approx.of_tendsto_norm_sub {F G : ℝ → Fin r → ℝ} (hF : Measurable F) (hFb : LocBdd F)
    (hG : Measurable G) (hGb : LocBdd G) (hd : Tendsto (fun y => ‖F y - G y‖) atTop (𝓝 0))
    (h : B2Approx F) : B2Approx G := by
  refine h.of_meanSquare hF hFb hG hGb fun ε hε => ?_
  have hm : Measurable fun y => ‖F y - G y‖ ^ 2 := (hF.sub hG).norm.pow_const 2
  have hb : LocBdd fun y => ‖F y - G y‖ ^ 2 := fun Y => by
    obtain ⟨C, hC⟩ := (hFb.sub hGb) Y
    exact ⟨C ^ 2, fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC y hy) 2⟩
  have h0 : Tendsto (fun y => ‖F y - G y‖ ^ 2) atTop (𝓝 0) := by
    simpa using hd.pow 2
  obtain ⟨Y₀, hY₀⟩ := (Metric.tendsto_atTop.1 (tendsto_mean_zero_of_tendsto_zero' hm hb h0)) ε hε
  refine ⟨Y₀, fun Y hY => ?_⟩
  have := hY₀ Y hY
  rw [Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans this.le

/-! ### Scalar functions and coordinates -/

/-- Scalar version of `B2Approx`: `g : ℝ → ℝ` is approximable in mean square by scalar
trigonometric polynomials (i.e. `B2Approx` of `g` seen as `ℝ¹`-valued). -/
def B2ApproxReal (g : ℝ → ℝ) : Prop := B2Approx (fun y (_ : Fin 1) => g y)

theorem b2ApproxReal_iff (g : ℝ → ℝ) :
    B2ApproxReal g ↔ B2Approx (fun y (_ : Fin 1) => g y) := Iff.rfl

/-- The `i`-th coordinate, as a linear map `ℝ^r → ℝ¹`. -/
noncomputable def coordL (i : Fin r) : (Fin r → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.proj i

/-- The embedding `ℝ¹ → ℝ^r` into the `i`-th coordinate. -/
noncomputable def embedL (i : Fin r) : (Fin 1 → ℝ) →L[ℝ] (Fin r → ℝ) :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin r => ℝ) i).comp (ContinuousLinearMap.proj 0)

theorem coordL_apply (i : Fin r) (v : Fin r → ℝ) : coordL i v = fun _ => v i := rfl

theorem embedL_apply (i : Fin r) (w : Fin 1 → ℝ) : embedL i w = Pi.single i (w 0) := rfl

/-- Coordinates of a `B2Approx` function are `B2ApproxReal`. -/
theorem B2Approx.coord {F : ℝ → Fin r → ℝ} (hF : Measurable F) (hFb : LocBdd F)
    (h : B2Approx F) (i : Fin r) : B2ApproxReal (fun y => F y i) :=
  h.clm_comp (coordL i) hF hFb

/-- **Assembling a vector from scalar pieces**: if each `g i : ℝ → ℝ` is measurable, locally
bounded and `B2ApproxReal`, then `y ↦ (g i y)_i` is `B2Approx`. -/
theorem b2Approx_pi {g : Fin r → ℝ → ℝ} (hg : ∀ i, Measurable (g i)) (hgb : ∀ i, LocBdd (g i))
    (h : ∀ i, B2ApproxReal (g i)) : B2Approx (fun y i => g i y) := by
  have e : (fun y i => g i y) = fun y => ∑ i, embedL i (fun _ => g i y) := by
    funext y j
    simp [embedL_apply, Finset.sum_apply, Pi.single_apply]
  rw [e]
  have hm : ∀ i, Measurable (fun y (_ : Fin 1) => g i y) := fun i => measurable_toFin1 (hg i)
  refine B2Approx.sum Finset.univ (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_)
  · exact (embedL i).continuous.measurable.comp (hm i)
  · exact (hgb i).toFin1.clm (embedL i)
  · exact (h i).clm_comp (embedL i) (hm i) (hgb i).toFin1

/-- `F` is `B2Approx` iff each coordinate is `B2ApproxReal` (for `F` measurable, locally
bounded). -/
theorem b2Approx_iff_coord {F : ℝ → Fin r → ℝ} (hF : Measurable F) (hFb : LocBdd F) :
    B2Approx F ↔ ∀ i, B2ApproxReal (fun y => F y i) :=
  ⟨fun h i => h.coord hF hFb i, fun h =>
    b2Approx_pi (g := fun i y => F y i) (fun i => (measurable_pi_apply i).comp hF)
      (locBdd_pi_iff.1 hFb) h⟩

end b2

section b2real

theorem b2ApproxReal_const (c : ℝ) : B2ApproxReal (fun _ => c) := b2Approx_const _

/-- `Re Σ_k c_k·exp(i·ω_k·y)` is a scalar trigonometric polynomial, hence `B2ApproxReal`. -/
theorem b2ApproxReal_re_sum_exp {n : ℕ} (c : Fin n → ℂ) (ω : Fin n → ℝ) :
    B2ApproxReal (fun y => (∑ k, c k * Complex.exp (Complex.I * ω k * y)).re) :=
  b2Approx_re_sum_exp (r := 1) (fun k _ => c k) ω

/-- `Re Σ_{k ∈ S} c_k·exp(i·γ_k·y)` is `B2ApproxReal`, for any finset `S`. -/
theorem b2ApproxReal_re_finset_sum_exp {ι : Type*} (S : Finset ι) (c : ι → ℂ) (γ : ι → ℝ) :
    B2ApproxReal (fun y => (∑ k ∈ S, c k * Complex.exp (Complex.I * γ k * y)).re) :=
  b2Approx_re_finset_sum_exp (r := 1) S (fun k _ => c k) γ

theorem B2ApproxReal.add {f g : ℝ → ℝ} (hf : Measurable f) (hfb : LocBdd f) (hg : Measurable g)
    (hgb : LocBdd g) (h₁ : B2ApproxReal f) (h₂ : B2ApproxReal g) :
    B2ApproxReal (fun y => f y + g y) :=
  B2Approx.add (measurable_toFin1 hf) hfb.toFin1
    (measurable_toFin1 hg) hgb.toFin1 h₁ h₂

theorem B2ApproxReal.sub {f g : ℝ → ℝ} (hf : Measurable f) (hfb : LocBdd f) (hg : Measurable g)
    (hgb : LocBdd g) (h₁ : B2ApproxReal f) (h₂ : B2ApproxReal g) :
    B2ApproxReal (fun y => f y - g y) :=
  B2Approx.sub (measurable_toFin1 hf) hfb.toFin1
    (measurable_toFin1 hg) hgb.toFin1 h₁ h₂

theorem B2ApproxReal.const_mul (c : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (hfb : LocBdd f)
    (h : B2ApproxReal f) : B2ApproxReal (fun y => c * f y) :=
  B2Approx.smul c (measurable_toFin1 hf) hfb.toFin1 h

theorem B2ApproxReal.add_const {f : ℝ → ℝ} (hf : Measurable f) (hfb : LocBdd f)
    (h : B2ApproxReal f) (c : ℝ) : B2ApproxReal (fun y => f y + c) :=
  h.add hf hfb measurable_const (locBdd_const c) (b2ApproxReal_const c)

/-- Scalar mean-square perturbation. -/
theorem B2ApproxReal.of_meanSquare {f g : ℝ → ℝ} (hf : Measurable f) (hfb : LocBdd f)
    (hg : Measurable g) (hgb : LocBdd g)
    (hd : ∀ ε > 0, ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, (1 / Y) * ∫ y in (0 : ℝ)..Y, (f y - g y) ^ 2 ≤ ε)
    (h : B2ApproxReal f) : B2ApproxReal g := by
  refine B2Approx.of_meanSquare (measurable_toFin1 hf) hfb.toFin1
    (measurable_toFin1 hg) hgb.toFin1 ?_ h
  have e : ∀ y, ‖(fun _ : Fin 1 => f y) - (fun _ : Fin 1 => g y)‖ ^ 2 = (f y - g y) ^ 2 := by
    intro y
    have : ((fun _ : Fin 1 => f y) - fun _ : Fin 1 => g y) = fun _ : Fin 1 => f y - g y := rfl
    rw [this, pi_norm_const, Real.norm_eq_abs, sq_abs]
  simpa only [e] using hd

/-- Scalar asymptotic perturbation. -/
theorem B2ApproxReal.of_tendsto_sub {f g : ℝ → ℝ} (hf : Measurable f) (hfb : LocBdd f)
    (hg : Measurable g) (hgb : LocBdd g) (hd : Tendsto (fun y => f y - g y) atTop (𝓝 0))
    (h : B2ApproxReal f) : B2ApproxReal g := by
  refine B2Approx.of_tendsto_norm_sub (measurable_toFin1 hf) hfb.toFin1
    (measurable_toFin1 hg) hgb.toFin1 ?_ h
  have e : ∀ y, ‖(fun _ : Fin 1 => f y) - (fun _ : Fin 1 => g y)‖ = |f y - g y| := by
    intro y
    have : ((fun _ : Fin 1 => f y) - fun _ : Fin 1 => g y) = fun _ : Fin 1 => f y - g y := rfl
    rw [this, pi_norm_const, Real.norm_eq_abs]
  simp only [e]
  simpa using hd.abs

end b2real

/-! ## 8. The concrete functions -/

section concrete

/-- `π(x; q, a)` for real `x` is `Nat.primeCountingMod` at `⌊x⌋₊`. -/
theorem primeCountingMod_eq (x : ℝ) (q : ℕ) (a : ZMod q) :
    primeCountingMod x q a = Nat.primeCountingMod ⌊x⌋₊ q a := rfl

theorem primeCountingMod_natCast (n q : ℕ) (a : ZMod q) :
    primeCountingMod (n : ℝ) q a = Nat.primeCountingMod n q a := by
  rw [primeCountingMod_eq, Nat.floor_natCast]

/-- Sanity: summing `π(n; q, a)` over all residue classes gives `π(n)`. -/
theorem Nat.sum_primeCountingMod (q : ℕ) [NeZero q] (n : ℕ) :
    ∑ a : ZMod q, Nat.primeCountingMod n q a = Nat.primeCounting n := by
  classical
  unfold Nat.primeCountingMod
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
    Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ => (p : ZMod q)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.filter_filter]

/-- Sanity: summing `π(x; q, a)` over all residue classes gives `π(x)`. -/
theorem sum_primeCountingMod (q : ℕ) [NeZero q] (x : ℝ) :
    ∑ a : ZMod q, primeCountingMod x q a = Nat.primeCounting ⌊x⌋₊ :=
  Nat.sum_primeCountingMod q ⌊x⌋₊

theorem Nat.primeCountingMod_le (n q : ℕ) (a : ZMod q) :
    Nat.primeCountingMod n q a ≤ n + 1 := by
  unfold Nat.primeCountingMod
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem Nat.primeCountingMod_mono (q : ℕ) (a : ZMod q) :
    Monotone fun n => Nat.primeCountingMod n q a := by
  intro m n hmn
  unfold Nat.primeCountingMod
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_subset_range.2 (Nat.succ_le_succ hmn)))

/-- Sanity: `π(10; 4, 1) = 1` (the prime `5`). -/
theorem primeCountingMod_ten_four_one : primeCountingMod 10 4 1 = 1 := by
  rw [primeCountingMod_eq, show ⌊(10 : ℝ)⌋₊ = 10 from Nat.floor_ofNat 10]
  decide

/-- Sanity: `π(10; 4, 3) = 2` (the primes `3, 7`). -/
theorem primeCountingMod_ten_four_three : primeCountingMod 10 4 3 = 2 := by
  rw [primeCountingMod_eq, show ⌊(10 : ℝ)⌋₊ = 10 from Nat.floor_ofNat 10]
  decide

theorem measurable_primeCountingMod (q : ℕ) (a : ZMod q) :
    Measurable fun x : ℝ => (primeCountingMod x q a : ℝ) :=
  (measurable_from_nat (f := fun n : ℕ => (Nat.primeCountingMod n q a : ℝ))).comp
    Nat.measurable_floor

theorem measurable_wintnerFun : Measurable wintnerFun := by
  show Measurable fun y : ℝ => Real.exp (-y / 2) * (Chebyshev.psi (Real.exp y) - Real.exp y)
  have h1 : Measurable fun y : ℝ => Chebyshev.psi (Real.exp y) :=
    (Chebyshev.psi_mono.comp Real.exp_monotone).measurable
  exact (Real.measurable_exp.comp (measurable_id.neg.div_const 2)).mul
    (h1.sub Real.measurable_exp)

/-- `wintnerFun` is bounded on every `[0, Y]`. -/
theorem wintnerFun_locBdd : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) Y, |wintnerFun y| ≤ C := by
  intro Y
  refine ⟨Chebyshev.psi (Real.exp Y) + Real.exp Y, fun y hy => ?_⟩
  unfold wintnerFun
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-y / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hy.1])
  have h2 : |Chebyshev.psi (Real.exp y) - Real.exp y|
      ≤ Chebyshev.psi (Real.exp Y) + Real.exp Y := by
    have a1 := Chebyshev.psi_mono (Real.exp_le_exp.2 hy.2)
    have a2 := Chebyshev.psi_nonneg (Real.exp y)
    have a3 := Real.exp_le_exp.2 hy.2
    have a4 := Real.exp_pos y
    rw [abs_le]; constructor <;> linarith
  calc Real.exp (-y / 2) * |Chebyshev.psi (Real.exp y) - Real.exp y|
      ≤ 1 * (Chebyshev.psi (Real.exp Y) + Real.exp Y) :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem locBdd_wintnerFun : LocBdd wintnerFun := wintnerFun_locBdd

theorem measurable_raceVector (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) :
    Measurable (raceVector q a) := by
  refine measurable_pi_iff.2 fun i => ?_
  show Measurable fun x : ℝ => Real.log x / Real.sqrt x *
    ((q.totient : ℝ) * (primeCountingMod x q (a i) : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ))
  exact (Real.measurable_log.div Real.continuous_sqrt.measurable).mul
    (((measurable_primeCountingMod q (a i)).const_mul _).sub
      ((measurable_from_nat (f := fun n : ℕ => (Nat.primeCounting n : ℝ))).comp
        Nat.measurable_floor))

theorem measurable_raceVector_comp_exp (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) :
    Measurable fun y : ℝ => raceVector q a (Real.exp y) :=
  (measurable_raceVector q a).comp Real.measurable_exp

/-- `y ↦ raceVector q a (e^y)` is bounded on every `[0, Y]`. -/
theorem raceVector_comp_exp_locBdd (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) :
    ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) Y, ‖raceVector q a (Real.exp y)‖ ≤ C := by
  intro Y
  refine ⟨Y * ((q.totient : ℝ) * ((⌊Real.exp Y⌋₊ : ℝ) + 1) + ((⌊Real.exp Y⌋₊ : ℝ) + 1)),
    fun y hy => ?_⟩
  have hY0 : 0 ≤ Y := hy.1.trans hy.2
  have hfl : ⌊Real.exp y⌋₊ ≤ ⌊Real.exp Y⌋₊ := Nat.floor_le_floor (Real.exp_le_exp.2 hy.2)
  have hN : (0 : ℝ) ≤ (⌊Real.exp Y⌋₊ : ℝ) + 1 := by positivity
  have hφ : (0 : ℝ) ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  show ‖Real.log (Real.exp y) / Real.sqrt (Real.exp y) *
    ((q.totient : ℝ) * (primeCountingMod (Real.exp y) q (a i) : ℝ)
      - (Nat.primeCounting ⌊Real.exp y⌋₊ : ℝ))‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.log_exp]
  have hsq : 1 ≤ Real.sqrt (Real.exp y) := by
    rw [Real.one_le_sqrt]; exact Real.one_le_exp hy.1
  have h1 : |y / Real.sqrt (Real.exp y)| ≤ Y := by
    rw [abs_of_nonneg (div_nonneg hy.1 (Real.sqrt_nonneg _))]
    exact (div_le_self hy.1 hsq).trans hy.2
  have hp1 : (primeCountingMod (Real.exp y) q (a i) : ℝ) ≤ (⌊Real.exp Y⌋₊ : ℝ) + 1 := by
    have : primeCountingMod (Real.exp y) q (a i) ≤ ⌊Real.exp Y⌋₊ + 1 :=
      (Nat.primeCountingMod_le _ _ _).trans (Nat.succ_le_succ hfl)
    exact_mod_cast this
  have hp2 : (Nat.primeCounting ⌊Real.exp y⌋₊ : ℝ) ≤ (⌊Real.exp Y⌋₊ : ℝ) + 1 := by
    have : Nat.primeCounting ⌊Real.exp y⌋₊ ≤ ⌊Real.exp Y⌋₊ + 1 := by
      rw [Nat.primeCounting, Nat.primeCounting']
      exact le_trans (Nat.count_le _) (Nat.succ_le_succ hfl)
    exact_mod_cast this
  have hp0 : (0 : ℝ) ≤ (primeCountingMod (Real.exp y) q (a i) : ℝ) := Nat.cast_nonneg _
  have hp3 : (0 : ℝ) ≤ (Nat.primeCounting ⌊Real.exp y⌋₊ : ℝ) := Nat.cast_nonneg _
  have h2 : |(q.totient : ℝ) * (primeCountingMod (Real.exp y) q (a i) : ℝ)
      - (Nat.primeCounting ⌊Real.exp y⌋₊ : ℝ)|
      ≤ (q.totient : ℝ) * ((⌊Real.exp Y⌋₊ : ℝ) + 1) + ((⌊Real.exp Y⌋₊ : ℝ) + 1) := by
    have h3 : (q.totient : ℝ) * (primeCountingMod (Real.exp y) q (a i) : ℝ)
        ≤ (q.totient : ℝ) * ((⌊Real.exp Y⌋₊ : ℝ) + 1) := mul_le_mul_of_nonneg_left hp1 hφ
    have h4 : (0 : ℝ) ≤ (q.totient : ℝ) * (primeCountingMod (Real.exp y) q (a i) : ℝ) :=
      mul_nonneg hφ hp0
    rw [abs_le]; constructor <;> linarith
  exact mul_le_mul h1 h2 (abs_nonneg _) hY0

theorem locBdd_raceVector_comp_exp (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) :
    LocBdd fun y : ℝ => raceVector q a (Real.exp y) := raceVector_comp_exp_locBdd q a

end concrete

/-! ## 1, 2, 7. Uniqueness, push-forward, sanity -/

section unique
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [HasOuterApproxClosed E]
  [BorelSpace E]

/-- **Uniqueness** of the limiting distribution (on any space where bounded continuous functions
separate finite Borel measures, e.g. any pseudo-metrizable space). -/
theorem HasLimitingDistribution.unique {F : ℝ → E} {μ ν : ProbabilityMeasure E}
    (h₁ : HasLimitingDistribution F μ) (h₂ : HasLimitingDistribution F ν) : μ = ν := by
  have := ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := (μ : Measure E))
    (ν := (ν : Measure E)) fun f => tendsto_nhds_unique (h₁ f) (h₂ f)
  exact Subtype.ext this

/-- **Uniqueness** of the limiting logarithmic distribution. -/
theorem HasLimitingLogDistribution.unique {F : ℝ → E} {μ ν : ProbabilityMeasure E}
    (h₁ : HasLimitingLogDistribution F μ) (h₂ : HasLimitingLogDistribution F ν) : μ = ν := by
  have := ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := (μ : Measure E))
    (ν := (ν : Measure E)) fun f => tendsto_nhds_unique (h₁ f) (h₂ f)
  exact Subtype.ext this

end unique

section map
variable {E E' : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [TopologicalSpace E'] [MeasurableSpace E'] [BorelSpace E']

theorem integral_bcf_map (μ : ProbabilityMeasure E) {g : E → E'} (hg : Continuous g)
    (f : E' →ᵇ ℝ) :
    ∫ x, f x ∂((μ.map g : ProbabilityMeasure E') : Measure E') = ∫ x, f (g x) ∂(μ : Measure E) := by
  rw [ProbabilityMeasure.toMeasure_map]
  exact integral_map hg.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable

/-- **Push-forward**: if `F` has limiting distribution `μ` and `g` is continuous, then `g ∘ F` has
limiting distribution `μ.map g`. -/
theorem HasLimitingDistribution.map {F : ℝ → E} {μ : ProbabilityMeasure E}
    (h : HasLimitingDistribution F μ) {g : E → E'} (hg : Continuous g) :
    HasLimitingDistribution (fun y => g (F y)) (μ.map g) := by
  intro f
  rw [integral_bcf_map μ hg f]
  exact h (f.compContinuous ⟨g, hg⟩)

/-- **Push-forward**, logarithmic version. -/
theorem HasLimitingLogDistribution.map {F : ℝ → E} {μ : ProbabilityMeasure E}
    (h : HasLimitingLogDistribution F μ) {g : E → E'} (hg : Continuous g) :
    HasLimitingLogDistribution (fun y => g (F y)) (μ.map g) := by
  intro f
  rw [integral_bcf_map μ hg f]
  exact h (f.compContinuous ⟨g, hg⟩)

end map

section sanity
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Sanity: a constant function has limiting distribution the Dirac mass. -/
theorem hasLimitingDistribution_const (c : E) :
    HasLimitingDistribution (fun _ : ℝ => c) (diracProba c) := by
  intro f
  have e : ∫ x, f x ∂((diracProba c : ProbabilityMeasure E) : Measure E) = f c :=
    integral_dirac' _ _ f.continuous.measurable.stronglyMeasurable
  rw [e]
  refine (tendsto_const_nhds (x := f c)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Y hY
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- Sanity: a constant function has limiting logarithmic distribution the Dirac mass. -/
theorem hasLimitingLogDistribution_const (c : E) :
    HasLimitingLogDistribution (fun _ : ℝ => c) (diracProba c) :=
  (hasLimitingLogDistribution_iff measurable_const).2 (hasLimitingDistribution_const c)

/-- Sanity: an eventually constant measurable function has limiting distribution the Dirac mass. -/
theorem hasLimitingDistribution_of_eventually_const {F : ℝ → E} (hF : Measurable F) (c : E)
    (h : ∀ᶠ y in atTop, F y = c) : HasLimitingDistribution F (diracProba c) :=
  (hasLimitingDistribution_const c).congr_eventually measurable_const hF
    (h.mono fun _ h => h.symm)

/-- Sanity: a function converging to `c` has limiting distribution the Dirac mass at `c`. -/
theorem hasLimitingDistribution_of_tendsto {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V]
    [OpensMeasurableSpace V] {F : ℝ → V} (hF : Measurable F) {c : V}
    (h : Tendsto F atTop (𝓝 c)) : HasLimitingDistribution F (diracProba c) :=
  (hasLimitingDistribution_const c).of_tendsto_dist measurable_const hF
    (by simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.1 h)

end sanity

/-! ## Further sanity and convenience -/

/-- The change of variables for the Rubinstein–Sarnak vector: it has limiting logarithmic
distribution `μ` iff `y ↦ raceVector q a (e^y)` has limiting distribution `μ`. -/
theorem hasLimitingLogDistribution_raceVector_iff (q : ℕ) {r : ℕ} (a : Fin r → ZMod q)
    {μ : ProbabilityMeasure (Fin r → ℝ)} :
    HasLimitingLogDistribution (raceVector q a) μ ↔
      HasLimitingDistribution (fun y => raceVector q a (Real.exp y)) μ :=
  hasLimitingLogDistribution_iff (measurable_raceVector q a)

/-- Sanity (the definition is not vacuous): a measurable function with `‖F y‖ → ∞` has **no**
limiting distribution. -/
theorem not_hasLimitingDistribution_of_tendsto_norm_atTop {V : Type*} [NormedAddCommGroup V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {F : ℝ → V} (hF : Measurable F)
    (h : Tendsto (fun y => ‖F y‖) atTop atTop) (μ : ProbabilityMeasure V) :
    ¬ HasLimitingDistribution F μ := by
  intro H
  have key : ∀ R : ℝ, (μ : Measure V) (Metric.closedBall 0 R) = 0 := by
    intro R
    have hgc : Continuous fun x : V => max 0 (min 1 (R + 1 - ‖x‖)) :=
      continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
    have hg0 : ∀ x : V, 0 ≤ max 0 (min 1 (R + 1 - ‖x‖)) := fun x => le_max_left _ _
    have hg1 : ∀ x : V, max 0 (min 1 (R + 1 - ‖x‖)) ≤ 1 :=
      fun x => max_le zero_le_one (min_le_left _ _)
    obtain ⟨f, hf⟩ : ∃ f : V →ᵇ ℝ, ∀ x, f x = max 0 (min 1 (R + 1 - ‖x‖)) :=
      ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hgc 1 (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hg1 x), fun x => rfl⟩
    have hz : Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0 : ℝ)..Y, f (F y)) atTop (𝓝 0) := by
      refine tendsto_mean_zero_of_tendsto_zero (C := 1) (measurable_bcf_comp f hF)
        (fun y => by rw [hf, abs_of_nonneg (hg0 _)]; exact hg1 _) ?_
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [h.eventually_ge_atTop (R + 1)] with y hy
      rw [hf, max_eq_left]
      exact (min_le_right _ _).trans (by linarith)
    have hint0 : ∫ x, f x ∂(μ : Measure V) = 0 := tendsto_nhds_unique (H f) hz
    have hfi : Integrable f (μ : Measure V) := f.integrable _
    have h1 : ∫ x in Metric.closedBall (0 : V) R, f x ∂(μ : Measure V)
        ≤ ∫ x, f x ∂(μ : Measure V) :=
      setIntegral_le_integral hfi (ae_of_all _ fun x => by rw [hf]; exact hg0 x)
    have h2 : ∫ x in Metric.closedBall (0 : V) R, f x ∂(μ : Measure V)
        = ((μ : Measure V) (Metric.closedBall 0 R)).toReal := by
      rw [setIntegral_congr_fun (g := fun _ => (1 : ℝ)) Metric.isClosed_closedBall.measurableSet
        (fun x hx => by
          have hx' : ‖x‖ ≤ R := by simpa using hx
          show f x = 1
          rw [hf, min_eq_left (by linarith), max_eq_right zero_le_one])]
      simp [Measure.real]
    rw [hint0, h2] at h1
    have h3 := le_antisymm h1 ENNReal.toReal_nonneg
    rcases (ENNReal.toReal_eq_zero_iff _).1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 (measure_ne_top _ _)
  have hU : (Set.univ : Set V) = ⋃ n : ℕ, Metric.closedBall (0 : V) (n : ℝ) := by
    ext x
    simp only [mem_univ, mem_iUnion, Metric.mem_closedBall, dist_zero_right, true_iff]
    exact exists_nat_ge ‖x‖
  have h0 : (μ : Measure V) Set.univ = 0 := by
    rw [hU]; exact measure_iUnion_null fun n => key n
  rw [measure_univ] at h0
  exact one_ne_zero h0

/-- Sanity: the identity `y ↦ y` has no limiting distribution. -/
theorem not_hasLimitingDistribution_id (μ : ProbabilityMeasure ℝ) :
    ¬ HasLimitingDistribution (fun y : ℝ => y) μ :=
  not_hasLimitingDistribution_of_tendsto_norm_atTop measurable_id
    (tendsto_norm_atTop_atTop.comp tendsto_id) μ

end ChebyshevBias
