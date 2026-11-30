/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
LimitC.lean — the abstract limiting-distribution theorem:
a measurable, locally bounded F : ℝ → ℝ^r that is approximable by trigonometric polynomials in
the Besicovitch B² seminorm has a limiting distribution.

Route: (1) for a trigonometric polynomial P and continuous f, the mean of f ∘ P exists
(Stone–Weierstrass on a closed ball + the linear span of cos(ω·), sin(ω·) is closed under
products + explicit means of cos, sin); (2) B²-approximation and the second-moment bound
transfer existence of the mean to f ∘ F for every bounded continuous f; (3) the empirical
measures are tight (Markov), so by Prokhorov an ultrafilter limit μ₀ exists, and ∫ f dμ₀ is
forced to be the mean of f ∘ F.
-/
import ChebyshevBias.Defs

set_option linter.all false

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

namespace ChebyshevBias

namespace LimitC

/-- The mean (1/Y)·∫₀^Y g. -/
noncomputable def M (g : ℝ → ℝ) (Y : ℝ) : ℝ := (1 / Y) * ∫ y in (0:ℝ)..Y, g y

/-- g has a mean value. -/
def HasMean (g : ℝ → ℝ) : Prop := ∃ m, Tendsto (M g) atTop (𝓝 m)

lemma hasMean_of_approx (g : ℝ → ℝ)
    (H : ∀ ε > 0, ∃ h : ℝ → ℝ, HasMean h ∧ ∀ᶠ Y in atTop, |M g Y - M h Y| ≤ ε) : HasMean g := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨h, ⟨m, hm⟩, hgh⟩ := H (ε / 4) (by positivity)
  have h1 : ∀ᶠ Y in atTop, |M h Y - m| < ε / 8 := by
    have := (Metric.tendsto_nhds.1 hm) (ε / 8) (by positivity)
    simpa [Real.dist_eq] using this
  obtain ⟨N, hN⟩ := (h1.and hgh).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a1, a2⟩ := hN n hn
  obtain ⟨b1, b2⟩ := hN N le_rfl
  rw [Real.dist_eq]
  rw [abs_lt] at a1 b1 ⊢
  rw [abs_le] at a2 b2
  constructor <;> linarith

lemma M_tendsto_zero_of_bounded (g : ℝ → ℝ) (B : ℝ) (hB : ∀ Y, |∫ y in (0:ℝ)..Y, g y| ≤ B) :
    Tendsto (M g) atTop (𝓝 0) := by
  have h0 : Tendsto (fun Y : ℝ => B / Y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_gt_atTop 0] with Y hY
  calc ‖M g Y‖ = (1 / Y) * |∫ y in (0:ℝ)..Y, g y| := by
        rw [M, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / Y)]
    _ ≤ (1 / Y) * B := mul_le_mul_of_nonneg_left (hB Y) (by positivity)
    _ = B / Y := by ring

lemma hasMean_cos (ω : ℝ) : HasMean (fun y => Real.cos (ω * y)) := by
  by_cases hω : ω = 0
  · subst hω
    refine ⟨1, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with Y hY
    have : ∫ y in (0:ℝ)..Y, Real.cos (0 * y) = Y := by simp
    rw [M, this]
    field_simp
  · refine ⟨0, M_tendsto_zero_of_bounded _ (|ω|⁻¹ * 2) fun Y => ?_⟩
    rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hω, integral_cos, smul_eq_mul,
      abs_mul, abs_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_le]
    constructor <;>
      linarith [Real.sin_le_one (ω * Y), Real.neg_one_le_sin (ω * Y), Real.sin_le_one (ω * 0),
        Real.neg_one_le_sin (ω * 0)]

lemma hasMean_sin (ω : ℝ) : HasMean (fun y => Real.sin (ω * y)) := by
  by_cases hω : ω = 0
  · subst hω
    exact ⟨0, M_tendsto_zero_of_bounded _ 0 fun Y => by simp⟩
  · refine ⟨0, M_tendsto_zero_of_bounded _ (|ω|⁻¹ * 2) fun Y => ?_⟩
    rw [intervalIntegral.integral_comp_mul_left (f := Real.sin) hω, integral_sin, smul_eq_mul,
      abs_mul, abs_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_le]
    constructor <;>
      linarith [Real.cos_le_one (ω * Y), Real.neg_one_le_cos (ω * Y), Real.cos_le_one (ω * 0),
        Real.neg_one_le_cos (ω * 0)]

lemma M_add {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (Y : ℝ) :
    M (g + h) Y = M g Y + M h Y := by
  simp only [M, Pi.add_apply]
  rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  ring

lemma M_smul (c : ℝ) (g : ℝ → ℝ) (Y : ℝ) : M (c • g) Y = c * M g Y := by
  simp only [M, Pi.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Continuous with a mean value. -/
def Nice (g : ℝ → ℝ) : Prop := Continuous g ∧ HasMean g

lemma nice_add {g h : ℝ → ℝ} (hg : Nice g) (hh : Nice h) : Nice (g + h) := by
  obtain ⟨m1, hm1⟩ := hg.2
  obtain ⟨m2, hm2⟩ := hh.2
  exact ⟨hg.1.add hh.1, m1 + m2, (hm1.add hm2).congr fun Y => (M_add hg.1 hh.1 Y).symm⟩

lemma nice_smul (c : ℝ) {g : ℝ → ℝ} (hg : Nice g) : Nice (c • g) := by
  obtain ⟨m1, hm1⟩ := hg.2
  exact ⟨hg.1.const_smul c, c * m1, (hm1.const_mul c).congr fun Y => (M_smul c g Y).symm⟩

noncomputable def cosF (ω : ℝ) : ℝ → ℝ := fun y => Real.cos (ω * y)
noncomputable def sinF (ω : ℝ) : ℝ → ℝ := fun y => Real.sin (ω * y)

/-- Scalar real trigonometric polynomials. -/
noncomputable abbrev V : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range cosF ∪ Set.range sinF)

lemma cosF_mem (ω : ℝ) : cosF ω ∈ V := Submodule.subset_span (Or.inl ⟨ω, rfl⟩)
lemma sinF_mem (ω : ℝ) : sinF ω ∈ V := Submodule.subset_span (Or.inr ⟨ω, rfl⟩)

lemma nice_of_mem_V {g : ℝ → ℝ} (hg : g ∈ V) : Nice g := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨ω, rfl⟩ | ⟨ω, rfl⟩
    · exact ⟨by unfold cosF; fun_prop, hasMean_cos ω⟩
    · exact ⟨by unfold sinF; fun_prop, hasMean_sin ω⟩
  | zero => exact ⟨continuous_zero, 0, M_tendsto_zero_of_bounded _ 0 fun Y => by simp⟩
  | add x y _ _ hx hy => exact nice_add hx hy
  | smul a x _ hx => exact nice_smul a hx

lemma one_mem_V : (1 : ℝ → ℝ) ∈ V := by
  have : (1 : ℝ → ℝ) = cosF 0 := by ext y; simp [cosF]
  rw [this]; exact cosF_mem 0

lemma mul_mem_V {u v : ℝ → ℝ} (hu : u ∈ V) (hv : v ∈ V) : u * v ∈ V := by
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hy with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have : cosF a * cosF b = (1 / 2 : ℝ) • (cosF (a - b) + cosF (a + b)) := by
        ext y
        simp only [cosF, Pi.mul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, sub_mul, add_mul,
          Real.cos_sub, Real.cos_add]
        ring
      rw [this]; exact V.smul_mem _ (V.add_mem (cosF_mem _) (cosF_mem _))
    · have : cosF a * sinF b = (1 / 2 : ℝ) • (sinF (a + b) - sinF (a - b)) := by
        ext y
        simp only [cosF, sinF, Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_mul,
          add_mul, Real.sin_sub, Real.sin_add]
        ring
      rw [this]; exact V.smul_mem _ (V.sub_mem (sinF_mem _) (sinF_mem _))
    · have : sinF a * cosF b = (1 / 2 : ℝ) • (sinF (a + b) + sinF (a - b)) := by
        ext y
        simp only [cosF, sinF, Pi.mul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, sub_mul,
          add_mul, Real.sin_sub, Real.sin_add]
        ring
      rw [this]; exact V.smul_mem _ (V.add_mem (sinF_mem _) (sinF_mem _))
    · have : sinF a * sinF b = (1 / 2 : ℝ) • (cosF (a - b) - cosF (a + b)) := by
        ext y
        simp only [cosF, sinF, Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_mul,
          add_mul, Real.cos_sub, Real.cos_add]
        ring
      rw [this]; exact V.smul_mem _ (V.sub_mem (cosF_mem _) (cosF_mem _))
  | zero_left y hy => rw [zero_mul]; exact V.zero_mem
  | zero_right x hx => rw [mul_zero]; exact V.zero_mem
  | add_left x y z _ _ _ h1 h2 => rw [add_mul]; exact V.add_mem h1 h2
  | add_right x y z _ _ _ h1 h2 => rw [mul_add]; exact V.add_mem h1 h2
  | smul_left c x y _ _ h => rw [smul_mul_assoc]; exact V.smul_mem c h
  | smul_right c x y _ _ h => rw [mul_smul_comm]; exact V.smul_mem c h

section TrigPoly

variable {n r : ℕ} (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ))

lemma trigPoly_coord_mem (i : Fin r) : (fun y => trigPoly ω a b y i) ∈ V := by
  have : (fun y => trigPoly ω a b y i) = ∑ k, (a k i • cosF (ω k) + b k i • sinF (ω k)) := by
    ext y
    simp [trigPoly, cosF, sinF, mul_comm]
  rw [this]
  exact V.sum_mem fun k _ => V.add_mem (V.smul_mem _ (cosF_mem _)) (V.smul_mem _ (sinF_mem _))

lemma trigPoly_norm_le (y : ℝ) : ‖trigPoly ω a b y‖ ≤ ∑ k, (‖a k‖ + ‖b k‖) := by
  unfold trigPoly
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _))
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((Real.norm_eq_abs _).trans_le (Real.abs_sin_le_one _))

lemma trigPoly_continuous : Continuous (trigPoly ω a b) := by
  show Continuous (fun y => ∑ k, (Real.cos (ω k * y) • a k + Real.sin (ω k * y) • b k))
  fun_prop

end TrigPoly

lemma abs_M_sub_le_M {g h k : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y)
    (hg : IntervalIntegrable g volume 0 Y) (hh : IntervalIntegrable h volume 0 Y)
    (hk : IntervalIntegrable k volume 0 Y) (H : ∀ y, |g y - h y| ≤ k y) :
    |M g Y - M h Y| ≤ M k Y := by
  have : M g Y - M h Y = (1 / Y) * ∫ y in (0:ℝ)..Y, (g y - h y) := by
    rw [M, M, intervalIntegral.integral_sub hg hh]; ring
  rw [this, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / Y), M]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact intervalIntegral.norm_integral_le_of_norm_le (f := fun y => g y - h y) hY.le
    (Eventually.of_forall fun y _ => H y) hk

lemma M_const (c : ℝ) {Y : ℝ} (hY : 0 < Y) : M (fun _ => c) Y = c := by
  rw [M, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

lemma abs_M_sub_le {g h : ℝ → ℝ} {c Y : ℝ} (hY : 0 < Y)
    (hg : IntervalIntegrable g volume 0 Y) (hh : IntervalIntegrable h volume 0 Y)
    (H : ∀ y, |g y - h y| ≤ c) : |M g Y - M h Y| ≤ c := by
  have := abs_M_sub_le_M hY hg hh (intervalIntegrable_const (c := c)) H
  rwa [M_const c hY] at this

lemma ii_affine {k₁ k₂ : ℝ → ℝ} {Y : ℝ} (c₀ c₁ c₂ : ℝ)
    (h1 : IntervalIntegrable k₁ volume 0 Y) (h2 : IntervalIntegrable k₂ volume 0 Y) :
    IntervalIntegrable (fun y => c₀ + c₁ * k₁ y + c₂ * k₂ y) volume 0 Y :=
  (intervalIntegrable_const.add (h1.const_mul c₁)).add (h2.const_mul c₂)

lemma M_affine {k₁ k₂ : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y) (c₀ c₁ c₂ : ℝ)
    (h1 : IntervalIntegrable k₁ volume 0 Y) (h2 : IntervalIntegrable k₂ volume 0 Y) :
    M (fun y => c₀ + c₁ * k₁ y + c₂ * k₂ y) Y = c₀ + c₁ * M k₁ Y + c₂ * M k₂ Y := by
  unfold M
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add (h1.const_mul c₁))
      (h2.const_mul c₂),
    intervalIntegral.integral_add intervalIntegrable_const (h1.const_mul c₁),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

lemma M_le_of_le {g k : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y) (hg : IntervalIntegrable g volume 0 Y)
    (hk : IntervalIntegrable k volume 0 Y) (H : ∀ y, g y ≤ k y) : M g Y ≤ M k Y := by
  unfold M
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hY.le hg hk fun y _ => H y)
    (by positivity)

/-- Step 1: the mean of f ∘ P exists for a trigonometric polynomial P and continuous f. -/
lemma hasMean_comp_trigPoly {n r : ℕ} (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ))
    (f : (Fin r → ℝ) → ℝ) (hf : Continuous f) :
    HasMean (fun y => f (trigPoly ω a b y)) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∑ k, (‖a k‖ + ‖b k‖) := ⟨_, rfl⟩
  haveI : CompactSpace (Metric.closedBall (0 : Fin r → ℝ) R) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 R)
  have hPK : ∀ y, trigPoly ω a b y ∈ Metric.closedBall (0 : Fin r → ℝ) R := fun y => by
    rw [mem_closedBall_zero_iff, hR]; exact trigPoly_norm_le ω a b y
  obtain ⟨Pk, hPk⟩ : ∃ Pk : ℝ → Metric.closedBall (0 : Fin r → ℝ) R,
      ∀ y, (Pk y).1 = trigPoly ω a b y := ⟨fun y => ⟨trigPoly ω a b y, hPK y⟩, fun y => rfl⟩
  have hPkc : Continuous Pk := by
    rw [continuous_induced_rng]
    exact (trigPoly_continuous ω a b).congr fun y => (hPk y).symm
  obtain ⟨coord, hcoord⟩ : ∃ coord : Fin r → C(Metric.closedBall (0 : Fin r → ℝ) R, ℝ),
      ∀ i x, coord i x = x.1 i := ⟨fun i => ⟨fun x => x.1 i, (continuous_apply i).comp continuous_subtype_val⟩, fun i x => rfl⟩
  have hsep : (Algebra.adjoin ℝ (Set.range coord)).SeparatesPoints := by
    intro x y hxy
    have : ∃ i, x.1 i ≠ y.1 i := by
      by_contra hcon
      push Not at hcon
      exact hxy (Subtype.ext (funext hcon))
    obtain ⟨i, hi⟩ := this
    refine ⟨coord i, ⟨coord i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, ?_⟩
    rw [hcoord, hcoord]; exact hi
  have hA : ∀ g ∈ Algebra.adjoin ℝ (Set.range coord), (fun y => g (Pk y)) ∈ V := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have : (fun y => coord i (Pk y)) = fun y => trigPoly ω a b y i := by
        ext y; rw [hcoord, hPk]
      rw [this]
      exact trigPoly_coord_mem ω a b i
    | algebraMap c =>
      have : (fun y => (algebraMap ℝ C(Metric.closedBall (0 : Fin r → ℝ) R, ℝ) c) (Pk y))
          = c • (1 : ℝ → ℝ) := by
        ext y; simp
      rw [this]; exact V.smul_mem _ one_mem_V
    | add x y _ _ hx hy => exact V.add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem_V hx hy
  apply hasMean_of_approx
  intro ε hε
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (Algebra.adjoin ℝ (Set.range coord)) hsep
    (fun x : Metric.closedBall (0 : Fin r → ℝ) R => f x.1) (by fun_prop) ε hε
  refine ⟨fun y => (g : C(Metric.closedBall (0 : Fin r → ℝ) R, ℝ)) (Pk y),
    (nice_of_mem_V (hA g g.2)).2, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with Y hY
  refine abs_M_sub_le hY ((hf.comp (trigPoly_continuous ω a b)).intervalIntegrable _ _)
    (((g : C(Metric.closedBall (0 : Fin r → ℝ) R, ℝ)).continuous.comp hPkc).intervalIntegrable _ _)
    fun y => ?_
  have := (hg (Pk y)).le
  rw [hPk, Real.norm_eq_abs, abs_sub_comm] at this
  exact this

lemma intervalIntegrable_of_bdd {g : ℝ → ℝ} (hg : Measurable g) {Y C : ℝ} (hY : 0 ≤ Y)
    (hb : ∀ y ∈ Set.Icc (0:ℝ) Y, |g y| ≤ C) : IntervalIntegrable g volume 0 Y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
  exact Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hg.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => hb y (Ioc_subset_Icc_self hy))

lemma ii_sq_norm {r : ℕ} {G : ℝ → (Fin r → ℝ)} (hG : Measurable G) {Y C : ℝ} (hY : 0 ≤ Y)
    (hb : ∀ y ∈ Set.Icc (0:ℝ) Y, ‖G y‖ ≤ C) :
    IntervalIntegrable (fun y => ‖G y‖ ^ 2) volume 0 Y :=
  intervalIntegrable_of_bdd (C := C ^ 2) (hG.norm.pow_const 2) hY fun y hy => by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb y hy) 2

section Transfer

variable {r : ℕ} {F : ℝ → (Fin r → ℝ)}

lemma ii_F (hF : Measurable F) (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C)
    {Y : ℝ} (hY : 0 ≤ Y) : IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume 0 Y := by
  obtain ⟨C, hC⟩ := hloc Y
  exact ii_sq_norm hF hY hC

lemma ii_F_sub (hF : Measurable F) (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C)
    {n : ℕ} (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) {Y : ℝ} (hY : 0 ≤ Y) :
    IntervalIntegrable (fun y => ‖F y - trigPoly ω a b y‖ ^ 2) volume 0 Y := by
  obtain ⟨C, hC⟩ := hloc Y
  exact ii_sq_norm (hF.sub (trigPoly_continuous ω a b).measurable) hY
    (C := C + ∑ k, (‖a k‖ + ‖b k‖)) fun y hy =>
      (norm_sub_le _ _).trans (add_le_add (hC y hy) (trigPoly_norm_le ω a b y))

lemma exists_R (c e : ℝ) (hc : 0 ≤ c) (he : 0 < e) : ∃ R : ℝ, 1 ≤ R ∧ c / R ^ 2 ≤ e := by
  have h0 : 0 ≤ c / e := by positivity
  refine ⟨1 + c / e, by linarith, ?_⟩
  obtain ⟨R, hR, hR1⟩ : ∃ R : ℝ, R = 1 + c / e ∧ 1 ≤ R := ⟨_, rfl, by linarith⟩
  rw [← hR]
  have hce : c ≤ e * R := by
    have : e * (1 + c / e) = e + c := by field_simp
    rw [hR, this]; linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hR1) (by positivity : 0 ≤ e * R)]

/-- The second moment of F has bounded means. -/
lemma second_moment_bound (hF : Measurable F)
    (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C) (h : B2Approx F) :
    ∃ C Y₁ : ℝ, 0 ≤ C ∧ 1 ≤ Y₁ ∧ ∀ Y ≥ Y₁, M (fun y => ‖F y‖ ^ 2) Y ≤ C := by
  obtain ⟨n, ω, a, b, Y₀, hP⟩ := h 1 one_pos
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∑ k, (‖a k‖ + ‖b k‖) := ⟨_, rfl⟩
  refine ⟨2 + 2 * R ^ 2, max Y₀ 1, by positivity, le_max_right _ _, fun Y hY => ?_⟩
  have hY0 : Y₀ ≤ Y := (le_max_left _ _).trans hY
  have hY1 : 1 ≤ Y := (le_max_right _ _).trans hY
  have hYpos : 0 < Y := by linarith
  have key : ∀ y, ‖F y‖ ^ 2 ≤ 2 * R ^ 2 + 2 * ‖F y - trigPoly ω a b y‖ ^ 2 + 0 * ‖F y‖ ^ 2 := by
    intro y
    have h1 : ‖F y‖ ≤ ‖F y - trigPoly ω a b y‖ + R := by
      calc ‖F y‖ = ‖(F y - trigPoly ω a b y) + trigPoly ω a b y‖ := by rw [sub_add_cancel]
        _ ≤ ‖F y - trigPoly ω a b y‖ + ‖trigPoly ω a b y‖ := norm_add_le _ _
        _ ≤ ‖F y - trigPoly ω a b y‖ + R := by
            rw [hR]; exact add_le_add le_rfl (trigPoly_norm_le ω a b y)
    have h2 : ‖F y‖ ^ 2 ≤ (‖F y - trigPoly ω a b y‖ + R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖F y - trigPoly ω a b y‖ - R)]
  have hi1 := ii_F_sub hF hloc ω a b hYpos.le
  have hi2 := ii_F hF hloc hYpos.le
  have e1 : M (fun y => ‖F y - trigPoly ω a b y‖ ^ 2) Y ≤ 1 := hP Y hY0
  calc M (fun y => ‖F y‖ ^ 2) Y
      ≤ M (fun y => 2 * R ^ 2 + 2 * ‖F y - trigPoly ω a b y‖ ^ 2 + 0 * ‖F y‖ ^ 2) Y :=
        M_le_of_le hYpos hi2 (ii_affine _ _ _ hi1 hi2) key
    _ = 2 * R ^ 2 + 2 * M (fun y => ‖F y - trigPoly ω a b y‖ ^ 2) Y
          + 0 * M (fun y => ‖F y‖ ^ 2) Y := M_affine hYpos _ _ _ hi1 hi2
    _ ≤ 2 + 2 * R ^ 2 := by linarith

/-- Step 2: the mean of f ∘ F exists for every bounded continuous f. -/
lemma hasMean_comp (hF : Measurable F)
    (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C) (h : B2Approx F)
    (f : (Fin r → ℝ) →ᵇ ℝ) : HasMean (fun y => f (F y)) := by
  obtain ⟨C, Y₁, hC0, hY1, hC⟩ := second_moment_bound hF hloc h
  apply hasMean_of_approx
  intro ε hε
  obtain ⟨B, hB0, hfB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B :=
    ⟨‖f‖, norm_nonneg _, fun x => f.norm_coe_le_norm x⟩
  obtain ⟨R, hR1, hRa⟩ := exists_R (2 * B * C) (ε / 3) (by positivity) (by positivity)
  have hRpos : 0 < R := by linarith
  have ha2 : 2 * B / R ^ 2 * C ≤ ε / 3 := by
    rw [show 2 * B / R ^ 2 * C = 2 * B * C / R ^ 2 by ring]; exact hRa
  have huc := (isCompact_closedBall (0 : Fin r → ℝ) (R + 1)).uniformContinuousOn_of_continuous
    f.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, hδ⟩ := huc (ε / 3) (by positivity)
  obtain ⟨δ, hδpos, hδ1, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ δ₀ :=
    ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨ε', hε'pos, ha1⟩ : ∃ ε' : ℝ, 0 < ε' ∧ 2 * B / δ ^ 2 * ε' ≤ ε / 3 := by
    refine ⟨ε * δ ^ 2 / (6 * B + 1), by positivity, ?_⟩
    have hδne : δ ≠ 0 := hδpos.ne'
    have h6 : (6 * B + 1) ≠ 0 := by positivity
    have e : 2 * B / δ ^ 2 * (ε * δ ^ 2 / (6 * B + 1)) = ε * (2 * B / (6 * B + 1)) := by
      field_simp
    have e2 : 2 * B / (6 * B + 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [e]
    calc ε * (2 * B / (6 * B + 1)) ≤ ε * (1 / 3) := mul_le_mul_of_nonneg_left e2 hε.le
      _ = ε / 3 := by ring
  obtain ⟨n, ω, a, b, Y₀, hP⟩ := h ε' hε'pos
  refine ⟨fun y => f (trigPoly ω a b y), hasMean_comp_trigPoly ω a b f f.continuous, ?_⟩
  filter_upwards [eventually_ge_atTop Y₀, eventually_ge_atTop Y₁] with Y hY0 hY1'
  have hYpos : 0 < Y := by linarith
  have key : ∀ y, |f (F y) - f (trigPoly ω a b y)| ≤
      ε / 3 + 2 * B / δ ^ 2 * ‖F y - trigPoly ω a b y‖ ^ 2 + 2 * B / R ^ 2 * ‖F y‖ ^ 2 := by
    intro y
    have h2B : |f (F y) - f (trigPoly ω a b y)| ≤ 2 * B := by
      obtain ⟨u1, u2⟩ := abs_le.1 (hfB (F y))
      obtain ⟨v1, v2⟩ := abs_le.1 (hfB (trigPoly ω a b y))
      rw [abs_le]; constructor <;> linarith
    have t1 : 0 ≤ 2 * B / δ ^ 2 * ‖F y - trigPoly ω a b y‖ ^ 2 := by positivity
    have t2 : 0 ≤ 2 * B / R ^ 2 * ‖F y‖ ^ 2 := by positivity
    by_cases c1 : R < ‖F y‖
    · have : 2 * B ≤ 2 * B / R ^ 2 * ‖F y‖ ^ 2 := by
        have hRR : R ^ 2 ≤ ‖F y‖ ^ 2 := pow_le_pow_left₀ hRpos.le c1.le 2
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hRR (by positivity)
      linarith
    · by_cases c2 : δ ≤ ‖F y - trigPoly ω a b y‖
      · have : 2 * B ≤ 2 * B / δ ^ 2 * ‖F y - trigPoly ω a b y‖ ^ 2 := by
          have hRR : δ ^ 2 ≤ ‖F y - trigPoly ω a b y‖ ^ 2 := pow_le_pow_left₀ hδpos.le c2 2
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left hRR (by positivity)
        linarith
      · push Not at c1 c2
        have m1 : F y ∈ Metric.closedBall (0 : Fin r → ℝ) (R + 1) := by
          rw [mem_closedBall_zero_iff]; linarith
        have m2 : trigPoly ω a b y ∈ Metric.closedBall (0 : Fin r → ℝ) (R + 1) := by
          rw [mem_closedBall_zero_iff]
          have := norm_sub_norm_le (trigPoly ω a b y) (F y)
          rw [norm_sub_rev] at this
          linarith
        have := hδ _ m1 _ m2 (by rw [dist_eq_norm]; exact lt_of_lt_of_le c2 hδle)
        rw [Real.dist_eq] at this
        linarith
  have hi1 := ii_F_sub hF hloc ω a b hYpos.le
  have hi2 := ii_F hF hloc hYpos.le
  have hig : IntervalIntegrable (fun y => f (F y)) volume 0 Y :=
    intervalIntegrable_of_bdd (f.continuous.measurable.comp hF) hYpos.le fun y _ => hfB (F y)
  have hih : IntervalIntegrable (fun y => f (trigPoly ω a b y)) volume 0 Y :=
    (f.continuous.comp (trigPoly_continuous ω a b)).intervalIntegrable _ _
  have e1 : M (fun y => ‖F y - trigPoly ω a b y‖ ^ 2) Y ≤ ε' := hP Y hY0
  have e2 := hC Y hY1'
  have c1 : 0 ≤ 2 * B / δ ^ 2 := by positivity
  have c2 : 0 ≤ 2 * B / R ^ 2 := by positivity
  calc |M (fun y => f (F y)) Y - M (fun y => f (trigPoly ω a b y)) Y|
      ≤ M (fun y => ε / 3 + 2 * B / δ ^ 2 * ‖F y - trigPoly ω a b y‖ ^ 2
          + 2 * B / R ^ 2 * ‖F y‖ ^ 2) Y :=
        abs_M_sub_le_M hYpos hig hih (ii_affine _ _ _ hi1 hi2) key
    _ = ε / 3 + 2 * B / δ ^ 2 * M (fun y => ‖F y - trigPoly ω a b y‖ ^ 2) Y
          + 2 * B / R ^ 2 * M (fun y => ‖F y‖ ^ 2) Y := M_affine hYpos _ _ _ hi1 hi2
    _ ≤ ε / 3 + 2 * B / δ ^ 2 * ε' + 2 * B / R ^ 2 * C :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left e1 c1))
          (mul_le_mul_of_nonneg_left e2 c2)
    _ ≤ ε := by linarith

/-- The empirical measure ν_Y = (1/Y)·(Lebesgue on (0, Y]).map F. -/
noncomputable def emp (F : ℝ → (Fin r → ℝ)) (Y : ℝ) : Measure (Fin r → ℝ) :=
  ENNReal.ofReal (1 / Y) • (volume.restrict (Set.Ioc 0 Y)).map F

lemma emp_prob (hF : Measurable F) {Y : ℝ} (hY : 0 < Y) : IsProbabilityMeasure (emp F Y) := by
  constructor
  rw [emp, Measure.smul_apply, Measure.map_apply hF MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), sub_zero]
  have : 1 / Y * Y = 1 := by field_simp
  rw [this, ENNReal.ofReal_one]

lemma integral_emp (hF : Measurable F) (f : (Fin r → ℝ) →ᵇ ℝ) {Y : ℝ} (hY : 0 < Y) :
    ∫ x, f x ∂(emp F Y) = M (fun y => f (F y)) Y := by
  rw [emp, integral_smul_measure, integral_map hF.aemeasurable f.continuous.aestronglyMeasurable,
    M, intervalIntegral.integral_of_le hY.le, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma emp_compl_ball_le (hF : Measurable F)
    (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C) {Y C R : ℝ} (hY : 0 < Y)
    (hR : 0 < R) (hC : M (fun y => ‖F y‖ ^ 2) Y ≤ C) :
    emp F Y (Metric.closedBall 0 R)ᶜ ≤ ENNReal.ofReal (C / R ^ 2) := by
  have hmeas : MeasurableSet (Metric.closedBall (0 : Fin r → ℝ) R)ᶜ :=
    Metric.isClosed_closedBall.measurableSet.compl
  rw [emp, Measure.smul_apply, Measure.map_apply hF hmeas, smul_eq_mul]
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ, μ = volume.restrict (Set.Ioc (0:ℝ) Y) := ⟨_, rfl⟩
  rw [← hμ]
  haveI : IsFiniteMeasure μ :=
    ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hsub : F ⁻¹' (Metric.closedBall 0 R)ᶜ ⊆ {y | R ^ 2 ≤ ‖F y‖ ^ 2} := by
    intro y hy
    simp only [Set.mem_preimage, Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
    exact pow_le_pow_left₀ hR.le hy.le 2
  have hint : Integrable (fun y => ‖F y‖ ^ 2) μ := by
    have := ii_F hF hloc hY.le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le] at this
    rw [hμ]; exact this
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun y => ‖F y‖ ^ 2)
    (Eventually.of_forall fun y => (sq_nonneg ‖F y‖ : (0:ℝ) ≤ ‖F y‖ ^ 2)) hint (R ^ 2)
  have hI : ∫ y, ‖F y‖ ^ 2 ∂μ = Y * M (fun y => ‖F y‖ ^ 2) Y := by
    rw [M, intervalIntegral.integral_of_le hY.le, hμ]; field_simp
  have hreal : μ.real {y | R ^ 2 ≤ ‖F y‖ ^ 2} ≤ Y * C / R ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    calc R ^ 2 * μ.real {y | R ^ 2 ≤ ‖F y‖ ^ 2} ≤ ∫ y, ‖F y‖ ^ 2 ∂μ := hmk
      _ = Y * M (fun y => ‖F y‖ ^ 2) Y := hI
      _ ≤ Y * C := mul_le_mul_of_nonneg_left hC hY.le
  calc ENNReal.ofReal (1 / Y) * μ (F ⁻¹' (Metric.closedBall 0 R)ᶜ)
      ≤ ENNReal.ofReal (1 / Y) * μ {y | R ^ 2 ≤ ‖F y‖ ^ 2} := by gcongr
    _ = ENNReal.ofReal (1 / Y) * ENNReal.ofReal (μ.real {y | R ^ 2 ≤ ‖F y‖ ^ 2}) := by
        rw [ofReal_measureReal]
    _ = ENNReal.ofReal (1 / Y * μ.real {y | R ^ 2 ≤ ‖F y‖ ^ 2}) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (C / R ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        calc 1 / Y * μ.real {y | R ^ 2 ≤ ‖F y‖ ^ 2} ≤ 1 / Y * (Y * C / R ^ 2) :=
              mul_le_mul_of_nonneg_left hreal (by positivity)
          _ = C / R ^ 2 := by field_simp

end Transfer

end LimitC

open LimitC in
/-- **Abstract limiting-distribution theorem.** A measurable, locally bounded F : ℝ → ℝ^r that is
approximable by trigonometric polynomials in the Besicovitch B² seminorm has a limiting
distribution. -/
theorem hasLimitingDistribution_of_b2Approx {r : ℕ} {F : ℝ → (Fin r → ℝ)} (hF : Measurable F)
    (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C) (h : B2Approx F) :
    ∃ μ : MeasureTheory.ProbabilityMeasure (Fin r → ℝ), HasLimitingDistribution F μ := by
  obtain ⟨C, Y₁, hC0, hY1, hC⟩ := second_moment_bound hF hloc h
  have hpos : ∀ Y : ℝ, 0 < max Y 1 := fun Y => lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ → ProbabilityMeasure (Fin r → ℝ),
      ∀ Y, 1 ≤ Y → ((ν Y : ProbabilityMeasure (Fin r → ℝ)) : Measure (Fin r → ℝ)) = emp F Y := by
    refine ⟨fun Y => ⟨emp F (max Y 1), emp_prob hF (hpos Y)⟩, fun Y hY => ?_⟩
    show emp F (max Y 1) = emp F Y
    rw [max_eq_left hY]
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (Fin r → ℝ)) : Measure (Fin r → ℝ)) | μ ∈ ν '' Set.Ici Y₁} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨e, -, he0, hle⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    have he : 0 < e := ENNReal.ofReal_pos.1 he0
    obtain ⟨R, hR1, hRe⟩ := exists_R C e hC0 he
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_⟩
    rintro _ ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
    have hY1' : 1 ≤ Y := hY1.trans hY
    rw [hν Y hY1']
    exact (emp_compl_ball_le hF hloc (by linarith) (by linarith) (hC Y hY)).trans
      ((ENNReal.ofReal_le_ofReal hRe).trans hle.le)
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  have hU : ((Ultrafilter.of atTop : Ultrafilter ℝ) : Filter ℝ) ≤ atTop := Ultrafilter.of_le atTop
  have hmem : ∀ᶠ Y in ((Ultrafilter.of atTop : Ultrafilter ℝ) : Filter ℝ),
      ν Y ∈ closure (ν '' Set.Ici Y₁) :=
    hU ((eventually_ge_atTop Y₁).mono fun Y hY => subset_closure ⟨Y, hY, rfl⟩)
  obtain ⟨μ₀, -, hμ₀⟩ := hcomp.ultrafilter_le_nhds ((Ultrafilter.of atTop).map ν)
    (by rw [le_principal_iff]; exact hmem)
  have hconv : Tendsto ν ((Ultrafilter.of atTop : Ultrafilter ℝ) : Filter ℝ) (𝓝 μ₀) := hμ₀
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hconv
  refine ⟨μ₀, fun f => ?_⟩
  obtain ⟨m, hm⟩ := hasMean_comp hF hloc h f
  have e1 : Tendsto (M (fun y => f (F y))) ((Ultrafilter.of atTop : Ultrafilter ℝ) : Filter ℝ)
      (𝓝 (∫ x, f x ∂(μ₀ : Measure (Fin r → ℝ)))) := by
    refine (hconv f).congr' (hU ?_)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with Y hY
    rw [hν Y hY, integral_emp hF f (by linarith)]
  have huniq := tendsto_nhds_unique (hm.mono_left hU) e1
  rw [← huniq]
  exact hm

end ChebyshevBias
