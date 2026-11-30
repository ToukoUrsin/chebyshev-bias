/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Race4/Density.lean — outline §4.8 H1–H4: the measure-theoretic density lemmas of theorem (3),
plus the sanity lemmas S9 for `HasNatDensity`, `FiniteLogMeasure`.
Proves `Race4.StmtH1`, `Race4.StmtH2`, `Race4.StmtH3`, `Race4.StmtH4` with no hypotheses.
-/
import ChebyshevBias.Race4.Defs

set_option linter.all false

open MeasureTheory Filter Topology Real Set

noncomputable section
namespace ChebyshevBias.Race4.Density

lemma vol_inter_Icc_le (A : Set ℝ) (X : ℝ) :
    volume (A ∩ Icc 2 X) ≤ ENNReal.ofReal (X - 2) :=
  calc volume (A ∩ Icc 2 X) ≤ volume (Icc (2 : ℝ) X) := measure_mono inter_subset_right
    _ = ENNReal.ofReal (X - 2) := Real.volume_Icc

lemma vol_inter_Icc_ne_top (A : Set ℝ) (X : ℝ) : volume (A ∩ Icc 2 X) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (vol_inter_Icc_le A X)

lemma toReal_vol_le (A : Set ℝ) {X : ℝ} (hX : 2 ≤ X) :
    (volume (A ∩ Icc 2 X)).toReal ≤ X - 2 :=
  ENNReal.toReal_le_of_le_ofReal (by linarith) (vol_inter_Icc_le A X)

lemma logMeasure_mono {S T : Set ℝ} (h : S ⊆ T) : logMeasure S ≤ logMeasure T :=
  lintegral_mono_set h

lemma logMeasure_union_le (S T : Set ℝ) : logMeasure (S ∪ T) ≤ logMeasure S + logMeasure T :=
  lintegral_union_le _ S T

lemma logMeasure_Icc_lt_top {a : ℝ} (b : ℝ) (ha : 0 < a) : logMeasure (Icc a b) < ⊤ := by
  unfold logMeasure
  calc ∫⁻ t in Icc a b, ENNReal.ofReal (1 / t)
      ≤ ∫⁻ t in Icc a b, ENNReal.ofReal (1 / a) :=
        setLIntegral_mono' measurableSet_Icc fun t ht =>
          ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le ha ht.1)
    _ = ENNReal.ofReal (1 / a) * volume (Icc a b) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

end ChebyshevBias.Race4.Density

namespace ChebyshevBias.Race4
open ChebyshevBias.Race4.Density

/-- (H1) the logarithmic measure of `exp '' B` is the Lebesgue measure of `B`. -/
theorem stmtH1 : StmtH1 := by
  intro B hB
  unfold logMeasure
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hB
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  have h : ∀ x : ℝ, ENNReal.ofReal |Real.exp x| * ENNReal.ofReal (1 / Real.exp x) = 1 := by
    intro x
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (Real.exp_pos x),
      mul_one_div_cancel (Real.exp_pos x).ne', ENNReal.ofReal_one]
  simp only [h]
  exact setLIntegral_one B

/-- (H2) finite logarithmic measure ⇒ natural density 0 (dominated convergence:
`1_{[2,X]}(t)/X ≤ 1/t` on `S`). -/
theorem stmtH2 : StmtH2 := by
  rintro S ⟨hSm, hS2, hfin⟩
  unfold HasNatDensity
  have hint : Integrable (fun t : ℝ => 1 / t) (volume.restrict S) := by
    refine ⟨(measurable_const.div measurable_id).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact hfin
    · exact (ae_restrict_iff' hSm).2 (Eventually.of_forall fun t ht => by
        have h2 : (2 : ℝ) ≤ t := hS2 ht
        show (0 : ℝ) ≤ 1 / t
        positivity)
  have key : Tendsto (fun X : ℝ => ∫ t, (Icc (2 : ℝ) X).indicator (fun _ => X⁻¹) t ∂(volume.restrict S))
      atTop (𝓝 (∫ t, (0 : ℝ) ∂(volume.restrict S))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => 1 / t) ?_ ?_ hint ?_
    · exact Eventually.of_forall fun X =>
        (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun t ht => ?_)
      have h2 : (2 : ℝ) ≤ t := hS2 ht
      have ht0 : (0 : ℝ) < t := by linarith
      by_cases h : t ∈ Icc (2 : ℝ) X
      · rw [indicator_of_mem h, Real.norm_of_nonneg (inv_nonneg.2 hX.le), one_div]
        exact inv_anti₀ ht0 h.2
      · rw [indicator_of_notMem h, norm_zero]
        positivity
    · refine Eventually.of_forall fun t => ?_
      refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      exact (norm_indicator_le_norm_self _ _).trans
        (Real.norm_of_nonneg (inv_nonneg.2 hX.le)).le
  rw [integral_zero] at key
  refine key.congr fun X => ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
    Measure.restrict_apply measurableSet_Icc, inter_comm, smul_eq_mul, div_eq_mul_inv]

/-- (H3) if `S` has natural density 0 and `A ⊇ [x₀,∞) \ S` then `A` has natural density 1
(no measurability needed: outer-measure subadditivity). -/
theorem stmtH3 : StmtH3 := by
  intro S A x₀ hS hA
  unfold HasNatDensity at hS ⊢
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℝ, x₀ ≤ m ∧ 2 ≤ m := ⟨max x₀ 2, le_max_left _ _, le_max_right _ _⟩
  have hlow : Tendsto (fun X : ℝ => 1 - m / X - (volume (S ∩ Icc 2 X)).toReal / X) atTop (𝓝 1) := by
    have h1 : Tendsto (fun X : ℝ => m / X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub h1).sub hS
    simpa using h2
  have hup : Tendsto (fun X : ℝ => 1 - 2 / X) atTop (𝓝 1) := by
    have h1 : Tendsto (fun X : ℝ => (2 : ℝ) / X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub h1
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop m] with X hX
    have hX2 : (2 : ℝ) ≤ X := le_trans hm2 hX
    have hX0 : (0 : ℝ) < X := by linarith
    have hsub : Icc m X ⊆ (A ∩ Icc 2 X) ∪ (S ∩ Icc 2 X) := by
      intro x hx
      have hx2 : x ∈ Icc (2 : ℝ) X := ⟨le_trans hm2 hx.1, hx.2⟩
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hxS, hx2⟩
      · exact Or.inl ⟨hA ⟨le_trans hm1 hx.1, hxS⟩, hx2⟩
    have hle : ENNReal.ofReal (X - m) ≤ volume (A ∩ Icc 2 X) + volume (S ∩ Icc 2 X) := by
      rw [← Real.volume_Icc]
      exact (measure_mono hsub).trans (measure_union_le _ _)
    have hreal : X - m ≤ (volume (A ∩ Icc 2 X)).toReal + (volume (S ∩ Icc 2 X)).toReal := by
      have h := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨vol_inter_Icc_ne_top A X, vol_inter_Icc_ne_top S X⟩) hle
      rwa [ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_add (vol_inter_Icc_ne_top A X) (vol_inter_Icc_ne_top S X)] at h
    have he : 1 - m / X - (volume (S ∩ Icc 2 X)).toReal / X
        = (X - m - (volume (S ∩ Icc 2 X)).toReal) / X := by
      field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith) hX0.le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    have hX0 : (0 : ℝ) < X := by linarith
    have he : 1 - 2 / X = (X - 2) / X := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (toReal_vol_le A hX) hX0.le

/-- (H4) real → integer density for sets of the form `{x ≥ 2 : P ⌊x⌋₊}`. -/
theorem stmtH4 : StmtH4 := by
  classical
  intro P hP
  unfold HasNatDensity at hP
  have hP' := hP.comp tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / N) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add h1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    field_simp
  have hcard : ∀ N : ℕ, {n : ℕ | n ≤ N ∧ P n}.ncard = ((Finset.range (N + 1)).filter P).card := by
    intro N
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [Nat.lt_succ_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hP' hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp]
    refine div_le_div_of_nonneg_right ?_ hN0.le
    rw [hcard]
    have hsub : {x : ℝ | 2 ≤ x ∧ P ⌊x⌋₊} ∩ Icc 2 (N : ℝ)
        ⊆ ⋃ n ∈ (Finset.range (N + 1)).filter P, Ico (n : ℝ) (n + 1) := by
      rintro x ⟨⟨hx2, hPx⟩, -, hxN⟩
      have hx0 : (0 : ℝ) ≤ x := by linarith
      simp only [mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
      exact ⟨⌊x⌋₊, ⟨Nat.lt_succ_of_le (Nat.floor_le_of_le hxN), hPx⟩,
        Nat.floor_le hx0, Nat.lt_floor_add_one x⟩
    have hvol : volume ({x : ℝ | 2 ≤ x ∧ P ⌊x⌋₊} ∩ Icc 2 (N : ℝ))
        ≤ (((Finset.range (N + 1)).filter P).card : ENNReal) := by
      refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
      simp [Real.volume_Ico]
    have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hvol
    simpa using h
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    refine div_le_div_of_nonneg_right ?_ hN0.le
    rw [hcard]
    have h : ((Finset.range (N + 1)).filter P).card ≤ N + 1 := by
      simpa using Finset.card_filter_le (Finset.range (N + 1)) P
    exact_mod_cast h

/-! ## Sanity lemmas (outline §3, S9) and corollaries used at assembly -/

/-- S9: the empty set has natural density 0. -/
theorem hasNatDensity_empty : HasNatDensity ∅ 0 := by
  unfold HasNatDensity
  simp

/-- S9: the whole half-line `[2,∞)` has natural density 1. -/
theorem hasNatDensity_Ici_two : HasNatDensity (Ici 2) 1 :=
  stmtH3 ∅ (Ici 2) 2 hasNatDensity_empty diff_subset

/-- S9: the natural density is unique. -/
theorem HasNatDensity.unique {A : Set ℝ} {d d' : ℝ} (h : HasNatDensity A d)
    (h' : HasNatDensity A d') : d = d' :=
  tendsto_nhds_unique h h'

/-- S9: monotonicity of the natural density. -/
theorem HasNatDensity.mono {A B : Set ℝ} {d d' : ℝ} (hAB : A ⊆ B) (hA : HasNatDensity A d)
    (hB : HasNatDensity B d') : d ≤ d' := by
  refine le_of_tendsto_of_tendsto hA hB ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (vol_inter_Icc_ne_top B X)
    (measure_mono (inter_subset_inter_left _ hAB))) hX.le

/-- S9: a natural density is `≥ 0`. -/
theorem HasNatDensity.nonneg {A : Set ℝ} {d : ℝ} (h : HasNatDensity A d) : 0 ≤ d := by
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  positivity

/-- S9: a natural density is `≤ 1`. -/
theorem HasNatDensity.le_one {A : Set ℝ} {d : ℝ} (h : HasNatDensity A d) : d ≤ 1 := by
  refine le_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
  rw [div_le_one (by linarith)]
  linarith [toReal_vol_le A hX]

/-- a subset of a set of natural density 0 has natural density 0 (no measurability). -/
theorem HasNatDensity.zero_of_subset {A B : Set ℝ} (hAB : A ⊆ B) (hB : HasNatDensity B 0) :
    HasNatDensity A 0 := by
  unfold HasNatDensity at hB ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (vol_inter_Icc_ne_top B X)
      (measure_mono (inter_subset_inter_left _ hAB))) hX.le

/-- S9: a bounded interval has finite logarithmic measure. -/
theorem finiteLogMeasure_Icc : FiniteLogMeasure (Icc 2 3) :=
  ⟨measurableSet_Icc, Icc_subset_Ici_self, logMeasure_Icc_lt_top 3 two_pos⟩

/-- S9: the logarithmic measure of `[2,∞)` is infinite. -/
theorem logMeasure_Ici_two : logMeasure (Ici 2) = ⊤ := by
  have h : Real.exp '' Ici (Real.log 2) = Ici 2 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp y := Real.exp_le_exp.2 hy
    · intro hx
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
      exact ⟨Real.log x, Real.log_le_log (by norm_num) hx, Real.exp_log hx0⟩
  rw [← h, stmtH1 _ measurableSet_Ici, Real.volume_Ici]

/-- S9: `[2,∞)` does not have finite logarithmic measure. -/
theorem not_finiteLogMeasure_Ici : ¬ FiniteLogMeasure (Ici 2) := fun h =>
  absurd (logMeasure_Ici_two ▸ h.2.2) (lt_irrefl _)

/-- assembly helper (I3): a measurable `S ⊆ [2,∞)` inside `[2,b] ∪ exp '' B` with `vol B < ∞` has
finite logarithmic measure. -/
theorem finiteLogMeasure_of_subset {S B : Set ℝ} {b : ℝ} (hS : MeasurableSet S) (hS2 : S ⊆ Ici 2)
    (hB : MeasurableSet B) (hBfin : volume B < ⊤) (hsub : S ⊆ Icc 2 b ∪ Real.exp '' B) :
    FiniteLogMeasure S :=
  ⟨hS, hS2, lt_of_le_of_lt ((logMeasure_mono hsub).trans (logMeasure_union_le _ _))
    (ENNReal.add_lt_top.2 ⟨logMeasure_Icc_lt_top b two_pos, by rw [stmtH1 B hB]; exact hBfin⟩)⟩

/-- assembly helper (I4, I5): H2 + H3 in one step. -/
theorem hasNatDensity_one_of_finiteLogMeasure {S A : Set ℝ} {x₀ : ℝ} (hS : FiniteLogMeasure S)
    (hA : Ici x₀ \ S ⊆ A) : HasNatDensity A 1 :=
  stmtH3 S A x₀ (stmtH2 S hS) hA

/-! ## H5 (optional, for (B')): logarithmic density -/

lemma Density.logMeasure_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    logMeasure (Icc a b) = ENNReal.ofReal (Real.log b - Real.log a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h : Real.exp '' Icc (Real.log a) (Real.log b) = Icc a b := by
    ext x
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨(Real.log_le_iff_le_exp ha).1 h1, (Real.le_log_iff_exp_le hb).1 h2⟩
    · rintro ⟨h1, h2⟩
      have hx : 0 < x := lt_of_lt_of_le ha h1
      exact ⟨Real.log x, ⟨Real.log_le_log ha h1, Real.log_le_log hx h2⟩, Real.exp_log hx⟩
  rw [← h, stmtH1 _ measurableSet_Icc, Real.volume_Icc]

lemma Density.logMeasure_inter_ne_top (A : Set ℝ) (X : ℝ) : logMeasure (A ∩ Icc 2 X) ≠ ⊤ :=
  ne_top_of_le_ne_top (logMeasure_Icc_lt_top X two_pos).ne (logMeasure_mono inter_subset_right)

lemma Density.toReal_logMeasure_le (A : Set ℝ) {X : ℝ} (hX : 2 ≤ X) :
    (logMeasure (A ∩ Icc 2 X)).toReal ≤ Real.log X - Real.log 2 :=
  ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (Real.log_le_log two_pos hX))
    ((logMeasure_mono inter_subset_right).trans (Density.logMeasure_Icc two_pos hX).le)

/-- sanity: the empty set has logarithmic density 0. -/
theorem hasLogDensity_empty : HasLogDensity ∅ 0 := by
  unfold HasLogDensity
  simp

/-- (H5, complement) if `S` has logarithmic density 0 and `A ⊇ [x₀,∞) \ S` then `A` has logarithmic
density 1 (no measurability needed). -/
theorem hasLogDensity_one_of_compl {S A : Set ℝ} {x₀ : ℝ} (hS : HasLogDensity S 0)
    (hA : Ici x₀ \ S ⊆ A) : HasLogDensity A 1 := by
  have hS' : Tendsto (fun X : ℝ => (logMeasure (S ∩ Icc 2 X)).toReal / Real.log X) atTop (𝓝 0) := hS
  show Tendsto (fun X : ℝ => (logMeasure (A ∩ Icc 2 X)).toReal / Real.log X) atTop (𝓝 1)
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℝ, x₀ ≤ m ∧ 2 ≤ m := ⟨max x₀ 2, le_max_left _ _, le_max_right _ _⟩
  have hm0 : (0 : ℝ) < m := by linarith
  have hlow : Tendsto (fun X : ℝ => 1 - Real.log m / Real.log X
      - (logMeasure (S ∩ Icc 2 X)).toReal / Real.log X) atTop (𝓝 1) := by
    have h1 : Tendsto (fun X : ℝ => Real.log m / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub h1).sub hS'
    simpa using h2
  have hup : Tendsto (fun X : ℝ => 1 - Real.log 2 / Real.log X) atTop (𝓝 1) := by
    have h1 : Tendsto (fun X : ℝ => Real.log 2 / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub h1
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop m] with X hX
    have hX2 : (2 : ℝ) ≤ X := le_trans hm2 hX
    have hL : 0 < Real.log X := Real.log_pos (by linarith)
    have hsub : Icc m X ⊆ (A ∩ Icc 2 X) ∪ (S ∩ Icc 2 X) := by
      intro x hx
      have hx2 : x ∈ Icc (2 : ℝ) X := ⟨le_trans hm2 hx.1, hx.2⟩
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hxS, hx2⟩
      · exact Or.inl ⟨hA ⟨le_trans hm1 hx.1, hxS⟩, hx2⟩
    have hle : ENNReal.ofReal (Real.log X - Real.log m)
        ≤ logMeasure (A ∩ Icc 2 X) + logMeasure (S ∩ Icc 2 X) := by
      rw [← Density.logMeasure_Icc hm0 hX]
      exact (logMeasure_mono hsub).trans (logMeasure_union_le _ _)
    have hreal : Real.log X - Real.log m
        ≤ (logMeasure (A ∩ Icc 2 X)).toReal + (logMeasure (S ∩ Icc 2 X)).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2
        ⟨Density.logMeasure_inter_ne_top A X, Density.logMeasure_inter_ne_top S X⟩) hle
      rwa [ENNReal.toReal_ofReal (sub_nonneg.2 (Real.log_le_log hm0 hX)),
        ENNReal.toReal_add (Density.logMeasure_inter_ne_top A X)
          (Density.logMeasure_inter_ne_top S X)] at h
    have he : 1 - Real.log m / Real.log X - (logMeasure (S ∩ Icc 2 X)).toReal / Real.log X
        = (Real.log X - Real.log m - (logMeasure (S ∩ Icc 2 X)).toReal) / Real.log X := by
      field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith) hL.le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    have hL : 0 < Real.log X := Real.log_pos (by linarith)
    have he : 1 - Real.log 2 / Real.log X = (Real.log X - Real.log 2) / Real.log X := by
      field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (Density.toReal_logMeasure_le A hX) hL.le

/-- sanity: `[2,∞)` has logarithmic density 1. -/
theorem hasLogDensity_Ici_two : HasLogDensity (Ici 2) 1 :=
  hasLogDensity_one_of_compl (S := ∅) (x₀ := 2) hasLogDensity_empty diff_subset

/-- (H5) Cesàro: if `vol(B ∩ [Y,Y+1]) → 0` along integers `Y` then `exp '' B` has logarithmic
density 0. -/
theorem hasLogDensity_zero_of_window {B : Set ℝ} (hB : MeasurableSet B)
    (h : Tendsto (fun Y : ℕ => (volume (B ∩ Icc (Y : ℝ) (Y + 1))).toReal) atTop (𝓝 0)) :
    HasLogDensity (Real.exp '' B) 0 := by
  show Tendsto (fun X : ℝ => (logMeasure (Real.exp '' B ∩ Icc 2 X)).toReal / Real.log X)
    atTop (𝓝 0)
  have hN : Tendsto (fun X : ℝ => ⌊Real.log X⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp Real.tendsto_log_atTop)
  have hup : Tendsto (fun X : ℝ => 2 * (((⌊Real.log X⌋₊ + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (⌊Real.log X⌋₊ + 1), (volume (B ∩ Icc (i : ℝ) (i + 1))).toReal))
      atTop (𝓝 0) := by
    have h2 := (h.cesaro.comp hN).const_mul 2
    rw [mul_zero] at h2
    exact h2
  have hfin : ∀ n : ℕ, volume (B ∩ Icc (n : ℝ) (n + 1)) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg hX)
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
    have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
    have hL : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hX
    have hL0 : 0 < Real.log X := by linarith
    have hNL : (((⌊Real.log X⌋₊ + 1 : ℕ) : ℝ)) ≤ 2 * Real.log X := by
      have := Nat.floor_le hL0.le
      push_cast
      linarith
    generalize hNdef : ⌊Real.log X⌋₊ + 1 = N at hNL ⊢
    have hNpos : (0 : ℝ) < N := by
      rw [← hNdef]; positivity
    have hsub1 : Real.exp '' B ∩ Icc 2 X ⊆ Real.exp '' (B ∩ Icc 0 (Real.log X)) := by
      rintro _ ⟨⟨y, hy, rfl⟩, h2, hx⟩
      refine ⟨y, ⟨hy, ?_, (Real.le_log_iff_exp_le hX0).2 hx⟩, rfl⟩
      by_contra hneg
      have := Real.exp_lt_one_iff.2 (not_le.1 hneg)
      linarith
    have hsub2 : B ∩ Icc 0 (Real.log X) ⊆ ⋃ n ∈ Finset.range N, B ∩ Icc (n : ℝ) (n + 1) := by
      rintro y ⟨hy, hy0, hyL⟩
      simp only [mem_iUnion, Finset.mem_range, exists_prop]
      refine ⟨⌊y⌋₊, ?_, hy, Nat.floor_le hy0, (Nat.lt_floor_add_one y).le⟩
      rw [← hNdef]
      exact Nat.lt_succ_of_le (Nat.floor_le_floor hyL)
    have hvol : logMeasure (Real.exp '' B ∩ Icc 2 X)
        ≤ ∑ n ∈ Finset.range N, volume (B ∩ Icc (n : ℝ) (n + 1)) :=
      calc logMeasure (Real.exp '' B ∩ Icc 2 X)
          ≤ logMeasure (Real.exp '' (B ∩ Icc 0 (Real.log X))) := logMeasure_mono hsub1
        _ = volume (B ∩ Icc 0 (Real.log X)) := stmtH1 _ (hB.inter measurableSet_Icc)
        _ ≤ volume (⋃ n ∈ Finset.range N, B ∩ Icc (n : ℝ) (n + 1)) := measure_mono hsub2
        _ ≤ ∑ n ∈ Finset.range N, volume (B ∩ Icc (n : ℝ) (n + 1)) :=
          measure_biUnion_finset_le _ _
    have hreal : (logMeasure (Real.exp '' B ∩ Icc 2 X)).toReal
        ≤ ∑ n ∈ Finset.range N, (volume (B ∩ Icc (n : ℝ) (n + 1))).toReal := by
      rw [← ENNReal.toReal_sum (fun n _ => hfin n)]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun n _ => hfin n) hvol
    have hs : 0 ≤ ∑ n ∈ Finset.range N, (volume (B ∩ Icc (n : ℝ) (n + 1))).toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    rw [div_le_iff₀ hL0]
    calc (logMeasure (Real.exp '' B ∩ Icc 2 X)).toReal
        ≤ ∑ n ∈ Finset.range N, (volume (B ∩ Icc (n : ℝ) (n + 1))).toReal := hreal
      _ = ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (volume (B ∩ Icc (n : ℝ) (n + 1))).toReal) * N := by
          field_simp
      _ ≤ ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (volume (B ∩ Icc (n : ℝ) (n + 1))).toReal)
            * (2 * Real.log X) :=
          mul_le_mul_of_nonneg_left hNL (mul_nonneg (inv_nonneg.2 hNpos.le) hs)
      _ = 2 * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (volume (B ∩ Icc (n : ℝ) (n + 1))).toReal)
            * Real.log X := by ring

end ChebyshevBias.Race4
