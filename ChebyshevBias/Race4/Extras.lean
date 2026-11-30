/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Race4/Extras.lean — small corollaries:
the losing set has density 0, and Sheth's corollary in its literal "one exceptional set" form.
-/
import ChebyshevBias.Race4.Assembly
import ChebyshevBias.Race4.Sanity

set_option linter.all false

open MeasureTheory Filter Topology

namespace ChebyshevBias.Race4

/-- complement of a measurable density-1 set has density 0 -/
theorem compl_density {A : Set ℝ} (hA : MeasurableSet A) (h : HasNatDensity A 1) :
    HasNatDensity (Set.Ici 2 \ A) 0 := by
  unfold HasNatDensity at h ⊢
  have h1 : Tendsto (fun X : ℝ => (X - 2) / X - (volume (A ∩ Set.Icc 2 X)).toReal / X) atTop
      (𝓝 (1 - 1)) := by
    refine Tendsto.sub ?_ h
    have h0 : Tendsto (fun X : ℝ => 1 - 2 / X) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    simp only [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    field_simp
  rw [sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
  have e : (Set.Ici 2 \ A) ∩ Set.Icc 2 X = Set.Icc 2 X \ (A ∩ Set.Icc 2 X) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_Ici, Set.mem_Icc]
    tauto
  have hfin : volume (Set.Icc (2 : ℝ) X) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  rw [e, measure_diff Set.inter_subset_right (hA.inter measurableSet_Icc).nullMeasurableSet
      (ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_right)),
    ENNReal.toReal_sub_of_le (measure_mono Set.inter_subset_right) hfin,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- class 1 leads or ties only on a set of density 0 -/
theorem losers (h : GRHchi4) :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x 4 3 ≤ piHalf x 4 1} 0 :=
  HasNatDensity.zero_of_subset (B := Set.Ici 2 \ biasSet)
    (fun x hx => ⟨hx.1, fun hb => absurd hb.2 (not_lt.2 hx.2)⟩)
    (compl_density Sanity.measurableSet_biasSet (Assembly.C h))

/-- Sheth's corollary in its literal form: one exceptional set, o(1) off it. -/
theorem sheth_literal (h : GRHchi4) : ∃ (c : ℝ) (S : Set ℝ), FiniteLogMeasure S ∧
    Tendsto (fun x : ℝ => piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c)
      (atTop ⊓ 𝓟 Sᶜ) (𝓝 0) := by
  obtain ⟨c, K, hfin⟩ := Assembly.A h
  refine ⟨c, errSet c K, hfin, ?_⟩
  refine squeeze_zero_norm' ?_ ((Bias4.tendsto_err K).mono_left inf_le_left)
  have h2 : ∀ᶠ x : ℝ in atTop ⊓ 𝓟 (errSet c K)ᶜ, 2 ≤ x :=
    (eventually_ge_atTop (2 : ℝ)).filter_mono inf_le_left
  filter_upwards [h2, mem_inf_of_right (mem_principal_self _)] with x hx hxS
  rw [Real.norm_eq_abs]
  by_contra hlt
  exact hxS ⟨hx, not_le.1 hlt⟩


end ChebyshevBias.Race4
