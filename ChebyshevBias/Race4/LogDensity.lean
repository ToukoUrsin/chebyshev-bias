/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Race4/LogDensity.lean — outline item I7: Hayani Thm 1.1 at q = 4, (a,b) = (3,1),
LOGARITHMIC-density clause (StmtB' of Race4/Defs.lean).

Source (arXiv:2512.23302, Thm 1.1, second clause): "Furthermore, there exists K = K(a,b) > 1 such that the
logarithmic density of the set {x ≥ 2 : |π_{1/2}(x;q,a) − π_{1/2}(x;q,b) + M(q;a,b) log log x − C|
≤ K log log x / log x} exists and equals 1."  At q = 4, (a,b) = (3,1): M = −1/2 (as L(1/2,χ₄) ≠ 0).

Proof: on the window y = log x ∈ [Y, Y+1) with δ = δ_Y, E2 + E3 + G2 give
  |D(x) − ½ log log x − C| ≤ (4 + |CE| + |CG| + ‖Szero y δ_Y‖)/y,
and by F2 (uniform mean square) and Chebyshev, vol{y ∈ [Y,Y+1) : ‖Szero y δ_Y‖ > log Y} ≤ CF/(log Y)² → 0;
so the exceptional set has logarithmic density 0 (Density.hasLogDensity_zero_of_window).
F3 is used only to know that y ↦ ‖Szero y δ‖² is bounded, hence integrable on the window.
-/
import Mathlib
import ChebyshevBias.Race4.Assembly

set_option linter.all false

open MeasureTheory Filter Topology Real

noncomputable section
namespace ChebyshevBias.Race4.LogDensity

open ChebyshevBias.Race4.Bias4

/-- the zero sum is a measurable function of y (limit of continuous block sums, or 0). -/
lemma measurable_Szero (hprim : chi4.IsPrimitive) (δ : ℝ) :
    Measurable (fun y : ℝ => Szero hprim y δ) := by
  have e : (fun y : ℝ => Szero hprim y δ)
      = fun y : ℝ => ∑' ρ : (Z4 hprim).carrier,
          Gallagher.term (Z4 hprim) (fun ρ => aCoef (ρ : ℂ).im δ) y ρ := rfl
  rw [e]
  by_cases hs : Summable (fun ρ : (Z4 hprim).carrier =>
      ((Z4 hprim).mult ρ : ℝ) * ‖aCoef (ρ : ℂ).im δ‖)
  · exact measurable_of_tendsto_metrizable
      (f := fun n y => ∑ k ∈ Finset.range n,
        Gallagher.Tk (Z4 hprim) (fun ρ => aCoef (ρ : ℂ).im δ) k y)
      (fun n => (continuous_finsetSum _ fun k _ =>
        Gallagher.continuous_Tk (Z4 hprim) (fun ρ => aCoef (ρ : ℂ).im δ) k).measurable)
      (tendsto_pi_nhds.2 fun y =>
        (Gallagher.hasSum_Tk (Z4 hprim) (fun ρ => aCoef (ρ : ℂ).im δ) y hs).tendsto_sum_nat)
  · have h0 : (fun y : ℝ => ∑' ρ : (Z4 hprim).carrier,
          Gallagher.term (Z4 hprim) (fun ρ => aCoef (ρ : ℂ).im δ) y ρ) = fun _ => 0 :=
      funext fun y => Gallagher.tsum_eq_zero_of_not (Z4 hprim) _ y hs
    rw [h0]
    exact measurable_const

/-- Chebyshev's inequality on a unit window, for a bounded measurable function. -/
lemma cheb {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) {M C a ε : ℝ}
    (hM : ∀ y, f y ≤ M) (hint : ∫ y in Set.Icc a (a + 1), f y ^ 2 ≤ C) (hε : 0 < ε) :
    (volume (Set.Ico a (a + 1) ∩ {y | ε < f y})).toReal ≤ C / ε ^ 2 := by
  have hI : Integrable (fun y => f y ^ 2) (volume.restrict (Set.Icc a (a + 1))) := by
    refine Integrable.mono' (integrable_const (M ^ 2)) (hf.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hf0 y) (hM y) 2
  have h := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Set.Icc a (a + 1)))
    (f := fun y => f y ^ 2) (Eventually.of_forall fun y => sq_nonneg (f y)) hI (ε ^ 2)
  have hms : MeasurableSet {y | ε ^ 2 ≤ f y ^ 2} :=
    measurableSet_le measurable_const (hf.pow_const 2)
  have hsub : Set.Ico a (a + 1) ∩ {y | ε < f y} ⊆ {y | ε ^ 2 ≤ f y ^ 2} ∩ Set.Icc a (a + 1) := by
    rintro y ⟨hy, hlt⟩
    exact ⟨pow_le_pow_left₀ hε.le (le_of_lt hlt) 2, Set.Ico_subset_Icc_self hy⟩
  have hle : (volume (Set.Ico a (a + 1) ∩ {y | ε < f y})).toReal
      ≤ (volume.restrict (Set.Icc a (a + 1))).real {y | ε ^ 2 ≤ f y ^ 2} := by
    rw [measureReal_def, Measure.restrict_apply hms]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono Set.inter_subset_right))
      (measure_mono hsub)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left hle (sq_nonneg ε)).trans (h.trans hint)

lemma δf_le_half {Y : ℕ} (hY : 1 ≤ Y) : δf Y ≤ 1 / 2 := by
  have hY' : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  unfold δf
  rw [div_le_iff₀ (by positivity)]
  have : Real.exp (-((Y : ℝ) + 1) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

/-- the exceptional part of the window [Y, Y+1) (variable y = log x). -/
def badWin (hprim : chi4.IsPrimitive) (Y : ℕ) : Set ℝ :=
  Set.Ico (Y : ℝ) (Y + 1) ∩ {y | Real.log Y < ‖Szero hprim y (δf Y)‖}

lemma measurableSet_badWin (hprim : chi4.IsPrimitive) (Y : ℕ) : MeasurableSet (badWin hprim Y) :=
  measurableSet_Ico.inter (measurableSet_lt measurable_const (measurable_Szero hprim (δf Y)).norm)

lemma vol_badWin_ne_top (hprim : chi4.IsPrimitive) (Y : ℕ) : volume (badWin hprim Y) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.inter_subset_left)

lemma vol_badWin_le (hprim : chi4.IsPrimitive) {CF C3 : ℝ}
    (hF : ∀ Y : ℕ, 2 ≤ Y → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∫ y in Set.Icc (Y : ℝ) (Y + 1), ‖Szero hprim y δ‖ ^ 2 ≤ CF)
    (hF3 : ∀ y δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ‖Szero hprim y δ‖ ≤ C3 * (Real.log (1 / δ)) ^ 2)
    {Y : ℕ} (hY : 2 ≤ Y) : (volume (badWin hprim Y)).toReal ≤ CF / (Real.log Y) ^ 2 := by
  have hl : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  exact cheb (f := fun y => ‖Szero hprim y (δf Y)‖) (measurable_Szero hprim (δf Y)).norm
    (fun y => norm_nonneg _) (M := C3 * (Real.log (1 / δf Y)) ^ 2)
    (fun y => hF3 y (δf Y) (δf_pos Y) (δf_le_half (by omega)))
    (hF Y hY (δf Y) (δf_pos Y) (δf_le_one Y)) hl

lemma tendsto_window (hprim : chi4.IsPrimitive) {CF C3 : ℝ}
    (hF : ∀ Y : ℕ, 2 ≤ Y → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∫ y in Set.Icc (Y : ℝ) (Y + 1), ‖Szero hprim y δ‖ ^ 2 ≤ CF)
    (hF3 : ∀ y δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ‖Szero hprim y δ‖ ≤ C3 * (Real.log (1 / δ)) ^ 2) :
    Tendsto (fun Y : ℕ => (volume ((⋃ Z, badWin hprim Z) ∩ Set.Icc (Y : ℝ) (Y + 1))).toReal)
      atTop (𝓝 0) := by
  have htend : Tendsto (fun Y : ℕ => CF / (Real.log (Y : ℝ)) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hup : Tendsto (fun Y : ℕ => CF / (Real.log (Y : ℝ)) ^ 2
      + CF / (Real.log ((Y + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) := by
    have h := htend.add (htend.comp (tendsto_add_atTop_nat 1))
    rw [add_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun Y => ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with Y hY
  have hsub : (⋃ Z, badWin hprim Z) ∩ Set.Icc (Y : ℝ) (Y + 1)
      ⊆ badWin hprim Y ∪ badWin hprim (Y + 1) := by
    rintro y ⟨hyB, hy1, hy2⟩
    obtain ⟨Z, hZ⟩ := Set.mem_iUnion.1 hyB
    have hZ1 : (Z : ℝ) ≤ y := hZ.1.1
    have hZ2 : y < (Z : ℝ) + 1 := hZ.1.2
    have h1 : (Z : ℝ) < (Y : ℝ) + 1 + 1 := by linarith
    have h2 : (Y : ℝ) < (Z : ℝ) + 1 := by linarith
    have h1' : Z < Y + 1 + 1 := by exact_mod_cast h1
    have h2' : Y < Z + 1 := by exact_mod_cast h2
    have h3 : Z = Y ∨ Z = Y + 1 := by omega
    rcases h3 with rfl | rfl
    · exact Or.inl hZ
    · exact Or.inr hZ
  calc (volume ((⋃ Z, badWin hprim Z) ∩ Set.Icc (Y : ℝ) (Y + 1))).toReal
      ≤ (volume (badWin hprim Y) + volume (badWin hprim (Y + 1))).toReal :=
        ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨vol_badWin_ne_top hprim _, vol_badWin_ne_top hprim _⟩)
          ((measure_mono hsub).trans (measure_union_le _ _))
    _ = (volume (badWin hprim Y)).toReal + (volume (badWin hprim (Y + 1))).toReal :=
        ENNReal.toReal_add (vol_badWin_ne_top hprim _) (vol_badWin_ne_top hprim _)
    _ ≤ CF / (Real.log (Y : ℝ)) ^ 2 + CF / (Real.log ((Y + 1 : ℕ) : ℝ)) ^ 2 :=
        add_le_add (vol_badWin_le hprim hF hF3 hY) (vol_badWin_le hprim hF hF3 (by omega))

/-- the set of Hayani Thm 1.1, second clause, at q = 4, (a,b) = (3,1) (the set of StmtB'). -/
def hayaniLogSet (C K : ℝ) : Set ℝ :=
  {x : ℝ | 2 ≤ x ∧
    |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|
      ≤ K * Real.log (Real.log x) / Real.log x}

end ChebyshevBias.Race4.LogDensity

namespace ChebyshevBias.Race4
open ChebyshevBias.Race4.Bias4 ChebyshevBias.Race4.LogDensity

/-- (I7) StmtB' from the explicit formula (E2), unsmoothing (E3), the uniform mean square (F2),
the pointwise bound (F3, for integrability only) and the prime-power step (G2). -/
theorem stmtB'_of (hprim : chi4.IsPrimitive) (hE2 : StmtE2 hprim) (hE3 : StmtE3)
    (hF2 : StmtF2 hprim) (hF3 : StmtF3 hprim) (hG2 : StmtG2) : StmtB' := by
  intro hGRH
  obtain ⟨C₂, CE, hE⟩ := hE2 hGRH
  obtain ⟨CF, hF⟩ := hF2 hGRH
  obtain ⟨C3, hF3'⟩ := hF3 hGRH
  obtain ⟨c₄, CG, hG⟩ := hG2
  have hdens : HasLogDensity (Real.exp '' (⋃ Z, badWin hprim Z)) 0 :=
    hasLogDensity_zero_of_window (MeasurableSet.iUnion (measurableSet_badWin hprim))
      (tendsto_window hprim hF hF3')
  refine ⟨c₄ - C₂.re, 5 + |CE| + |CG|, by linarith [abs_nonneg CE, abs_nonneg CG], ?_⟩
  refine hasLogDensity_one_of_compl (x₀ := Real.exp 3) hdens ?_
  rintro x ⟨hx, hxB⟩
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 3) hx
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, x = Real.exp y := ⟨Real.log x, (Real.exp_log hxpos).symm⟩
  have hy3 : 3 ≤ y := Real.exp_le_exp.1 hx
  have hy0 : 0 < y := by linarith
  have hyB : y ∉ ⋃ Z, badWin hprim Z := fun h => hxB ⟨y, h, rfl⟩
  have he3 : (4 : ℝ) ≤ Real.exp y := by
    have := Real.add_one_le_exp y
    linarith
  have hL1 : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    have := Real.exp_one_lt_three
    linarith
  have key : ∀ Y : ℕ, (Y : ℝ) ≤ y → y < (Y : ℝ) + 1 → 3 ≤ Y →
      |PiChi (Real.exp y) - C₂.re| ≤ (4 + |CE| + Real.log y) / y := by
    intro Y hYle hYlt hY3
    have hS : ‖Szero hprim y (δf Y)‖ ≤ Real.log Y := by
      by_contra hneg
      exact hyB (Set.mem_iUnion.2 ⟨Y, ⟨hYle, hYlt⟩, not_le.1 hneg⟩)
    have h2 := hE y (δf Y) (by linarith) (δf_pos Y) (δf_le_one Y)
    have h3 := hE3 y (δf Y) (by linarith) (δf_pos Y) (δf_le_one Y)
    have h := core_Pi hy0 h3 h2 hS
    have b3 : (2 * δf Y * Real.exp y + 1) * Real.exp (-y / 2) ≤ 4 / y :=
      e3_bound hy0 hYle hYlt.le
    have hYr1 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
    have hlogY : Real.log Y ≤ Real.log y := Real.log_le_log (by linarith) hYle
    have b2 : CE / y ^ 2 ≤ |CE| / y :=
      calc CE / y ^ 2 ≤ |CE| / y ^ 2 :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |CE| / y := div_le_div_of_nonneg_left (abs_nonneg _) hy0 (by nlinarith)
    calc |PiChi (Real.exp y) - C₂.re|
        ≤ (2 * δf Y * Real.exp y + 1) * Real.exp (-y / 2) + CE / y ^ 2 + Real.log Y / y := h
      _ ≤ 4 / y + |CE| / y + Real.log y / y :=
          add_le_add (add_le_add b3 b2) (div_le_div_of_nonneg_right hlogY hy0.le)
      _ = (4 + |CE| + Real.log y) / y := by ring
  have hA := key ⌊y⌋₊ (Nat.floor_le hy0.le) (Nat.lt_floor_add_one y)
    (Nat.le_floor (by push_cast; exact hy3))
  have hG' := hG (Real.exp y) (by linarith)
  rw [Real.log_exp] at hG'
  have hB : |PiChi (Real.exp y) - (piHalf (Real.exp y) 4 1 - piHalf (Real.exp y) 4 3)
      - (1 / 2) * Real.log y - c₄| ≤ |CG| / y :=
    hG'.trans (div_le_div_of_nonneg_right (le_abs_self _) hy0.le)
  have hfin : (4 + |CE| + Real.log y) / y + |CG| / y
      ≤ (5 + |CE| + |CG|) * Real.log y / y := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hy0.le
    nlinarith [abs_nonneg CE, abs_nonneg CG, mul_nonneg (add_nonneg (add_nonneg
      (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg CE)) (abs_nonneg CG)) (sub_nonneg.2 hL1)]
  simp only [Set.mem_setOf_eq, Real.log_exp]
  refine ⟨by linarith, ?_⟩
  have a1 := abs_le.1 hA
  have a2 := abs_le.1 hB
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- **(B')** Hayani Thm 1.1 at q = 4, (a,b) = (3,1), logarithmic-density clause; hypothesis-free
(StmtB' is of the form GRHchi4 → …). -/
theorem stmtB' : StmtB' :=
  stmtB'_of chi4_isPrimitive Assembly.E2 e3 Assembly.F2 Assembly.F3 Assembly.G2

end ChebyshevBias.Race4

#print axioms ChebyshevBias.Race4.stmtB'

/-! ## the constant C: both clauses of Hayani Thm 1.1 (q = 4) hold with the same, unique C -/

namespace ChebyshevBias.Race4.LogDensity
open ChebyshevBias.Race4.Bias4

lemma tendsto_err1 (K : ℝ) :
    Tendsto (fun x : ℝ => K * Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
  have h := (tendsto_rpow_err 1).const_mul K
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  rw [Real.rpow_one]
  ring

/-- if C ≠ c then, for large x, a point within e(x) → 0 of C lies in errSet c K₀. -/
lemma subset_of_ne {C c K₀ : ℝ} (hne : C ≠ c) {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    ∃ x₀ : ℝ, {x : ℝ | 2 ≤ x ∧
      |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C| ≤ e x}
      ⊆ Set.Icc 2 x₀ ∪ errSet c K₀ := by
  have hd : 0 < |C - c| / 2 := by
    have := abs_pos.2 (sub_ne_zero.2 hne)
    linarith
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, ∀ x ≥ x₀, e x < |C - c| / 2 ∧
      K₀ * (Real.log (Real.log x)) ^ 2 / Real.log x < |C - c| / 2 :=
    eventually_atTop.1 ((he.eventually (gt_mem_nhds hd)).and
      ((tendsto_err K₀).eventually (gt_mem_nhds hd)))
  refine ⟨x₀, ?_⟩
  rintro x ⟨hx2, hle⟩
  by_cases hx : x ≤ x₀
  · exact Or.inl ⟨hx2, hx⟩
  · refine Or.inr ⟨hx2, ?_⟩
    by_contra hnot
    rw [not_lt] at hnot
    obtain ⟨e1, e2⟩ := hx₀ x (not_le.1 hx).le
    have a1 := abs_lt.1 (lt_of_le_of_lt hle e1)
    have a2 := abs_lt.1 (lt_of_le_of_lt hnot e2)
    have : |C - c| < |C - c| := by
      rw [abs_lt]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    exact lt_irrefl _ this

lemma finiteLogMeasure_union {c K₀ : ℝ} (x₀ : ℝ) (h2 : FiniteLogMeasure (errSet c K₀)) :
    FiniteLogMeasure (Set.Icc 2 x₀ ∪ errSet c K₀) :=
  ⟨measurableSet_Icc.union h2.1, Set.union_subset Set.Icc_subset_Ici_self h2.2.1,
    lt_of_le_of_lt (Density.logMeasure_union_le _ _)
      (ENNReal.add_lt_top.2 ⟨Density.logMeasure_Icc_lt_top x₀ two_pos, h2.2.2⟩)⟩

/-- the constant of the natural-density clause is the constant c of the master statement (A). -/
lemma nat_const_eq {C c ε K₀ : ℝ} (h1 : HasNatDensity (hayaniSet C ε) 1)
    (h2 : FiniteLogMeasure (errSet c K₀)) : C = c := by
  by_contra hne
  obtain ⟨x₀, hsub⟩ := subset_of_ne (K₀ := K₀) hne (tendsto_rpow_err (3 + ε))
  have hsub' : hayaniSet C ε ⊆ Set.Icc 2 x₀ ∪ errSet c K₀ := hsub
  have h0 := stmtH2 _ (finiteLogMeasure_union x₀ h2)
  have h10 : (1 : ℝ) ≤ 0 := HasNatDensity.mono hsub' h1 h0
  linarith

/-- the constant of the logarithmic-density clause is the constant c of the master statement (A). -/
lemma log_const_eq {C c K K₀ : ℝ} (h1 : HasLogDensity (hayaniLogSet C K) 1)
    (h2 : FiniteLogMeasure (errSet c K₀)) : C = c := by
  by_contra hne
  obtain ⟨x₀, hsub⟩ := subset_of_ne (K₀ := K₀) hne (tendsto_err1 K)
  have hsub' : hayaniLogSet C K ⊆ Set.Icc 2 x₀ ∪ errSet c K₀ := hsub
  have hU := (finiteLogMeasure_union x₀ h2).2.2
  have h1' : Tendsto (fun X : ℝ => (logMeasure (hayaniLogSet C K ∩ Set.Icc 2 X)).toReal
      / Real.log X) atTop (𝓝 1) := h1
  have hup : Tendsto (fun X : ℝ => (logMeasure (Set.Icc 2 x₀ ∪ errSet c K₀)).toReal
      / Real.log X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h10 : (1 : ℝ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto h1' hup ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hU.ne
      (Density.logMeasure_mono (Set.inter_subset_left.trans hsub'))) (Real.log_nonneg hX)
  linarith

end ChebyshevBias.Race4.LogDensity

namespace ChebyshevBias.Race4
open ChebyshevBias.Race4.Bias4 ChebyshevBias.Race4.LogDensity

/-- **Hayani Thm 1.1 at q = 4, (a,b) = (3,1), in full** (arXiv:2512.23302): under GRH for L(s,χ₄)
there is a constant C such that, for every ε > 0, the first set has natural density 1, and for some
K > 1 the second set has logarithmic density 1 — the SAME C in both clauses, and C is the only
constant for which either clause can hold (for any ε, resp. any K). -/
theorem hayani_thm_1_1_q4 (hGRH : GRHchi4) :
    ∃ C : ℝ,
      (∀ ε : ℝ, 0 < ε → HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1) ∧
      (∃ K : ℝ, 1 < K ∧ HasLogDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|
          ≤ K * Real.log (Real.log x) / Real.log x} 1) ∧
      (∀ C' ε : ℝ, HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C'|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1 → C' = C) ∧
      (∀ C' K' : ℝ, HasLogDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C'|
          ≤ K' * Real.log (Real.log x) / Real.log x} 1 → C' = C) := by
  obtain ⟨c, K₀, hfin⟩ := Assembly.A hGRH
  obtain ⟨CB, hCB⟩ := Assembly.B hGRH
  obtain ⟨CL, K, hK, hL⟩ := stmtB' hGRH
  have e1 : CB = c := nat_const_eq (hCB 1 one_pos : HasNatDensity (hayaniSet CB 1) 1) hfin
  have e2 : CL = c := log_const_eq (hL : HasLogDensity (hayaniLogSet CL K) 1) hfin
  rw [e1] at hCB
  rw [e2] at hL
  exact ⟨c, hCB, ⟨K, hK, hL⟩,
    fun C' ε h => nat_const_eq (h : HasNatDensity (hayaniSet C' ε) 1) hfin,
    fun C' K' h => log_const_eq (h : HasLogDensity (hayaniLogSet C' K') 1) hfin⟩

end ChebyshevBias.Race4

#print axioms ChebyshevBias.Race4.hayani_thm_1_1_q4
