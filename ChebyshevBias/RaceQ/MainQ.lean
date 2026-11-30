/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RaceQ/MainQ.lean — outline §4.9 (Q9): assembly of Hayani's Theorem 1.1 (arXiv:2512.23302) for a
general modulus q, from the per-character statement StmtPChi and the Q2 statements.
Twin of Race4/Bias4.lean (stmtA, stmtB, stmtC, stmtCNat, hayaniSet_const_unique) and
Race4/LogDensity.lean (stmtB'_of, hayani_thm_1_1_q4, nat_const_eq, log_const_eq).

Proves (hypotheses are interface statements of RaceQ/Defs.lean only):
  stmtAQ'          : StmtAQ'          from StmtPChi, StmtOrthoPi, StmtMcoef
  stmtAQ           : StmtAQ           from the same
  stmtHayaniPair   : StmtHayaniPair   from the same
  stmtHayaniUnique : StmtHayaniUnique (no hypothesis)
  stmtHayaniNat    : StmtHayaniNat    from StmtPChi, StmtOrthoPi, StmtMcoef
  stmtHayaniFull   : StmtHayaniFull   from the same
  stmtBiasQ        : StmtBiasQ        from the same
  stmtBiasQNat     : StmtBiasQNat     from the same
  stmtRemark       : StmtRemark       from the same + StmtMzero
  stmtRemarkL      : StmtRemarkL      from the same + StmtMzero + StmtOrdZero
  hayaniQ_full     : both clauses with one constant, unique for either clause (extra)
The density lemmas H1–H4 of Race4/Density.lean are used directly by import.
-/
import Mathlib
import ChebyshevBias.RaceQ.Defs
import ChebyshevBias.Race4.Density
import ChebyshevBias.Race4.Bias4
import ChebyshevBias.Race4.LogDensity

set_option linter.all false

open MeasureTheory Filter Topology Real

noncomputable section
namespace ChebyshevBias.RaceQ.MainQ
open ChebyshevBias.Race4 ChebyshevBias.Race4.Bias4

/-! ## 1. density core for an abstract real function D (no characters) -/

/-- exceptional set of the master statement, abstract D. -/
def errS (D : ℝ → ℝ) (M c K : ℝ) : Set ℝ :=
  {x : ℝ | 2 ≤ x ∧
    K * (Real.log (Real.log x)) ^ 2 / Real.log x < |D x + M * Real.log (Real.log x) - c|}

/-- natural-density set, abstract D. -/
def natS (D : ℝ → ℝ) (M C ε : ℝ) : Set ℝ :=
  {x : ℝ | 2 ≤ x ∧
    |D x + M * Real.log (Real.log x) - C| ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x}

/-- logarithmic-density set, abstract D. -/
def logS (D : ℝ → ℝ) (M C K : ℝ) : Set ℝ :=
  {x : ℝ | 2 ≤ x ∧
    |D x + M * Real.log (Real.log x) - C| ≤ K * Real.log (Real.log x) / Real.log x}

lemma measurable_devS {D : ℝ → ℝ} (hD : Measurable D) (M c : ℝ) :
    Measurable (fun x : ℝ => |D x + M * Real.log (Real.log x) - c|) :=
  continuous_abs.measurable.comp ((hD.add (measurable_ll.const_mul M)).sub_const c)

lemma measurableSet_errS {D : ℝ → ℝ} (hD : Measurable D) (M c K : ℝ) :
    MeasurableSet (errS D M c K) := by
  have h1 : Measurable (fun x : ℝ => K * (Real.log (Real.log x)) ^ 2 / Real.log x) :=
    ((measurable_ll.pow_const 2).const_mul K).div Real.measurable_log
  exact measurableSet_Ici.inter (measurableSet_lt h1 (measurable_devS hD M c))

lemma measurableSet_natS {D : ℝ → ℝ} (hD : Measurable D) (M C ε : ℝ) :
    MeasurableSet (natS D M C ε) := by
  have h2 : Measurable (fun x : ℝ => (Real.log (Real.log x)) ^ (3 + ε) / Real.log x) :=
    (measurable_ll.pow_const (3 + ε)).div Real.measurable_log
  exact measurableSet_Ici.inter (measurableSet_le (measurable_devS hD M C) h2)

/-- clause (i) ⇒ the exceptional set has finite logarithmic measure. -/
lemma finite_errS {D : ℝ → ℝ} (hD : Measurable D) {M c K : ℝ} {B : Set ℝ} (hBm : MeasurableSet B)
    (hBv : volume B < ⊤)
    (hB : ∀ y : ℝ, 3 ≤ y → y ∉ B →
      |D (Real.exp y) + M * Real.log y - c| ≤ K * (Real.log y) ^ 2 / y) :
    FiniteLogMeasure (errS D M c K) := by
  refine finiteLogMeasure_of_subset (b := Real.exp 3) (measurableSet_errS hD M c K)
    (fun x hx => hx.1) hBm hBv ?_
  rintro x ⟨hx2, hlt⟩
  by_cases hx3 : x ≤ Real.exp 3
  · exact Or.inl ⟨hx2, hx3⟩
  · right
    rw [not_le] at hx3
    have hxpos : 0 < x := by linarith
    have hy3 : 3 < Real.log x := by rwa [Real.lt_log_iff_exp_lt hxpos]
    refine ⟨Real.log x, ?_, Real.exp_log hxpos⟩
    by_contra hnB
    have h1 := hB (Real.log x) hy3.le hnB
    rw [Real.exp_log hxpos] at h1
    exact absurd hlt (not_lt.2 h1)

/-- finite logarithmic measure of the exceptional set ⇒ natural-density clause. -/
lemma nat_of_errS {D : ℝ → ℝ} {M c K : ℝ} (hfin : FiniteLogMeasure (errS D M c K)) {ε : ℝ}
    (hε : 0 < ε) : HasNatDensity (natS D M c ε) 1 := by
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℝ, ∀ x ≥ x₁, max K 1 ≤ Real.log (Real.log x) :=
    eventually_atTop.1 (tendsto_ll.eventually_ge_atTop (max K 1))
  refine hasNatDensity_one_of_finiteLogMeasure (x₀ := max x₁ (Real.exp 1)) hfin ?_
  rintro x ⟨hx, hnot⟩
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hx2 : 2 ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hL := hx₁ x ((le_max_left _ _).trans hx)
  have hK : K ≤ Real.log (Real.log x) := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ Real.log (Real.log x) := (le_max_right _ _).trans hL
  have hy : 0 < Real.log x := Real.log_pos (by linarith)
  have hle : |D x + M * Real.log (Real.log x) - c|
      ≤ K * (Real.log (Real.log x)) ^ 2 / Real.log x := by
    by_contra h
    exact hnot ⟨hx2, not_le.1 h⟩
  have hnum : K * (Real.log (Real.log x)) ^ 2 ≤ (Real.log (Real.log x)) ^ (3 + ε) :=
    calc K * (Real.log (Real.log x)) ^ 2
        ≤ Real.log (Real.log x) * (Real.log (Real.log x)) ^ 2 :=
          mul_le_mul_of_nonneg_right hK (sq_nonneg _)
      _ = (Real.log (Real.log x)) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ (Real.log (Real.log x)) ^ (3 + ε) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  exact ⟨hx2, hle.trans (div_le_div_of_nonneg_right hnum hy.le)⟩

/-- uniqueness of the constant of the natural-density clause. -/
lemma natS_unique {D : ℝ → ℝ} (hD : Measurable D) {M C C' ε ε' : ℝ}
    (h : HasNatDensity (natS D M C ε) 1) (h' : HasNatDensity (natS D M C' ε') 1) : C = C' := by
  by_contra hne
  have hd : 0 < |C - C'| / 2 := by
    have := abs_pos.2 (sub_ne_zero.2 hne)
    linarith
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, ∀ x ≥ x₀,
      (Real.log (Real.log x)) ^ (3 + ε) / Real.log x < |C - C'| / 2 ∧
      (Real.log (Real.log x)) ^ (3 + ε') / Real.log x < |C - C'| / 2 :=
    eventually_atTop.1 (((tendsto_rpow_err (3 + ε)).eventually (gt_mem_nhds hd)).and
      ((tendsto_rpow_err (3 + ε')).eventually (gt_mem_nhds hd)))
  have hx₃2 : (2 : ℝ) ≤ max x₀ 2 := le_max_right _ _
  have hdisj : ∀ x, x ∈ natS D M C ε → x ∈ natS D M C' ε' → x ≤ max x₀ 2 := by
    intro x h1 h2
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨e1, e2⟩ := hx₀ x ((le_max_left _ _).trans hlt.le)
    have a1 := abs_lt.1 (lt_of_le_of_lt h1.2 e1)
    have a2 := abs_lt.1 (lt_of_le_of_lt h2.2 e2)
    have : |C - C'| < |C - C'| := by
      rw [abs_lt]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    exact lt_irrefl _ this
  have hfin : ∀ (A : Set ℝ) (X : ℝ), volume (A ∩ Set.Icc 2 X) ≠ ⊤ := fun A X =>
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  have hmeas : ∀ X : ℝ, 2 ≤ X →
      (volume (natS D M C ε ∩ Set.Icc 2 X)).toReal
        + (volume (natS D M C' ε' ∩ Set.Icc 2 X)).toReal ≤ (X - 2) + (max x₀ 2 - 2) := by
    intro X hX
    have hle : volume (natS D M C ε ∩ Set.Icc 2 X) + volume (natS D M C' ε' ∩ Set.Icc 2 X)
        ≤ ENNReal.ofReal (X - 2) + ENNReal.ofReal (max x₀ 2 - 2) := by
      rw [← measure_union_add_inter _ ((measurableSet_natS hD M C' ε').inter measurableSet_Icc),
        ← Real.volume_Icc, ← Real.volume_Icc]
      refine add_le_add (measure_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_right))
        (measure_mono (fun x hx => ⟨hx.1.1.1, hdisj x hx.1.1 hx.2.1⟩))
    have h3 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hle
    rwa [ENNReal.toReal_add (hfin _ _) (hfin _ _),
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at h3
  unfold HasNatDensity at h h'
  have hsum := h.add h'
  have hup : Tendsto (fun X : ℝ => 1 + (max x₀ 2 - 4) / X) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hle : (1 : ℝ) + 1 ≤ 1 + 0 := by
    refine le_of_tendsto_of_tendsto hsum hup ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    have hX0 : 0 < X := by linarith
    have hm := hmeas X hX
    rw [← add_div, div_le_iff₀ hX0]
    have e : (1 + (max x₀ 2 - 4) / X) * X = X + (max x₀ 2 - 4) := by field_simp
    rw [e]
    linarith
  norm_num at hle

/-- M < 0 ⇒ D > 0 on a set of natural density 1. -/
lemma bias_of_errS {D : ℝ → ℝ} {M c K : ℝ} (hfin : FiniteLogMeasure (errS D M c K)) (hM : M < 0)
    {A : Set ℝ} (hA : ∀ x : ℝ, 2 ≤ x → 0 < D x → x ∈ A) : HasNatDensity A 1 := by
  have h1 : Tendsto (fun x : ℝ => (-M) * Real.log (Real.log x)
      + (c - K * (Real.log (Real.log x)) ^ 2 / Real.log x)) atTop atTop :=
    (tendsto_ll.const_mul_atTop (by linarith : (0 : ℝ) < -M)).atTop_add
      (tendsto_const_nhds.sub (tendsto_err K))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, ∀ x ≥ x₀, 0 < (-M) * Real.log (Real.log x)
      + (c - K * (Real.log (Real.log x)) ^ 2 / Real.log x) :=
    eventually_atTop.1 (h1.eventually_gt_atTop 0)
  refine hasNatDensity_one_of_finiteLogMeasure (x₀ := max x₀ 2) hfin ?_
  rintro x ⟨hx, hnot⟩
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hpos := hx₀ x hx0
  have hle : |D x + M * Real.log (Real.log x) - c|
      ≤ K * (Real.log (Real.log x)) ^ 2 / Real.log x := by
    by_contra h
    exact hnot ⟨hx2, not_le.1 h⟩
  have hb := (abs_le.1 hle).1
  have e : (-M) * Real.log (Real.log x) = -(M * Real.log (Real.log x)) := by ring
  rw [e] at hpos
  exact hA x hx2 (by linarith)

/-- clause (ii) (unit windows in y = log x) ⇒ logarithmic-density clause. -/
lemma log_of_window {D : ℝ → ℝ} {M c K : ℝ} (hK : 0 ≤ K) (W : ℕ → Set ℝ)
    (hW : ∀ Y : ℕ, MeasurableSet (W Y) ∧ W Y ⊆ Set.Ico (Y : ℝ) (Y + 1) ∧
      (3 ≤ Y → volume (W Y) ≤ ENNReal.ofReal (K / (Real.log Y) ^ 2)))
    (hmain : ∀ Y : ℕ, 3 ≤ Y → ∀ y ∈ Set.Ico (Y : ℝ) (Y + 1), y ∉ W Y →
      |D (Real.exp y) + M * Real.log y - c| ≤ K * Real.log y / y) :
    HasLogDensity (logS D M c K) 1 := by
  have hWfin : ∀ Y : ℕ, volume (W Y) ≠ ⊤ := fun Y =>
    ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono (hW Y).2.1)
  have hWle : ∀ Y : ℕ, 3 ≤ Y → (volume (W Y)).toReal ≤ K / (Real.log Y) ^ 2 := by
    intro Y hY
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hW Y).2.2 hY)
    rwa [ENNReal.toReal_ofReal (div_nonneg hK (sq_nonneg _))] at h
  have htend : Tendsto (fun Y : ℕ => K / (Real.log (Y : ℝ)) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hup : Tendsto (fun Y : ℕ => K / (Real.log (Y : ℝ)) ^ 2
      + K / (Real.log ((Y + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) := by
    have h := htend.add (htend.comp (tendsto_add_atTop_nat 1))
    rw [add_zero] at h
    exact h
  have hwin : Tendsto (fun Y : ℕ => (volume ((⋃ Z, W Z) ∩ Set.Icc (Y : ℝ) (Y + 1))).toReal)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun Y => ENNReal.toReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 3] with Y hY
    have hsub : (⋃ Z, W Z) ∩ Set.Icc (Y : ℝ) (Y + 1) ⊆ W Y ∪ W (Y + 1) := by
      rintro y ⟨hyB, hy1, hy2⟩
      obtain ⟨Z, hZ⟩ := Set.mem_iUnion.1 hyB
      have hZ' := (hW Z).2.1 hZ
      have hZ1 : (Z : ℝ) ≤ y := hZ'.1
      have hZ2 : y < (Z : ℝ) + 1 := hZ'.2
      have h1 : (Z : ℝ) < (Y : ℝ) + 1 + 1 := by linarith
      have h2 : (Y : ℝ) < (Z : ℝ) + 1 := by linarith
      have h1' : Z < Y + 1 + 1 := by exact_mod_cast h1
      have h2' : Y < Z + 1 := by exact_mod_cast h2
      have h3 : Z = Y ∨ Z = Y + 1 := by omega
      rcases h3 with h3 | h3
      · rw [h3] at hZ
        exact Or.inl hZ
      · rw [h3] at hZ
        exact Or.inr hZ
    calc (volume ((⋃ Z, W Z) ∩ Set.Icc (Y : ℝ) (Y + 1))).toReal
        ≤ (volume (W Y) + volume (W (Y + 1))).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hWfin _, hWfin _⟩)
            ((measure_mono hsub).trans (measure_union_le _ _))
      _ = (volume (W Y)).toReal + (volume (W (Y + 1))).toReal :=
          ENNReal.toReal_add (hWfin _) (hWfin _)
      _ ≤ K / (Real.log (Y : ℝ)) ^ 2 + K / (Real.log ((Y + 1 : ℕ) : ℝ)) ^ 2 :=
          add_le_add (hWle Y hY) (hWle (Y + 1) (by omega))
  have hdens : HasLogDensity (Real.exp '' (⋃ Z, W Z)) 0 :=
    hasLogDensity_zero_of_window (MeasurableSet.iUnion fun Z => (hW Z).1) hwin
  refine hasLogDensity_one_of_compl (x₀ := Real.exp 3) hdens ?_
  rintro x ⟨hx, hxB⟩
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 3) hx
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, x = Real.exp y := ⟨Real.log x, (Real.exp_log hxpos).symm⟩
  have hy3 : 3 ≤ y := Real.exp_le_exp.1 hx
  have hy0 : 0 < y := by linarith
  have hyB : y ∉ ⋃ Z, W Z := fun h => hxB ⟨y, h, rfl⟩
  have he3 : (4 : ℝ) ≤ Real.exp y := by
    have := Real.add_one_le_exp y
    linarith
  have hfl : 3 ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; exact hy3)
  have hA := hmain ⌊y⌋₊ hfl y ⟨Nat.floor_le hy0.le, Nat.lt_floor_add_one y⟩
    (fun h => hyB (Set.mem_iUnion.2 ⟨_, h⟩))
  simp only [logS, Set.mem_setOf_eq, Real.log_exp]
  exact ⟨by linarith, hA⟩

/-- if C ≠ c then, for large x, a point within e(x) → 0 of C lies in errS … c K₀. -/
lemma subset_of_ne {D : ℝ → ℝ} {M C c K₀ : ℝ} (hne : C ≠ c) {e : ℝ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) :
    ∃ x₀ : ℝ, {x : ℝ | 2 ≤ x ∧ |D x + M * Real.log (Real.log x) - C| ≤ e x}
      ⊆ Set.Icc 2 x₀ ∪ errS D M c K₀ := by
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

lemma finiteLogMeasure_union {D : ℝ → ℝ} {M c K₀ : ℝ} (x₀ : ℝ)
    (h2 : FiniteLogMeasure (errS D M c K₀)) :
    FiniteLogMeasure (Set.Icc 2 x₀ ∪ errS D M c K₀) :=
  ⟨measurableSet_Icc.union h2.1, Set.union_subset Set.Icc_subset_Ici_self h2.2.1,
    lt_of_le_of_lt (Density.logMeasure_union_le _ _)
      (ENNReal.add_lt_top.2 ⟨Density.logMeasure_Icc_lt_top x₀ two_pos, h2.2.2⟩)⟩

/-- the constant of the logarithmic-density clause is the constant c of the master statement. -/
lemma log_const_eq {D : ℝ → ℝ} {M C c K K₀ : ℝ} (h1 : HasLogDensity (logS D M C K) 1)
    (h2 : FiniteLogMeasure (errS D M c K₀)) : C = c := by
  by_contra hne
  obtain ⟨x₀, hsub⟩ := subset_of_ne (D := D) (M := M) (K₀ := K₀) hne (LogDensity.tendsto_err1 K)
  have hsub' : logS D M C K ⊆ Set.Icc 2 x₀ ∪ errS D M c K₀ := hsub
  have hU := (finiteLogMeasure_union x₀ h2).2.2
  have h1' : Tendsto (fun X : ℝ => (logMeasure (logS D M C K ∩ Set.Icc 2 X)).toReal
      / Real.log X) atTop (𝓝 1) := h1
  have hup : Tendsto (fun X : ℝ => (logMeasure (Set.Icc 2 x₀ ∪ errS D M c K₀)).toReal
      / Real.log X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h10 : (1 : ℝ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto h1' hup ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hU.ne
      (Density.logMeasure_mono (Set.inter_subset_left.trans hsub'))) (Real.log_nonneg hX)
  linarith

/-! ## 2. characters: from StmtPChi to the two clauses for π_{1/2}(x;q,a) − π_{1/2}(x;q,b) -/

lemma measurable_piHalfQ (q : ℕ) (a : ZMod q) : Measurable (fun x : ℝ => piHalf x q a) :=
  (measurable_from_nat (f := fun n : ℕ => ∑ p ∈ (Finset.Icc 1 n).filter
    (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a), (p : ℝ) ^ (-(1 / 2 : ℝ)))).comp Nat.measurable_floor

lemma measurable_D (q : ℕ) (a b : ZMod q) :
    Measurable (fun x : ℝ => piHalf x q a - piHalf x q b) :=
  (measurable_piHalfQ q a).sub (measurable_piHalfQ q b)

lemma char_mul_inv {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (χ : DirichletCharacter ℂ q) :
    χ a * χ a⁻¹ = 1 := by
  rw [← map_mul, ZMod.mul_inv_of_unit a ha, map_one]

/-- χ(a) = χ(b) ⇒ the weight χ(a⁻¹) − χ(b⁻¹) vanishes. -/
lemma w_eq_zero {q : ℕ} [NeZero q] {a b : ZMod q} (ha : IsUnit a) (hb : IsUnit b)
    (χ : DirichletCharacter ℂ q) (h : χ a = χ b) : χ a⁻¹ - χ b⁻¹ = 0 := by
  have h1 := char_mul_inv ha χ
  have h2 := char_mul_inv hb χ
  rw [sub_eq_zero]
  calc χ a⁻¹ = χ a⁻¹ * (χ b * χ b⁻¹) := by rw [h2, mul_one]
    _ = (χ a * χ a⁻¹) * χ b⁻¹ := by rw [← h]; ring
    _ = χ b⁻¹ := by rw [h1, one_mul]

lemma ne_one_of_ne {q : ℕ} [NeZero q] {a b : ZMod q} (ha : IsUnit a) (hb : IsUnit b)
    {χ : DirichletCharacter ℂ q} (h : χ a ≠ χ b) : χ ≠ 1 := by
  rintro rfl
  exact h (by rw [MulChar.one_apply ha, MulChar.one_apply hb])

lemma grhpair_of_grhmod {q : ℕ} [NeZero q] {a b : ZMod q} (ha : IsUnit a) (hb : IsUnit b)
    (h : GRHmod q) : GRHpair q a b :=
  fun χ hχ => h χ (ne_one_of_ne ha hb hχ)

/-- per-character data, total in χ (trivial data when χ(a) = χ(b)). -/
lemma perChar (hP : StmtPChi) {q : ℕ} [NeZero q] {a b : ZMod q} (ha : IsUnit a) (hb : IsUnit b)
    (hG : GRHpair q a b) (χ : DirichletCharacter ℂ q) :
    ∃ (c : ℂ) (K : ℝ) (B : Set ℝ) (W : ℕ → Set ℝ), 0 ≤ K ∧ MeasurableSet B ∧ volume B < ⊤ ∧
      (∀ Y : ℕ, MeasurableSet (W Y) ∧ W Y ⊆ Set.Ico (Y : ℝ) (Y + 1) ∧
        (3 ≤ Y → volume (W Y) ≤ ENNReal.ofReal (K / (Real.log Y) ^ 2))) ∧
      (χ a ≠ χ b →
        (∀ y : ℝ, 3 ≤ y → y ∉ B →
          ‖pChi χ (Real.exp y) - c + ((mOrd χ : ℂ) + sqInd χ / 2) * (Real.log y : ℂ)‖
            ≤ K * ((Real.log y) ^ 2 / y)) ∧
        (∀ Y : ℕ, 3 ≤ Y → ∀ y ∈ Set.Ico (Y : ℝ) (Y + 1), y ∉ W Y →
          ‖pChi χ (Real.exp y) - c + ((mOrd χ : ℂ) + sqInd χ / 2) * (Real.log y : ℂ)‖
            ≤ K * (Real.log y / y))) := by
  by_cases heq : χ a = χ b
  · exact ⟨0, 0, ∅, fun _ => ∅, le_rfl, MeasurableSet.empty, by simp,
      fun Y => ⟨MeasurableSet.empty, Set.empty_subset _, fun _ => by simp⟩,
      fun h => absurd heq h⟩
  · obtain ⟨c, K, ⟨B, hBm, hBv, hB⟩, hwin⟩ := hP q χ (ne_one_of_ne ha hb heq) (hG χ heq)
    have hwin' : ∀ Y : ℕ, ∃ W : Set ℝ, MeasurableSet W ∧ W ⊆ Set.Ico (Y : ℝ) (Y + 1) ∧
        (3 ≤ Y → volume W ≤ ENNReal.ofReal (K / (Real.log Y) ^ 2) ∧
          ∀ y ∈ Set.Ico (Y : ℝ) (Y + 1), y ∉ W →
            ‖pChi χ (Real.exp y) - c + ((mOrd χ : ℂ) + sqInd χ / 2) * (Real.log y : ℂ)‖
              ≤ K * Real.log y / y) := by
      intro Y
      by_cases hY : 3 ≤ Y
      · obtain ⟨W, h1, h2, h3, h4⟩ := hwin Y hY
        exact ⟨W, h1, h2, fun _ => ⟨h3, h4⟩⟩
      · exact ⟨∅, MeasurableSet.empty, Set.empty_subset _, fun h => absurd h hY⟩
    choose W hWm hWs hW3 using hwin'
    refine ⟨c, |K|, B, W, abs_nonneg K, hBm, hBv, fun Y => ⟨hWm Y, hWs Y, fun hY => ?_⟩,
      fun _ => ⟨?_, ?_⟩⟩
    · exact ((hW3 Y hY).1).trans (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (le_abs_self K) (sq_nonneg _)))
    · intro y hy hyB
      have hy0 : 0 < y := by linarith
      refine (hB y hy hyB).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (div_nonneg (sq_nonneg _) hy0.le)
    · intro Y hY y hyI hyW
      have hY3 : (3 : ℝ) ≤ Y := by exact_mod_cast hY
      have hy3 : 3 ≤ y := hY3.trans hyI.1
      have hy0 : 0 < y := by linarith
      have hl : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
      refine ((hW3 Y hY).2 y hyI hyW).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (div_nonneg hl hy0.le)

lemma alg (Φ Dc MC ℓ S1 S2 S3 : ℂ) (hΦ : Φ ≠ 0) (h1 : Φ * Dc = S1) (h2 : 1 / Φ * S3 = MC) :
    Dc + MC * ℓ - 1 / Φ * S2 = 1 / Φ * (S1 - S2 + S3 * ℓ) := by
  subst h1 h2
  have h : 1 / Φ * (Φ * Dc) = Dc := by rw [one_div, inv_mul_cancel_left₀ hΦ]
  calc Dc + 1 / Φ * S3 * ℓ - 1 / Φ * S2
      = 1 / Φ * (Φ * Dc) - 1 / Φ * S2 + 1 / Φ * S3 * ℓ := by rw [h]; ring
    _ = 1 / Φ * (Φ * Dc - S2 + S3 * ℓ) := by ring

/-- character decomposition at one point: complex → real, log log coefficient = hayaniM. -/
lemma key (hOrtho : StmtOrthoPi) (hMc : StmtMcoef) {q : ℕ} [NeZero q] {a b : ZMod q}
    (ha : IsUnit a) (hb : IsUnit b)
    (c : DirichletCharacter ℂ q → ℂ) (K : DirichletCharacter ℂ q → ℝ) (x ℓ E : ℝ)
    (h : ∀ χ : DirichletCharacter ℂ q, χ a ≠ χ b →
      ‖pChi χ x - c χ + ((mOrd χ : ℂ) + sqInd χ / 2) * (ℓ : ℂ)‖ ≤ K χ * E) :
    |piHalf x q a - piHalf x q b + hayaniM q a b * ℓ
        - (1 / (q.totient : ℂ) * ∑ χ : DirichletCharacter ℂ q, (χ a⁻¹ - χ b⁻¹) * c χ).re|
      ≤ (1 / (q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖χ a⁻¹ - χ b⁻¹‖ * K χ) * E := by
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφc : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have h1 : (q.totient : ℂ) * (((piHalf x q a : ℝ) : ℂ) - ((piHalf x q b : ℝ) : ℂ))
      = ∑ χ : DirichletCharacter ℂ q, (χ a⁻¹ - χ b⁻¹) * pChi χ x := by
    have ea := hOrtho q a ha x
    have eb := hOrtho q b hb x
    rw [Complex.ofReal_natCast] at ea eb
    rw [mul_sub, ea, eb, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun χ _ => by ring
  have h2 := hMc q a b ha hb
  have hz := alg (q.totient : ℂ) (((piHalf x q a : ℝ) : ℂ) - ((piHalf x q b : ℝ) : ℂ))
    (hayaniMC q a b) (ℓ : ℂ)
    (∑ χ : DirichletCharacter ℂ q, (χ a⁻¹ - χ b⁻¹) * pChi χ x)
    (∑ χ : DirichletCharacter ℂ q, (χ a⁻¹ - χ b⁻¹) * c χ)
    (∑ χ : DirichletCharacter ℂ q, (χ a⁻¹ - χ b⁻¹) * ((mOrd χ : ℂ) + sqInd χ / 2)) hφc h1 h2
  have hsum : (∑ χ : DirichletCharacter ℂ q, (χ a⁻¹ - χ b⁻¹) * pChi χ x)
      - (∑ χ : DirichletCharacter ℂ q, (χ a⁻¹ - χ b⁻¹) * c χ)
      + (∑ χ : DirichletCharacter ℂ q, (χ a⁻¹ - χ b⁻¹) * ((mOrd χ : ℂ) + sqInd χ / 2)) * (ℓ : ℂ)
      = ∑ χ : DirichletCharacter ℂ q, (χ a⁻¹ - χ b⁻¹)
          * (pChi χ x - c χ + ((mOrd χ : ℂ) + sqInd χ / 2) * (ℓ : ℂ)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun χ _ => by ring
  rw [hsum] at hz
  have hnorm : ‖1 / (q.totient : ℂ) * ∑ χ : DirichletCharacter ℂ q, (χ a⁻¹ - χ b⁻¹)
          * (pChi χ x - c χ + ((mOrd χ : ℂ) + sqInd χ / 2) * (ℓ : ℂ))‖
      ≤ 1 / (q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖χ a⁻¹ - χ b⁻¹‖ * (K χ * E) := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_))
      (by positivity)
    rw [norm_mul]
    by_cases hχ : χ a = χ b
    · simp [w_eq_zero ha hb χ hχ]
    · exact mul_le_mul_of_nonneg_left (h χ hχ) (norm_nonneg _)
  have hre : (((piHalf x q a : ℝ) : ℂ) - ((piHalf x q b : ℝ) : ℂ) + hayaniMC q a b * (ℓ : ℂ)
        - 1 / (q.totient : ℂ) * ∑ χ : DirichletCharacter ℂ q, (χ a⁻¹ - χ b⁻¹) * c χ).re
      = piHalf x q a - piHalf x q b + hayaniM q a b * ℓ
        - (1 / (q.totient : ℂ) * ∑ χ : DirichletCharacter ℂ q, (χ a⁻¹ - χ b⁻¹) * c χ).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal, hayaniM]
  have hfin : (1 / (q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖χ a⁻¹ - χ b⁻¹‖ * K χ) * E
      = 1 / (q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖χ a⁻¹ - χ b⁻¹‖ * (K χ * E) := by
    rw [mul_assoc, Finset.sum_mul]
    simp only [mul_assoc]
  rw [← hre, hz, hfin]
  exact (Complex.abs_re_le_norm _).trans hnorm

/-- the two clauses for D(x) = π_{1/2}(x;q,a) − π_{1/2}(x;q,b), with one constant c and one K > 1. -/
lemma combined (hP : StmtPChi) (hOrtho : StmtOrthoPi) (hMc : StmtMcoef) {q : ℕ} [NeZero q]
    {a b : ZMod q} (ha : IsUnit a) (hb : IsUnit b) (hG : GRHpair q a b) :
    ∃ (c K : ℝ), 1 < K ∧
      (∃ B : Set ℝ, MeasurableSet B ∧ volume B < ⊤ ∧ ∀ y : ℝ, 3 ≤ y → y ∉ B →
        |piHalf (Real.exp y) q a - piHalf (Real.exp y) q b + hayaniM q a b * Real.log y - c|
          ≤ K * (Real.log y) ^ 2 / y) ∧
      (∃ W : ℕ → Set ℝ,
        (∀ Y : ℕ, MeasurableSet (W Y) ∧ W Y ⊆ Set.Ico (Y : ℝ) (Y + 1) ∧
          (3 ≤ Y → volume (W Y) ≤ ENNReal.ofReal (K / (Real.log Y) ^ 2))) ∧
        ∀ Y : ℕ, 3 ≤ Y → ∀ y ∈ Set.Ico (Y : ℝ) (Y + 1), y ∉ W Y →
          |piHalf (Real.exp y) q a - piHalf (Real.exp y) q b + hayaniM q a b * Real.log y - c|
            ≤ K * Real.log y / y) := by
  choose c K B W hK hBm hBv hW hmain using perChar hP ha hb hG
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hS1 : 0 ≤ 1 / (q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖χ a⁻¹ - χ b⁻¹‖ * K χ :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun χ _ => mul_nonneg (norm_nonneg _) (hK χ))
  have hS2 : 0 ≤ ∑ χ : DirichletCharacter ℂ q, K χ := Finset.sum_nonneg fun χ _ => hK χ
  refine ⟨(1 / (q.totient : ℂ) * ∑ χ : DirichletCharacter ℂ q, (χ a⁻¹ - χ b⁻¹) * c χ).re,
    1 / (q.totient : ℝ) * (∑ χ : DirichletCharacter ℂ q, ‖χ a⁻¹ - χ b⁻¹‖ * K χ)
      + (∑ χ : DirichletCharacter ℂ q, K χ) + 2, by linarith,
    ⟨⋃ χ, B χ, MeasurableSet.iUnion hBm, ?_, ?_⟩, ⟨fun Y => ⋃ χ, W χ Y, ?_, ?_⟩⟩
  · exact lt_of_le_of_lt (measure_iUnion_fintype_le _ _)
      (ENNReal.sum_lt_top.2 fun χ _ => hBv χ)
  · intro y hy hyB
    have hy0 : 0 < y := by linarith
    have hE : 0 ≤ (Real.log y) ^ 2 / y := div_nonneg (sq_nonneg _) hy0.le
    have hk := key hOrtho hMc ha hb c K (Real.exp y) (Real.log y) ((Real.log y) ^ 2 / y)
      (fun χ hχ => (hmain χ hχ).1 y hy (fun h => hyB (Set.mem_iUnion.2 ⟨χ, h⟩)))
    refine hk.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hE
  · intro Y
    refine ⟨MeasurableSet.iUnion fun χ => (hW χ Y).1,
      Set.iUnion_subset fun χ => (hW χ Y).2.1, fun hY => ?_⟩
    have e : ∑ χ : DirichletCharacter ℂ q, ENNReal.ofReal (K χ / (Real.log Y) ^ 2)
        = ENNReal.ofReal ((∑ χ : DirichletCharacter ℂ q, K χ) / (Real.log Y) ^ 2) := by
      rw [Finset.sum_div]
      exact (ENNReal.ofReal_sum_of_nonneg fun χ _ => div_nonneg (hK χ) (sq_nonneg _)).symm
    calc volume (⋃ χ, W χ Y) ≤ ∑ χ : DirichletCharacter ℂ q, volume (W χ Y) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ENNReal.ofReal (K χ / (Real.log Y) ^ 2) :=
          Finset.sum_le_sum fun χ _ => (hW χ Y).2.2 hY
      _ = ENNReal.ofReal ((∑ χ : DirichletCharacter ℂ q, K χ) / (Real.log Y) ^ 2) := e
      _ ≤ _ := ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  · intro Y hY y hyI hyW
    have hY3 : (3 : ℝ) ≤ Y := by exact_mod_cast hY
    have hy3 : 3 ≤ y := hY3.trans hyI.1
    have hy0 : 0 < y := by linarith
    have hE : 0 ≤ Real.log y / y := div_nonneg (Real.log_nonneg (by linarith)) hy0.le
    have hk := key hOrtho hMc ha hb c K (Real.exp y) (Real.log y) (Real.log y / y)
      (fun χ hχ => (hmain χ hχ).2 Y hY y hyI (fun h => hyW (Set.mem_iUnion.2 ⟨χ, h⟩)))
    refine hk.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hE

lemma raceSet_eq (q : ℕ) (a b : ZMod q) :
    raceSet q a b = {x : ℝ | 2 ≤ x ∧ (fun n : ℕ => piHalf n q b < piHalf n q a) ⌊x⌋₊} := by
  ext x
  simp only [raceSet, Set.mem_setOf_eq, piHalf_floor]

end ChebyshevBias.RaceQ.MainQ

/-! ## 3. main statements -/

namespace ChebyshevBias.RaceQ
open ChebyshevBias.Race4 ChebyshevBias.RaceQ.MainQ

/-- (A_Q') master statement with the logarithmic-density clause, same constant. -/
theorem stmtAQ' (hP : StmtPChi) (hOrtho : StmtOrthoPi) (hMc : StmtMcoef) : StmtAQ' := by
  intro q _ a b ha hb hG
  obtain ⟨c, K, hK, ⟨B, hBm, hBv, hB⟩, ⟨W, hW, hmain⟩⟩ := combined hP hOrtho hMc ha hb hG
  have h1 : FiniteLogMeasure (errS (fun x : ℝ => piHalf x q a - piHalf x q b) (hayaniM q a b) c K) :=
    finite_errS (measurable_D q a b) hBm hBv hB
  have h2 : HasLogDensity (logS (fun x : ℝ => piHalf x q a - piHalf x q b) (hayaniM q a b) c K) 1 :=
    log_of_window (by linarith) W hW hmain
  exact ⟨c, K, hK, h1, h2⟩

/-- (A_Q) master statement. -/
theorem stmtAQ (hP : StmtPChi) (hOrtho : StmtOrthoPi) (hMc : StmtMcoef) : StmtAQ := by
  intro q _ a b ha hb hG
  obtain ⟨c, K, -, h, -⟩ := stmtAQ' hP hOrtho hMc q a b ha hb hG
  exact ⟨c, K, h⟩

/-- Hayani Thm 3.1 for t = 1_a − 1_b (GRH only for the χ with χ(a) ≠ χ(b)): both clauses, one constant. -/
theorem stmtHayaniPair (hP : StmtPChi) (hOrtho : StmtOrthoPi) (hMc : StmtMcoef) :
    StmtHayaniPair := by
  intro q _ a b ha hb hG
  obtain ⟨c, K, hK, hfin, hlog⟩ := stmtAQ' hP hOrtho hMc q a b ha hb hG
  have hnat : ∀ ε : ℝ, 0 < ε →
      HasNatDensity (natS (fun x : ℝ => piHalf x q a - piHalf x q b) (hayaniM q a b) c ε) 1 :=
    fun ε hε => nat_of_errS (K := K) hfin hε
  exact ⟨c, hnat, K, hK, hlog⟩

/-- uniqueness of the constant C (no hypothesis). -/
theorem stmtHayaniUnique : StmtHayaniUnique := by
  intro q _ a b C C' ε ε' h h'
  exact natS_unique (D := fun x : ℝ => piHalf x q a - piHalf x q b) (M := hayaniM q a b)
    (ε := ε) (ε' := ε') (measurable_D q a b) h h'

/-- **Hayani Thm 1.1, natural-density clause.** -/
theorem stmtHayaniNat (hP : StmtPChi) (hOrtho : StmtOrthoPi) (hMc : StmtMcoef) :
    StmtHayaniNat := by
  intro q _ _ a b ha hb _ hG
  obtain ⟨C, hC, -⟩ := stmtHayaniPair hP hOrtho hMc q a b ha hb (grhpair_of_grhmod ha hb hG)
  exact ⟨C, hC⟩

/-- **Hayani Thm 1.1 in full**: one constant C, unique, both density clauses. -/
theorem stmtHayaniFull (hP : StmtPChi) (hOrtho : StmtOrthoPi) (hMc : StmtMcoef) :
    StmtHayaniFull := by
  intro q _ _ a b ha hb _ hG
  obtain ⟨C, hC, hL⟩ := stmtHayaniPair hP hOrtho hMc q a b ha hb (grhpair_of_grhmod ha hb hG)
  exact ⟨C, hC, fun C' hC' => stmtHayaniUnique q a b C' C 1 1 (hC' 1 one_pos) (hC 1 one_pos), hL⟩

/-- bias: M(q;a,b) < 0 ⇒ π_{1/2}(x;q,a) > π_{1/2}(x;q,b) on a set of natural density 1. -/
theorem stmtBiasQ (hP : StmtPChi) (hOrtho : StmtOrthoPi) (hMc : StmtMcoef) : StmtBiasQ := by
  intro q _ a b ha hb hG hM
  obtain ⟨c, K, hfin⟩ := stmtAQ hP hOrtho hMc q a b ha hb hG
  exact bias_of_errS (D := fun x : ℝ => piHalf x q a - piHalf x q b) (M := hayaniM q a b)
    (c := c) (K := K) hfin hM (fun x hx2 hpos => ⟨hx2, sub_pos.1 hpos⟩)

/-- integer version of the bias statement. -/
theorem stmtBiasQNat (hP : StmtPChi) (hOrtho : StmtOrthoPi) (hMc : StmtMcoef) :
    StmtBiasQNat := by
  intro q _ a b ha hb hG hM
  have h := stmtBiasQ hP hOrtho hMc q a b ha hb hG hM
  rw [raceSet_eq] at h
  exact stmtH4 (fun n : ℕ => piHalf n q b < piHalf n q a) h

/-- **Hayani's Remark after Thm 1.1.** -/
theorem stmtRemark (hP : StmtPChi) (hOrtho : StmtOrthoPi) (hMc : StmtMcoef) (hMz : StmtMzero) :
    StmtRemark := by
  intro q _ _ a b ha hb hG hm hr
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hM : hayaniM q a b < 0 := by
    rw [hMz q a b hm]
    have hr' : (rSq q a : ℝ) < rSq q b := by exact_mod_cast hr
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  exact stmtBiasQ hP hOrtho hMc q a b ha hb (grhpair_of_grhmod ha hb hG) hM

/-- the Remark with "m_χ = 0" spelled as L(1/2,χ) ≠ 0. -/
theorem stmtRemarkL (hP : StmtPChi) (hOrtho : StmtOrthoPi) (hMc : StmtMcoef) (hMz : StmtMzero)
    (hOZ : StmtOrdZero) : StmtRemarkL := by
  intro q _ hq a b ha hb hG hL hr
  exact stmtRemark hP hOrtho hMc hMz q hq a b ha hb hG
    (fun χ hχ => (hOZ q χ hχ).2 (hL χ hχ)) hr

/-- extra (twin of Race4.hayani_thm_1_1_q4): under GRH for the χ with χ(a) ≠ χ(b), one constant C
serves both clauses, and C is the only constant for which EITHER clause can hold
(for any ε, resp. any K'). -/
theorem hayaniQ_full (hP : StmtPChi) (hOrtho : StmtOrthoPi) (hMc : StmtMcoef)
    (q : ℕ) [NeZero q] (a b : ZMod q) (ha : IsUnit a) (hb : IsUnit b) (hG : GRHpair q a b) :
    ∃ C : ℝ,
      (∀ ε : ℝ, 0 < ε → HasNatDensity (hayaniSetQ q a b C ε) 1) ∧
      (∃ K : ℝ, 1 < K ∧ HasLogDensity (hayaniLogSetQ q a b C K) 1) ∧
      (∀ C' ε : ℝ, HasNatDensity (hayaniSetQ q a b C' ε) 1 → C' = C) ∧
      (∀ C' K' : ℝ, HasLogDensity (hayaniLogSetQ q a b C' K') 1 → C' = C) := by
  obtain ⟨c, K, hK, hfin, hlog⟩ := stmtAQ' hP hOrtho hMc q a b ha hb hG
  have hfin' : FiniteLogMeasure
      (errS (fun x : ℝ => piHalf x q a - piHalf x q b) (hayaniM q a b) c K) := hfin
  have hnat : ∀ ε : ℝ, 0 < ε → HasNatDensity (hayaniSetQ q a b c ε) 1 :=
    fun ε hε => nat_of_errS (K := K) hfin' hε
  refine ⟨c, hnat, ⟨K, hK, hlog⟩,
    fun C' ε h => stmtHayaniUnique q a b C' c ε 1 h (hnat 1 one_pos), fun C' K' h => ?_⟩
  have h' : HasLogDensity
      (logS (fun x : ℝ => piHalf x q a - piHalf x q b) (hayaniM q a b) C' K') 1 := h
  exact log_const_eq h' hfin'

end ChebyshevBias.RaceQ

#print axioms ChebyshevBias.RaceQ.stmtAQ'
#print axioms ChebyshevBias.RaceQ.stmtAQ
#print axioms ChebyshevBias.RaceQ.stmtHayaniPair
#print axioms ChebyshevBias.RaceQ.stmtHayaniUnique
#print axioms ChebyshevBias.RaceQ.stmtHayaniNat
#print axioms ChebyshevBias.RaceQ.stmtHayaniFull
#print axioms ChebyshevBias.RaceQ.stmtBiasQ
#print axioms ChebyshevBias.RaceQ.stmtBiasQNat
#print axioms ChebyshevBias.RaceQ.stmtRemark
#print axioms ChebyshevBias.RaceQ.stmtRemarkL
#print axioms ChebyshevBias.RaceQ.hayaniQ_full
