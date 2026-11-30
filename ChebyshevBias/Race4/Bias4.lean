/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Race4/Bias4.lean — outline §4.8–4.9 (I1–I6): assembly of theorem (3), the weighted prime race mod 4.

Proves, each from interface statements of Race4/Defs.lean only:
  stmtPi          : StmtPi          from StmtE2, StmtE3, StmtF1
  stmtPiPointwise : StmtPiPointwise from StmtE2, StmtE3, StmtF3
  stmtA           : StmtA           from StmtPi, StmtG2, StmtH1
  stmtB, stmtC    : StmtB, StmtC    from StmtA, StmtH2, StmtH3
  stmtCNat        : StmtCNat        from StmtC, StmtH4
  sheth_corollary : ShethCorollary  from StmtA            (Sheth's Corollary, printed o(1) form)
  hayaniSet_const_unique / stmtB_existsUnique : the constant C of StmtB is unique
and the final theorems *_of_GRH (hypothesis: PrimitiveDirichletLZerosOnLine, used only for chi4).
-/
import Mathlib
import ChebyshevBias.Race4.Defs
import ChebyshevBias.Upstream

set_option linter.all false

open MeasureTheory Filter Topology Real

noncomputable section
namespace ChebyshevBias.Race4.Bias4

/-! ### measurability -/

lemma measurable_piHalf (a : ZMod 4) : Measurable (fun x : ℝ => piHalf x 4 a) :=
  (measurable_from_nat (f := fun n : ℕ => ∑ p ∈ (Finset.Icc 1 n).filter
    (fun p : ℕ => p.Prime ∧ (p : ZMod 4) = a), (p : ℝ) ^ (-(1 / 2 : ℝ)))).comp Nat.measurable_floor

lemma measurable_ll : Measurable (fun x : ℝ => Real.log (Real.log x)) :=
  Real.measurable_log.comp Real.measurable_log

lemma measurable_dev (c : ℝ) : Measurable (fun x : ℝ =>
    |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|) :=
  continuous_abs.measurable.comp
    ((((measurable_piHalf 3).sub (measurable_piHalf 1)).sub (measurable_ll.const_mul (1 / 2))).sub_const c)

lemma measurableSet_errSet (c K : ℝ) : MeasurableSet (errSet c K) := by
  have h1 : Measurable (fun x : ℝ => K * (Real.log (Real.log x)) ^ 2 / Real.log x) :=
    ((measurable_ll.pow_const 2).const_mul K).div Real.measurable_log
  exact measurableSet_Ici.inter (measurableSet_lt h1 (measurable_dev c))

/-- the set of Sheth's Corollary (o(1) form). -/
def shethSet (c ε : ℝ) : Set ℝ :=
  {x : ℝ | 2 ≤ x ∧ ε < |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|}

lemma measurableSet_shethSet (c ε : ℝ) : MeasurableSet (shethSet c ε) :=
  measurableSet_Ici.inter (measurableSet_lt measurable_const (measurable_dev c))

/-- the set of Hayani Thm 1.1 at q = 4, (a,b) = (3,1) (the set of StmtB). -/
def hayaniSet (C ε : ℝ) : Set ℝ :=
  {x : ℝ | 2 ≤ x ∧
    |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|
      ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x}

lemma measurableSet_hayaniSet (C ε : ℝ) : MeasurableSet (hayaniSet C ε) := by
  have h1 : Measurable (fun x : ℝ =>
      |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|) :=
    continuous_abs.measurable.comp
      ((((measurable_piHalf 3).sub (measurable_piHalf 1)).add
        (measurable_ll.const_mul (-(1 / 2 : ℝ)))).sub_const C)
  have h2 : Measurable (fun x : ℝ => (Real.log (Real.log x)) ^ (3 + ε) / Real.log x) :=
    (measurable_ll.pow_const (3 + ε)).div Real.measurable_log
  exact measurableSet_Ici.inter (measurableSet_le h1 h2)

lemma piHalf_floor (x : ℝ) (q : ℕ) (a : ZMod q) : piHalf ((⌊x⌋₊ : ℕ) : ℝ) q a = piHalf x q a := by
  unfold piHalf
  rw [Nat.floor_natCast]

/-! ### logarithmic measure -/

lemma logMeasure_Icc_lt_top (a b : ℝ) (ha : 1 ≤ a) : logMeasure (Set.Icc a b) < ⊤ := by
  unfold logMeasure
  calc ∫⁻ t in Set.Icc a b, ENNReal.ofReal (1 / t)
      ≤ ∫⁻ t in Set.Icc a b, 1 := by
        refine setLIntegral_mono measurable_const (fun t ht => ?_)
        have ht1 : (1 : ℝ) ≤ t := ha.trans ht.1
        refine ENNReal.ofReal_le_one.2 ?_
        rw [div_le_one (by linarith)]
        exact ht1
    _ = volume (Set.Icc a b) := setLIntegral_one _
    _ < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

lemma logMeasure_lt_top_of_subset {S T U : Set ℝ} (h : S ⊆ T ∪ U) (hT : logMeasure T < ⊤)
    (hU : logMeasure U < ⊤) : logMeasure S < ⊤ :=
  calc logMeasure S ≤ logMeasure (T ∪ U) := lintegral_mono_set h
    _ ≤ logMeasure T + logMeasure U := lintegral_union_le _ _ _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hT, hU⟩

/-! ### limits -/

lemma tendsto_ll : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma tendsto_err (K : ℝ) :
    Tendsto (fun x : ℝ => K * (Real.log (Real.log x)) ^ 2 / Real.log x) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp Real.tendsto_log_atTop
  have h2 := h.const_mul K
  simp only [mul_zero] at h2
  refine h2.congr (fun x => ?_)
  simp only [Function.comp_apply, one_mul, add_zero]
  ring

lemma tendsto_rpow_err (r : ℝ) :
    Tendsto (fun x : ℝ => (Real.log (Real.log x)) ^ r / Real.log x) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => Real.log t ^ r / t ^ (1 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop r one_pos).tendsto_div_nhds_zero
  have h := h0.comp Real.tendsto_log_atTop
  refine h.congr (fun x => ?_)
  simp only [Function.comp_apply, Real.rpow_one]

/-! ### real-variable cores -/

lemma core_Pi {P : ℝ} {Sm C₂ S : ℂ} {y e3 e2 s : ℝ} (hy : 0 < y)
    (h3 : ‖Sm - (P : ℂ)‖ ≤ e3) (h2 : ‖Sm - C₂ + S / (y : ℂ)‖ ≤ e2) (hS : ‖S‖ ≤ s) :
    |P - C₂.re| ≤ e3 + e2 + s / y := by
  have e : ((P : ℂ) - C₂) = -(Sm - (P : ℂ)) + (Sm - C₂ + S / (y : ℂ)) - S / (y : ℂ) := by ring
  have h1 : |P - C₂.re| ≤ ‖(P : ℂ) - C₂‖ := by
    have := Complex.abs_re_le_norm ((P : ℂ) - C₂)
    simpa using this
  have hSy : ‖S / (y : ℂ)‖ ≤ s / y := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hy.le]
    exact div_le_div_of_nonneg_right hS hy.le
  have h4 : ‖-(Sm - (P : ℂ)) + (Sm - C₂ + S / (y : ℂ)) - S / (y : ℂ)‖ ≤ e3 + e2 + s / y := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ h2)) hSy)
    rw [norm_neg]; exact h3
  rw [e] at h1
  exact h1.trans h4

lemma e3_bound {y Yr : ℝ} (hy : 0 < y) (hYle : Yr ≤ y) (hylt : y ≤ Yr + 1) :
    (2 * (Real.exp (-(Yr + 1) / 2) / (Yr + 1)) * Real.exp y + 1) * Real.exp (-y / 2) ≤ 4 / y := by
  have hY1 : 0 < Yr + 1 := by linarith
  have ha : Real.exp (-(Yr + 1) / 2) * Real.exp y * Real.exp (-y / 2) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hep : 0 < Real.exp (-y / 2) := Real.exp_pos _
  have hb : Real.exp (-y / 2) ≤ 2 / y := by
    have h1 : y / 2 + 1 ≤ Real.exp (y / 2) := Real.add_one_le_exp _
    have hprod : Real.exp (-y / 2) * Real.exp (y / 2) = 1 := by
      rw [← Real.exp_add, show -y / 2 + y / 2 = 0 by ring, Real.exp_zero]
    have hm := mul_le_mul_of_nonneg_left h1 hep.le
    rw [le_div_iff₀ hy]
    nlinarith
  have hc : 2 * (Real.exp (-(Yr + 1) / 2) / (Yr + 1)) * Real.exp y * Real.exp (-y / 2) ≤ 2 / y := by
    have e : 2 * (Real.exp (-(Yr + 1) / 2) / (Yr + 1)) * Real.exp y * Real.exp (-y / 2)
        = 2 * (Real.exp (-(Yr + 1) / 2) * Real.exp y * Real.exp (-y / 2)) / (Yr + 1) := by
      field_simp
    rw [e]
    calc 2 * (Real.exp (-(Yr + 1) / 2) * Real.exp y * Real.exp (-y / 2)) / (Yr + 1)
        ≤ 2 / (Yr + 1) := div_le_div_of_nonneg_right (by linarith) hY1.le
      _ ≤ 2 / y := div_le_div_of_nonneg_left (by norm_num) hy hylt
  calc (2 * (Real.exp (-(Yr + 1) / 2) / (Yr + 1)) * Real.exp y + 1) * Real.exp (-y / 2)
      = 2 * (Real.exp (-(Yr + 1) / 2) / (Yr + 1)) * Real.exp y * Real.exp (-y / 2)
          + Real.exp (-y / 2) := by ring
    _ ≤ 2 / y + 2 / y := add_le_add hc hb
    _ = 4 / y := by ring

lemma log_cube_bound (Y : ℝ) (hY : 1 ≤ Y) :
    (Real.log Y) ^ 3 / Y ^ 2 ≤ 216 * Y ^ (-(3 / 2 : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have h1 : Real.log Y ≤ 6 * Y ^ (1 / 6 : ℝ) := by
    have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 6 by norm_num)
    linarith
  have h0 : 0 ≤ Real.log Y := Real.log_nonneg hY
  have h2 : (Real.log Y) ^ 3 ≤ (6 * Y ^ (1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have h3 : (6 * Y ^ (1 / 6 : ℝ)) ^ 3 = 216 * Y ^ (1 / 2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (Y ^ (1 / 6 : ℝ)) 3, ← Real.rpow_mul hY0.le]
    norm_num
  have h4 : Y ^ (-(3 / 2 : ℝ)) = Y ^ (1 / 2 : ℝ) / Y ^ 2 := by
    rw [← Real.rpow_natCast Y 2, ← Real.rpow_sub hY0]
    norm_num
  rw [h4, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h2.trans h3.le) (by positivity)

/-- the smoothing parameter on the window [Y, Y+1]. -/
def δf (Y : ℕ) : ℝ := Real.exp (-((Y : ℝ) + 1) / 2) / ((Y : ℝ) + 1)

lemma δf_pos (Y : ℕ) : 0 < δf Y := div_pos (Real.exp_pos _) (by positivity)

lemma δf_le_one (Y : ℕ) : δf Y ≤ 1 := by
  have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  unfold δf
  rw [div_le_one (by positivity)]
  have : Real.exp (-((Y : ℝ) + 1) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

lemma core_A {P a1 a3 L y c₂ c₄ KP CG : ℝ} (hy : 0 < y) (hL : 1 ≤ L)
    (h1 : |P - c₂| ≤ KP * L ^ 2 / y) (h2 : |P - (a1 - a3) - (1 / 2) * L - c₄| ≤ CG / y) :
    |a3 - a1 - (1 / 2) * L - (c₄ - c₂)| ≤ (|KP| + |CG|) * L ^ 2 / y := by
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have h3 : KP * L ^ 2 / y ≤ |KP| * L ^ 2 / y :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hy.le
  have h4 : CG / y ≤ |CG| * L ^ 2 / y := by
    apply div_le_div_of_nonneg_right _ hy.le
    nlinarith [le_abs_self CG, abs_nonneg CG]
  have e : (|KP| + |CG|) * L ^ 2 / y = |CG| * L ^ 2 / y + |KP| * L ^ 2 / y := by ring
  have b1 := abs_le.1 (h1.trans h3)
  have b2 := abs_le.1 (h2.trans h4)
  rw [e, abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

lemma pointwise_core {y CE CF P : ℝ} {Sm C₂ S : ℂ} (hy : 1 ≤ y)
    (h3 : ‖Sm - (P : ℂ)‖ ≤ (2 * (Real.exp (-y / 2) / 2) * Real.exp y + 1) * Real.exp (-y / 2))
    (h2 : ‖Sm - C₂ + S / (y : ℂ)‖ ≤ CE / y ^ 2)
    (hS : ‖S‖ ≤ CF * (Real.log (1 / (Real.exp (-y / 2) / 2))) ^ 2) :
    |P - C₂.re| ≤ (2 + |CE| + 3 * |CF|) * y := by
  have hy0 : 0 < y := by linarith
  have h := core_Pi hy0 h3 h2 hS
  have e3 : (2 * (Real.exp (-y / 2) / 2) * Real.exp y + 1) * Real.exp (-y / 2) ≤ 2 := by
    have hem : Real.exp (-y / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hprod : Real.exp (-y / 2) * Real.exp y * Real.exp (-y / 2) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show -y / 2 + y + -y / 2 = 0 by ring, Real.exp_zero]
    nlinarith [hprod, hem]
  have e2 : CE / y ^ 2 ≤ |CE| := by
    calc CE / y ^ 2 ≤ |CE| / y ^ 2 := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |CE| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) one_pos (by nlinarith)
      _ = |CE| := div_one _
  have hlog : Real.log (1 / (Real.exp (-y / 2) / 2)) = Real.log 2 + y / 2 := by
    have e : 1 / (Real.exp (-y / 2) / 2) = 2 * Real.exp (y / 2) := by
      rw [show -y / 2 = -(y / 2) by ring, Real.exp_neg]
      field_simp
    rw [e, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have es : CF * (Real.log (1 / (Real.exp (-y / 2) / 2))) ^ 2 / y ≤ 3 * |CF| * y := by
    rw [hlog, div_le_iff₀ hy0]
    have ha : Real.log 2 + y / 2 ≤ (3 / 2) * y := by linarith
    have hb : 0 ≤ Real.log 2 + y / 2 := by linarith
    have hsq : (Real.log 2 + y / 2) ^ 2 ≤ (9 / 4) * y ^ 2 := by
      calc (Real.log 2 + y / 2) ^ 2 ≤ ((3 / 2) * y) ^ 2 := pow_le_pow_left₀ hb ha 2
        _ = (9 / 4) * y ^ 2 := by ring
    calc CF * (Real.log 2 + y / 2) ^ 2 ≤ |CF| * (Real.log 2 + y / 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |CF| * ((9 / 4) * y ^ 2) := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      _ ≤ 3 * |CF| * y * y := by nlinarith [mul_nonneg (abs_nonneg CF) (sq_nonneg y)]
  have hc1 := mul_nonneg (abs_nonneg CE) (sub_nonneg.2 hy)
  nlinarith [abs_nonneg CE, abs_nonneg CF]

lemma grhchi4_of_GRH (hGRH : PrimitiveDirichletLZerosOnLine) (hprim : chi4.IsPrimitive) : GRHchi4 :=
  fun s h0 h1 hz => hGRH 4 chi4 hprim s h0 h1 hz

end ChebyshevBias.Race4.Bias4

namespace ChebyshevBias.Race4
open ChebyshevBias.Race4.Bias4

/-- (I1) StmtPi from the explicit formula (E2), unsmoothing (E3) and the Gallagher step (F1). -/
theorem stmtPi (hprim : chi4.IsPrimitive) (hE2 : StmtE2 hprim) (hE3 : StmtE3)
    (hF1 : StmtF1 hprim) : StmtPi := by
  intro hGRH
  obtain ⟨C₂, CE, hE⟩ := hE2 hGRH
  obtain ⟨CF, hF⟩ := hF1 hGRH
  have hF' : ∀ Y : ℕ, ∃ B : Set ℝ, MeasurableSet B ∧
      volume B ≤ ENNReal.ofReal (|CF| * 216 * (Y : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      (2 ≤ Y → ∀ y ∈ Set.Icc (Y : ℝ) (Y + 1), y ∉ B →
        ‖Szero hprim y (δf Y)‖ ≤ CF * (Real.log Y) ^ 2) := by
    intro Y
    by_cases hY : 2 ≤ Y
    · obtain ⟨B, hBm, -, hBv, hB⟩ := hF Y hY (δf Y) (δf_pos Y) (δf_le_one Y)
      refine ⟨B, hBm, hBv.trans (ENNReal.ofReal_le_ofReal ?_), fun _ => hB⟩
      have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
      have hb := log_cube_bound (Y : ℝ) hY1
      have hnn : 0 ≤ (Real.log Y) ^ 3 / (Y : ℝ) ^ 2 :=
        div_nonneg (pow_nonneg (Real.log_nonneg hY1) 3) (by positivity)
      calc CF * (Real.log Y) ^ 3 / (Y : ℝ) ^ 2 = CF * ((Real.log Y) ^ 3 / (Y : ℝ) ^ 2) := by ring
        _ ≤ |CF| * ((Real.log Y) ^ 3 / (Y : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hnn
        _ ≤ |CF| * (216 * (Y : ℝ) ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = |CF| * 216 * (Y : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
    · exact ⟨∅, MeasurableSet.empty, by simp, fun h => absurd h hY⟩
  choose Bf hBm hBv hB using hF'
  have hsum : Summable (fun Y : ℕ => |CF| * 216 * (Y : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (Real.summable_nat_rpow.2 (by norm_num : (-(3 / 2 : ℝ)) < -1)).mul_left _
  refine ⟨C₂.re, 4 + |CE| + |CF|, ⋃ Y, Bf Y, MeasurableSet.iUnion hBm, ?_, ?_⟩
  · calc volume (⋃ Y, Bf Y) ≤ ∑' Y, volume (Bf Y) := measure_iUnion_le _
      _ ≤ ∑' Y : ℕ, ENNReal.ofReal (|CF| * 216 * (Y : ℝ) ^ (-(3 / 2 : ℝ))) :=
          ENNReal.tsum_le_tsum hBv
      _ = ENNReal.ofReal (∑' Y : ℕ, |CF| * 216 * (Y : ℝ) ^ (-(3 / 2 : ℝ))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun Y => by positivity) hsum).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  · intro y hy hyB
    have hy0 : 0 < y := by linarith
    have key : ∀ Y : ℕ, (Y : ℝ) ≤ y → y < (Y : ℝ) + 1 → 3 ≤ Y →
        |PiChi (Real.exp y) - C₂.re| ≤ (4 + |CE| + |CF|) * (Real.log y) ^ 2 / y := by
      intro Y hYle hYlt hY3
      have hY2 : 2 ≤ Y := by omega
      have hyBY : y ∉ Bf Y := fun h => hyB (Set.mem_iUnion.2 ⟨Y, h⟩)
      have hS := hB Y hY2 y ⟨hYle, hYlt.le⟩ hyBY
      have h2 := hE y (δf Y) (by linarith) (δf_pos Y) (δf_le_one Y)
      have h3 := hE3 y (δf Y) (by linarith) (δf_pos Y) (δf_le_one Y)
      have h := core_Pi hy0 h3 h2 hS
      have b3 : (2 * δf Y * Real.exp y + 1) * Real.exp (-y / 2) ≤ 4 / y :=
        e3_bound hy0 hYle hYlt.le
      have hL1 : 1 ≤ Real.log y := by
        rw [Real.le_log_iff_exp_le hy0]
        have := Real.exp_one_lt_three
        linarith
      have hYr1 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
      have hlogY : Real.log Y ≤ Real.log y := Real.log_le_log (by linarith) hYle
      have hlogY0 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hYr1
      have bs : CF * (Real.log Y) ^ 2 ≤ |CF| * (Real.log y) ^ 2 :=
        calc CF * (Real.log Y) ^ 2 ≤ |CF| * (Real.log Y) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
          _ ≤ |CF| * (Real.log y) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogY0 hlogY 2) (abs_nonneg _)
      have b2 : CE / y ^ 2 ≤ |CE| / y :=
        calc CE / y ^ 2 ≤ |CE| / y ^ 2 :=
              div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |CE| / y := div_le_div_of_nonneg_left (abs_nonneg _) hy0 (by nlinarith)
      have hL2 : 1 ≤ (Real.log y) ^ 2 := by nlinarith
      have hc := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 + |CE|) (sub_nonneg.2 hL2)
      calc |PiChi (Real.exp y) - C₂.re|
          ≤ (2 * δf Y * Real.exp y + 1) * Real.exp (-y / 2) + CE / y ^ 2
              + CF * (Real.log Y) ^ 2 / y := h
        _ ≤ 4 / y + |CE| / y + |CF| * (Real.log y) ^ 2 / y :=
            add_le_add (add_le_add b3 b2) (div_le_div_of_nonneg_right bs hy0.le)
        _ = (4 + |CE| + |CF| * (Real.log y) ^ 2) / y := by ring
        _ ≤ (4 + |CE| + |CF|) * (Real.log y) ^ 2 / y := by
            apply div_le_div_of_nonneg_right _ hy0.le
            nlinarith
    exact key ⌊y⌋₊ (Nat.floor_le hy0.le) (Nat.lt_floor_add_one y)
      (Nat.le_floor (by exact_mod_cast hy))

/-- (I2) StmtPiPointwise from (E2), (E3) and the pointwise bound (F3). -/
theorem stmtPiPointwise (hprim : chi4.IsPrimitive) (hE2 : StmtE2 hprim) (hE3 : StmtE3)
    (hF3 : StmtF3 hprim) : StmtPiPointwise := by
  intro hGRH
  obtain ⟨C₂, CE, hE⟩ := hE2 hGRH
  obtain ⟨CF, hF⟩ := hF3 hGRH
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₂.re, 2 + |CE| + 3 * |CF| + |PiChi 2 - C₂.re| / Real.log 2, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hK0 : 0 ≤ 2 + |CE| + 3 * |CF| := by positivity
  have hq0 : 0 ≤ |PiChi 2 - C₂.re| / Real.log 2 := by positivity
  by_cases hxe : x < Real.exp 1
  · have hfl : ⌊x⌋₊ = 2 := by
      rw [Nat.floor_eq_iff hx0.le]
      refine ⟨by exact_mod_cast hx, ?_⟩
      have := Real.exp_one_lt_three
      push_cast
      linarith
    have hP : PiChi x = PiChi 2 := by
      unfold PiChi
      rw [hfl, (by simp : ⌊(2 : ℝ)⌋₊ = 2)]
    rw [hP]
    calc |PiChi 2 - C₂.re| = |PiChi 2 - C₂.re| / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ |PiChi 2 - C₂.re| / Real.log 2 * Real.log x := mul_le_mul_of_nonneg_left hlogx hq0
      _ ≤ (2 + |CE| + 3 * |CF| + |PiChi 2 - C₂.re| / Real.log 2) * Real.log x :=
          mul_le_mul_of_nonneg_right (by linarith) (hlog2.le.trans hlogx)
  · rw [not_lt] at hxe
    have hy1 : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
    have hep : 0 < Real.exp (-Real.log x / 2) := Real.exp_pos _
    have hem : Real.exp (-Real.log x / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hδ0 : 0 < Real.exp (-Real.log x / 2) / 2 := by positivity
    have h2 := hE (Real.log x) (Real.exp (-Real.log x / 2) / 2) hy1 hδ0 (by linarith)
    have h3 := hE3 (Real.log x) (Real.exp (-Real.log x / 2) / 2) hy1 hδ0 (by linarith)
    have hS := hF (Real.log x) (Real.exp (-Real.log x / 2) / 2) hδ0 (by linarith)
    have h := pointwise_core hy1 h3 h2 hS
    rw [Real.exp_log hx0] at h
    refine h.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

/-- (I3) the master statement (A) from StmtPi, the prime-power lemma (G2) and (H1). -/
theorem stmtA (hPi : StmtPi) (hG2 : StmtG2) (hH1 : StmtH1) : StmtA := by
  intro hGRH
  obtain ⟨c₂, KP, B, hBm, hBv, hB⟩ := hPi hGRH
  obtain ⟨c₄, CG, hG⟩ := hG2
  refine ⟨c₄ - c₂, |KP| + |CG|, measurableSet_errSet _ _, fun x hx => hx.1, ?_⟩
  have hsub : errSet (c₄ - c₂) (|KP| + |CG|) ⊆ Set.Icc 2 (Real.exp 3) ∪ Real.exp '' B := by
    intro x hx
    obtain ⟨hx2, hlt⟩ := hx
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
      have hx3' : 3 ≤ x := by
        have := Real.add_one_le_exp (3 : ℝ)
        linarith
      have h2 := hG x hx3'
      have hy : 0 < Real.log x := by linarith
      have hll1 : 1 ≤ Real.log (Real.log x) := by
        rw [Real.le_log_iff_exp_le hy]
        have := Real.exp_one_lt_three
        linarith
      exact absurd hlt (not_lt.2 (core_A hy hll1 h1 h2))
  exact logMeasure_lt_top_of_subset hsub (logMeasure_Icc_lt_top _ _ (by norm_num))
    (by rw [hH1 B hBm]; exact hBv)

/-- Sheth's Corollary (arXiv:2405.01512) in its printed o(1) form. -/
def ShethCorollary : Prop := GRHchi4 → ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
  FiniteLogMeasure {x : ℝ | 2 ≤ x ∧
    ε < |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|}

theorem sheth_corollary (hA : StmtA) : ShethCorollary := by
  intro hGRH
  obtain ⟨c, K, hm, hS2, hfin⟩ := hA hGRH
  refine ⟨c, fun ε hε => ?_⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x₂ : ℝ, ∀ x ≥ x₂, K * (Real.log (Real.log x)) ^ 2 / Real.log x < ε :=
    eventually_atTop.1 ((tendsto_err K).eventually (gt_mem_nhds hε))
  refine ⟨measurableSet_shethSet c ε, fun x hx => hx.1, ?_⟩
  have hsub : {x : ℝ | 2 ≤ x ∧
      ε < |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|}
      ⊆ errSet c K ∪ Set.Icc 2 x₂ := by
    intro x hx
    obtain ⟨hx2, hlt⟩ := hx
    by_cases h : x ≤ x₂
    · exact Or.inr ⟨hx2, h⟩
    · exact Or.inl ⟨hx2, (hx₂ x (le_of_not_ge h)).trans hlt⟩
  exact logMeasure_lt_top_of_subset hsub hfin (logMeasure_Icc_lt_top _ _ (by norm_num))

/-- (I4) Hayani Cor 1.2 (C) from (A) and the density lemmas (H2), (H3). -/
theorem stmtC (hA : StmtA) (hH2 : StmtH2) (hH3 : StmtH3) : StmtC := by
  intro hGRH
  obtain ⟨c, K, hfin⟩ := hA hGRH
  have h1 : Tendsto (fun x : ℝ => (1 / 2) * Real.log (Real.log x)
      + (c - K * (Real.log (Real.log x)) ^ 2 / Real.log x)) atTop atTop :=
    (tendsto_ll.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add
      (tendsto_const_nhds.sub (tendsto_err K))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, ∀ x ≥ x₀, 0 < (1 / 2) * Real.log (Real.log x)
      + (c - K * (Real.log (Real.log x)) ^ 2 / Real.log x) :=
    eventually_atTop.1 (h1.eventually_gt_atTop 0)
  refine hH3 (errSet c K) biasSet (max x₀ 2) (hH2 _ hfin) ?_
  rintro x ⟨hx, hnot⟩
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hpos := hx₀ x hx0
  have hle : |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|
      ≤ K * (Real.log (Real.log x)) ^ 2 / Real.log x := by
    by_contra h
    exact hnot ⟨hx2, not_le.1 h⟩
  have hb := (abs_le.1 hle).1
  exact ⟨hx2, by linarith⟩

/-- (I5) Hayani Thm 1.1 at q = 4 (B) from (A) and the density lemmas (H2), (H3). -/
theorem stmtB (hA : StmtA) (hH2 : StmtH2) (hH3 : StmtH3) : StmtB := by
  intro hGRH
  obtain ⟨c, K, hfin⟩ := hA hGRH
  refine ⟨c, fun ε hε => ?_⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℝ, ∀ x ≥ x₁, max K 1 ≤ Real.log (Real.log x) :=
    eventually_atTop.1 (tendsto_ll.eventually_ge_atTop (max K 1))
  refine hH3 (errSet c K) _ (max x₁ (Real.exp 1)) (hH2 _ hfin) ?_
  rintro x ⟨hx, hnot⟩
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hx2 : 2 ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hL := hx₁ x ((le_max_left _ _).trans hx)
  have hK : K ≤ Real.log (Real.log x) := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ Real.log (Real.log x) := (le_max_right _ _).trans hL
  have hy : 0 < Real.log x := Real.log_pos (by linarith)
  have hle : |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|
      ≤ K * (Real.log (Real.log x)) ^ 2 / Real.log x := by
    by_contra h
    exact hnot ⟨hx2, not_le.1 h⟩
  have e : piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - c
      = piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c := by ring
  have hnum : K * (Real.log (Real.log x)) ^ 2 ≤ (Real.log (Real.log x)) ^ (3 + ε) :=
    calc K * (Real.log (Real.log x)) ^ 2
        ≤ Real.log (Real.log x) * (Real.log (Real.log x)) ^ 2 :=
          mul_le_mul_of_nonneg_right hK (sq_nonneg _)
      _ = (Real.log (Real.log x)) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ (Real.log (Real.log x)) ^ (3 + ε) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have goal : |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - c|
      ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x := by
    rw [e]
    exact hle.trans (div_le_div_of_nonneg_right hnum hy.le)
  exact ⟨hx2, goal⟩

/-- (I6) the integer version (C_ℕ) from (C) and (H4). -/
theorem stmtCNat (hC : StmtC) (hH4 : StmtH4) : StmtCNat := by
  intro hGRH
  have h := hC hGRH
  have e : biasSet = {x : ℝ | 2 ≤ x ∧ (fun n : ℕ => piHalf n 4 1 < piHalf n 4 3) ⌊x⌋₊} := by
    ext x
    simp only [biasSet, Set.mem_setOf_eq, piHalf_floor]
  rw [e] at h
  exact hH4 _ h

/-- The constant C of Hayani's Theorem 1.1 (StmtB) is unique: two constants for which the
sets have natural density 1 (for any exponents) coincide. -/
theorem hayaniSet_const_unique {C C' ε ε' : ℝ} (h : HasNatDensity (hayaniSet C ε) 1)
    (h' : HasNatDensity (hayaniSet C' ε') 1) : C = C' := by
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
  have hdisj : ∀ x, x ∈ hayaniSet C ε → x ∈ hayaniSet C' ε' → x ≤ max x₀ 2 := by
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
      (volume (hayaniSet C ε ∩ Set.Icc 2 X)).toReal
        + (volume (hayaniSet C' ε' ∩ Set.Icc 2 X)).toReal ≤ (X - 2) + (max x₀ 2 - 2) := by
    intro X hX
    have hle : volume (hayaniSet C ε ∩ Set.Icc 2 X) + volume (hayaniSet C' ε' ∩ Set.Icc 2 X)
        ≤ ENNReal.ofReal (X - 2) + ENNReal.ofReal (max x₀ 2 - 2) := by
      rw [← measure_union_add_inter _ ((measurableSet_hayaniSet C' ε').inter measurableSet_Icc),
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

/-- StmtB in the form "there is exactly one constant". -/
theorem stmtB_existsUnique (hB : StmtB) (hGRH4 : GRHchi4) : ∃! C : ℝ, ∀ ε : ℝ, 0 < ε →
    HasNatDensity {x : ℝ | 2 ≤ x ∧
      |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|
        ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1 := by
  obtain ⟨C, hC⟩ := hB hGRH4
  exact ⟨C, hC, fun C' hC' => hayaniSet_const_unique (hC' 1 one_pos) (hC 1 one_pos)⟩

/-! ## final theorems: GRH (upstream statement) + the remaining interface statements -/

/-- (I1) Π(e^y) is within K log²y / y of a constant off a set of finite Lebesgue measure. -/
theorem stmtPi_of_GRH (hGRH : PrimitiveDirichletLZerosOnLine) (hprim : chi4.IsPrimitive)
    (hE2 : StmtE2 hprim) (hE3 : StmtE3) (hF1 : StmtF1 hprim) :
    ∃ (c₂ K : ℝ) (B : Set ℝ), MeasurableSet B ∧ volume B < ⊤ ∧
      ∀ y : ℝ, 3 ≤ y → y ∉ B → |PiChi (Real.exp y) - c₂| ≤ K * (Real.log y) ^ 2 / y :=
  stmtPi hprim hE2 hE3 hF1 (grhchi4_of_GRH hGRH hprim)

/-- (I2) Π(x) = c₂ + O(log x). -/
theorem stmtPiPointwise_of_GRH (hGRH : PrimitiveDirichletLZerosOnLine) (hprim : chi4.IsPrimitive)
    (hE2 : StmtE2 hprim) (hE3 : StmtE3) (hF3 : StmtF3 hprim) :
    ∃ c₂ K : ℝ, ∀ x : ℝ, 2 ≤ x → |PiChi x - c₂| ≤ K * Real.log x :=
  stmtPiPointwise hprim hE2 hE3 hF3 (grhchi4_of_GRH hGRH hprim)

/-- (A) master statement: π_{1/2}(x;4,3) − π_{1/2}(x;4,1) = ½ log log x + c + O((log log x)²/log x)
off a set of finite logarithmic measure. -/
theorem stmtA_of_GRH (hGRH : PrimitiveDirichletLZerosOnLine) (hprim : chi4.IsPrimitive)
    (hE2 : StmtE2 hprim) (hE3 : StmtE3) (hF1 : StmtF1 hprim) (hG2 : StmtG2) (hH1 : StmtH1) :
    ∃ c K : ℝ, FiniteLogMeasure {x : ℝ | 2 ≤ x ∧
      K * (Real.log (Real.log x)) ^ 2 / Real.log x
        < |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|} :=
  stmtA (stmtPi hprim hE2 hE3 hF1) hG2 hH1 (grhchi4_of_GRH hGRH hprim)

/-- Sheth's Corollary, o(1) form. -/
theorem sheth_corollary_of_GRH (hGRH : PrimitiveDirichletLZerosOnLine) (hprim : chi4.IsPrimitive)
    (hE2 : StmtE2 hprim) (hE3 : StmtE3) (hF1 : StmtF1 hprim) (hG2 : StmtG2) (hH1 : StmtH1) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → FiniteLogMeasure {x : ℝ | 2 ≤ x ∧
      ε < |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|} :=
  sheth_corollary (stmtA (stmtPi hprim hE2 hE3 hF1) hG2 hH1) (grhchi4_of_GRH hGRH hprim)

/-- Hayani Thm 1.1 at q = 4, (a,b) = (3,1), natural-density clause, with uniqueness of the constant. -/
theorem stmtB_of_GRH (hGRH : PrimitiveDirichletLZerosOnLine) (hprim : chi4.IsPrimitive)
    (hE2 : StmtE2 hprim) (hE3 : StmtE3) (hF1 : StmtF1 hprim) (hG2 : StmtG2) (hH1 : StmtH1)
    (hH2 : StmtH2) (hH3 : StmtH3) :
    ∃! C : ℝ, ∀ ε : ℝ, 0 < ε →
      HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1 :=
  stmtB_existsUnique (stmtB (stmtA (stmtPi hprim hE2 hE3 hF1) hG2 hH1) hH2 hH3)
    (grhchi4_of_GRH hGRH hprim)

/-- Hayani Cor 1.2: the weighted race mod 4 is won by the class 3 on a set of natural density 1. -/
theorem stmtC_of_GRH (hGRH : PrimitiveDirichletLZerosOnLine) (hprim : chi4.IsPrimitive)
    (hE2 : StmtE2 hprim) (hE3 : StmtE3) (hF1 : StmtF1 hprim) (hG2 : StmtG2) (hH1 : StmtH1)
    (hH2 : StmtH2) (hH3 : StmtH3) :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x 4 1 < piHalf x 4 3} 1 :=
  stmtC (stmtA (stmtPi hprim hE2 hE3 hF1) hG2 hH1) hH2 hH3 (grhchi4_of_GRH hGRH hprim)

/-- Hayani Cor 1.2, integer version. -/
theorem stmtCNat_of_GRH (hGRH : PrimitiveDirichletLZerosOnLine) (hprim : chi4.IsPrimitive)
    (hE2 : StmtE2 hprim) (hE3 : StmtE3) (hF1 : StmtF1 hprim) (hG2 : StmtG2) (hH1 : StmtH1)
    (hH2 : StmtH2) (hH3 : StmtH3) (hH4 : StmtH4) :
    Tendsto (fun N : ℕ => (({n : ℕ | n ≤ N ∧ piHalf n 4 1 < piHalf n 4 3}.ncard : ℝ)) / N)
      atTop (𝓝 1) :=
  stmtCNat (stmtC (stmtA (stmtPi hprim hE2 hE3 hF1) hG2 hH1) hH2 hH3) hH4
    (grhchi4_of_GRH hGRH hprim)

end ChebyshevBias.Race4
