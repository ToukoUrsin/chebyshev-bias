/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RaceQ/PerChar.lean — outline §4.8 (Q8): per-character statements for Hayani's Thm 1.1, general q.

Proves, each from interface statements of RaceQ/Defs.lean only:
  stmtPiG  : StmtPiG   from StmtE2G, StmtE3G, StmtF1G, StmtF2Gc, StmtF3G, StmtZLlocal
  stmtPChi : StmtPChi  from StmtPiG, StmtG2G, StmtGRHprim, StmtOrdPrim, StmtSqPrim, StmtPChiPrim
Twins of Race4/Bias4.lean (stmtPi, stmtPiPointwise) and of the window argument of Race4/LogDensity.lean.
-/
import Mathlib
import ChebyshevBias.RaceQ.Defs
import ChebyshevBias.Race4.Bias4
import ChebyshevBias.Arith.Characters

set_option linter.all false

open MeasureTheory Filter Topology Real

noncomputable section
namespace ChebyshevBias.RaceQ.PerChar
open ChebyshevBias.Race4 ChebyshevBias.Race4.Bias4 Zeta23 Zeta23.ThmE

lemma δf_le_half {Y : ℕ} (hY : 1 ≤ Y) : δf Y ≤ 1 / 2 := by
  have hY' : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  unfold δf
  rw [div_le_iff₀ (by positivity)]
  have : Real.exp (-((Y : ℝ) + 1) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

lemma one_le_log {y : ℝ} (hy : 3 ≤ y) : 1 ≤ Real.log y := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_three
  linarith

/-- complex twin of Bias4.core_Pi, with the central-zero term M. -/
lemma coreG {P Sm C₂ S M : ℂ} {y e3 e2 s : ℝ} (hy : 0 < y)
    (h3 : ‖Sm - P‖ ≤ e3) (h2 : ‖Sm - C₂ + M + S / (y : ℂ)‖ ≤ e2) (hS : ‖S‖ ≤ s) :
    ‖P - C₂ + M‖ ≤ e3 + e2 + s / y := by
  have e : P - C₂ + M = -(Sm - P) + (Sm - C₂ + M + S / (y : ℂ)) - S / (y : ℂ) := by ring
  have hSy : ‖S / (y : ℂ)‖ ≤ s / y := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hy.le]
    exact div_le_div_of_nonneg_right hS hy.le
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ h2)) hSy)
  rw [norm_neg]; exact h3

lemma e2_bound {CE y δ : ℝ} (hy : 1 ≤ y) (hδ0 : 0 < δ) (hδ : δ ≤ 1) :
    CE / y ^ 2 + CE * δ / y ≤ 2 * |CE| / y := by
  have hy0 : 0 < y := by linarith
  have b1 : CE / y ^ 2 ≤ |CE| / y :=
    calc CE / y ^ 2 ≤ |CE| / y ^ 2 := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |CE| / y := div_le_div_of_nonneg_left (abs_nonneg _) hy0 (by nlinarith)
  have b2 : CE * δ / y ≤ |CE| / y := by
    apply div_le_div_of_nonneg_right _ hy0.le
    calc CE * δ ≤ |CE| * δ := mul_le_mul_of_nonneg_right (le_abs_self _) hδ0.le
      _ ≤ |CE| * 1 := mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
      _ = |CE| := mul_one _
  calc CE / y ^ 2 + CE * δ / y ≤ |CE| / y + |CE| / y := add_le_add b1 b2
    _ = 2 * |CE| / y := by ring

/-- the bound on a window [Y, Y+1] with δ = δf Y, given a bound s for the zero sum. -/
lemma window_bound {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) {C₂ : ℂ} {CE : ℝ}
    {Z : ZeroConfig}
    (hE : ∀ y δ : ℝ, 1 ≤ y → 0 < δ → δ ≤ 1 →
      ‖PiSmG ψ y δ - C₂ + (mOrd ψ : ℂ) * (Real.log y : ℂ) + SzeroG Z y δ / y‖
        ≤ CE / y ^ 2 + CE * δ / y)
    (hE3 : StmtE3G) {Y : ℕ} {y s : ℝ} (hy : 1 ≤ y) (hYle : (Y : ℝ) ≤ y)
    (hYlt : y ≤ (Y : ℝ) + 1) (hS : ‖SzeroG Z y (δf Y)‖ ≤ s) :
    ‖PiChiG ψ (Real.exp y) - C₂ + (mOrd ψ : ℂ) * (Real.log y : ℂ)‖
      ≤ (4 + 2 * |CE| + s) / y := by
  have hy0 : 0 < y := by linarith
  have h2 := hE y (δf Y) hy (δf_pos Y) (δf_le_one Y)
  have h3 := hE3 f ψ y (δf Y) hy (δf_pos Y) (δf_le_one Y)
  have h := coreG hy0 h3 h2 hS
  have b3 : (2 * δf Y * Real.exp y + 1) * Real.exp (-y / 2) ≤ 4 / y := e3_bound hy0 hYle hYlt
  have b2 : CE / y ^ 2 + CE * δf Y / y ≤ 2 * |CE| / y := e2_bound hy (δf_pos Y) (δf_le_one Y)
  calc ‖PiChiG ψ (Real.exp y) - C₂ + (mOrd ψ : ℂ) * (Real.log y : ℂ)‖
      ≤ (2 * δf Y * Real.exp y + 1) * Real.exp (-y / 2) + (CE / y ^ 2 + CE * δf Y / y) + s / y := h
    _ ≤ 4 / y + 2 * |CE| / y + s / y := add_le_add (add_le_add b3 b2) le_rfl
    _ = (4 + 2 * |CE| + s) / y := by ring

/-- complex twin of Bias4.pointwise_core. -/
lemma pointwise_coreG {y CE CF : ℝ} {P Sm C₂ S M : ℂ} (hy : 1 ≤ y)
    (h3 : ‖Sm - P‖ ≤ (2 * (Real.exp (-y / 2) / 2) * Real.exp y + 1) * Real.exp (-y / 2))
    (h2 : ‖Sm - C₂ + M + S / (y : ℂ)‖ ≤ CE / y ^ 2 + CE * (Real.exp (-y / 2) / 2) / y)
    (hS : ‖S‖ ≤ CF * (Real.log (1 / (Real.exp (-y / 2) / 2))) ^ 2) :
    ‖P - C₂ + M‖ ≤ (2 + 2 * |CE| + 3 * |CF|) * y := by
  have hy0 : 0 < y := by linarith
  have h := coreG hy0 h3 h2 hS
  have hem : Real.exp (-y / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hep : 0 < Real.exp (-y / 2) := Real.exp_pos _
  have e3 : (2 * (Real.exp (-y / 2) / 2) * Real.exp y + 1) * Real.exp (-y / 2) ≤ 2 := by
    have hprod : Real.exp (-y / 2) * Real.exp y * Real.exp (-y / 2) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show -y / 2 + y + -y / 2 = 0 by ring, Real.exp_zero]
    nlinarith [hprod, hem]
  have e2 : CE / y ^ 2 + CE * (Real.exp (-y / 2) / 2) / y ≤ 2 * |CE| :=
    (e2_bound hy (by positivity) (by linarith)).trans (div_le_self (by positivity) hy)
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
  have hc1 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 + 2 * |CE|) (sub_nonneg.2 hy)
  nlinarith [abs_nonneg CE, abs_nonneg CF]

/-- algebra of the passage Π(·,ψ) → P(·,χ). -/
lemma core_P {pχ pψ Pg c₂ cG c0 m s L : ℂ} (hpp : pχ = pψ - c0) {e g : ℝ}
    (hE : ‖Pg - c₂ + m * L‖ ≤ e) (hG : ‖Pg - pψ - s / 2 * L - cG‖ ≤ g) :
    ‖pχ - (c₂ - cG - c0) + (m + s / 2) * L‖ ≤ e + g := by
  have h : pχ - (c₂ - cG - c0) + (m + s / 2) * L
      = (Pg - c₂ + m * L) - (Pg - pψ - s / 2 * L - cG) := by rw [hpp]; ring
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add hE hG)

end ChebyshevBias.RaceQ.PerChar

namespace ChebyshevBias.RaceQ
open ChebyshevBias.Race4 ChebyshevBias.Race4.Bias4 ChebyshevBias.RaceQ.PerChar Zeta23 Zeta23.ThmE

/-- (Q8a) StmtPiG from the explicit formula (E2G), unsmoothing (E3G) and the Gallagher wrappers
(F1G: clause (i); F2Gc: clause (ii); F3G: clause (iii)). -/
theorem stmtPiG (hE2 : StmtE2G) (hE3 : StmtE3G) (hF1 : StmtF1G) (hF2c : StmtF2Gc) (hF3 : StmtF3G)
    (hLoc : StmtZLlocal) : StmtPiG := by
  intro f _ ψ hf hprim hGRH
  obtain ⟨C₂, CE, hE⟩ := hE2 f ψ hf hprim hGRH
  have hloc : LogLocalCount (ZL ψ hf hprim) := hLoc f ψ hf hprim
  obtain ⟨CF, hF⟩ := hF1 _ hloc
  obtain ⟨C2, hF2⟩ := hF2c _ hloc
  obtain ⟨C3, hF3'⟩ := hF3 _ hloc
  have hCE := abs_nonneg CE
  have hCF := abs_nonneg CF
  have hC2 := abs_nonneg C2
  have hC3 := abs_nonneg C3
  refine ⟨C₂, 5 + 2 * |CE| + |CF| + |C2| + 3 * |C3|, ?_, ?_, ?_⟩
  · -- clause (i)
    have hF' : ∀ Y : ℕ, ∃ B : Set ℝ, MeasurableSet B ∧
        volume B ≤ ENNReal.ofReal (|CF| * 216 * (Y : ℝ) ^ (-(3 / 2 : ℝ))) ∧
        (2 ≤ Y → ∀ y ∈ Set.Icc (Y : ℝ) (Y + 1), y ∉ B →
          ‖SzeroG (ZL ψ hf hprim) y (δf Y)‖ ≤ CF * (Real.log Y) ^ 2) := by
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
    refine ⟨⋃ Y, Bf Y, MeasurableSet.iUnion hBm, ?_, ?_⟩
    · calc volume (⋃ Y, Bf Y) ≤ ∑' Y, volume (Bf Y) := measure_iUnion_le _
        _ ≤ ∑' Y : ℕ, ENNReal.ofReal (|CF| * 216 * (Y : ℝ) ^ (-(3 / 2 : ℝ))) :=
            ENNReal.tsum_le_tsum hBv
        _ = ENNReal.ofReal (∑' Y : ℕ, |CF| * 216 * (Y : ℝ) ^ (-(3 / 2 : ℝ))) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun Y => by positivity) hsum).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    · intro y hy hyB
      have hy0 : 0 < y := by linarith
      have hYle : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hy0.le
      have hYlt : y < ((⌊y⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one y
      have hY3 : 3 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
      have hyBY : y ∉ Bf ⌊y⌋₊ := fun h => hyB (Set.mem_iUnion.2 ⟨_, h⟩)
      have hS := hB ⌊y⌋₊ (by omega) y ⟨hYle, hYlt.le⟩ hyBY
      have hw := window_bound ψ hE hE3 (by linarith) hYle hYlt.le hS
      have hL1 : 1 ≤ Real.log y := one_le_log hy
      have hYr1 : (1 : ℝ) ≤ ((⌊y⌋₊ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊y⌋₊)
      have hlogY : Real.log ((⌊y⌋₊ : ℕ) : ℝ) ≤ Real.log y := Real.log_le_log (by linarith) hYle
      have hlogY0 : 0 ≤ Real.log ((⌊y⌋₊ : ℕ) : ℝ) := Real.log_nonneg hYr1
      have bs : CF * (Real.log ((⌊y⌋₊ : ℕ) : ℝ)) ^ 2 ≤ |CF| * (Real.log y) ^ 2 :=
        calc CF * (Real.log ((⌊y⌋₊ : ℕ) : ℝ)) ^ 2 ≤ |CF| * (Real.log ((⌊y⌋₊ : ℕ) : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
          _ ≤ |CF| * (Real.log y) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogY0 hlogY 2) (abs_nonneg _)
      have hL2 : 1 ≤ (Real.log y) ^ 2 := by nlinarith
      have hc := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 + 2 * |CE|) (sub_nonneg.2 hL2)
      have hd := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + |C2| + 3 * |C3|)
        (sq_nonneg (Real.log y))
      refine hw.trans ?_
      apply div_le_div_of_nonneg_right _ hy0.le
      nlinarith [hc, hd, bs]
  · -- clause (ii)
    intro Y hY3
    obtain ⟨B, hBm, hBsub, hBv, hB⟩ :=
      hF2 Y (by omega) (δf Y) (δf_pos Y) (δf_le_half (by omega))
    have hYr : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
    have hlY : 0 < Real.log (Y : ℝ) := Real.log_pos (by linarith)
    refine ⟨B, hBm, hBsub, hBv.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
    · apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [le_abs_self C2]
    · intro y hyI hyB
      have hy3 : 3 ≤ y := hYr.trans hyI.1
      have hy0 : 0 < y := by linarith
      have hS := hB y hyI hyB
      have hw := window_bound ψ hE hE3 (by linarith) hyI.1 hyI.2.le hS
      have hL1 : 1 ≤ Real.log y := one_le_log hy3
      have hlogY : Real.log (Y : ℝ) ≤ Real.log y := Real.log_le_log (by linarith) hyI.1
      have hc := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 + 2 * |CE|) (sub_nonneg.2 hL1)
      have hd := mul_nonneg (by positivity : (0 : ℝ) ≤ |CF| + |C2| + 3 * |C3|)
        (by linarith : (0 : ℝ) ≤ Real.log y)
      refine hw.trans ?_
      apply div_le_div_of_nonneg_right _ hy0.le
      nlinarith [hc, hd, hlogY]
  · -- clause (iii)
    intro x hx
    have hx0 : 0 < x := by linarith
    have hy1 : 1 ≤ Real.log x := one_le_log hx
    have hep : 0 < Real.exp (-Real.log x / 2) := Real.exp_pos _
    have hem : Real.exp (-Real.log x / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hδ0 : 0 < Real.exp (-Real.log x / 2) / 2 := by positivity
    have h2 := hE (Real.log x) (Real.exp (-Real.log x / 2) / 2) hy1 hδ0 (by linarith)
    have h3 := hE3 f ψ (Real.log x) (Real.exp (-Real.log x / 2) / 2) hy1 hδ0 (by linarith)
    have hS := hF3' (Real.log x) (Real.exp (-Real.log x / 2) / 2) hδ0 (by linarith)
    have h := pointwise_coreG hy1 h3 h2 hS
    rw [Real.exp_log hx0] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

/-- (Q8b) StmtPChi: any non-principal χ mod q (primitive or not) with GRH, from StmtPiG for the
primitive character inducing χ, the prime-power step (G2G) and the character facts (Q1). -/
theorem stmtPChi (hPi : StmtPiG) (hG2 : StmtG2G) (hprimGRH : StmtGRHprim) (hOrd : StmtOrdPrim)
    (hSq : StmtSqPrim) (hPP : StmtPChiPrim) : StmtPChi := by
  intro q _ χ hχ hGRH
  haveI : NeZero χ.conductor := Characters.neZero_conductor χ
  have hf : 1 < χ.conductor := Characters.one_lt_conductor χ hχ
  have hprim : χ.primitiveCharacter.IsPrimitive := Characters.primitiveCharacter_isPrimitive χ
  have hGψ : GRHchar χ.primitiveCharacter := (hprimGRH q χ).1 hGRH
  obtain ⟨c₂, KP, ⟨B, hBm, hBv, hB⟩, hW, -⟩ := hPi χ.conductor χ.primitiveCharacter hf hprim hGψ
  obtain ⟨cG, CG, hG⟩ := hG2 χ.conductor χ.primitiveCharacter
  obtain ⟨c0, hc0⟩ := hPP q χ
  have hm : mOrd χ = mOrd χ.primitiveCharacter := hOrd q χ
  have hs : sqInd χ = sqInd χ.primitiveCharacter := by
    unfold sqInd
    by_cases h : χ ^ 2 = 1
    · rw [if_pos h, if_pos ((hSq q χ).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hSq q χ).2 h'))]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hKP := abs_nonneg KP
  have hCG := abs_nonneg CG
  have hlq := sq_nonneg (Real.log (q : ℝ))
  have key : ∀ y e : ℝ, 3 ≤ y → (q : ℝ) ≤ Real.exp y →
      ‖PiChiG χ.primitiveCharacter (Real.exp y) - c₂
          + (mOrd χ.primitiveCharacter : ℂ) * (Real.log y : ℂ)‖ ≤ e →
      ‖pChi χ (Real.exp y) - (c₂ - cG - c0) + ((mOrd χ : ℂ) + sqInd χ / 2) * (Real.log y : ℂ)‖
        ≤ e + |CG| / y := by
    intro y e hy hqy hE
    have hy0 : 0 < y := by linarith
    have hG' := hG (Real.exp y) (by have := Real.add_one_le_exp y; linarith)
    rw [Real.log_exp] at hG'
    have hG'' := hG'.trans (div_le_div_of_nonneg_right (le_abs_self CG) hy0.le)
    rw [hm, hs]
    exact core_P (hc0 _ hqy) hE hG''
  refine ⟨c₂ - cG - c0, |KP| + |CG| + (Real.log q) ^ 2, ?_, ?_⟩
  · -- clause (i)
    refine ⟨B ∪ Set.Icc 3 (Real.log q), hBm.union measurableSet_Icc,
      measure_union_lt_top hBv (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top), ?_⟩
    intro y hy hyB
    have hy0 : 0 < y := by linarith
    have hyB1 : y ∉ B := fun h => hyB (Or.inl h)
    have hlqy : Real.log q < y := by
      by_contra h
      exact hyB (Or.inr ⟨hy, not_lt.1 h⟩)
    have hqy : (q : ℝ) ≤ Real.exp y :=
      calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log hq0).symm
        _ ≤ Real.exp y := Real.exp_le_exp.2 hlqy.le
    have h := key y _ hy hqy (hB y hy hyB1)
    have hL1 : 1 ≤ Real.log y := one_le_log hy
    have hL2 : 1 ≤ (Real.log y) ^ 2 := by nlinarith
    have ha := mul_le_mul_of_nonneg_right (le_abs_self KP) (sq_nonneg (Real.log y))
    have hb := mul_nonneg hCG (sub_nonneg.2 hL2)
    have hc := mul_nonneg hlq (sq_nonneg (Real.log y))
    refine h.trans ?_
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hy0.le
    nlinarith [ha, hb, hc]
  · -- clause (ii)
    intro Y hY3
    have hYr : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
    have hlY : 0 < Real.log (Y : ℝ) := Real.log_pos (by linarith)
    by_cases hqY : (q : ℝ) ≤ Real.exp Y
    · obtain ⟨BY, hBYm, hBYs, hBYv, hBY⟩ := hW Y hY3
      refine ⟨BY, hBYm, hBYs, hBYv.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
      · apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [le_abs_self KP]
      · intro y hyI hyB
        have hy3 : 3 ≤ y := hYr.trans hyI.1
        have hy0 : 0 < y := by linarith
        have hqy : (q : ℝ) ≤ Real.exp y := hqY.trans (Real.exp_le_exp.2 hyI.1)
        have h := key y _ hy3 hqy (hBY y hyI hyB)
        have hL1 : 1 ≤ Real.log y := one_le_log hy3
        have hL0 : 0 ≤ Real.log y := by linarith
        have ha := mul_le_mul_of_nonneg_right (le_abs_self KP) hL0
        have hb := mul_nonneg hCG (sub_nonneg.2 hL1)
        have hc := mul_nonneg hlq hL0
        refine h.trans ?_
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hy0.le
        nlinarith [ha, hb, hc]
    · rw [not_le] at hqY
      refine ⟨Set.Ico (Y : ℝ) (Y + 1), measurableSet_Ico, subset_rfl, ?_,
        fun y hy hyn => absurd hy hyn⟩
      rw [Real.volume_Ico]
      apply ENNReal.ofReal_le_ofReal
      have hYlq : (Y : ℝ) < Real.log q := by rwa [Real.lt_log_iff_exp_lt hq0]
      have hlogY : Real.log (Y : ℝ) ≤ Y :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hsq : (Real.log (Y : ℝ)) ^ 2 ≤ (Real.log q) ^ 2 :=
        pow_le_pow_left₀ hlY.le (by linarith) 2
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hsq]

end ChebyshevBias.RaceQ

#print axioms ChebyshevBias.RaceQ.stmtPiG
#print axioms ChebyshevBias.RaceQ.stmtPChi
