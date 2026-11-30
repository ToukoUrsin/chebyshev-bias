/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RaceQ/TestZero.lean — outline §4.5 (Q5): the test function at frequency 0.

  k̂_{y,δ}(0) = ∫ kTest y δ = log y + c_g + O(δ/y),   c_g = ∫_{1/4}^{1/2} gW + log 2.

Owns: StmtKhat0 (proved, no hypotheses). Helper namespace: ChebyshevBias.RaceQ.TestZero.
-/
import ChebyshevBias.RaceQ.Defs
import ChebyshevBias.Race4.TestFn

set_option linter.all false

open MeasureTheory Filter Topology Set

noncomputable section
namespace ChebyshevBias.RaceQ
open ChebyshevBias.Race4 Zeta23

namespace TestZero
open ChebyshevBias.Race4.TestFn

/-- the constant c_g = ∫_{1/4}^{1/2} g + log 2. -/
def cg : ℝ := (∫ u in (1 / 4 : ℝ)..(1 / 2), gW u) + Real.log 2

/-- k̂(0) is the integral of the (real) test function. -/
theorem paperFT_zero (y δ : ℝ) :
    paperFT (kTest y δ) 0 = ((∫ u : ℝ, kR y δ u : ℝ) : ℂ) := by
  have h : (fun u : ℝ => kTest y δ u * Complex.exp (Complex.I * 0 * (u : ℂ)))
      = fun u : ℝ => ((kR y δ u : ℝ) : ℂ) := by
    funext u
    rw [mul_zero, zero_mul, Complex.exp_zero, mul_one, kTest_eq_ofReal]
  unfold paperFT
  rw [h]
  exact integral_complex_ofReal

/-- ∫ k_{y,δ} = log y + c_g + O(δ/y), with constant 1. -/
theorem integral_kR {y δ : ℝ} (hy : 1 ≤ y) (hδ : 0 < δ) :
    |(∫ u : ℝ, kR y δ u) - (Real.log y + cg)| ≤ δ / y := by
  have hy0 : 0 < y := by linarith
  have hsupp : Function.support (kR y δ) ⊆ Ioc (1 / 4) (y + δ) := by
    rw [Function.support_subset_iff']
    intro u hu
    rw [mem_Ioc, not_and_or] at hu
    rcases hu with h | h
    · exact kR_eq_zero_of_le (not_lt.mp h)
    · exact kR_eq_zero_of_ge hδ (le_of_lt (not_le.mp h))
  have hcont : Continuous (kR y δ) := (kR_contDiff y δ).continuous
  have hii : ∀ a b : ℝ, IntervalIntegrable (kR y δ) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have h0 : (∫ u : ℝ, kR y δ u) = ∫ u in (1 / 4 : ℝ)..(y + δ), kR y δ u :=
    (intervalIntegral.integral_eq_integral_of_support_subset hsupp).symm
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hii (1 / 4) (1 / 2)) (hii (1 / 2) y)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hii (1 / 4) y) (hii y (y + δ))
  have hA : (∫ u in (1 / 4 : ℝ)..(1 / 2), kR y δ u) = ∫ u in (1 / 4 : ℝ)..(1 / 2), gW u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] at hu
    exact kR_eq_gW hδ.le (by linarith [hu.2])
  have hB : (∫ u in (1 / 2 : ℝ)..y, kR y δ u) = Real.log y + Real.log 2 := by
    have hB' : (∫ u in (1 / 2 : ℝ)..y, kR y δ u) = ∫ u in (1 / 2 : ℝ)..y, 1 / u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ y)] at hu
      exact kR_eq_inv hδ.le hu.1 hu.2
    rw [hB', integral_one_div_of_pos (by norm_num) hy0, Real.log_div hy0.ne' (by norm_num),
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    ring
  have hC : |∫ u in y..(y + δ), kR y δ u| ≤ δ / y := by
    have h : ‖∫ u in y..(y + δ), kR y δ u‖ ≤ 1 / y * |y + δ - y| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [uIoc_of_le (by linarith : y ≤ y + δ)] at hu
      have hu0 : 0 < u := by linarith [hu.1]
      rw [Real.norm_of_nonneg (kR_nonneg y δ u)]
      exact (kR_le_inv y δ hu0).trans (one_div_le_one_div_of_le hy0 hu.1.le)
    have e : 1 / y * |y + δ - y| = δ / y := by
      rw [add_sub_cancel_left, abs_of_pos hδ]; ring
    rw [Real.norm_eq_abs, e] at h
    exact h
  have hfin : (∫ u : ℝ, kR y δ u) - (Real.log y + cg) = ∫ u in y..(y + δ), kR y δ u := by
    unfold cg
    linarith [h0, e1, e2, hA, hB]
  rw [hfin]
  exact hC

/-- sanity: c_g ≥ log 2 > 0 (the constant is a genuine real number, g ≥ 0). -/
theorem cg_ge : Real.log 2 ≤ cg := by
  unfold cg
  have h : 0 ≤ ∫ u in (1 / 4 : ℝ)..(1 / 2), gW u :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => gW_nonneg u)
  linarith

end TestZero

/-- **StmtKhat0**: k̂_{y,δ}(0) = log y + c_g + O(δ/y), c_g = ∫_{1/4}^{1/2} g + log 2. -/
theorem stmtKhat0 : StmtKhat0 := by
  unfold StmtKhat0
  refine ⟨TestZero.cg, fun y δ hy hδ _ => ?_⟩
  rw [TestZero.paperFT_zero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact TestZero.integral_kR hy hδ

end ChebyshevBias.RaceQ

#print axioms ChebyshevBias.RaceQ.stmtKhat0
