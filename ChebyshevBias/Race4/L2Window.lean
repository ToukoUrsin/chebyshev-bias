/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Race4/L2Window.lean — outline §4.3 (C): L² on a unit window.
* `stmtL2 : Race4.StmtL2` (C1), unconditional.
* `l2_weighted` (C2): weighted form over a finset of zeros, with hypothesis `Race4.StmtB4`.
-/
import ChebyshevBias.Race4.Defs

set_option linter.all false

open MeasureTheory Filter Topology Real

noncomputable section
namespace ChebyshevBias.Race4.L2Window

/-- |∫_Y^{Y+1} e^{iθy} dy| ≤ 4/(1+|θ|). -/
lemma norm_integral_exp_le (θ Y : ℝ) :
    ‖∫ y in Y..(Y + 1), Complex.exp (Complex.I * θ * y)‖ ≤ 4 / (1 + |θ|) := by
  have hpos : (0 : ℝ) < 1 + |θ| := by positivity
  rw [le_div_iff₀ hpos]
  by_cases h : |θ| ≤ 1
  · have h1 : ‖∫ y in Y..(Y + 1), Complex.exp (Complex.I * θ * y)‖ ≤ 1 * |Y + 1 - Y| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y _
      rw [Complex.norm_exp]; simp
    simp at h1
    nlinarith [norm_nonneg (∫ y in Y..(Y + 1), Complex.exp (Complex.I * θ * y)), abs_nonneg θ]
  · push Not at h
    have hθ0 : θ ≠ 0 := by
      rintro rfl; simp at h; linarith
    have hθ : (Complex.I * θ : ℂ) ≠ 0 := by simp [hθ0]
    rw [integral_exp_mul_complex hθ, norm_div]
    have hn : ‖(Complex.I * θ : ℂ)‖ = |θ| := by simp
    have h2 : ‖Complex.exp (Complex.I * θ * ((Y + 1 : ℝ) : ℂ)) - Complex.exp (Complex.I * θ * (Y : ℂ))‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp (Complex.I * θ * ((Y + 1 : ℝ) : ℂ))‖ + ‖Complex.exp (Complex.I * θ * (Y : ℂ))‖ :=
            norm_sub_le _ _
        _ = 1 + 1 := by
            rw [Complex.norm_exp, Complex.norm_exp]
            have e1 : (Complex.I * θ * ((Y + 1 : ℝ) : ℂ)).re = 0 := by simp
            have e2 : (Complex.I * θ * (Y : ℂ)).re = 0 := by simp
            rw [e1, e2, Real.exp_zero]
        _ = 2 := by norm_num
    rw [hn, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith

end ChebyshevBias.Race4.L2Window

namespace ChebyshevBias.Race4
open L2Window

/-- (C1) the L² window lemma. -/
theorem stmtL2 : StmtL2 := by
  intro ι F γ c Y
  have hY : Y ≤ Y + 1 := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hY]
  have key : ∀ y : ℝ, ‖∑ i ∈ F, c i * Complex.exp (Complex.I * (γ i) * y)‖ ^ 2
      = (∑ i ∈ F, ∑ j ∈ F, c i * (starRingEnd ℂ) (c j)
          * Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * y)).re := by
    intro y
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
      map_sum, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have h1 : (starRingEnd ℂ) (Complex.I * (γ j) * y) = -(Complex.I * γ j * y) := by
      simp [Complex.conj_ofReal]
    rw [h1]
    have e : Complex.I * ((γ i - γ j : ℝ) : ℂ) * y = Complex.I * γ i * y + -(Complex.I * γ j * y) := by
      push_cast; ring
    rw [e, Complex.exp_add]; ring
  simp_rw [key]
  have hcont : ∀ i j, Continuous fun y : ℝ => c i * (starRingEnd ℂ) (c j)
      * Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * y) := by
    intro i j
    exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hG : Continuous fun y : ℝ => ∑ i ∈ F, ∑ j ∈ F, c i * (starRingEnd ℂ) (c j)
      * Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * y) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hcont i j
  have hint : ∫ y in Y..(Y + 1), ∑ i ∈ F, ∑ j ∈ F, c i * (starRingEnd ℂ) (c j)
        * Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * y)
      = ∑ i ∈ F, ∑ j ∈ F, c i * (starRingEnd ℂ) (c j)
        * ∫ y in Y..(Y + 1), Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * y) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro j _; exact (hcont i j).intervalIntegrable _ _
    · intro i _; exact (continuous_finsetSum _ fun j _ => hcont i j).intervalIntegrable _ _
  have hre : ∫ y in Y..(Y + 1), (∑ i ∈ F, ∑ j ∈ F, c i * (starRingEnd ℂ) (c j)
        * Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * y)).re
      = (∫ y in Y..(Y + 1), ∑ i ∈ F, ∑ j ∈ F, c i * (starRingEnd ℂ) (c j)
        * Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * y)).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hG.intervalIntegrable _ _)
  rw [hre, hint]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (norm_integral_exp_le _ _) (by positivity)

/-- (C2) weighted form over a finset of zeros of a `ZeroConfig` with log local count:
∫_Y^{Y+1} ‖Σ_{ρ∈F} m_ρ a_ρ e^{iγ_ρ y}‖² dy ≤ C·log²T·Σ_{ρ∈F} m_ρ‖a_ρ‖², uniformly in F ⊆ {|γ| ≤ T}, a, Y. -/
theorem l2_weighted (hB4 : StmtB4) (Z : Zeta23.ZeroConfig) (A₀ : ℝ) (hA : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    ∃ C : ℝ, ∀ (F : Finset Z.carrier) (T : ℝ), 2 ≤ T → (∀ ρ ∈ F, |(ρ : ℂ).im| ≤ T) →
      ∀ (a : Z.carrier → ℂ) (Y : ℝ),
        ∫ y in Set.Icc Y (Y + 1),
            ‖∑ ρ ∈ F, (Z.mult ρ : ℂ) * a ρ * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * y)‖ ^ 2
          ≤ C * (Real.log T) ^ 2 * ∑ ρ ∈ F, (Z.mult ρ : ℝ) * ‖a ρ‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hB4 Z A₀ hA hloc
  refine ⟨C, fun F T hT hF a Y => ?_⟩
  have h1 := stmtL2 Z.carrier F (fun ρ => (ρ : ℂ).im) (fun ρ => (Z.mult ρ : ℂ) * a ρ) Y
  beta_reduce at h1
  refine h1.trans ?_
  have hB : ∀ t : ℝ, ∑ ρ ∈ F, (Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - t|)) ≤ C * (Real.log T) ^ 2 :=
    fun t => hC F T t hT hF
  generalize C * (Real.log T) ^ 2 = B at hB ⊢
  have hterm : ∀ ρ σ : Z.carrier,
      ‖(Z.mult ρ : ℂ) * a ρ‖ * ‖(Z.mult σ : ℂ) * a σ‖ * (4 / (1 + |(ρ : ℂ).im - (σ : ℂ).im|))
      ≤ (1 / 2) * ((Z.mult ρ : ℝ) * ‖a ρ‖ ^ 2) * ((Z.mult σ : ℝ) * (4 / (1 + |(σ : ℂ).im - (ρ : ℂ).im|)))
        + (1 / 2) * ((Z.mult σ : ℝ) * ‖a σ‖ ^ 2) * ((Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - (σ : ℂ).im|))) := by
    intro ρ σ
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, abs_sub_comm (σ : ℂ).im]
    have hw : 0 ≤ 4 / (1 + |(ρ : ℂ).im - (σ : ℂ).im|) := by positivity
    have hm1 : (0 : ℝ) ≤ Z.mult ρ := Nat.cast_nonneg _
    have hm2 : (0 : ℝ) ≤ Z.mult σ := Nat.cast_nonneg _
    have h2 : ‖a ρ‖ * ‖a σ‖ ≤ (1 / 2) * ‖a ρ‖ ^ 2 + (1 / 2) * ‖a σ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a ρ‖ - ‖a σ‖)]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hm1 hm2) hw)
    calc _ = (Z.mult ρ : ℝ) * (Z.mult σ : ℝ) * (4 / (1 + |(ρ : ℂ).im - (σ : ℂ).im|)) * (‖a ρ‖ * ‖a σ‖) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  have hS1 : ∑ ρ ∈ F, ∑ σ ∈ F, (1 / 2) * ((Z.mult ρ : ℝ) * ‖a ρ‖ ^ 2)
        * ((Z.mult σ : ℝ) * (4 / (1 + |(σ : ℂ).im - (ρ : ℂ).im|)))
      ≤ (1 / 2) * B * ∑ ρ ∈ F, (Z.mult ρ : ℝ) * ‖a ρ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ _ => ?_
    rw [← Finset.mul_sum]
    have hu : (0 : ℝ) ≤ (1 / 2) * ((Z.mult ρ : ℝ) * ‖a ρ‖ ^ 2) := by positivity
    calc _ ≤ (1 / 2) * ((Z.mult ρ : ℝ) * ‖a ρ‖ ^ 2) * B := mul_le_mul_of_nonneg_left (hB (ρ : ℂ).im) hu
      _ = _ := by ring
  have hS2 : ∑ ρ ∈ F, ∑ σ ∈ F, (1 / 2) * ((Z.mult σ : ℝ) * ‖a σ‖ ^ 2)
        * ((Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - (σ : ℂ).im|)))
      ≤ (1 / 2) * B * ∑ ρ ∈ F, (Z.mult ρ : ℝ) * ‖a ρ‖ ^ 2 := by
    rw [Finset.sum_comm]; exact hS1
  calc _ ≤ ∑ ρ ∈ F, ∑ σ ∈ F,
        ((1 / 2) * ((Z.mult ρ : ℝ) * ‖a ρ‖ ^ 2) * ((Z.mult σ : ℝ) * (4 / (1 + |(σ : ℂ).im - (ρ : ℂ).im|)))
        + (1 / 2) * ((Z.mult σ : ℝ) * ‖a σ‖ ^ 2) * ((Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - (σ : ℂ).im|)))) :=
        Finset.sum_le_sum fun ρ _ => Finset.sum_le_sum fun σ _ => hterm ρ σ
    _ = (∑ ρ ∈ F, ∑ σ ∈ F, (1 / 2) * ((Z.mult ρ : ℝ) * ‖a ρ‖ ^ 2)
          * ((Z.mult σ : ℝ) * (4 / (1 + |(σ : ℂ).im - (ρ : ℂ).im|))))
        + ∑ ρ ∈ F, ∑ σ ∈ F, (1 / 2) * ((Z.mult σ : ℝ) * ‖a σ‖ ^ 2)
          * ((Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - (σ : ℂ).im|))) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ _ := by linarith

end ChebyshevBias.Race4
