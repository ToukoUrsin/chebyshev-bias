/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Cheb4/Landau.lean — Landau's lemma in Mathlib's `complexMGF` / `integrableExpSet` form
(outline §4 (L)).  Unconditional; μ is an arbitrary measure.
Main theorems: `stmtLandauStep : StmtLandauStep`, `stmtLandau : StmtLandau`.
-/
import Mathlib
import ChebyshevBias.Cheb4.Defs

set_option linter.all false

open MeasureTheory Filter Topology ProbabilityTheory

noncomputable section
namespace ChebyshevBias.Cheb4

namespace Landau

open scoped Nat

/-- the n-th (nonnegative) Taylor term ((σ−z)X)^n/n! · e^{zX}. -/
def term (X : ℝ → ℝ) (z σ : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  ((σ - z) * X ω) ^ n / (n ! : ℝ) * Real.exp (z * X ω)

lemma term_nonneg {X : ℝ → ℝ} (hneg : ∀ y, X y ≤ 0) {z σ : ℝ} (hσ : σ ≤ z) (n : ℕ) (ω : ℝ) :
    0 ≤ term X z σ n ω := by
  have h : 0 ≤ (σ - z) * X ω := mul_nonneg_of_nonpos_of_nonpos (by linarith) (hneg ω)
  unfold term
  positivity

lemma term_measurable {X : ℝ → ℝ} (hX : Measurable X) (z σ : ℝ) (n : ℕ) :
    Measurable (term X z σ n) :=
  (((measurable_const.mul hX).pow_const n).div_const _).mul
    (Real.measurable_exp.comp (measurable_const.mul hX))

lemma term_integrable {μ : Measure ℝ} {X : ℝ → ℝ} {z : ℝ}
    (hz : z ∈ interior (integrableExpSet X μ)) (σ : ℝ) (n : ℕ) :
    Integrable (term X z σ n) μ := by
  have h := (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hz n).const_mul
    ((σ - z) ^ n / (n ! : ℝ))
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only [term]
  rw [mul_pow]
  ring

lemma integral_term {μ : Measure ℝ} (X : ℝ → ℝ) (z σ : ℝ) (n : ℕ) :
    ∫ ω, term X z σ n ω ∂μ
      = (σ - z) ^ n / (n ! : ℝ) * ∫ ω, X ω ^ n * Real.exp (z * X ω) ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [term]
  rw [mul_pow]
  ring

/-- pointwise: Σ_n term_n = e^{σX}. -/
lemma hasSum_term (X : ℝ → ℝ) (z σ ω : ℝ) :
    HasSum (fun n => term X z σ n ω) (Real.exp (σ * X ω)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((σ - z) * X ω)).mul_right (Real.exp (z * X ω))
  have e : NormedSpace.exp ((σ - z) * X ω) = Real.exp ((σ - z) * X ω) :=
    (congrFun Real.exp_eq_exp_ℝ _).symm
  rw [e] at h
  have e2 : Real.exp (σ * X ω) = Real.exp ((σ - z) * X ω) * Real.exp (z * X ω) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e2]
  exact h

end Landau

open Landau in
/-- **Landau's lemma, one Taylor step.** -/
theorem stmtLandauStep : StmtLandauStep := by
  intro μ X z r σ g hX hneg hz hg hgM h1 h2
  have hzc : ((z : ℂ)).re ∈ interior (integrableExpSet X μ) := by
    rw [Complex.ofReal_re]; exact hz
  have hmem : (σ : ℂ) ∈ Metric.ball (z : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hT := Complex.hasSum_taylorSeries_on_ball hg hmem
  have hterm : ∀ n : ℕ, ((n.factorial : ℂ)⁻¹ • ((σ : ℂ) - (z : ℂ)) ^ n • iteratedDeriv n g (z : ℂ))
      = ((∫ ω, term X z σ n ω ∂μ : ℝ) : ℂ) := by
    intro n
    have e : ∫ ω, ((X ω : ℂ)) ^ n * Complex.exp ((z : ℂ) * (X ω : ℂ)) ∂μ
        = ((∫ ω, X ω ^ n * Real.exp (z * X ω) ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      push_cast
      rfl
    rw [hgM.iteratedDeriv_eq n, iteratedDeriv_complexMGF hzc n, e, integral_term]
    simp only [smul_eq_mul]
    push_cast
    ring
  have hT' : HasSum (fun n : ℕ => ((∫ ω, term X z σ n ω ∂μ : ℝ) : ℂ)) (g σ) := by
    rw [← funext hterm]
    exact hT
  have hsum : Summable (fun n : ℕ => ∫ ω, term X z σ n ω ∂μ) :=
    Complex.summable_ofReal.mp hT'.summable
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (σ * X ω))
      = ∑' n, ENNReal.ofReal (term X z σ n ω) := fun ω => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => term_nonneg hneg h2 n ω)
      (hasSum_term X z σ ω).summable, (hasSum_term X z σ ω).tsum_eq]
  have hint : ∀ n, ∫⁻ ω, ENNReal.ofReal (term X z σ n ω) ∂μ
      = ENNReal.ofReal (∫ ω, term X z σ n ω ∂μ) := fun n =>
    (ofReal_integral_eq_lintegral_ofReal (term_integrable hz σ n)
      (ae_of_all _ (term_nonneg hneg h2 n))).symm
  have hfin : ∫⁻ ω, ENNReal.ofReal (Real.exp (σ * X ω)) ∂μ ≠ ⊤ := by
    rw [lintegral_congr hpt,
      lintegral_tsum (fun n => (term_measurable hX z σ n).ennreal_ofReal.aemeasurable),
      tsum_congr hint,
      ← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (term_nonneg hneg h2 n)) hsum]
    exact ENNReal.ofReal_ne_top
  show Integrable (fun ω => Real.exp (σ * X ω)) μ
  exact (lintegral_ofReal_ne_top_iff_integrable
    (Real.measurable_exp.comp (measurable_const.mul hX)).aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.exp_pos _).le)).mp hfin

/-- **Landau's lemma** (global form). -/
theorem stmtLandau : StmtLandau := by
  intro μ X c a hX hneg ha hcont
  set B : Set ℝ := {b | c ≤ b ∧ Set.Ioi b ⊆ integrableExpSet X μ} with hB
  have hBne : B.Nonempty :=
    ⟨max a c, le_max_right _ _, fun t ht => ha (Set.mem_Ioi.mpr (lt_of_le_of_lt (le_max_left a c) (Set.mem_Ioi.mp ht)))⟩
  have hBbdd : BddBelow B := ⟨c, fun b hb => hb.1⟩
  have hcb : c ≤ sInf B := le_csInf hBne fun b hb => hb.1
  have hIoi : Set.Ioi (sInf B) ⊆ integrableExpSet X μ := by
    intro t ht
    obtain ⟨b, hb, hbt⟩ := (csInf_lt_iff hBbdd hBne).mp ht
    exact hb.2 hbt
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = sInf B := ⟨_, rfl⟩
  rw [← hb₀] at hcb hIoi
  rcases eq_or_lt_of_le hcb with h | h
  · rw [h]; exact hIoi
  exfalso
  obtain ⟨r, hr, g, hg, hgM⟩ := hcont b₀ h hIoi
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ, z = b₀ + r / 4 := ⟨_, rfl⟩
  have hz : z ∈ interior (integrableExpSet X μ) :=
    interior_maximal hIoi isOpen_Ioi (show b₀ < z by linarith)
  have hd : dist (z : ℂ) (b₀ : ℂ) = r / 4 := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have : z - b₀ = r / 4 := by linarith
    rw [this, abs_of_pos (by positivity)]
  have hsub : Metric.ball (z : ℂ) (r / 2) ⊆ Metric.ball (b₀ : ℂ) r :=
    Metric.ball_subset_ball' (by rw [hd]; linarith)
  have hev : g =ᶠ[𝓝 (z : ℂ)] complexMGF X μ := by
    have hopen : IsOpen (Metric.ball (b₀ : ℂ) r ∩ {s : ℂ | b₀ < s.re}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hzmem : (z : ℂ) ∈ Metric.ball (b₀ : ℂ) r ∩ {s : ℂ | b₀ < s.re} := by
      refine ⟨hsub (Metric.mem_ball_self (by positivity)), ?_⟩
      show b₀ < ((z : ℝ) : ℂ).re
      rw [Complex.ofReal_re]
      linarith
    filter_upwards [hopen.mem_nhds hzmem] with s hs using hgM s hs.1 hs.2
  have hnew : Set.Ioi (b₀ - r / 4) ⊆ integrableExpSet X μ := by
    intro σ hσ
    rw [Set.mem_Ioi] at hσ
    rcases le_or_gt σ z with h' | h'
    · exact stmtLandauStep μ X z (r / 2) σ g hX hneg hz (hg.mono hsub) hev (by linarith) h'
    · exact hIoi (show b₀ < σ by linarith)
  have hmem : max c (b₀ - r / 4) ∈ B :=
    ⟨le_max_left _ _, fun t ht => hnew (Set.mem_Ioi.mpr (lt_of_le_of_lt (le_max_right c (b₀ - r / 4)) (Set.mem_Ioi.mp ht)))⟩
  have h3 := csInf_le hBbdd hmem
  have h4 : max c (b₀ - r / 4) < b₀ := max_lt h (by linarith)
  rw [← hb₀] at h3
  linarith

end ChebyshevBias.Cheb4

#print axioms ChebyshevBias.Cheb4.stmtLandauStep
#print axioms ChebyshevBias.Cheb4.stmtLandau
