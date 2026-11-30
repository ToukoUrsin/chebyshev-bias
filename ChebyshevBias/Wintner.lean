/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Wintner.lean — Wintner's theorem (1935), conditional form `Iface.Wintner_of_RH`:
under RH, `e^{−y/2}(ψ(e^y) − e^y)` has a limiting distribution; and the equivalent log form:
`(ψ(x) − x)/√x` has a limiting logarithmic distribution.

Proof: `Iface.B_out_zeta` gives B²-approximability of `wintnerFun`; the abstract theorem
`hasLimitingDistribution_of_b2Approx` (r = 1) gives a limiting distribution on `Fin 1 → ℝ`, which is
pushed forward along the continuous evaluation map to `ℝ`.
-/
import ChebyshevBias.Iface
import ChebyshevBias.Abstract.LimitB
import ChebyshevBias.Abstract.Api

set_option linter.all false

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

noncomputable section

namespace ChebyshevBias
namespace Wintner

theorem measurable_psi_exp : Measurable (fun y : ℝ => Chebyshev.psi (Real.exp y)) :=
  Chebyshev.psi_mono.measurable.comp Real.measurable_exp

theorem measurable_wintnerFun : Measurable wintnerFun := by
  unfold wintnerFun
  exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-y / 2)).measurable.mul
    (measurable_psi_exp.sub Real.measurable_exp)

/-- `wintnerFun` is bounded on every `[0, Y]`. -/
theorem wintnerFun_bdd (Y : ℝ) : ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, |wintnerFun y| ≤ C := by
  refine ⟨Chebyshev.psi (Real.exp Y) + Real.exp Y, fun y hy => ?_⟩
  unfold wintnerFun
  have h1 : Real.exp (-y / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hy.1])
  have h1' : 0 < Real.exp (-y / 2) := Real.exp_pos _
  have h2 : Chebyshev.psi (Real.exp y) ≤ Chebyshev.psi (Real.exp Y) :=
    Chebyshev.psi_mono (Real.exp_le_exp.2 hy.2)
  have h3 : 0 ≤ Chebyshev.psi (Real.exp y) := Chebyshev.psi_nonneg _
  have h4 : Real.exp y ≤ Real.exp Y := Real.exp_le_exp.2 hy.2
  have h5 : 0 < Real.exp y := Real.exp_pos _
  have h6 : |Chebyshev.psi (Real.exp y) - Real.exp y| ≤ Chebyshev.psi (Real.exp Y) + Real.exp Y := by
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos h1']
  calc Real.exp (-y / 2) * |Chebyshev.psi (Real.exp y) - Real.exp y|
      ≤ 1 * (Chebyshev.psi (Real.exp Y) + Real.exp Y) :=
        mul_le_mul h1 h6 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **Push-forward** of a limiting distribution along a continuous map. -/
theorem map_continuous {E E' : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace E'] [MeasurableSpace E'] [BorelSpace E']
    {F : ℝ → E} {μ : ProbabilityMeasure E} (h : HasLimitingDistribution F μ) {g : E → E'}
    (hg : Continuous g) : HasLimitingDistribution (fun y => g (F y)) (μ.map g) := by
  intro f
  have h1 := h (f.compContinuous ⟨g, hg⟩)
  have e : ∫ x, f x ∂((μ.map g : ProbabilityMeasure E') : Measure E')
      = ∫ x, f (g x) ∂(μ : Measure E) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map hg.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable
  rw [e]
  exact h1

/-- `(ψ(e^y) − e^y)/√(e^y)` is `wintnerFun y`. -/
theorem div_sqrt_exp_eq :
    (fun y : ℝ => (Chebyshev.psi (Real.exp y) - Real.exp y) / Real.sqrt (Real.exp y)) = wintnerFun := by
  funext y
  unfold wintnerFun
  rw [← Real.exp_half, neg_div, Real.exp_neg, div_eq_inv_mul]

end Wintner

/-- **Wintner (1935)**, conditional on the output of part B for ζ: under RH,
`e^{−y/2}(ψ(e^y) − e^y)` has a limiting distribution. -/
theorem wintner_of_RH (hout : Iface.B_out_zeta) : Iface.Wintner_of_RH := by
  intro hRH
  have hb2 : B2Approx (fun y (_ : Fin 1) => wintnerFun y) := (hout hRH).1
  have hmeas : Measurable (fun y (_ : Fin 1) => wintnerFun y) :=
    measurable_pi_iff.2 fun _ => Wintner.measurable_wintnerFun
  have hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖(fun (_ : Fin 1) => wintnerFun y)‖ ≤ C := by
    intro Y
    obtain ⟨C, hC⟩ := Wintner.wintnerFun_bdd Y
    refine ⟨C, fun y hy => ?_⟩
    rw [pi_norm_const]
    exact (Real.norm_eq_abs _).le.trans (hC y hy)
  obtain ⟨μ, hμ⟩ := hasLimitingDistribution_of_b2Approx hmeas hloc hb2
  have hcont : Continuous (fun v : Fin 1 → ℝ => v 0) := continuous_apply (0 : Fin 1)
  have h3 : HasLimitingDistribution wintnerFun (μ.map (fun v : Fin 1 → ℝ => v 0)) :=
    Wintner.map_continuous (g := fun v : Fin 1 → ℝ => v 0) hμ hcont
  exact ⟨_, h3⟩

/-- **Wintner, log form**: under RH, `(ψ(x) − x)/√x` has a limiting logarithmic distribution. -/
theorem wintner_log_of_RH (hout : Iface.B_out_zeta) (hRH : RiemannHypothesis) :
    ∃ μ : ProbabilityMeasure ℝ,
      HasLimitingLogDistribution (fun x : ℝ => (Chebyshev.psi x - x) / Real.sqrt x) μ := by
  obtain ⟨μ, hμ⟩ := wintner_of_RH hout hRH
  have hmeas : Measurable (fun x : ℝ => (Chebyshev.psi x - x) / Real.sqrt x) :=
    (Chebyshev.psi_mono.measurable.sub measurable_id).div Real.continuous_sqrt.measurable
  have h2 : HasLimitingDistribution
      (fun y : ℝ => (Chebyshev.psi (Real.exp y) - Real.exp y) / Real.sqrt (Real.exp y)) μ := by
    rw [Wintner.div_sqrt_exp_eq]; exact hμ
  exact ⟨μ, (hasLimitingLogDistribution_iff hmeas).2 h2⟩

end ChebyshevBias
