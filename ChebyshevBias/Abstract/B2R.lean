/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
B2R.lean — the "A" interface statements: scalar/vector B²-approximability glue, the unit-block ⇒
Cesàro bound, perturbation, the change of variables x = e^y, Theorem A, and translation of
limiting distributions by a constant vector (push-forward lemmas are in Api.lean).
-/
import ChebyshevBias.Iface
import ChebyshevBias.Abstract.Api
import ChebyshevBias.Abstract.LimitB

set_option linter.all false

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

namespace ChebyshevBias

namespace B2R

/-- The sup norm on `ℝ¹` is the absolute value of the only coordinate. -/
theorem norm_fin1 (v : Fin 1 → ℝ) : ‖v‖ = |v 0| := by
  have h : v = fun _ => v 0 := by
    funext i
    rw [Subsingleton.elim i 0]
  conv_lhs => rw [h]
  rw [pi_norm_const, Real.norm_eq_abs]

/-- The only coordinate of an `ℝ¹`-valued trigonometric polynomial. -/
theorem trigPoly_fin1_apply {n : ℕ} (ω : Fin n → ℝ) (a b : Fin n → (Fin 1 → ℝ)) (y : ℝ) :
    trigPoly ω a b y 0 = ∑ k, (a k 0 * Real.cos (ω k * y) + b k 0 * Real.sin (ω k * y)) := by
  simp only [trigPoly, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem sq_norm_sub_trigPoly {n : ℕ} (c : ℝ) (ω : Fin n → ℝ) (a b : Fin n → (Fin 1 → ℝ))
    (y : ℝ) :
    ‖(fun _ : Fin 1 => c) - trigPoly ω a b y‖ ^ 2
      = (c - ∑ k, (a k 0 * Real.cos (ω k * y) + b k 0 * Real.sin (ω k * y))) ^ 2 := by
  rw [norm_fin1, sq_abs, Pi.sub_apply, trigPoly_fin1_apply]

end B2R

/-- `Iface.A_b2R_iff`: explicit scalar form of `B2ApproxR`. -/
theorem a_b2R_iff : Iface.A_b2R_iff := by
  unfold Iface.A_b2R_iff
  intro F
  unfold B2ApproxR B2Approx
  constructor
  · intro h ε hε
    obtain ⟨n, ω, a, b, Y₀, hY⟩ := h ε hε
    refine ⟨n, ω, fun k => a k 0, fun k => b k 0, Y₀, fun Y hYY => ?_⟩
    have := hY Y hYY
    simp only [B2R.sq_norm_sub_trigPoly] at this
    exact this
  · intro h ε hε
    obtain ⟨n, ω, a, b, Y₀, hY⟩ := h ε hε
    refine ⟨n, ω, fun k _ => a k, fun k _ => b k, Y₀, fun Y hYY => ?_⟩
    simp only [B2R.sq_norm_sub_trigPoly]
    exact hY Y hYY

/-- `Iface.A_block_cesaro`: a bound on the unit blocks `∫_n^{n+1} u ≤ ε` (`n ≥ n₀`) gives the
Cesàro bound `(1/Y)·∫₀^Y u ≤ 2ε` for all large `Y`. -/
theorem a_block_cesaro : Iface.A_block_cesaro := by
  unfold Iface.A_block_cesaro
  intro u ε n₀ hε hu hint hblock
  have key : ∀ N : ℕ, n₀ ≤ N → ∫ y in (n₀:ℝ)..(N:ℝ), u y ≤ ((N:ℝ) - n₀) * ε := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      have h1 : ∫ y in (n₀:ℝ)..((N + 1 : ℕ) : ℝ), u y
          = (∫ y in (n₀:ℝ)..(N:ℝ), u y) + ∫ y in (N:ℝ)..((N:ℝ) + 1), u y := by
        rw [Nat.cast_add_one]
        exact (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
      rw [h1, Nat.cast_add_one]
      have h2 := hblock N hN
      nlinarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∫ y in (0:ℝ)..(n₀:ℝ), u y := ⟨_, rfl⟩
  refine ⟨max ((n₀:ℝ) + 1) (M / ε + 1), fun Y hY => ?_⟩
  have hn0 : (0:ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hY1 : (n₀:ℝ) + 1 ≤ Y := (le_max_left _ _).trans hY
  have hY2 : M / ε + 1 ≤ Y := (le_max_right _ _).trans hY
  have hYpos : 0 < Y := by linarith
  have hN1 : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
  have hN2 : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one hYpos.le
  have hN0 : n₀ ≤ ⌈Y⌉₊ := by
    have : (n₀:ℝ) ≤ (⌈Y⌉₊ : ℝ) := by linarith
    exact_mod_cast this
  have h2 : ∫ y in (0:ℝ)..Y, u y ≤ ∫ y in (0:ℝ)..(⌈Y⌉₊ : ℝ), u y := by
    have e := intervalIntegral.integral_add_adjacent_intervals (hint 0 Y) (hint Y (⌈Y⌉₊ : ℝ))
    have p := intervalIntegral.integral_nonneg (μ := volume) hN1 (fun y _ => hu y)
    linarith
  have h3 : ∫ y in (0:ℝ)..(⌈Y⌉₊ : ℝ), u y = M + ∫ y in (n₀:ℝ)..(⌈Y⌉₊ : ℝ), u y := by
    rw [hM]
    exact (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have h4 := key _ hN0
  have h5 : M ≤ (Y - 1) * ε := by
    have : M / ε ≤ Y - 1 := by linarith
    exact (div_le_iff₀ hε).1 this
  have h6 : ((⌈Y⌉₊ : ℝ) - n₀) * ε ≤ (Y + 1) * ε :=
    mul_le_mul_of_nonneg_right (by linarith) hε.le
  rw [one_div, inv_mul_le_iff₀ hYpos]
  nlinarith

/-- `Iface.A_b2_components`: components B²-approximable ⇒ vector B²-approximable. -/
theorem a_b2_components : Iface.A_b2_components := by
  unfold Iface.A_b2_components
  intro r F hm hb h
  exact b2Approx_pi (g := fun i y => F y i) hm hb h

/-- `Iface.A_b2R_sub`. -/
theorem a_b2R_sub : Iface.A_b2R_sub := by
  unfold Iface.A_b2R_sub
  intro F G hF hG hFb hGb h1 h2
  exact B2ApproxReal.sub hF hFb hG hGb h1 h2

/-- `Iface.A_b2R_add_const` (no measurability needed: the constant is absorbed into the
approximating trigonometric polynomial as a frequency-`0` term). -/
theorem a_b2R_add_const : Iface.A_b2R_add_const := by
  unfold Iface.A_b2R_add_const
  intro F c h
  unfold B2ApproxR B2Approx at h ⊢
  intro ε hε
  obtain ⟨n, ω, a, b, Y₀, hY⟩ := h ε hε
  refine ⟨n + 1, Fin.append ω (fun _ : Fin 1 => (0:ℝ)), Fin.append a (fun _ _ => c),
    Fin.append b (fun _ => 0), Y₀, fun Y hYY => ?_⟩
  have e : ∀ y, (fun _ : Fin 1 => F y + c)
      - trigPoly (Fin.append ω (fun _ : Fin 1 => (0:ℝ))) (Fin.append a (fun _ _ => c))
          (Fin.append b (fun _ => 0)) y
      = (fun _ : Fin 1 => F y) - trigPoly ω a b y := by
    intro y
    rw [trigPoly_append, trigPoly_const]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  simp only [e]
  exact hY Y hYY

/-- `Iface.A_perturb`: `G − F → 0` keeps the limiting distribution. -/
theorem a_perturb : Iface.A_perturb := by
  unfold Iface.A_perturb
  intro r F G μ hF hG h hd
  refine h.of_tendsto_norm_sub hF hG ?_
  have h0 := tendsto_zero_iff_norm_tendsto_zero.1 hd
  exact h0.congr fun y => norm_sub_rev _ _

/-- `Iface.A_log_iff`: change of variables `x = e^y`. -/
theorem a_log_iff : Iface.A_log_iff := by
  unfold Iface.A_log_iff
  intro r F μ hF
  exact hasLimitingLogDistribution_iff hF

/-- `Iface.TheoremA` (restatement of `hasLimitingDistribution_of_b2Approx`). -/
theorem theoremA : Iface.TheoremA := by
  unfold Iface.TheoremA
  intro r F hF hloc h
  exact hasLimitingDistribution_of_b2Approx hF hloc h

/-! ## Translation by a constant vector

(The push-forward lemmas `HasLimitingDistribution.map`, `HasLimitingLogDistribution.map` are in
`Abstract/Api.lean`; here is their use for translations. Names live in `B2R` to avoid clashes.) -/

namespace B2R

section translate
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]

/-- **Translation by a constant vector**: `F + v` has the translated limiting distribution. -/
theorem hasLimitingDistribution_add_const {F : ℝ → V} {μ : ProbabilityMeasure V}
    (h : HasLimitingDistribution F μ) (v : V) :
    HasLimitingDistribution (fun y => F y + v) (μ.map fun x => x + v) :=
  h.map (g := fun x => x + v) (continuous_id.add continuous_const)

/-- **Translation by a constant vector**, logarithmic version. -/
theorem hasLimitingLogDistribution_add_const {F : ℝ → V} {μ : ProbabilityMeasure V}
    (h : HasLimitingLogDistribution F μ) (v : V) :
    HasLimitingLogDistribution (fun x => F x + v) (μ.map fun x => x + v) :=
  h.map (g := fun x => x + v) (continuous_id.add continuous_const)

/-- Existence form: translating by a constant keeps the existence of a limiting distribution. -/
theorem exists_hasLimitingDistribution_add_const {F : ℝ → V}
    (h : ∃ μ : ProbabilityMeasure V, HasLimitingDistribution F μ) (v : V) :
    ∃ μ : ProbabilityMeasure V, HasLimitingDistribution (fun y => F y + v) μ := by
  obtain ⟨μ, hμ⟩ := h
  exact ⟨_, hasLimitingDistribution_add_const hμ v⟩

theorem exists_hasLimitingLogDistribution_add_const {F : ℝ → V}
    (h : ∃ μ : ProbabilityMeasure V, HasLimitingLogDistribution F μ) (v : V) :
    ∃ μ : ProbabilityMeasure V, HasLimitingLogDistribution (fun x => F x + v) μ := by
  obtain ⟨μ, hμ⟩ := h
  exact ⟨_, hasLimitingLogDistribution_add_const hμ v⟩

end translate

end B2R

end ChebyshevBias
