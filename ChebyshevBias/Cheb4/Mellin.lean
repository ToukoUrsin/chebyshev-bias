/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Cheb4/Mellin.lean — the Mellin side of Chebyshev's sum (outline §4 (M), (E)); unconditional.

Main results (namespace ChebyshevBias.Cheb4):
* stmtMGF        : StmtMGF
* stmtMellin     : StmtMellin
* stmtLowEntire  : StmtLowEntire
* integrableOn_chebSum_cpow
-/
import Mathlib
import ChebyshevBias.Cheb4.Defs

set_option linter.all false

open MeasureTheory Filter Topology ProbabilityTheory

noncomputable section
namespace ChebyshevBias.Cheb4

namespace Mellin

/-- |χ₄(n)| ≤ 1. -/
theorem abs_chiR_le (n : ℕ) : |chiR n| ≤ 1 := by
  unfold chiR
  rcases ZMod.isQuadratic_χ₄ (n : ZMod 4) with h | h | h <;> rw [h] <;> norm_num

theorem exp_neg_div_eq (x : ℝ) (n : ℕ) : Real.exp (-(n : ℝ) / x) = Real.exp (-1 / x) ^ n := by
  rw [← Real.exp_nat_mul]; congr 1; ring

theorem exp_neg_inv_lt_one (x : ℝ) (hx : 0 < x) : Real.exp (-1 / x) < 1 := by
  have h : 0 < 1 / x := by positivity
  calc Real.exp (-1 / x) < Real.exp 0 := Real.exp_lt_exp.mpr (by rw [neg_div]; linarith)
    _ = 1 := Real.exp_zero

/-- the series defining chebSum converges for x > 0 (own copy of Sanity_summable). -/
theorem summable_term (x : ℝ) (hx : 0 < x) :
    Summable (fun p : Nat.Primes => chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)) := by
  have hr0 : 0 ≤ Real.exp (-1 / x) := (Real.exp_pos _).le
  have hg : Summable (fun p : Nat.Primes => Real.exp (-1 / x) ^ (p : ℕ)) :=
    (summable_geometric_of_lt_one hr0 (exp_neg_inv_lt_one x hx)).comp_injective
      Nat.Primes.coe_nat_injective
  refine Summable.of_norm_bounded hg (fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, exp_neg_div_eq, abs_of_nonneg (pow_nonneg hr0 _)]
  exact mul_le_of_le_one_left (pow_nonneg hr0 _) (abs_chiR_le _)

/-- |f(x)| ≤ x e^{-1/x} for all x > 0 (gives both |f(x)| ≤ x and the decay at 0). -/
theorem abs_chebSum_le (x : ℝ) (hx : 0 < x) : |chebSum x| ≤ x * Real.exp (-1 / x) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-1 / x) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.exp_pos _
  have hr1 : r < 1 := by rw [hr]; exact exp_neg_inv_lt_one x hx
  have hgeo := summable_geometric_of_lt_one hr0.le hr1
  have hinj : Function.Injective (fun p : Nat.Primes => (p : ℕ) - 2) := by
    intro p q h
    have hp := p.2.two_le
    have hq := q.2.two_le
    apply Nat.Primes.coe_nat_injective
    simp only at h
    omega
  have hg : Summable (fun p : Nat.Primes => r ^ ((p : ℕ) - 2)) := hgeo.comp_injective hinj
  have hle : ∑' p : Nat.Primes, r ^ ((p : ℕ) - 2) ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0.le hr1]
    exact tsum_comp_le_tsum_of_inj hgeo (fun n => pow_nonneg hr0.le n) hinj
  have hterm : ∀ p : Nat.Primes,
      ‖chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)‖ ≤ r ^ 2 * r ^ ((p : ℕ) - 2) := by
    intro p
    rw [Real.norm_eq_abs, abs_mul, exp_neg_div_eq, ← hr, abs_of_nonneg (pow_nonneg hr0.le _),
      ← pow_add, Nat.add_sub_cancel' p.2.two_le]
    exact mul_le_of_le_one_left (pow_nonneg hr0.le _) (abs_chiR_le _)
  have hsn : Summable (fun p : Nat.Primes => ‖chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hg.mul_left _)
  have h1 : |chebSum x| ≤ r ^ 2 * (1 - r)⁻¹ := by
    calc |chebSum x| = ‖chebSum x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' p : Nat.Primes, ‖chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)‖ := by
          unfold chebSum; exact norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' p : Nat.Primes, r ^ 2 * r ^ ((p : ℕ) - 2) :=
          hsn.tsum_le_tsum hterm (hg.mul_left _)
      _ = r ^ 2 * ∑' p : Nat.Primes, r ^ ((p : ℕ) - 2) := tsum_mul_left
      _ ≤ r ^ 2 * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hle (by positivity)
  have hE : 1 / x + 1 ≤ Real.exp (1 / x) := Real.add_one_le_exp _
  have hrE : r * Real.exp (1 / x) = 1 := by
    rw [hr, ← Real.exp_add, show -1 / x + 1 / x = 0 by ring, Real.exp_zero]
  have h4 : r * (1 + x) ≤ x := by
    have h5 : 1 + x ≤ x * Real.exp (1 / x) := by
      calc 1 + x = x * (1 / x + 1) := by rw [mul_add, mul_one_div_cancel hx.ne', mul_one]
        _ ≤ x * Real.exp (1 / x) := mul_le_mul_of_nonneg_left hE hx.le
    calc r * (1 + x) ≤ r * (x * Real.exp (1 / x)) := mul_le_mul_of_nonneg_left h5 hr0.le
      _ = x * (r * Real.exp (1 / x)) := by ring
      _ = x := by rw [hrE, mul_one]
  have h1r : 0 < 1 - r := by linarith
  have h6 : r ^ 2 * (1 - r)⁻¹ ≤ x * r := by
    rw [← div_eq_mul_inv, div_le_iff₀ h1r]
    nlinarith [mul_le_mul_of_nonneg_left h4 hr0.le]
  rw [← hr]
  exact h1.trans h6

theorem exp_neg_inv_le (N : ℕ) (x : ℝ) (hx : 0 < x) :
    Real.exp (-1 / x) ≤ (N.factorial : ℝ) * x ^ N := by
  have h := Real.pow_div_factorial_le_exp (x := 1 / x) (by positivity) N
  have hpos : 0 < (1 / x) ^ N / (N.factorial : ℝ) := by positivity
  rw [show -1 / x = -(1 / x) by ring, Real.exp_neg]
  calc (Real.exp (1 / x))⁻¹ ≤ ((1 / x) ^ N / (N.factorial : ℝ))⁻¹ := inv_anti₀ hpos h
    _ = (N.factorial : ℝ) * x ^ N := by
      rw [one_div, inv_pow, inv_div, div_inv_eq_mul]

/-- |f(x)| ≤ N!·x^{N+1} for every N and every x > 0 (N = 0: |f(x)| ≤ x). -/
theorem abs_chebSum_le_pow (N : ℕ) (x : ℝ) (hx : 0 < x) :
    |chebSum x| ≤ (N.factorial : ℝ) * x ^ (N + 1) := by
  calc |chebSum x| ≤ x * Real.exp (-1 / x) := abs_chebSum_le x hx
    _ ≤ x * ((N.factorial : ℝ) * x ^ N) :=
        mul_le_mul_of_nonneg_left (exp_neg_inv_le N x hx) hx.le
    _ = (N.factorial : ℝ) * x ^ (N + 1) := by ring

/-- chebSum is a.e.-strongly measurable on (0,∞). -/
theorem aesm_chebSum_real : AEStronglyMeasurable chebSum (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset Nat.Primes))
    (f := fun (S : Finset Nat.Primes) (x : ℝ) =>
      ∑ p ∈ S, chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)) (fun S => ?_) ?_
  · have : Measurable (fun x : ℝ => ∑ p ∈ S, chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)) := by
      fun_prop
    exact this.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (summable_term x hx).hasSum

theorem aesm_chebSum :
    AEStronglyMeasurable (fun x : ℝ => ((chebSum x : ℝ) : ℂ)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
  Complex.continuous_ofReal.comp_aestronglyMeasurable aesm_chebSum_real

theorem aesm_term (s : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
  aesm_chebSum.mul (Complex.measurable_ofReal.pow_const _).aestronglyMeasurable

/-- ‖f(x) x^{-s-1}‖ ≤ N!·x^{N − Re s} for x > 0. -/
theorem norm_term_le (N : ℕ) (s : ℂ) (x : ℝ) (hx : 0 < x) :
    ‖((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ (N.factorial : ℝ) * x ^ ((N : ℝ) - s.re) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (-s - 1).re = -s.re - 1 := by simp
  rw [hre]
  have hxp : 0 ≤ x ^ (-s.re - 1) := (Real.rpow_pos_of_pos hx _).le
  calc |chebSum x| * x ^ (-s.re - 1)
      ≤ ((N.factorial : ℝ) * x ^ (N + 1)) * x ^ (-s.re - 1) :=
        mul_le_mul_of_nonneg_right (abs_chebSum_le_pow N x hx) hxp
    _ = (N.factorial : ℝ) * x ^ ((N : ℝ) - s.re) := by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hx]
      congr 2; push_cast; ring

/-- Mellin transform of t ↦ f(1/t): Γ(s)·Σ_p χ₄(p) p^{-s}, for Re s > 1. -/
theorem hasSum_mellin_chebSum (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes =>
        Complex.Gamma s * ((chiR (p : ℕ) : ℝ) : ℂ) / ((((p : ℕ) : ℝ) : ℂ)) ^ s)
      (mellin (fun t : ℝ => ((chebSum t⁻¹ : ℝ) : ℂ)) s) := by
  refine hasSum_mellin (a := fun p : Nat.Primes => ((chiR (p : ℕ) : ℝ) : ℂ))
    (p := fun p : Nat.Primes => ((p : ℕ) : ℝ))
    (fun p => Or.inr (by exact_mod_cast p.2.pos)) (by linarith) (fun t ht => ?_) ?_
  · have h := (summable_term t⁻¹ (inv_pos.mpr ht)).hasSum
    have h2 : HasSum (fun p : Nat.Primes =>
        ((chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / t⁻¹) : ℝ) : ℂ)) ((chebSum t⁻¹ : ℝ) : ℂ) :=
      Complex.hasSum_ofReal.mpr h
    convert h2 using 1
    funext p
    push_cast
    rw [div_inv_eq_mul]
  · refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
      (Nat.Primes.summable_rpow.mpr (by linarith : -s.re < -1))
    beta_reduce
    rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
    gcongr
    exact abs_chiR_le _

end Mellin

/-- integrability of f(x) x^{-s-1} on (0, x₀], for every s. -/
theorem integrableOn_chebSum_cpow (x₀ : ℝ) (hx₀ : 0 < x₀) (s : ℂ) :
    IntegrableOn (fun x : ℝ => ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioc 0 x₀) := by
  obtain ⟨N, hN⟩ := exists_nat_ge s.re
  have hm : AEStronglyMeasurable (fun x : ℝ => ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioc 0 x₀)) :=
    (Mellin.aesm_term s).mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)
  refine ⟨hm, HasFiniteIntegral.restrict_of_bounded
    ((N.factorial : ℝ) * x₀ ^ ((N : ℝ) - s.re)) measure_Ioc_lt_top ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  refine (Mellin.norm_term_le N s x hx.1).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hx.2 (by linarith)) (by positivity)

/-- integrability of f(x) x^{-s-1} on (0, ∞), for Re s > 1. -/
theorem integrableOn_chebSum_cpow_Ioi (s : ℂ) (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union (integrableOn_chebSum_cpow 1 one_pos s) ?_
  have hm := (Mellin.aesm_term s).mono_measure
    (Measure.restrict_mono (Set.Ioi_subset_Ioi (zero_le_one' ℝ)) le_rfl)
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) one_pos) hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := lt_trans one_pos hx
  refine (Mellin.norm_term_le 0 s x hx0).trans (le_of_eq ?_)
  simp

/-- **(M)** ∫₀^∞ f(x) x^{−s−1} dx = Γ(s) P(s) for Re s > 1. -/
theorem stmtMellin : StmtMellin := by
  intro s hs
  refine ⟨integrableOn_chebSum_cpow_Ioi s hs, ?_⟩
  have h1 := (Mellin.hasSum_mellin_chebSum s hs).tsum_eq
  have h2 : mellin (fun t : ℝ => ((chebSum t⁻¹ : ℝ) : ℂ)) s
      = mellin (fun x : ℝ => ((chebSum x : ℝ) : ℂ)) (-s) :=
    mellin_comp_inv (fun x : ℝ => ((chebSum x : ℝ) : ℂ)) s
  have h3 : mellin (fun x : ℝ => ((chebSum x : ℝ) : ℂ)) (-s)
      = ∫ x in Set.Ioi (0 : ℝ), ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    beta_reduce
    rw [smul_eq_mul, mul_comm]
  rw [← h3, ← h2, ← h1]
  unfold primeDir
  rw [← tsum_mul_left]
  refine tsum_congr (fun p => ?_)
  rw [Complex.cpow_neg, Complex.ofReal_natCast]
  ring

/-- **(E)** the part of the transform over (0, x₀] is entire. -/
theorem stmtLowEntire : StmtLowEntire := by
  intro x₀ hx₀
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ,
      g = (Set.Ioc 0 x₀).indicator (fun x : ℝ => ((chebSum x : ℝ) : ℂ)) := ⟨_, rfl⟩
  have hfun : (fun s : ℂ => ∫ x in Set.Ioc (0 : ℝ) x₀, ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      = fun s : ℂ => mellin g (-s) := by
    funext s
    rw [mellin]
    have h : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • g t
        = (Set.Ioc 0 x₀).indicator
            (fun x : ℝ => ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) t := by
      intro t
      by_cases ht : t ∈ Set.Ioc 0 x₀
      · rw [hg, Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_comm]
      · rw [hg, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
    simp_rw [h]
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
  rw [hfun]
  intro s
  have hloc : LocallyIntegrableOn g (Set.Ioi 0) := by
    have hi : Integrable g := by
      rw [hg, integrable_indicator_iff measurableSet_Ioc]
      refine (integrableOn_chebSum_cpow x₀ hx₀ (-1)).congr_fun (fun x hx => ?_) measurableSet_Ioc
      simp
    exact hi.locallyIntegrable.locallyIntegrableOn _
  have hgle : ∀ t : ℝ, ‖g t‖ ≤ |chebSum t| := by
    intro t
    by_cases ht : t ∈ Set.Ioc 0 x₀
    · rw [hg, Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs]
    · rw [hg, Set.indicator_of_notMem ht, norm_zero]; exact abs_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt s.re
  have htop : g =O[atTop] (fun x : ℝ => x ^ (-(-s.re + 1))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop x₀] with x hx
    have h0 : g x = 0 := by
      rw [hg]; exact Set.indicator_of_notMem (fun h : x ∈ Set.Ioc 0 x₀ => absurd h.2 (not_le.mpr hx)) _
    rw [h0, norm_zero]; positivity
  have hbot : g =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(-((N : ℝ) + 1)))) := by
    refine Asymptotics.IsBigO.of_bound (N.factorial : ℝ) ?_
    refine eventually_nhdsWithin_of_forall (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    rw [neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_pos_of_pos hx0 _).le]
    refine (hgle x).trans ?_
    have h := Mellin.abs_chebSum_le_pow N x hx0
    rwa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at h
  have hd : DifferentiableAt ℂ (mellin g) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow hloc htop (by rw [Complex.neg_re]; linarith) hbot
      (by rw [Complex.neg_re]; linarith)
  exact hd.comp s (differentiable_neg s)

/-- the withDensity measure lMeas vs the explicit integral. -/
theorem stmtMGF : StmtMGF := by
  intro A x₀ s hx₀ hA hpos
  have hd : Measurable (fun x : ℝ => ENNReal.ofReal (A x / x)) :=
    (hA.div measurable_id).ennreal_ofReal
  unfold complexMGF lMeas
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx1 : 1 < x := lt_of_le_of_lt hx₀ hx
  have hx0 : 0 < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  beta_reduce
  rw [ENNReal.toReal_ofReal (div_nonneg (hpos x hx) hx0.le), Complex.real_smul]
  have hlX : lX x = -Real.log x := by unfold lX; rw [max_eq_left hx1.le]
  have he : Complex.exp (s * ((lX x : ℝ) : ℂ)) = (x : ℂ) ^ (-s) := by
    rw [hlX, Complex.cpow_def_of_ne_zero hxc, ← Complex.ofReal_log hx0.le]
    congr 1; push_cast; ring
  rw [he, Complex.cpow_sub _ _ hxc, Complex.cpow_one]
  push_cast
  ring

end ChebyshevBias.Cheb4

#print axioms ChebyshevBias.Cheb4.stmtMGF
#print axioms ChebyshevBias.Cheb4.stmtMellin
#print axioms ChebyshevBias.Cheb4.stmtLowEntire
#print axioms ChebyshevBias.Cheb4.integrableOn_chebSum_cpow
#print axioms ChebyshevBias.Cheb4.integrableOn_chebSum_cpow_Ioi
