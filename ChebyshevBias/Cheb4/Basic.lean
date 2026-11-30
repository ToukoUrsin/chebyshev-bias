/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Cheb4/Basic.lean — sanity statements and regularity of Chebyshev's sum (outline §3, §4 Setup).

Main results (namespace ChebyshevBias.Cheb4):
  sanity_chi4 : Sanity_chi4, sanity_summable : Sanity_summable, sanity_lit : Sanity_lit,
  sanity_bound : Sanity_bound, sanity_zeroForm : Sanity_zeroForm, sanity_GRH : Sanity_GRH,
  abs_chiR_le_one, chiR_two, continuousOn_chebSum, measurable_chebSum, chebSum_decay_zero.
Helpers (namespace ChebyshevBias.Cheb4.Basic): chiR_eq_if, abs_chiR_of_odd, chiR_eq_neg_one_pow,
  exp_neg_div, summable_exp_primes, norm_term_le, abs_chebSum_le, not_summable_of_nonpos,
  chebSum_of_nonpos, continuousOn_chebSum_Ioo.
Unconditional: no axiom is used.
-/
import ChebyshevBias.Cheb4.Defs
import ChebyshevBias.Race4.Chi4

set_option linter.all false

open MeasureTheory Filter Topology

noncomputable section
namespace ChebyshevBias.Cheb4

open ChebyshevBias.Race4 Zeta23 Zeta23.ThmE

/-! ## values of χ₄ -/

theorem Basic.chiR_eq_if (n : ℕ) :
    chiR n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  unfold chiR
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

theorem abs_chiR_le_one (n : ℕ) : |chiR n| ≤ 1 := by
  rw [Basic.chiR_eq_if]
  split_ifs <;> simp

theorem chiR_two : chiR 2 = 0 := by
  rw [Basic.chiR_eq_if]
  simp

namespace Basic

theorem abs_chiR_of_odd {n : ℕ} (h : n % 2 = 1) : |chiR n| = 1 := by
  rw [chiR_eq_if]
  have h0 : ¬ n % 2 = 0 := by omega
  rw [if_neg h0]
  split_ifs <;> simp

theorem chiR_eq_neg_one_pow {n : ℕ} (h : n % 2 = 1) : chiR n = (-1 : ℝ) ^ (n / 2) := by
  unfold chiR
  rw [ZMod.χ₄_eq_neg_one_pow h]
  simp

/-! ## the geometric majorant -/

/-- e^{-n/x} = (e^{-1/x})^n. -/
theorem exp_neg_div (x : ℝ) (n : ℕ) : Real.exp (-(n : ℝ) / x) = Real.exp (-1 / x) ^ n := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem r_pos (x : ℝ) : 0 < Real.exp (-1 / x) := Real.exp_pos _

theorem r_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-1 / x) < 1 := by
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) hx

theorem r_mul_le {x : ℝ} (hx : 0 < x) : Real.exp (-1 / x) * (1 + 1 / x) ≤ 1 := by
  have h1 : 1 / x + 1 ≤ Real.exp (1 / x) := Real.add_one_le_exp _
  have h2 : Real.exp (-1 / x) * Real.exp (1 / x) = 1 := by
    rw [← Real.exp_add]
    have : -1 / x + 1 / x = 0 := by ring
    rw [this, Real.exp_zero]
  calc Real.exp (-1 / x) * (1 + 1 / x) ≤ Real.exp (-1 / x) * Real.exp (1 / x) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = 1 := h2

/-- Σ_p e^{-p/x} converges for x > 0. -/
theorem summable_exp_primes {x : ℝ} (hx : 0 < x) :
    Summable (fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / x)) := by
  have h : Summable (fun n : ℕ => Real.exp (-(n : ℝ) / x)) := by
    simp_rw [exp_neg_div]
    exact summable_geometric_of_lt_one (r_pos x).le (r_lt_one hx)
  exact h.comp_injective Nat.Primes.coe_nat_injective

theorem norm_term_le (x : ℝ) (p : Nat.Primes) :
    ‖chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)‖ ≤ Real.exp (-((p : ℕ) : ℝ) / x) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_chiR_le_one _)

/-- the majorant (e^{-1/x})^n for n ≥ 3, 0 below. -/
def maj (x : ℝ) (n : ℕ) : ℝ := if n < 3 then 0 else Real.exp (-1 / x) ^ n

theorem maj_nonneg (x : ℝ) (n : ℕ) : 0 ≤ maj x n := by
  unfold maj
  split_ifs
  · exact le_rfl
  · exact pow_nonneg (r_pos x).le _

theorem maj_le (x : ℝ) (n : ℕ) : maj x n ≤ Real.exp (-1 / x) ^ n := by
  unfold maj
  split_ifs
  · exact pow_nonneg (r_pos x).le _
  · exact le_rfl

theorem summable_maj {x : ℝ} (hx : 0 < x) : Summable (maj x) :=
  Summable.of_nonneg_of_le (maj_nonneg x) (maj_le x)
    (summable_geometric_of_lt_one (r_pos x).le (r_lt_one hx))

theorem tsum_maj {x : ℝ} (hx : 0 < x) :
    ∑' n, maj x n = Real.exp (-1 / x) ^ 3 / (1 - Real.exp (-1 / x)) := by
  have h := (summable_maj hx).sum_add_tsum_nat_add 3
  rw [← h]
  have h0 : ∑ i ∈ Finset.range 3, maj x i = 0 :=
    Finset.sum_eq_zero fun i hi => if_pos (Finset.mem_range.1 hi)
  have h1 : ∀ i : ℕ, maj x (i + 3) = Real.exp (-1 / x) ^ 3 * Real.exp (-1 / x) ^ i := by
    intro i
    unfold maj
    rw [if_neg (by omega)]
    ring
  rw [h0, zero_add, tsum_congr h1, tsum_mul_left,
    tsum_geometric_of_lt_one (r_pos x).le (r_lt_one hx)]
  exact (div_eq_mul_inv _ _).symm

theorem norm_term_le_maj (x : ℝ) (p : Nat.Primes) :
    ‖chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)‖ ≤ maj x (p : ℕ) := by
  rcases p.2.eq_two_or_odd with h2 | hodd
  · rw [h2, chiR_two, zero_mul, norm_zero]
    exact maj_nonneg _ _
  · have h3 : ¬ (p : ℕ) < 3 := by
      have := p.2.two_le
      omega
    unfold maj
    rw [if_neg h3, ← exp_neg_div]
    exact norm_term_le x p

/-- |f(x)| ≤ Σ_{n ≥ 3} e^{-n/x} = r³/(1−r), r = e^{-1/x}, for every x > 0. -/
theorem abs_chebSum_le {x : ℝ} (hx : 0 < x) :
    |chebSum x| ≤ Real.exp (-1 / x) ^ 3 / (1 - Real.exp (-1 / x)) := by
  have hs : Summable (fun p : Nat.Primes => maj x (p : ℕ)) :=
    (summable_maj hx).comp_injective Nat.Primes.coe_nat_injective
  have h1 : ‖∑' p : Nat.Primes, chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)‖
      ≤ ∑' p : Nat.Primes, maj x (p : ℕ) :=
    tsum_of_norm_bounded hs.hasSum (norm_term_le_maj x)
  have h2 : ∑' p : Nat.Primes, maj x (p : ℕ) ≤ ∑' n, maj x n :=
    tsum_comp_le_tsum_of_inj (summable_maj hx) (maj_nonneg x) Nat.Primes.coe_nat_injective
  rw [tsum_maj hx] at h2
  unfold chebSum
  rw [← Real.norm_eq_abs]
  exact h1.trans h2

/-! ## x ≤ 0: the series is not summable, so chebSum x = 0 -/

theorem not_summable_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    ¬ Summable (fun p : Nat.Primes => chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)) := by
  intro hs
  have h1 := hs.tendsto_cofinite_zero.eventually (Metric.ball_mem_nhds 0 zero_lt_one)
  rw [Filter.eventually_cofinite] at h1
  have hsub : ({(⟨2, Nat.prime_two⟩ : Nat.Primes)} : Set Nat.Primes)ᶜ ⊆
      {p : Nat.Primes | ¬ (chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)) ∈ Metric.ball (0 : ℝ) 1} := by
    intro p hp
    have hp2 : (p : ℕ) ≠ 2 := fun h => hp (Subtype.ext h)
    have hodd : (p : ℕ) % 2 = 1 := p.2.eq_two_or_odd.resolve_left hp2
    show ¬ (chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)) ∈ Metric.ball (0 : ℝ) 1
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_chiR_of_odd hodd, one_mul,
      abs_of_pos (Real.exp_pos _), not_lt]
    exact Real.one_le_exp (div_nonneg_of_nonpos (neg_nonpos.2 (Nat.cast_nonneg _)) hx)
  exact (Set.finite_singleton _).infinite_compl (h1.subset hsub)

theorem chebSum_of_nonpos {x : ℝ} (hx : x ≤ 0) : chebSum x = 0 :=
  tsum_eq_zero_of_not_summable (not_summable_of_nonpos hx)

/-! ## continuity -/

theorem continuousOn_chebSum_Ioo {M : ℝ} (hM : 0 < M) : ContinuousOn chebSum (Set.Ioo 0 M) := by
  show ContinuousOn (fun x : ℝ => ∑' p : Nat.Primes, chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x))
    (Set.Ioo 0 M)
  refine continuousOn_tsum (u := fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / M))
    (fun p => ?_) (summable_exp_primes hM) (fun p x hx => ?_)
  · exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (ContinuousOn.div₀ continuousOn_const continuousOn_id (fun x hx => hx.1.ne')))
  · refine (norm_term_le x p).trans (Real.exp_le_exp.2 ?_)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hx.1 hx.2.le

end Basic

open Basic

/-! ## the interface statements -/

theorem sanity_chi4 : Sanity_chi4 := fun n => by
  rw [chi4_natCast]
  unfold chiR
  exact (Complex.ofReal_intCast _).symm

theorem sanity_summable : Sanity_summable := fun x hx =>
  (summable_exp_primes hx).of_norm_bounded (fun p => norm_term_le x p)

theorem sanity_bound : Sanity_bound := by
  intro x hx
  refine (abs_chebSum_le hx).trans ?_
  have hr0 := r_pos x
  have hr1 := r_lt_one hx
  have hrx := r_mul_le hx
  set r := Real.exp (-1 / x) with hr
  have h2 : r * (x + 1) ≤ x := by
    have h := mul_le_mul_of_nonneg_right hrx hx.le
    have e : r * (1 + 1 / x) * x = r * (x + 1) := by
      rw [mul_assoc, add_mul, one_mul, one_div, inv_mul_cancel₀ hx.ne']
    linarith
  have h3 : r ^ 3 ≤ r := pow_le_of_le_one hr0.le hr1.le (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem continuousOn_chebSum : ContinuousOn chebSum (Set.Ioi 0) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  exact ((continuousOn_chebSum_Ioo (M := x + 1) (by linarith)).continuousAt
    (Ioo_mem_nhds hx0 (by linarith))).continuousWithinAt

theorem measurable_chebSum : Measurable chebSum := by
  refine measurable_of_restrict_of_restrict_compl (s := Set.Ioi 0) measurableSet_Ioi ?_ ?_
  · exact (continuousOn_iff_continuous_domRestrict.1 continuousOn_chebSum).measurable
  · have h : (Set.Ioi (0 : ℝ))ᶜ.domRestrict chebSum = fun _ => 0 := by
      funext y
      have hy : ¬ (0 : ℝ) < y.1 := y.2
      exact chebSum_of_nonpos (not_lt.1 hy)
    rw [h]
    exact measurable_const

/-- f(x) = O(e^{-3/x}) as x → 0+ (constant 2; the sharp constant is not claimed). -/
theorem chebSum_decay_zero : ∀ x : ℝ, 0 < x → x ≤ 1 → |chebSum x| ≤ 2 * Real.exp (-3 / x) := by
  intro x hx hx1
  refine (abs_chebSum_le hx).trans ?_
  have e3 : Real.exp (-3 / x) = Real.exp (-1 / x) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e3]
  have hr0 := r_pos x
  have hrx := r_mul_le hx
  have h1x : 1 ≤ 1 / x := one_le_one_div hx hx1
  set r := Real.exp (-1 / x) with hr
  have hhalf : r ≤ 1 / 2 := by
    nlinarith [mul_nonneg hr0.le (sub_nonneg.2 h1x)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (pow_pos hr0 3).le (by linarith : (0 : ℝ) ≤ 1 - 2 * r)]

theorem sanity_lit : Sanity_lit := by
  intro x
  unfold chebSum chebSumLit
  refine tsum_congr fun p => ?_
  rcases p.2.eq_two_or_odd with h2 | hodd
  · have h : ¬ 2 < (p : ℕ) := by omega
    rw [if_neg h, h2, chiR_two, zero_mul]
  · have h3 : 2 < (p : ℕ) := by
      have := p.2.two_le
      omega
    have e : ((p : ℕ) - 1) / 2 = (p : ℕ) / 2 := by omega
    rw [if_pos h3, e, chiR_eq_neg_one_pow hodd]

theorem sanity_zeroForm : Sanity_zeroForm := by
  unfold Sanity_zeroForm ChebAssertion
  constructor
  · intro h
    have h2 := h.comp (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
    refine Filter.Tendsto.congr (fun x => ?_) h2
    simp [Function.comp]
  · intro h
    have h2 := h.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    refine Filter.Tendsto.congr (fun t => ?_) h2
    simp [Function.comp, one_div]

theorem sanity_GRH : Sanity_GRH := by
  unfold Sanity_GRH
  constructor
  · intro h s hs hz
    by_cases h1 : 1 ≤ s.re
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4 (Or.inl chi4_ne_one) h1 hz
    · have := h s (by linarith) (not_le.1 h1) hz
      linarith
  · intro h s h0 h1 hz
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : s ∈ (Z4 chi4_isPrimitive).carrier :=
        (mem_Z4 chi4_isPrimitive s).2 ⟨hz, h0, h1⟩
      have hr := (mem_Z4 chi4_isPrimitive _).1 ((Z4 chi4_isPrimitive).reflect_mem s hmem)
      have hre : (reflect s).re = 1 - s.re := by simp [reflect]
      exact h (reflect s) (by rw [hre]; linarith) hr.1
    · exact h s hgt hz

end ChebyshevBias.Cheb4

#print axioms ChebyshevBias.Cheb4.sanity_chi4
#print axioms ChebyshevBias.Cheb4.sanity_summable
#print axioms ChebyshevBias.Cheb4.sanity_lit
#print axioms ChebyshevBias.Cheb4.sanity_bound
#print axioms ChebyshevBias.Cheb4.sanity_zeroForm
#print axioms ChebyshevBias.Cheb4.sanity_GRH
#print axioms ChebyshevBias.Cheb4.continuousOn_chebSum
#print axioms ChebyshevBias.Cheb4.measurable_chebSum
#print axioms ChebyshevBias.Cheb4.chebSum_decay_zero
#print axioms ChebyshevBias.Cheb4.abs_chiR_le_one
#print axioms ChebyshevBias.Cheb4.chiR_two
