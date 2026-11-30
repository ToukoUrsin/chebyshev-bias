/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Race4/PrimePowers.lean — outline §4.7 (G2, G2-lite) and sanity lemma S4.

* `piHalf_sub` (S4): π_{1/2}(x;4,1) − π_{1/2}(x;4,3) = Σ_{p ≤ x} χ₄(p) p^{-1/2}.
* `piChi_decomp`: Π(x) = (π_{1/2}(x;4,1) − π_{1/2}(x;4,3)) + ½ Σ_{2<p≤√x} 1/p + Σ_{n ≤ x} rest(n),
  where rest is the summand of Π on prime powers p^k, k ≥ 3.
* `g2_lite` (G2-lite, unconditional, no Mertens): the difference of Π(x) − (π_{1/2}(x;4,1) − π_{1/2}(x;4,3))
  to ½ Σ_{2<p≤√x} 1/p is a constant + O(x^{-1/12}).
* `tendsto_piChi_sub` (unconditional): Π(x) − (π_{1/2}(x;4,1) − π_{1/2}(x;4,3)) → +∞.
* `g2 (hG1 : StmtG1) : StmtG2` (G2).
-/
import ChebyshevBias.Race4.Defs

set_option linter.all false

open MeasureTheory Filter Topology Real

noncomputable section
namespace ChebyshevBias.Race4.PrimePowers

/-- the summand of `PiChi`. -/
def term (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * (ZMod.χ₄ (n : ZMod 4) : ℝ) / (Real.sqrt n * Real.log n)

lemma piChi_eq (x : ℝ) : PiChi x = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, term n := rfl

/-- "n is the square of a prime". -/
def IsPrimeSq (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ n = p ^ 2

/-- the summand on primes. -/
def prPart (n : ℕ) : ℝ := if n.Prime then term n else 0

open Classical in
/-- the summand on squares of primes. -/
def sqPart (n : ℕ) : ℝ := if IsPrimeSq n then term n else 0

open Classical in
/-- the summand on everything else (non-zero only on prime powers p^k, k ≥ 3). -/
def rest (n : ℕ) : ℝ := if n.Prime ∨ IsPrimeSq n then 0 else term n

lemma term_split (n : ℕ) : term n = prPart n + sqPart n + rest n := by
  unfold prPart sqPart rest
  by_cases hp : n.Prime
  · by_cases hs : IsPrimeSq n
    · obtain ⟨p, _, rfl⟩ := hs
      exact absurd hp (Nat.Prime.not_prime_pow (le_refl 2))
    · simp [hp, hs]
  · by_cases hs : IsPrimeSq n
    · simp [hp, hs]
    · simp [hp, hs]

lemma term_prime {p : ℕ} (hp : p.Prime) :
    term p = (ZMod.χ₄ (p : ZMod 4) : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold term
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog : 0 < Real.log p := Real.log_pos (by linarith)
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow,
    mul_comm (Real.log (p : ℝ)), mul_div_mul_right _ _ hlog.ne', div_eq_mul_inv]

lemma term_prime_sq {p : ℕ} (hp : p.Prime) :
    term (p ^ 2) = if p = 2 then 0 else 1 / (2 * (p : ℝ)) := by
  unfold term
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 0 < Real.log p := Real.log_pos (by linarith)
  have hchi : ((ZMod.χ₄ (((p ^ 2 : ℕ)) : ZMod 4) : ℤ) : ℝ) = if p = 2 then 0 else 1 := by
    rw [Nat.cast_pow, map_pow, ZMod.χ₄_nat_eq_if_mod_four]
    rcases hp.eq_two_or_odd with h | h
    · subst h; simp
    · have h2 : p ≠ 2 := by rintro rfl; omega
      have h20 : ¬ p % 2 = 0 := by omega
      rw [if_neg h20, if_neg h2]
      split_ifs <;> norm_num
  rw [hchi, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.sqrt_sq hp0.le, Real.log_pow]
  split_ifs with h
  · simp
  · push_cast
    field_simp

/-- S4: the weighted race difference is the χ₄-twisted prime sum. -/
theorem _root_.ChebyshevBias.Race4.piHalf_sub (x : ℝ) : piHalf x 4 1 - piHalf x 4 3
    = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
        (ZMod.χ₄ (p : ZMod 4) : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold piHalf
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have key : ∀ a : ZMod 4,
      (ZMod.χ₄ a : ℤ) = (if a = 1 then 1 else 0) - (if a = 3 then 1 else 0) := by decide
  by_cases hp : p.Prime
  · simp only [hp, true_and, if_true]
    rw [key]
    push_cast
    split_ifs <;> simp
  · simp [hp]

lemma sum_prPart (N : ℕ) : ∑ n ∈ Finset.Icc 2 N, prPart n
    = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (ZMod.χ₄ (p : ZMod 4) : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Finset.sum_filter]
  have h1 : ∑ n ∈ Finset.Icc 2 N, prPart n = ∑ n ∈ Finset.Icc 1 N, prPart n := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by norm_num)) fun n hn hn' => ?_
    have : n = 1 := by simp only [Finset.mem_Icc] at hn hn'; omega
    subst this; simp [prPart, Nat.not_prime_one]
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold prPart
  split_ifs with hp
  · exact term_prime hp
  · rfl

lemma sum_sqPart (x : ℝ) (hx : 0 ≤ x) : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, sqPart n
    = ∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
        (if p = 2 then 0 else 1 / (2 * (p : ℝ))) := by
  classical
  have hset : (Finset.Icc 2 ⌊x⌋₊).filter IsPrimeSq
      = ((Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime).image (fun p => p ^ 2) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h2, hn⟩, p, hp, rfl⟩
      refine ⟨p, ⟨⟨hp.one_le, ?_⟩, hp⟩, rfl⟩
      rw [Nat.le_floor_iff (Real.sqrt_nonneg x)]
      rw [Nat.le_floor_iff hx] at hn
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast hn
    · rintro ⟨p, ⟨⟨h1, hp⟩, hpp⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, p, hpp, rfl⟩
      · have := hpp.two_le; nlinarith
      · rw [Nat.le_floor_iff hx]
        rw [Nat.le_floor_iff (Real.sqrt_nonneg x)] at hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        have := (Real.le_sqrt' hp0).1 hp
        exact_mod_cast this
  have h1 : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, sqPart n
      = ∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter IsPrimeSq, term n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold sqPart
    split_ifs <;> rfl
  rw [h1, hset, Finset.sum_image (fun a _ b _ h => Nat.pow_left_injective (by norm_num) h)]
  exact Finset.sum_congr rfl fun p hp => term_prime_sq (Finset.mem_filter.1 hp).2

/-- Σ_{2 < p ≤ M} 1/p. -/
def oddPrimeRecip (M : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 M).filter (fun p : ℕ => p.Prime ∧ p ≠ 2), 1 / (p : ℝ)

lemma sum_sq_eq (M : ℕ) :
    ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (if p = 2 then 0 else 1 / (2 * (p : ℝ)))
      = (1 / 2) * oddPrimeRecip M := by
  unfold oddPrimeRecip
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · by_cases h2 : p = 2
    · subst h2; simp
    · rw [if_pos hp, if_neg h2, if_pos ⟨hp, h2⟩]; ring
  · rw [if_neg hp, if_neg (fun h => hp h.1)]; ring

lemma oddPrimeRecip_eq (M : ℕ) : oddPrimeRecip M
    = (∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, 1 / (p : ℝ)) - (if 2 ≤ M then 1 / 2 else 0) := by
  unfold oddPrimeRecip
  have h : ∀ p : ℕ, (if p.Prime ∧ p ≠ 2 then 1 / (p : ℝ) else 0)
      = (if p.Prime then 1 / (p : ℝ) else 0) - (if p = 2 then 1 / (2 : ℝ) else 0) := by
    intro p
    by_cases h2 : p = 2
    · subst h2; simp [Nat.prime_two]
    · simp [h2]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_congr rfl (fun p _ => h p),
    Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [Finset.mem_Icc]

/-- the decomposition of Π by the exponent of the prime power. -/
theorem piChi_decomp (x : ℝ) (hx : 0 ≤ x) : PiChi x = (piHalf x 4 1 - piHalf x 4 3)
    + (1 / 2) * oddPrimeRecip ⌊Real.sqrt x⌋₊ + ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, rest n := by
  rw [piChi_eq, Finset.sum_congr rfl (fun n _ => term_split n), Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_prPart, sum_sqPart x hx, sum_sq_eq, piHalf_sub]

/-! ### the prime powers p^k, k ≥ 3 -/

lemma abs_term_le {n : ℕ} (hn : 2 ≤ n) : |term n| ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold term
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hchi : |((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ)| ≤ 1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> norm_num
  rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, abs_div, abs_mul,
    abs_of_pos (mul_pos hsq hlog), abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    div_le_iff₀ (mul_pos hsq hlog)]
  calc ArithmeticFunction.vonMangoldt n * |((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ)|
      ≤ Real.log n * 1 :=
        mul_le_mul ArithmeticFunction.vonMangoldt_le_log hchi (abs_nonneg _) hlog.le
    _ = (Real.sqrt n)⁻¹ * (Real.sqrt n * Real.log n) := by field_simp

/-- weight: |rest n| · n^{1/12}. -/
def W (n : ℕ) : ℝ := |rest n| * (n : ℝ) ^ ((1 / 12 : ℝ))

lemma W_nonneg (n : ℕ) : 0 ≤ W n :=
  mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma W_le {n : ℕ} (hn : 2 ≤ n) : W n ≤ (n : ℝ) ^ (-(5 / 12 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : |rest n| ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold rest; split_ifs
    · simpa using Real.rpow_nonneg hn0.le _
    · exact abs_term_le hn
  calc W n ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ ((1 / 12 : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn0.le _)
    _ = (n : ℝ) ^ (-(5 / 12 : ℝ)) := by rw [← Real.rpow_add hn0]; norm_num

lemma rest_ne_zero {n : ℕ} (h : rest n ≠ 0) :
    ∃ p : Nat.Primes, ∃ j : ℕ, (p : ℕ) ^ (j + 3) = n := by
  unfold rest at h
  split_ifs at h with hc
  · exact absurd rfl h
  · push Not at hc
    have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by
      intro h0; apply h; simp [term, h0]
    obtain ⟨p, k, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff n).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
    have hk1 : k ≠ 1 := by rintro rfl; exact hc.1 (by simpa using hp)
    have hk2 : k ≠ 2 := by rintro rfl; exact hc.2 ⟨p, hp, rfl⟩
    refine ⟨⟨p, hp⟩, k - 3, ?_⟩
    show p ^ (k - 3 + 3) = p ^ k
    congr 1; omega

lemma summable_W : Summable W := by
  let φ : Nat.Primes × ℕ → ℕ := fun x => (x.1 : ℕ) ^ (x.2 + 3)
  have hφ : Function.Injective φ := by
    rintro ⟨p, j⟩ ⟨q, i⟩ h
    have := Nat.Prime.pow_inj p.2 q.2 (m := j + 2) (n := i + 2) h
    refine Prod.ext (Subtype.ext this.1) ?_
    simpa using this.2
  have hc0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(5 / 12 : ℝ)) := by positivity
  have hc1 : (2 : ℝ) ^ (-(5 / 12 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hG : Summable (fun x : Nat.Primes × ℕ =>
      ((x.1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) * ((2 : ℝ) ^ (-(5 / 12 : ℝ))) ^ x.2) :=
    Summable.mul_of_nonneg (Nat.Primes.summable_rpow.2 (by norm_num))
      (summable_geometric_of_lt_one hc0 hc1) (fun p => by positivity) (fun k => by positivity)
  have hcomp : Summable (W ∘ φ) := by
    refine Summable.of_nonneg_of_le (fun x => W_nonneg _) (fun x => ?_) hG
    obtain ⟨p, j⟩ := x
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have hn : 2 ≤ (p : ℕ) ^ (j + 3) := le_trans p.2.two_le (Nat.le_self_pow (by omega) _)
    refine (W_le hn).trans ?_
    show ((((p : ℕ) ^ (j + 3) : ℕ)) : ℝ) ^ (-(5 / 12 : ℝ))
      ≤ ((p : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) * ((2 : ℝ) ^ (-(5 / 12 : ℝ))) ^ j
    have e3 : (((p : ℕ) : ℝ) ^ (-(5 / 12 : ℝ))) ^ 3 = ((p : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
    rw [Nat.cast_pow, ← Real.rpow_pow_comm hp0.le, pow_add, mul_comm, e3]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hp0.le _)
    apply pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _)
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
  refine (Function.Injective.summable_iff hφ fun n hn => ?_).1 hcomp
  by_contra h
  apply hn
  have hr : rest n ≠ 0 := by
    intro h0; apply h; simp [W, h0]
  obtain ⟨p, j, rfl⟩ := rest_ne_zero hr
  exact ⟨(p, j), rfl⟩

lemma rest_small (n : ℕ) (hn : n < 2) : rest n = 0 := by
  interval_cases n <;> simp [rest, term]

lemma abs_rest_le_W (n : ℕ) : |rest n| ≤ W n := by
  unfold W
  rcases Nat.lt_or_ge n 2 with h | h
  · rw [rest_small n h]; simp
  · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 / 12 : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    nlinarith [abs_nonneg (rest n)]

lemma summable_rest : Summable rest :=
  Summable.of_norm_bounded summable_W (fun n => by simpa using abs_rest_le_W n)

lemma rest_tail (x : ℝ) (hx : 2 ≤ x) :
    |(∑ n ∈ Finset.Icc 2 ⌊x⌋₊, rest n) - ∑' n, rest n| ≤ (∑' n, W n) * x ^ (-(1 / 12 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have h1 : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, rest n = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), rest n := by
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
    · simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
    · apply rest_small; simp only [Finset.mem_Icc, Finset.mem_range] at hn hn'; omega
  have h2 := summable_rest.sum_add_tsum_nat_add (⌊x⌋₊ + 1)
  have hW2 := summable_W.sum_add_tsum_nat_add (⌊x⌋₊ + 1)
  have hWk : Summable (fun i => W (i + (⌊x⌋₊ + 1))) :=
    (summable_nat_add_iff (⌊x⌋₊ + 1)).2 summable_W
  have hb : ∀ i : ℕ, |rest (i + (⌊x⌋₊ + 1))| ≤ x ^ (-(1 / 12 : ℝ)) * W (i + (⌊x⌋₊ + 1)) := by
    intro i
    have hxn : x ≤ ((i + (⌊x⌋₊ + 1) : ℕ) : ℝ) := by
      have h := Nat.lt_floor_add_one x
      have h' : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      push_cast; linarith
    generalize i + (⌊x⌋₊ + 1) = n at hxn ⊢
    have hn0 : (0 : ℝ) < n := by linarith
    have e : |rest n| = W n * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
      unfold W; rw [mul_assoc, ← Real.rpow_add hn0]; norm_num
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx0 hxn (by norm_num)) (W_nonneg n)
  have hs : Summable (fun i => |rest (i + (⌊x⌋₊ + 1))|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb (hWk.mul_left _)
  have h3 : |∑' i, rest (i + (⌊x⌋₊ + 1))| ≤ x ^ (-(1 / 12 : ℝ)) * ∑' i, W (i + (⌊x⌋₊ + 1)) := by
    rw [← tsum_mul_left]
    calc |∑' i, rest (i + (⌊x⌋₊ + 1))| ≤ ∑' i, |rest (i + (⌊x⌋₊ + 1))| := by
          simpa using norm_tsum_le_tsum_norm (f := fun i => rest (i + (⌊x⌋₊ + 1))) (by simpa using hs)
      _ ≤ _ := Summable.tsum_le_tsum hb hs (hWk.mul_left _)
  have h4 : ∑' i, W (i + (⌊x⌋₊ + 1)) ≤ ∑' n, W n := by
    rw [← hW2]
    linarith [Finset.sum_nonneg (fun n (_ : n ∈ Finset.range (⌊x⌋₊ + 1)) => W_nonneg n)]
  have hxp : 0 ≤ x ^ (-(1 / 12 : ℝ)) := Real.rpow_nonneg hx0.le _
  rw [h1, ← h2, sub_add_cancel_left, abs_neg]
  refine h3.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h4 hxp

end ChebyshevBias.Race4.PrimePowers

namespace ChebyshevBias.Race4
open PrimePowers

/-- G2-lite (unconditional, no Mertens): Π(x) − (π_{1/2}(x;4,1) − π_{1/2}(x;4,3)) − ½ Σ_{2<p≤√x} 1/p
is a constant c₃ up to O(x^{-1/12}); the constant is the absolutely convergent sum of the
summand of Π over the prime powers p^k, k ≥ 3. -/
theorem g2_lite : ∃ c₃ S : ℝ, 0 ≤ S ∧ ∀ x : ℝ, 2 ≤ x →
    |PiChi x - (piHalf x 4 1 - piHalf x 4 3)
        - (1 / 2) * (∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≠ 2),
            1 / (p : ℝ)) - c₃|
      ≤ S * x ^ (-(1 / 12 : ℝ)) := by
  refine ⟨∑' n, rest n, ∑' n, W n, tsum_nonneg W_nonneg, fun x hx => ?_⟩
  have h := rest_tail x hx
  rw [piChi_decomp x (by linarith)]
  have e : (piHalf x 4 1 - piHalf x 4 3) + (1 / 2) * oddPrimeRecip ⌊Real.sqrt x⌋₊
        + ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, rest n - (piHalf x 4 1 - piHalf x 4 3)
        - (1 / 2) * (∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≠ 2),
            1 / (p : ℝ)) - ∑' n, rest n
      = (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, rest n) - ∑' n, rest n := by
    unfold oddPrimeRecip; ring
  rw [e]
  exact h

/-- the divergence of Σ_{2<p≤√x} 1/p. -/
theorem tendsto_oddPrimeRecip_sqrt :
    Tendsto (fun x : ℝ => ∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≠ 2),
      1 / (p : ℝ)) atTop atTop := by
  have h0 : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
      Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i) atTop atTop := by
    rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg]
    · exact not_summable_one_div_on_primes
    · intro n; exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have h1 : Tendsto (fun M : ℕ => ∑ i ∈ Finset.range (M + 1),
      Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i) atTop atTop :=
    h0.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun M : ℕ => oddPrimeRecip M) atTop atTop := by
    refine tendsto_atTop_mono (fun M => ?_) (tendsto_atTop_add_const_right _ (-(1 / 2 : ℝ)) h1)
    rw [oddPrimeRecip_eq]
    have e : ∑ i ∈ Finset.range (M + 1), Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i
        = ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, 1 / (p : ℝ) := by
      rw [Finset.sum_filter]
      have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := by
        intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub (fun n hn hn' => ?_)]
      · refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hp : n.Prime <;> simp [Set.indicator, hp]
      · have : n = 0 := by simp only [Finset.mem_Icc, Finset.mem_range] at hn hn'; omega
        subst this; simp [Nat.not_prime_zero]
    rw [e]
    split_ifs <;> linarith
  exact h2.comp (tendsto_nat_floor_atTop.comp Real.tendsto_sqrt_atTop)

/-- G2-lite, the form used for (C): Π(x) − (π_{1/2}(x;4,1) − π_{1/2}(x;4,3)) → +∞ (unconditional). -/
theorem tendsto_piChi_sub :
    Tendsto (fun x : ℝ => PiChi x - (piHalf x 4 1 - piHalf x 4 3)) atTop atTop := by
  obtain ⟨c₃, S, hS, h⟩ := g2_lite
  have h1 : Tendsto (fun x : ℝ => (1 / 2) * (∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter
      (fun p : ℕ => p.Prime ∧ p ≠ 2), 1 / (p : ℝ)) + (c₃ - S)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_oddPrimeRecip_sqrt.const_mul_atTop (by norm_num))
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hle : x ^ (-(1 / 12 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hb := (abs_le.1 (h x hx)).1
  nlinarith [mul_le_mul_of_nonneg_left hle hS]

/-- (G2) Π(x) = (π_{1/2}(x;4,1) − π_{1/2}(x;4,3)) + ½ log log x + c₄ + O(1/log x), from Mertens'
second theorem with rate (G1). -/
theorem g2 (hG1 : StmtG1) : StmtG2 := by
  obtain ⟨M, C₁, hM⟩ := hG1
  obtain ⟨c₃, S, hS, hlite⟩ := g2_lite
  have hC₁ : 0 ≤ C₁ := by
    by_contra hneg
    push Not at hneg
    have h := hM 2 le_rfl
    have h' := div_neg_of_neg_of_pos hneg (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    linarith [abs_nonneg ((∑ p ∈ (Finset.Icc 1 ⌊(2 : ℝ)⌋₊).filter Nat.Prime, 1 / (p : ℝ))
      - Real.log (Real.log 2) - M)]
  refine ⟨(1 / 2) * (M - Real.log 2) - 1 / 4 + c₃,
    C₁ + 12 * S + 3 + 3 * |(1 / 2) * (M - Real.log 2) - 1 / 4|, fun x hx => ?_⟩
  set d : ℝ := (1 / 2) * (M - Real.log 2) - 1 / 4 with hd
  have hx0 : 0 < x := by linarith
  have hL : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]
    linarith [Real.exp_one_lt_three]
  have hL0 : 0 < Real.log x := by linarith
  have hpow : x ^ (-(1 / 12 : ℝ)) * Real.log x ≤ 12 := by
    have h := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 12)
    have hp : 0 < x ^ ((1 / 12 : ℝ)) := Real.rpow_pos_of_pos hx0 _
    rw [Real.rpow_neg hx0.le, inv_mul_le_iff₀ hp]
    have h' : x ^ ((1 / 12 : ℝ)) / (1 / 12) = x ^ ((1 / 12 : ℝ)) * 12 := by ring
    linarith
  have hA := abs_le.1 (hlite x (by linarith))
  have hQ := oddPrimeRecip_eq ⌊Real.sqrt x⌋₊
  unfold oddPrimeRecip at hQ
  have hSt : S * x ^ (-(1 / 12 : ℝ)) ≤ 12 * S / Real.log x := by
    rw [le_div_iff₀ hL0]
    nlinarith [mul_le_mul_of_nonneg_left hpow hS]
  rw [abs_le]
  rcases le_or_gt 4 x with h4 | h4
  · have hs2 : (2 : ℝ) ≤ Real.sqrt x := by
      apply Real.le_sqrt_of_sq_le; norm_num; linarith
    have hfl : 2 ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor (by exact_mod_cast hs2)
    have hm := hM (Real.sqrt x) hs2
    rw [Real.log_sqrt hx0.le, Real.log_div hL0.ne' two_ne_zero] at hm
    rw [if_pos hfl] at hQ
    have hB := abs_le.1 hm
    have e1 : C₁ / (Real.log x / 2) = 2 * (C₁ / Real.log x) := by field_simp
    have e2 : (C₁ + 12 * S + 3 + 3 * |d|) / Real.log x
        = C₁ / Real.log x + 12 * S / Real.log x + (3 + 3 * |d|) / Real.log x := by ring
    have h3 : 0 ≤ (3 + 3 * |d|) / Real.log x := div_nonneg (by positivity) hL0.le
    rw [e1] at hB
    rw [e2]
    constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]
  · have hs2 : Real.sqrt x < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
    have hQ0 : ∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≠ 2),
        1 / (p : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
      have hpl : (p : ℝ) ≤ Real.sqrt x := (Nat.le_floor_iff (Real.sqrt_nonneg x)).1 hp.1.2
      linarith
    rw [hQ0] at hA
    have hL3 : Real.log x ≤ 3 := by
      have := Real.log_le_sub_one_of_pos hx0; linarith
    have hLL0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL.le
    have hLL2 : Real.log (Real.log x) ≤ 2 := by
      have := Real.log_le_sub_one_of_pos hL0; linarith
    have hd' := abs_le.1 (le_refl |d|)
    have e2 : (C₁ + 12 * S + 3 + 3 * |d|) / Real.log x
        = C₁ / Real.log x + 12 * S / Real.log x + (3 + 3 * |d|) / Real.log x := by ring
    have h3 : 1 + |d| ≤ (3 + 3 * |d|) / Real.log x := by
      rw [le_div_iff₀ hL0]; nlinarith [abs_nonneg d]
    have h5 : 0 ≤ C₁ / Real.log x := div_nonneg hC₁ hL0.le
    rw [e2]
    constructor <;> linarith [hA.1, hA.2, hd'.1, hd'.2]

end ChebyshevBias.Race4
