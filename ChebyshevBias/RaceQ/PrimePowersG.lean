/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RaceQ/PrimePowersG.lean — outline §4.4 (Q4): the general-character twin of
Race4/PrimePowers.lean.

* piChiG_decomp: Π(x,χ) = P(x,χ) + ½ Σ_{p ≤ √x} χ(p)²/p + Σ_{n ≤ x} rest(n), where rest is the summand of Π
  on the prime powers p^k, k ≥ 3 (absolutely summable, tail O(x^{-1/12}); only ‖χ‖ ≤ 1 is used).
* stmtG2G (hM : StmtMertensSq) : StmtG2G.
-/
import ChebyshevBias.RaceQ.Defs

set_option linter.all false

open MeasureTheory Filter Topology Real

noncomputable section
namespace ChebyshevBias.RaceQ.PrimePowersG

/-- the real weight Λ(n)/(√n log n). -/
def wt (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n / (Real.sqrt n * Real.log n)

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

/-- the summand of PiChiG. -/
def term (n : ℕ) : ℂ := ((wt n : ℝ) : ℂ) * χ (n : ZMod N)

lemma piChiG_eq (x : ℝ) : PiChiG χ x = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, term χ n := rfl

/-- "n is the square of a prime". -/
def IsPrimeSq (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ n = p ^ 2

/-- the summand on primes. -/
def prPart (n : ℕ) : ℂ := if n.Prime then term χ n else 0

open Classical in
/-- the summand on squares of primes. -/
def sqPart (n : ℕ) : ℂ := if IsPrimeSq n then term χ n else 0

open Classical in
/-- the summand on everything else (non-zero only on prime powers p^k, k ≥ 3). -/
def rest (n : ℕ) : ℂ := if n.Prime ∨ IsPrimeSq n then 0 else term χ n

lemma term_split (n : ℕ) : term χ n = prPart χ n + sqPart χ n + rest χ n := by
  unfold prPart sqPart rest
  by_cases hp : n.Prime
  · by_cases hs : IsPrimeSq n
    · obtain ⟨p, _, rfl⟩ := hs
      exact absurd hp (Nat.Prime.not_prime_pow (le_refl 2))
    · simp [hp, hs]
  · by_cases hs : IsPrimeSq n
    · simp [hp, hs]
    · simp [hp, hs]

lemma wt_prime {p : ℕ} (hp : p.Prime) : wt p = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold wt
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog : 0 < Real.log p := Real.log_pos (by linarith)
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow,
    div_mul_eq_div_div_swap, div_self hlog.ne', one_div]

lemma wt_prime_sq {p : ℕ} (hp : p.Prime) : wt (p ^ 2) = 1 / (2 * (p : ℝ)) := by
  unfold wt
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 0 < Real.log p := Real.log_pos (by linarith)
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.sqrt_sq hp0.le, Real.log_pow]
  push_cast
  field_simp

lemma term_prime {p : ℕ} (hp : p.Prime) :
    term χ p = χ (p : ZMod N) * (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  unfold term
  rw [wt_prime hp, mul_comm]

lemma term_prime_sq {p : ℕ} (hp : p.Prime) :
    term χ (p ^ 2) = (1 / 2) * (χ (p : ZMod N) ^ 2 / (p : ℂ)) := by
  unfold term
  rw [wt_prime_sq hp, Nat.cast_pow, map_pow]
  push_cast
  ring

lemma sum_prPart (M : ℕ) : ∑ n ∈ Finset.Icc 2 M, prPart χ n
    = ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime,
        χ (p : ZMod N) * (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  rw [Finset.sum_filter]
  have h1 : ∑ n ∈ Finset.Icc 2 M, prPart χ n = ∑ n ∈ Finset.Icc 1 M, prPart χ n := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by norm_num)) fun n hn hn' => ?_
    have : n = 1 := by simp only [Finset.mem_Icc] at hn hn'; omega
    subst this; simp [prPart, Nat.not_prime_one]
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold prPart
  split_ifs with hp
  · exact term_prime χ hp
  · rfl

lemma sum_sqPart (x : ℝ) (hx : 0 ≤ x) : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, sqPart χ n
    = (1 / 2) * ∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
        χ (p : ZMod N) ^ 2 / (p : ℂ) := by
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
  have h1 : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, sqPart χ n
      = ∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter IsPrimeSq, term χ n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold sqPart
    split_ifs <;> rfl
  rw [h1, hset, Finset.sum_image (fun a _ b _ h => Nat.pow_left_injective (by norm_num) h),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => term_prime_sq χ (Finset.mem_filter.1 hp).2

/-- the decomposition of Π(x,χ) by the exponent of the prime power. -/
theorem piChiG_decomp (x : ℝ) (hx : 0 ≤ x) : PiChiG χ x = pChi χ x
    + (1 / 2) * (∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime, χ (p : ZMod N) ^ 2 / (p : ℂ))
    + ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, rest χ n := by
  have h : pChi χ x = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, prPart χ n := (sum_prPart χ ⌊x⌋₊).symm
  rw [h, ← sum_sqPart χ x hx, piChiG_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => term_split χ n

/-! ### the prime powers p^k, k ≥ 3 -/

lemma abs_wt_le {n : ℕ} (hn : 2 ≤ n) : |wt n| ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold wt
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, abs_div,
    abs_of_pos (mul_pos hsq hlog), abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    div_le_iff₀ (mul_pos hsq hlog)]
  calc ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    _ = (Real.sqrt n)⁻¹ * (Real.sqrt n * Real.log n) := by field_simp

lemma norm_term_le {n : ℕ} (hn : 2 ≤ n) : ‖term χ n‖ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold term
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |wt n| * ‖χ (n : ZMod N)‖ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * 1 :=
        mul_le_mul (abs_wt_le hn) (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := mul_one _

/-- weight: ‖rest n‖ · n^{1/12}. -/
def W (n : ℕ) : ℝ := ‖rest χ n‖ * (n : ℝ) ^ ((1 / 12 : ℝ))

lemma W_nonneg (n : ℕ) : 0 ≤ W χ n :=
  mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma W_le {n : ℕ} (hn : 2 ≤ n) : W χ n ≤ (n : ℝ) ^ (-(5 / 12 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : ‖rest χ n‖ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold rest; split_ifs
    · rw [norm_zero]; exact Real.rpow_nonneg hn0.le _
    · exact norm_term_le χ hn
  calc W χ n ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ ((1 / 12 : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn0.le _)
    _ = (n : ℝ) ^ (-(5 / 12 : ℝ)) := by rw [← Real.rpow_add hn0]; norm_num

lemma rest_ne_zero {n : ℕ} (h : rest χ n ≠ 0) :
    ∃ p : Nat.Primes, ∃ j : ℕ, (p : ℕ) ^ (j + 3) = n := by
  unfold rest at h
  split_ifs at h with hc
  · exact absurd rfl h
  · push Not at hc
    have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by
      intro h0; apply h; simp [term, wt, h0]
    obtain ⟨p, k, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff n).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
    have hk1 : k ≠ 1 := by rintro rfl; exact hc.1 (by simpa using hp)
    have hk2 : k ≠ 2 := by rintro rfl; exact hc.2 ⟨p, hp, rfl⟩
    refine ⟨⟨p, hp⟩, k - 3, ?_⟩
    show p ^ (k - 3 + 3) = p ^ k
    congr 1; omega

lemma summable_W : Summable (W χ) := by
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
  have hcomp : Summable (W χ ∘ φ) := by
    refine Summable.of_nonneg_of_le (fun x => W_nonneg χ _) (fun x => ?_) hG
    obtain ⟨p, j⟩ := x
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have hn : 2 ≤ (p : ℕ) ^ (j + 3) := le_trans p.2.two_le (Nat.le_self_pow (by omega) _)
    refine (W_le χ hn).trans ?_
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
  have hr : rest χ n ≠ 0 := by
    intro h0; apply h; simp [W, h0]
  obtain ⟨p, j, rfl⟩ := rest_ne_zero χ hr
  exact ⟨(p, j), rfl⟩

lemma term_small (n : ℕ) (hn : n < 2) : term χ n = 0 := by
  have h : wt n = 0 := by
    unfold wt
    interval_cases n <;> simp
  simp [term, h]

lemma rest_small (n : ℕ) (hn : n < 2) : rest χ n = 0 := by
  unfold rest; split_ifs
  · rfl
  · exact term_small χ n hn

lemma norm_rest_le_W (n : ℕ) : ‖rest χ n‖ ≤ W χ n := by
  unfold W
  rcases Nat.lt_or_ge n 2 with h | h
  · rw [rest_small χ n h]; simp
  · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 / 12 : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    nlinarith [norm_nonneg (rest χ n)]

lemma summable_rest : Summable (rest χ) :=
  Summable.of_norm_bounded (summable_W χ) (fun n => norm_rest_le_W χ n)

lemma rest_tail (x : ℝ) (hx : 2 ≤ x) :
    ‖(∑ n ∈ Finset.Icc 2 ⌊x⌋₊, rest χ n) - ∑' n, rest χ n‖
      ≤ (∑' n, W χ n) * x ^ (-(1 / 12 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have h1 : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, rest χ n = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), rest χ n := by
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
    · simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
    · apply rest_small; simp only [Finset.mem_Icc, Finset.mem_range] at hn hn'; omega
  have h2 := (summable_rest χ).sum_add_tsum_nat_add (⌊x⌋₊ + 1)
  have hW2 := (summable_W χ).sum_add_tsum_nat_add (⌊x⌋₊ + 1)
  have hWk : Summable (fun i => W χ (i + (⌊x⌋₊ + 1))) :=
    (summable_nat_add_iff (⌊x⌋₊ + 1)).2 (summable_W χ)
  have hb : ∀ i : ℕ, ‖rest χ (i + (⌊x⌋₊ + 1))‖ ≤ x ^ (-(1 / 12 : ℝ)) * W χ (i + (⌊x⌋₊ + 1)) := by
    intro i
    have hxn : x ≤ ((i + (⌊x⌋₊ + 1) : ℕ) : ℝ) := by
      have h := Nat.lt_floor_add_one x
      have h' : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      push_cast; linarith
    generalize i + (⌊x⌋₊ + 1) = n at hxn ⊢
    have hn0 : (0 : ℝ) < n := by linarith
    have e : ‖rest χ n‖ = W χ n * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
      unfold W; rw [mul_assoc, ← Real.rpow_add hn0]; norm_num
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx0 hxn (by norm_num))
      (W_nonneg χ n)
  have hs : Summable (fun i => ‖rest χ (i + (⌊x⌋₊ + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hWk.mul_left _)
  have h3 : ‖∑' i, rest χ (i + (⌊x⌋₊ + 1))‖
      ≤ x ^ (-(1 / 12 : ℝ)) * ∑' i, W χ (i + (⌊x⌋₊ + 1)) := by
    rw [← tsum_mul_left]
    calc ‖∑' i, rest χ (i + (⌊x⌋₊ + 1))‖ ≤ ∑' i, ‖rest χ (i + (⌊x⌋₊ + 1))‖ :=
          norm_tsum_le_tsum_norm hs
      _ ≤ _ := Summable.tsum_le_tsum hb hs (hWk.mul_left _)
  have h4 : ∑' i, W χ (i + (⌊x⌋₊ + 1)) ≤ ∑' n, W χ n := by
    rw [← hW2]
    linarith [Finset.sum_nonneg (fun n (_ : n ∈ Finset.range (⌊x⌋₊ + 1)) => W_nonneg χ n)]
  have hxp : 0 ≤ x ^ (-(1 / 12 : ℝ)) := Real.rpow_nonneg hx0.le _
  rw [h1, ← h2, sub_add_cancel_left, norm_neg]
  refine h3.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h4 hxp

/-- the prime powers p^k, k ≥ 3, contribute a constant up to O(x^{-1/12}). -/
lemma rest_tail' : ∃ (T : ℂ) (S : ℝ), 0 ≤ S ∧ ∀ x : ℝ, 2 ≤ x →
    ‖(∑ n ∈ Finset.Icc 2 ⌊x⌋₊, rest χ n) - T‖ ≤ S * x ^ (-(1 / 12 : ℝ)) :=
  ⟨∑' n, rest χ n, ∑' n, W χ n, tsum_nonneg (W_nonneg χ), rest_tail χ⟩

/-- G2-lite for a general character (unconditional, no Mertens):
Π(x,χ) − P(x,χ) − ½ Σ_{p ≤ √x} χ(p)²/p is a constant up to O(x^{-1/12}). -/
theorem g2G_lite : ∃ (T : ℂ) (S : ℝ), 0 ≤ S ∧ ∀ x : ℝ, 2 ≤ x →
    ‖PiChiG χ x - pChi χ x
        - (1 / 2) * (∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
            χ (p : ZMod N) ^ 2 / (p : ℂ)) - T‖ ≤ S * x ^ (-(1 / 12 : ℝ)) := by
  obtain ⟨T, S, hS, hT⟩ := rest_tail' χ
  refine ⟨T, S, hS, fun x hx => ?_⟩
  have e : PiChiG χ x - pChi χ x
        - (1 / 2) * (∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
            χ (p : ZMod N) ^ 2 / (p : ℂ)) - T
      = (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, rest χ n) - T := by
    rw [piChiG_decomp χ x (by linarith)]; ring
  rw [e]
  exact hT x hx

end ChebyshevBias.RaceQ.PrimePowersG

namespace ChebyshevBias.RaceQ
open PrimePowersG

/-- (G2_G) Π(x,χ) = P(x,χ) + ½[χ² = χ₀] log log x + c + O(1/log x) for any Dirichlet character,
from Mertens for χ² with rate (StmtMertensSq). -/
theorem stmtG2G (hM : StmtMertensSq) : StmtG2G := by
  intro N _ χ
  obtain ⟨cM, CM, hM⟩ := hM N χ
  obtain ⟨T, S, hS, hT⟩ := rest_tail' χ
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = (1 / 2) * (cM - sqInd χ * (Real.log 2 : ℂ)) := ⟨_, rfl⟩
  refine ⟨d + T, |CM| + 12 * S + 3 + 3 * ‖d‖, fun x hx => ?_⟩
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
  have hSt : S * x ^ (-(1 / 12 : ℝ)) ≤ 12 * S / Real.log x := by
    rw [le_div_iff₀ hL0]
    nlinarith [mul_le_mul_of_nonneg_left hpow hS]
  have hTx := hT x (by linarith)
  have hdec := piChiG_decomp χ x hx0.le
  have hsq1 : ‖sqInd χ‖ ≤ 1 := by unfold sqInd; split_ifs <;> simp
  have e2 : (|CM| + 12 * S + 3 + 3 * ‖d‖) / Real.log x
      = |CM| / Real.log x + 12 * S / Real.log x + (3 + 3 * ‖d‖) / Real.log x := by ring
  rw [e2]
  rcases le_or_gt 4 x with h4 | h4
  · have hs2 : (2 : ℝ) ≤ Real.sqrt x := by
      apply Real.le_sqrt_of_sq_le; norm_num; linarith
    have hm := hM (Real.sqrt x) hs2
    rw [Real.log_sqrt hx0.le, Real.log_div hL0.ne' two_ne_zero] at hm
    have e1 : CM / (Real.log x / 2) = 2 * (CM / Real.log x) := by field_simp
    rw [e1] at hm
    have hCM : CM / Real.log x ≤ |CM| / Real.log x :=
      div_le_div_of_nonneg_right (le_abs_self _) hL0.le
    have h3 : 0 ≤ (3 + 3 * ‖d‖) / Real.log x := div_nonneg (by positivity) hL0.le
    have hE : PiChiG χ x - pChi χ x - sqInd χ / 2 * (Real.log (Real.log x) : ℂ) - (d + T)
        = (1 / 2) * ((∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
              χ (p : ZMod N) ^ 2 / (p : ℂ))
            - sqInd χ * ((Real.log (Real.log x) - Real.log 2 : ℝ) : ℂ) - cM)
          + ((∑ n ∈ Finset.Icc 2 ⌊x⌋₊, rest χ n) - T) := by
      rw [hdec, hd]; push_cast; ring
    rw [hE]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12]
    linarith
  · have hs2 : Real.sqrt x < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
    have hQ0 : ∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
        χ (p : ZMod N) ^ 2 / (p : ℂ) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      have hpl : (p : ℝ) ≤ Real.sqrt x := (Nat.le_floor_iff (Real.sqrt_nonneg x)).1 hp.1.2
      linarith
    have hL3 : Real.log x ≤ 3 := by
      have := Real.log_le_sub_one_of_pos hx0; linarith
    have hLL0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL.le
    have hLL2 : Real.log (Real.log x) ≤ 2 := by
      have := Real.log_le_sub_one_of_pos hL0; linarith
    have hE : PiChiG χ x - pChi χ x - sqInd χ / 2 * (Real.log (Real.log x) : ℂ) - (d + T)
        = ((∑ n ∈ Finset.Icc 2 ⌊x⌋₊, rest χ n) - T)
          - sqInd χ / 2 * (Real.log (Real.log x) : ℂ) - d := by
      rw [hdec, hQ0]; ring
    rw [hE]
    have hn1 : ‖sqInd χ / 2 * (Real.log (Real.log x) : ℂ)‖ ≤ 1 := by
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLL0, h2]
      calc ‖sqInd χ‖ / 2 * Real.log (Real.log x) ≤ 1 / 2 * 2 :=
            mul_le_mul (by linarith) hLL2 hLL0 (by norm_num)
        _ = 1 := by norm_num
    have h3 : 1 + ‖d‖ ≤ (3 + 3 * ‖d‖) / Real.log x := by
      rw [le_div_iff₀ hL0]
      nlinarith [mul_nonneg (add_nonneg zero_le_one (norm_nonneg d)) (sub_nonneg.2 hL3)]
    have h5 : 0 ≤ |CM| / Real.log x := div_nonneg (abs_nonneg _) hL0.le
    have ha := norm_sub_le ((∑ n ∈ Finset.Icc 2 ⌊x⌋₊, rest χ n) - T
      - sqInd χ / 2 * (Real.log (Real.log x) : ℂ)) d
    have hb := norm_sub_le ((∑ n ∈ Finset.Icc 2 ⌊x⌋₊, rest χ n) - T)
      (sqInd χ / 2 * (Real.log (Real.log x) : ℂ))
    linarith

end ChebyshevBias.RaceQ

#print axioms ChebyshevBias.RaceQ.stmtG2G
#print axioms ChebyshevBias.RaceQ.PrimePowersG.g2G_lite
