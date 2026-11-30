/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Cheb4/Squares.lean — forward direction, steps (F2)–(F4) of the outline, §5 (unconditional, no axiom).

* `stmtSquaresLog : StmtSquaresLog` — Σ_{p>2} log p·e^{−p²/y} ≥ (1−ε)(√π/2)√y − C, from the PNT
  (`Chebyshev.tendsto_theta_div_atTop`), a discrete Abel comparison (`Squares.abel_ge`), the
  sum–integral comparison and the Gaussian integral.
* `stmtHigherLog : StmtHigherLog` — |ψ_e − T − sqLog| ≤ C(1 + y^{1/3}): reindexing over prime powers
  (`tsum_eq_tsum_primes_of_support_subset_prime_powers`), p^{k+3} ≥ 2^k p³, Chebyshev's
  θ(x) ≤ log 4 · x and ∫₀^∞ e^{−t³/z} dt = Γ(4/3) z^{1/3}, summed over k as a geometric series.
* `stmtChebT` — the assembly (F4): T(y) ≤ C − c√y with c = (1−θ₀)(√π/2)/4.
-/
import ChebyshevBias.Cheb4.Basic

set_option linter.all false

open MeasureTheory Filter Topology

noncomputable section
namespace ChebyshevBias.Cheb4

open ChebyshevBias.Race4

namespace Squares

/-- discrete Abel comparison: if the partial sums of `d` are ≥ −C and `f` is antitone, nonnegative,
then Σ_{n<N} d n · f n ≥ −C · f 0. -/
theorem abel_ge (f d : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hf : Antitone f) (hf0 : ∀ n, 0 ≤ f n)
    (hD : ∀ N, -C ≤ ∑ n ∈ Finset.range N, d n) (N : ℕ) :
    -C * f 0 ≤ ∑ n ∈ Finset.range N, d n * f n := by
  have key : ∀ N, (∑ n ∈ Finset.range N, d n) * f N - C * (f 0 - f N)
      ≤ ∑ n ∈ Finset.range N, d n * f n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 := hD (N + 1)
      rw [Finset.sum_range_succ] at h1
      have h2 : f (N + 1) ≤ f N := hf (Nat.le_succ N)
      nlinarith [mul_nonneg (by linarith : 0 ≤ ∑ n ∈ Finset.range N, d n + d N + C)
        (by linarith : 0 ≤ f N - f (N + 1))]
  have h := key N
  nlinarith [hD N, hf0 N, mul_nonneg (by linarith [hD N] : 0 ≤ ∑ n ∈ Finset.range N, d n + C) (hf0 N)]

/-- log m on primes, 0 elsewhere. -/
def aP (m : ℕ) : ℝ := if m.Prime then Real.log m else 0

theorem aP_nonneg (m : ℕ) : 0 ≤ aP m := by
  unfold aP
  split_ifs
  · exact Real.log_natCast_nonneg m
  · exact le_rfl

theorem theta_nat (N : ℕ) : Chebyshev.theta (N : ℝ) = ∑ n ∈ Finset.range N, aP (n + 1) := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Finset.sum_filter]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), ih, Finset.sum_range_succ]
    rfl

/-- PNT lower bound θ(N) ≥ (1−ε)N − C. -/
theorem theta_lower (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, (1 - ε) * N - C ≤ Chebyshev.theta N := by
  have h := Chebyshev.tendsto_theta_div_atTop
  have h2 : ∀ᶠ x : ℝ in atTop, 1 - ε < Chebyshev.theta x / x :=
    h.eventually (lt_mem_nhds (by linarith))
  obtain ⟨T, hT⟩ := (h2.and (eventually_gt_atTop 0)).exists_forall_of_atTop
  refine ⟨max T 0, le_max_right _ _, fun N => ?_⟩
  by_cases hN : T ≤ (N : ℝ)
  · obtain ⟨h3, h4⟩ := hT N hN
    rw [lt_div_iff₀ h4] at h3
    linarith [le_max_right T 0]
  · have h5 := Chebyshev.theta_nonneg (N : ℝ)
    rw [not_le] at hN
    nlinarith [le_max_left T 0, Nat.cast_nonneg (α := ℝ) N, mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) N)]

/-- Chebyshev upper comparison: Σ_{p ≤ N} log p · f(p) ≤ log 4 · Σ_{1 ≤ n ≤ N} f(n). -/
theorem cheb_upper (f : ℕ → ℝ) (hf : Antitone f) (hf0 : ∀ n, 0 ≤ f n) (N : ℕ) :
    ∑ n ∈ Finset.range N, aP (n + 1) * f (n + 1) ≤ Real.log 4 * ∑ n ∈ Finset.range N, f (n + 1) := by
  have h := abel_ge (fun n => f (n + 1)) (fun n => Real.log 4 - aP (n + 1)) 0 le_rfl
    (fun a b hab => hf (Nat.succ_le_succ hab)) (fun n => hf0 _) (fun M => by
      rw [Finset.sum_sub_distrib, ← theta_nat]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) M)
      linarith) N
  simp only [neg_zero, zero_mul, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  linarith

/-- PNT lower comparison. -/
theorem pnt_lower (ε C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ N : ℕ, (1 - ε) * N - C ≤ Chebyshev.theta N)
    (f : ℕ → ℝ) (hf : Antitone f) (hf0 : ∀ n, 0 ≤ f n) (hf1 : f 1 ≤ 1) (N : ℕ) :
    (1 - ε) * ∑ n ∈ Finset.range N, f (n + 1) - C ≤ ∑ n ∈ Finset.range N, aP (n + 1) * f (n + 1) := by
  have h := abel_ge (fun n => f (n + 1)) (fun n => aP (n + 1) - (1 - ε)) C hC0
    (fun a b hab => hf (Nat.succ_le_succ hab)) (fun n => hf0 _) (fun M => by
      rw [Finset.sum_sub_distrib, ← theta_nat]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have := hC M
      linarith) N
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, zero_add] at h
  nlinarith [mul_le_mul_of_nonneg_left hf1 hC0]

theorem tsum_primes (h : ℕ → ℝ) :
    ∑' p : Nat.Primes, h p = ∑' n : ℕ, if n.Prime then h n else 0 := by
  rw [← Function.Injective.tsum_eq Nat.Primes.coe_nat_injective
    (f := fun n : ℕ => if n.Prime then h n else 0)]
  · exact tsum_congr fun p => by simp [p.prop]
  · intro n hn
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hn
    obtain ⟨hp, -⟩ := hn
    exact ⟨⟨n, hp⟩, rfl⟩

theorem summable_primes (h : ℕ → ℝ) (hs : Summable fun n : ℕ => if n.Prime then h n else 0) :
    Summable fun p : Nat.Primes => h p := by
  have := hs.comp_injective Nat.Primes.coe_nat_injective
  exact this.congr fun p => by simp [p.prop]

/-! ## (F2) prime squares -/

theorem sq_antitone (y : ℝ) (hy : 0 < y) :
    AntitoneOn (fun t : ℝ => Real.exp (-(1 / y) * t ^ 2)) (Set.Ici 0) := by
  intro a ha b hb hab
  apply Real.exp_le_exp.mpr
  have h1 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  have h2 : 0 ≤ 1 / y := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

theorem sqLog_nonneg (y : ℝ) : 0 ≤ sqLog y := by
  unfold sqLog
  refine tsum_nonneg fun p => ?_
  split_ifs
  · exact mul_nonneg (Real.log_natCast_nonneg _) (Real.exp_pos _).le
  · exact le_rfl

theorem stmtSquaresLog_aux (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, ∀ y : ℝ, 0 < y →
      (1 - ε) * (Real.sqrt Real.pi / 2) * Real.sqrt y - C ≤ sqLog y := by
  obtain ⟨C, hC0, hC⟩ := theta_lower ε hε hε1
  refine ⟨C + Real.log 2 + 1, fun y hy => ?_⟩
  set fr : ℝ → ℝ := fun t => Real.exp (-(1 / y) * t ^ 2) with hfr
  have hanti := sq_antitone y hy
  have hfr0 : ∀ t, 0 ≤ fr t := fun t => (Real.exp_pos _).le
  have hfr1 : ∀ t, fr t ≤ 1 := fun t => by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ 1 / y * t ^ 2 := by positivity
    linarith
  have hfrE : ∀ t : ℝ, Real.exp (-t ^ 2 / y) = fr t := fun t => by
    simp only [hfr]; congr 1; ring
  -- the ℕ-indexed series
  set G : ℕ → ℝ := fun n => if n.Prime then
    (if 2 < n then Real.log (n : ℝ) * Real.exp (-(n : ℝ) ^ 2 / y) else 0) else 0 with hG
  have hsq : sqLog y = ∑' n : ℕ, G n := by
    unfold sqLog
    exact tsum_primes (fun n => if 2 < n then Real.log (n : ℝ) * Real.exp (-(n : ℝ) ^ 2 / y) else 0)
  have hG0 : ∀ n, 0 ≤ G n := fun n => by
    simp only [hG]
    split_ifs
    · exact mul_nonneg (Real.log_natCast_nonneg _) (Real.exp_pos _).le
    · exact le_rfl
    · exact le_rfl
  have hGs : Summable G := by
    have hm := Real.summable_pow_mul_exp_neg_nat_mul 1 (r := 1 / y) (by positivity)
    refine Summable.of_nonneg_of_le hG0 (fun n => ?_) hm
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hb : Real.log (n : ℝ) * Real.exp (-(n : ℝ) ^ 2 / y) ≤ (n : ℝ) ^ 1 * Real.exp (-(1 / y) * n) := by
      rw [pow_one]
      apply mul_le_mul (Real.log_le_self hn0) _ (Real.exp_pos _).le hn0
      apply Real.exp_le_exp.mpr
      have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
      have h2 : 0 ≤ 1 / y := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 h2
      have h4 : -(n : ℝ) ^ 2 / y = -(1 / y * (n : ℝ) ^ 2) := by ring
      rw [h4]; linarith
    simp only [hG]
    split_ifs
    · exact hb
    · positivity
    · positivity
  -- the partial sums
  have hpart : ∀ N : ℕ, (1 - ε) * ((∫ x in (0 : ℝ)..((N + 1 : ℕ) : ℝ), fr x) - 1) - C - Real.log 2
      ≤ sqLog y := by
    intro N
    have s1 : ∑ n ∈ Finset.range (N + 1), G n ≤ sqLog y := by
      rw [hsq]; exact hGs.sum_le_tsum _ (fun n _ => hG0 n)
    have hG00 : G 0 = 0 := by simp [hG]
    rw [Finset.sum_range_succ', hG00, add_zero] at s1
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have s2 : ∑ n ∈ Finset.range N, (aP (n + 1) * fr ((n + 1 : ℕ) : ℝ) - if n = 1 then Real.log 2 else 0)
        ≤ ∑ n ∈ Finset.range N, G (n + 1) := by
      refine Finset.sum_le_sum fun n _ => ?_
      simp only [hG, aP]
      by_cases hp : (n + 1).Prime
      · rw [if_pos hp, if_pos hp]
        by_cases h2 : 2 < n + 1
        · rw [if_pos h2, hfrE]
          have : (0 : ℝ) ≤ if n = 1 then Real.log 2 else 0 := by split_ifs <;> simp [hl2]
          linarith
        · have hn1 : n = 1 := by have := hp.two_le; omega
          subst hn1
          rw [if_neg h2, if_pos rfl]
          have h5 := hfr1 (((1 + 1 : ℕ) : ℝ))
          have h6 : Real.log ((1 + 1 : ℕ) : ℝ) = Real.log 2 := by norm_num
          rw [h6]
          nlinarith [mul_le_mul_of_nonneg_left h5 hl2]
      · rw [if_neg hp, if_neg hp]
        have : (0 : ℝ) ≤ if n = 1 then Real.log 2 else 0 := by split_ifs <;> simp [hl2]
        linarith
    have s3 : ∑ n ∈ Finset.range N, (if n = 1 then Real.log 2 else (0 : ℝ)) ≤ Real.log 2 := by
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact hl2
    rw [Finset.sum_sub_distrib] at s2
    have hfN : Antitone (fun n : ℕ => fr (n : ℝ)) := fun a b hab =>
      hanti (Set.mem_Ici.2 (Nat.cast_nonneg a)) (Set.mem_Ici.2 (Nat.cast_nonneg b)) (Nat.cast_le.2 hab)
    have s4 := pnt_lower ε C hC0 hC (fun n : ℕ => fr (n : ℝ)) hfN (fun n => hfr0 _) (hfr1 _) N
    have s5 := AntitoneOn.integral_le_sum (f := fr) (x₀ := 0) (a := N + 1)
      (hanti.mono (fun t ht => Set.mem_Ici.2 ht.1))
    rw [Finset.sum_range_succ'] at s5
    simp only [zero_add] at s5
    have hfr00 : fr ((0 : ℕ) : ℝ) = 1 := by simp [hfr]
    rw [hfr00] at s5
    have h1e : 0 ≤ 1 - ε := by linarith
    have s6 := mul_le_mul_of_nonneg_left s5 h1e
    nlinarith
  have hint : Integrable fr := integrable_exp_neg_mul_sq (b := 1 / y) (by positivity)
  have hlim : Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..((N + 1 : ℕ) : ℝ), fr x) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), fr x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint.integrableOn
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlim2 : Tendsto (fun N : ℕ => (1 - ε) * ((∫ x in (0 : ℝ)..((N + 1 : ℕ) : ℝ), fr x) - 1) - C
      - Real.log 2) atTop (𝓝 ((1 - ε) * ((∫ x in Set.Ioi (0 : ℝ), fr x) - 1) - C - Real.log 2)) :=
    (((hlim.sub_const 1).const_mul (1 - ε)).sub_const C).sub_const _
  have hfin := le_of_tendsto' hlim2 hpart
  have hI : ∫ x in Set.Ioi (0 : ℝ), fr x = Real.sqrt Real.pi / 2 * Real.sqrt y := by
    simp only [hfr]
    rw [integral_gaussian_Ioi (1 / y)]
    have : Real.pi / (1 / y) = Real.pi * y := by field_simp
    rw [this, Real.sqrt_mul Real.pi_pos.le]; ring
  rw [hI] at hfin
  nlinarith

theorem stmtSquaresLog : StmtSquaresLog := by
  intro ε hε
  by_cases hε1 : ε ≤ 1
  · exact stmtSquaresLog_aux ε hε hε1
  · rw [not_le] at hε1
    refine ⟨0, fun y hy => ?_⟩
    have h1 := sqLog_nonneg y
    have h2 : 0 ≤ (Real.sqrt Real.pi / 2) * Real.sqrt y := by positivity
    nlinarith

/-! ## (F3) prime powers p^k, k ≥ 3 -/

theorem cube_antitone (z : ℝ) (hz : 0 < z) :
    AntitoneOn (fun t : ℝ => Real.exp (-(1 / z) * t ^ 3)) (Set.Ici 0) := by
  intro a ha b hb hab
  apply Real.exp_le_exp.mpr
  have h1 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha hab 3
  have h2 : 0 ≤ 1 / z := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

/-- Chebyshev: Σ_p log p · e^{−p³/z} ≤ log 4 · Γ(4/3) · z^{1/3}. -/
theorem cube_bound (z : ℝ) (hz : 0 < z) :
    Summable (fun p : Nat.Primes => Real.log ((p : ℕ) : ℝ) * Real.exp (-(1 / z) * ((p : ℕ) : ℝ) ^ 3)) ∧
    ∑' p : Nat.Primes, Real.log ((p : ℕ) : ℝ) * Real.exp (-(1 / z) * ((p : ℕ) : ℝ) ^ 3)
      ≤ Real.log 4 * (Real.Gamma (1 / 3 + 1) * z ^ ((1 : ℝ) / 3)) := by
  set fr : ℝ → ℝ := fun t => Real.exp (-(1 / z) * t ^ 3) with hfr
  have hanti := cube_antitone z hz
  have hfr0 : ∀ t, 0 ≤ fr t := fun t => (Real.exp_pos _).le
  have hz' : (0 : ℝ) < 1 / z := by positivity
  have hint : IntegrableOn fr (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 3) (b := 1 / z)
      (by norm_num) (by norm_num) hz'
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [hfr, Real.rpow_zero, one_mul]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hI : ∫ x in Set.Ioi (0 : ℝ), fr x = Real.Gamma (1 / 3 + 1) * z ^ ((1 : ℝ) / 3) := by
    have h := integral_exp_neg_mul_rpow (p := 3) (b := 1 / z) (by norm_num) hz'
    have e : ∫ x in Set.Ioi (0 : ℝ), fr x = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / z) * x ^ (3 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      simp only [hfr]
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e, h, one_div, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, mul_comm]
    congr 2
    norm_num
  set G : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) * Real.exp (-(1 / z) * (n : ℝ) ^ 3) else 0
    with hG
  have hG0 : ∀ n, 0 ≤ G n := fun n => by
    simp only [hG]
    split_ifs
    · exact mul_nonneg (Real.log_natCast_nonneg _) (Real.exp_pos _).le
    · exact le_rfl
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hInn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), fr x := integral_nonneg fun x => hfr0 x
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, G n ≤ Real.log 4 * ∫ x in Set.Ioi (0 : ℝ), fr x := by
    intro N
    rcases N with _ | M
    · simpa using mul_nonneg hl4 hInn
    · have hG00 : G 0 = 0 := by simp [hG]
      rw [Finset.sum_range_succ', hG00, add_zero]
      have e1 : ∑ n ∈ Finset.range M, G (n + 1)
          = ∑ n ∈ Finset.range M, aP (n + 1) * fr ((n + 1 : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [hG, aP, hfr]
        split_ifs <;> simp
      rw [e1]
      have hfN : Antitone (fun n : ℕ => fr (n : ℝ)) := fun a b hab =>
        hanti (Set.mem_Ici.2 (Nat.cast_nonneg a)) (Set.mem_Ici.2 (Nat.cast_nonneg b))
          (Nat.cast_le.2 hab)
      have s1 := cheb_upper (fun n : ℕ => fr (n : ℝ)) hfN (fun n => hfr0 _) M
      have s2 := AntitoneOn.sum_le_integral (f := fr) (x₀ := 0) (a := M)
        (hanti.mono (fun t ht => Set.mem_Ici.2 ht.1))
      simp only [zero_add] at s2
      have s3 : ∫ x in (0 : ℝ)..(M : ℝ), fr x ≤ ∫ x in Set.Ioi (0 : ℝ), fr x := by
        rw [intervalIntegral.integral_of_le (Nat.cast_nonneg M)]
        exact setIntegral_mono_set hint (Eventually.of_forall fun x => hfr0 x)
          (Eventually.of_forall fun x hx => Set.Ioc_subset_Ioi_self hx)
      have s4 := mul_le_mul_of_nonneg_left (s2.trans s3) hl4
      exact s1.trans s4
  have hGs : Summable G := summable_of_sum_range_le hG0 hpart
  have hGt : ∑' n, G n ≤ Real.log 4 * ∫ x in Set.Ioi (0 : ℝ), fr x :=
    Real.tsum_le_of_sum_range_le hG0 hpart
  refine ⟨summable_primes (fun n => Real.log (n : ℝ) * Real.exp (-(1 / z) * (n : ℝ) ^ 3)) hGs, ?_⟩
  rw [tsum_primes (fun n => Real.log (n : ℝ) * Real.exp (-(1 / z) * (n : ℝ) ^ 3)), ← hI]
  exact hGt

/-- the summand of ψ_exp. -/
def Fy (y : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * chiR n * Real.exp (-(n : ℝ) / y)

theorem summable_Fy (y : ℝ) (hy : 0 < y) : Summable (Fy y) := by
  have hm := Real.summable_pow_mul_exp_neg_nat_mul 1 (r := 1 / y) (by positivity)
  refine Summable.of_norm_bounded hm (fun n => ?_)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold Fy
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, pow_one]
  have h1 : ArithmeticFunction.vonMangoldt n * |chiR n| ≤ (n : ℝ) := by
    have a1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have a2 := Real.log_le_self hn0
    have a3 := abs_chiR_le_one n
    have a4 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith [mul_le_mul_of_nonneg_left a3 a4]
  have h2 : Real.exp (-(n : ℝ) / y) = Real.exp (-(1 / y) * n) := by congr 1; ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

theorem support_Fy (y : ℝ) : Function.support (Fy y) ⊆ {n | IsPrimePow n} := by
  intro n hn
  rw [Function.mem_support] at hn
  exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (fun h0 => hn (by simp [Fy, h0]))

theorem chiR_prime_sq (p : ℕ) (hp : p.Prime) : chiR (p ^ 2) = if 2 < p then 1 else 0 := by
  rw [Basic.chiR_eq_if]
  rcases hp.eq_two_or_odd with h | h
  · subst h; norm_num
  · have h2 : 2 < p := by have := hp.two_le; omega
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    have e2 : p ^ 2 % 2 = 1 := by simp [Nat.pow_mod, h]
    have e4 : p ^ 2 % 4 = 1 := by rcases h4 with h4 | h4 <;> simp [Nat.pow_mod, h4]
    rw [if_neg (by omega), if_pos e4, if_pos h2]

theorem two_pow_rpow (k : ℕ) : ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 3) = ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ k := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) k, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num), mul_comm]

/-- bound of one prime-power term. -/
theorem norm_Fy_pow_le (y : ℝ) (hy : 0 < y) (p : Nat.Primes) (k : ℕ) :
    ‖Fy y ((p : ℕ) ^ (k + 2 + 1))‖
      ≤ Real.log ((p : ℕ) : ℝ) * Real.exp (-(1 / (y / 2 ^ k)) * ((p : ℕ) : ℝ) ^ 3) := by
  unfold Fy
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime p.prop, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.log_natCast_nonneg _)]
  have hl := Real.log_natCast_nonneg (p : ℕ)
  have h1 : Real.log ((p : ℕ) : ℝ) * |chiR ((p : ℕ) ^ (k + 2 + 1))| ≤ Real.log ((p : ℕ) : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left (abs_chiR_le_one ((p : ℕ) ^ (k + 2 + 1))) hl]
  have h2 : Real.exp (-(((p : ℕ) ^ (k + 2 + 1) : ℕ) : ℝ) / y)
      ≤ Real.exp (-(1 / (y / 2 ^ k)) * ((p : ℕ) : ℝ) ^ 3) := by
    apply Real.exp_le_exp.mpr
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
    have h3 : (2 : ℝ) ^ k ≤ ((p : ℕ) : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hp2 k
    have h4 : (0 : ℝ) ≤ ((p : ℕ) : ℝ) ^ 3 := by positivity
    have h5 : -(1 / (y / 2 ^ k)) * ((p : ℕ) : ℝ) ^ 3 = -((2 : ℝ) ^ k * ((p : ℕ) : ℝ) ^ 3) / y := by
      field_simp
    have h6 : (((p : ℕ) ^ (k + 2 + 1) : ℕ) : ℝ) = ((p : ℕ) : ℝ) ^ k * ((p : ℕ) : ℝ) ^ 3 := by
      push_cast; ring
    rw [h5, h6]
    apply div_le_div_of_nonneg_right _ hy.le
    nlinarith [mul_le_mul_of_nonneg_right h3 h4]
  calc Real.log ((p : ℕ) : ℝ) * |chiR ((p : ℕ) ^ (k + 2 + 1))| * Real.exp (-(((p : ℕ) ^ (k + 2 + 1) : ℕ) : ℝ) / y)
      ≤ Real.log ((p : ℕ) : ℝ) * Real.exp (-(((p : ℕ) ^ (k + 2 + 1) : ℕ) : ℝ) / y) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hl

theorem stmtHigherLog : StmtHigherLog := by
  set r : ℝ := ((2 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ with hr
  have h21 : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ h21
  set C0 : ℝ := Real.log 4 * Real.Gamma (1 / 3 + 1) with hC0
  have hC00 : 0 ≤ C0 :=
    mul_nonneg (Real.log_nonneg (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num)).le
  have h1r : 0 < 1 - r := by linarith
  refine ⟨C0 * (1 - r)⁻¹, fun y hy => ?_⟩
  have hF := summable_Fy y hy
  have hG : Summable (fun pk : Nat.Primes × ℕ => Fy y ((pk.1 : ℕ) ^ (pk.2 + 1))) := by
    have := hF.comp_injective (Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective)
    refine this.congr fun pk => ?_
    obtain ⟨p, k⟩ := pk
    simp [Nat.Primes.coe_prodNatEquiv_apply]
  have hG' : Summable (Function.uncurry fun (p : Nat.Primes) (k : ℕ) => Fy y ((p : ℕ) ^ (k + 1))) := hG
  set S : ℕ → ℝ := fun k => ∑' p : Nat.Primes, Fy y ((p : ℕ) ^ (k + 1)) with hSdef
  have hS : Summable S := hG.prod_symm.prod
  have hpsi : psiExp y = ∑' k, S k := by
    have e1 : psiExp y = ∑' n : ℕ, Fy y n := rfl
    rw [e1, tsum_eq_tsum_primes_of_support_subset_prime_powers hF (support_Fy y)]
    exact (Summable.tsum_comm hG').symm
  have hS0 : S 0 = chebT y := by
    unfold chebT
    refine tsum_congr fun p => ?_
    rw [zero_add, pow_one]
    unfold Fy
    rw [ArithmeticFunction.vonMangoldt_apply_prime p.prop]
    ring
  have hS1 : S 1 = sqLog y := by
    unfold sqLog
    refine tsum_congr fun p => ?_
    unfold Fy
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime p.prop, chiR_prime_sq _ p.prop]
    split_ifs
    · push_cast; ring
    · simp
  have hsplit : psiExp y - chebT y - sqLog y = ∑' k, S (k + 2) := by
    rw [hpsi, hS.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hS).tsum_eq_zero_add, hS0]
    simp only [zero_add]
    rw [hS1]; ring
  have hy3 : 0 ≤ y ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hy.le _
  have hbound : ∀ k : ℕ, ‖S (k + 2)‖ ≤ C0 * y ^ ((1 : ℝ) / 3) * r ^ k := by
    intro k
    have hz : 0 < y / 2 ^ k := by positivity
    obtain ⟨hs, ht⟩ := cube_bound (y / 2 ^ k) hz
    have h1 := tsum_of_norm_bounded hs.hasSum (fun p : Nat.Primes => norm_Fy_pow_le y hy p k)
    have e : (y / 2 ^ k) ^ ((1 : ℝ) / 3) = y ^ ((1 : ℝ) / 3) * r ^ k := by
      rw [Real.div_rpow hy.le (by positivity), two_pow_rpow, hr, inv_pow, div_eq_mul_inv]
    rw [e] at ht
    calc ‖S (k + 2)‖ ≤ _ := h1
      _ ≤ _ := ht
      _ = _ := by rw [hC0]; ring
  have hsum : HasSum (fun k : ℕ => C0 * y ^ ((1 : ℝ) / 3) * r ^ k)
      (C0 * y ^ ((1 : ℝ) / 3) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hfin := tsum_of_norm_bounded hsum hbound
  rw [hsplit, ← Real.norm_eq_abs]
  have hC1 : 0 ≤ C0 * (1 - r)⁻¹ := mul_nonneg hC00 (inv_nonneg.2 h1r.le)
  calc ‖∑' k, S (k + 2)‖ ≤ C0 * y ^ ((1 : ℝ) / 3) * (1 - r)⁻¹ := hfin
    _ = C0 * (1 - r)⁻¹ * y ^ ((1 : ℝ) / 3) := by ring
    _ ≤ C0 * (1 - r)⁻¹ * (1 + y ^ ((1 : ℝ) / 3)) := by nlinarith

/-! ## (F4) assembly -/

theorem cube_le (y δ : ℝ) (hy : 0 < y) (hδ : 0 < δ) :
    y ^ ((1 : ℝ) / 3) ≤ δ * Real.sqrt y + (δ ^ 2)⁻¹ := by
  set u : ℝ := y ^ ((1 : ℝ) / 6) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hy _
  have e1 : y ^ ((1 : ℝ) / 3) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  have e2 : Real.sqrt y = u ^ 3 := by
    rw [Real.sqrt_eq_rpow, hu, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  rw [e1, e2]
  have hi : 0 ≤ (δ ^ 2)⁻¹ := by positivity
  by_cases h : 1 ≤ δ * u
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg u)]
  · rw [not_le] at h
    have h1 : u < 1 / δ := (lt_div_iff₀ hδ).2 (by rw [mul_comm]; exact h)
    have h2 : u ^ 2 ≤ (1 / δ) ^ 2 := pow_le_pow_left₀ hu0.le h1.le 2
    have h3 : (1 / δ) ^ 2 = (δ ^ 2)⁻¹ := by rw [one_div, inv_pow]
    have h4 : 0 ≤ δ * u ^ 3 := by positivity
    linarith

theorem stmtChebT (hprim : chi4.IsPrimitive) (hP : StmtPsiExp hprim) (hS : StmtSquaresLog)
    (hH : StmtHigherLog) : StmtChebT hprim := by
  intro hGRH hG
  obtain ⟨θ₀, hθ, hF⟩ := hG
  obtain ⟨C₁, h1⟩ := hP hGRH (θ₀ * (Real.sqrt Real.pi / 2)) hF
  obtain ⟨C₂, h2⟩ := hS ((1 - θ₀) / 2) (by linarith)
  obtain ⟨C₃, h3⟩ := hH
  have hs0 : 0 < Real.sqrt Real.pi / 2 := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt Real.pi / 2 := ⟨_, rfl⟩
  rw [← hs] at h1 h2 hs0
  have hc0 : 0 < (1 - θ₀) * s / 4 := div_pos (mul_pos (by linarith) hs0) (by norm_num)
  have hC3 : 0 ≤ C₃ := by
    have := h3 1 one_pos
    rw [Real.one_rpow] at this
    nlinarith [abs_nonneg (psiExp 1 - chebT 1 - sqLog 1)]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (1 - θ₀) * s / 4 / (C₃ + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos hc0 (by linarith)
  have hCδ : C₃ * δ ≤ (1 - θ₀) * s / 4 := by
    rw [hδ]
    have e : C₃ * ((1 - θ₀) * s / 4 / (C₃ + 1)) = (1 - θ₀) * s / 4 * (C₃ / (C₃ + 1)) := by
      field_simp
    rw [e]
    have h : C₃ / (C₃ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  refine ⟨(1 - θ₀) * s / 4, C₁ + C₂ + C₃ + C₃ * (δ ^ 2)⁻¹, hc0, fun y hy => ?_⟩
  have e1 := h1 y hy
  have e2 := h2 y hy
  have e3 := h3 y hy
  have e4 := cube_le y δ hy hδ0
  have hsy := Real.sqrt_nonneg y
  rw [abs_le] at e1 e3
  have e5 : C₃ * y ^ ((1 : ℝ) / 3) ≤ (1 - θ₀) * s / 4 * Real.sqrt y + C₃ * (δ ^ 2)⁻¹ := by
    calc C₃ * y ^ ((1 : ℝ) / 3) ≤ C₃ * (δ * Real.sqrt y + (δ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left e4 hC3
      _ = (C₃ * δ) * Real.sqrt y + C₃ * (δ ^ 2)⁻¹ := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hCδ hsy]
  linarith [e1.1, e1.2, e3.1, e3.2]

end Squares

/-- (F2) prime squares, from the prime number theorem θ(t) ~ t. -/
theorem stmtSquaresLog : StmtSquaresLog := Squares.stmtSquaresLog

/-- (F3) prime powers p^k, k ≥ 3. -/
theorem stmtHigherLog : StmtHigherLog := Squares.stmtHigherLog

/-- (F4) T(y) ≤ C − c√y for all y > 0 (assembly). -/
theorem stmtChebT (hprim : chi4.IsPrimitive) (hP : StmtPsiExp hprim) (hS : StmtSquaresLog)
    (hH : StmtHigherLog) : StmtChebT hprim := Squares.stmtChebT hprim hP hS hH

end ChebyshevBias.Cheb4

#print axioms ChebyshevBias.Cheb4.stmtSquaresLog
#print axioms ChebyshevBias.Cheb4.stmtHigherLog
#print axioms ChebyshevBias.Cheb4.stmtChebT
