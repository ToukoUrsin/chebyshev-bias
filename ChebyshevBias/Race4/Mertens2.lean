/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Race4/Mertens2.lean — (G1) Mertens' second theorem with rate O(1/log x):
  ∃ M C, ∀ x ≥ 2, |Σ_{p ≤ x} 1/p − log log x − M| ≤ C / log x.
Derived from Zeta23.Cheb.mertensFirst (Σ_{n≤x} Λ(n)/n = log x + O(1)), the convergence of the
proper-prime-power part, and Abel summation with f = 1/log.
-/
import Mathlib
import ChebyshevBias.Race4.Defs
import Zeta23.Chebyshev

set_option linter.all false

open MeasureTheory Filter Topology Finset

noncomputable section
namespace ChebyshevBias.Mertens2

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- c n = log n / n on primes, 0 elsewhere. -/
def c (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0

/-- A(t) = Σ_{p ≤ t} log p / p. -/
def A (t : ℝ) : ℝ := ∑ k ∈ Icc 0 ⌊t⌋₊, c k

/-- contribution of the proper prime powers. -/
def d (n : ℕ) : ℝ := Λ n / n - c n

/-- (t log² t)⁻¹ = −(1/log)'. -/
def h (t : ℝ) : ℝ := (t * Real.log t ^ 2)⁻¹

/-- R(t) = A(t) − log t. -/
def R (t : ℝ) : ℝ := A t - Real.log t

lemma c_zero : c 0 = 0 := by simp [c]
lemma c_one : c 1 = 0 := by simp [c]

lemma d_nonneg (n : ℕ) : 0 ≤ d n := by
  unfold d c
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]; simp
  · simpa using div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)

lemma term_nonneg (p k : ℕ) : 0 ≤ Real.log p / (p : ℝ) ^ k :=
  div_nonneg (Real.log_natCast_nonneg p) (by positivity)

lemma d_le (n N : ℕ) (hn : n ≤ N) :
    d n ≤ ∑ p ∈ range (N + 1), ∑ k ∈ Ico 2 (N + 1),
      (if p ^ k = n then Real.log p / (p : ℝ) ^ k else 0) := by
  have hnn : ∀ p ∈ range (N + 1), 0 ≤ ∑ k ∈ Ico 2 (N + 1),
      (if p ^ k = n then Real.log p / (p : ℝ) ^ k else 0) := fun p _ =>
    Finset.sum_nonneg fun k _ => by split_ifs; exacts [term_nonneg p k, le_rfl]
  by_cases hpp : IsPrimePow n ∧ ¬ n.Prime
  · obtain ⟨hpp, hnp⟩ := hpp
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · have : k = 1 := by omega
        subst this
        exact absurd (by simpa using hp) hnp
      · exact h
    have hpN : p ≤ N := (Nat.le_self_pow hk.ne' p).trans hn
    have hkN : k ≤ N := (Nat.lt_pow_self hp.one_lt).le.trans hn
    have hd : d (p ^ k) = Real.log p / (p : ℝ) ^ k := by
      unfold d c
      rw [if_neg hnp, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      push_cast
      ring
    rw [hd]
    calc Real.log p / (p : ℝ) ^ k
        = (if p ^ k = p ^ k then Real.log p / (p : ℝ) ^ k else 0) := by simp
      _ ≤ ∑ k' ∈ Ico 2 (N + 1), (if p ^ k' = p ^ k then Real.log p / (p : ℝ) ^ k' else 0) :=
          Finset.single_le_sum
            (f := fun k' => (if p ^ k' = p ^ k then Real.log p / (p : ℝ) ^ k' else 0))
            (fun k' _ => by split_ifs; exacts [term_nonneg p k', le_rfl])
            (Finset.mem_Ico.2 ⟨hk2, by omega⟩)
      _ ≤ _ := Finset.single_le_sum
            (f := fun p' => ∑ k' ∈ Ico 2 (N + 1),
              (if p' ^ k' = p ^ k then Real.log p' / (p' : ℝ) ^ k' else 0))
            hnn (Finset.mem_range.2 (by omega))
  · have hd0 : d n = 0 := by
      unfold d c
      by_cases hp : n.Prime
      · rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp]; simp
      · have : ¬ IsPrimePow n := fun h' => hpp ⟨h', hp⟩
        rw [if_neg hp, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 this]; simp
    rw [hd0]
    exact Finset.sum_nonneg hnn

lemma sum_d_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, d n ≤ ∑ p ∈ range (N + 1), ∑ k ∈ Ico 2 (N + 1), Real.log p / (p : ℝ) ^ k := by
  calc ∑ n ∈ Ioc 0 N, d n
      ≤ ∑ n ∈ Ioc 0 N, ∑ p ∈ range (N + 1), ∑ k ∈ Ico 2 (N + 1),
          (if p ^ k = n then Real.log p / (p : ℝ) ^ k else 0) :=
        Finset.sum_le_sum fun n hn => d_le n N (Finset.mem_Ioc.1 hn).2
    _ = ∑ p ∈ range (N + 1), ∑ k ∈ Ico 2 (N + 1), ∑ n ∈ Ioc 0 N,
          (if p ^ k = n then Real.log p / (p : ℝ) ^ k else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun k _ => ?_
        rw [Finset.sum_ite_eq]
        split_ifs
        exacts [le_rfl, term_nonneg p k]

lemma geom_le (p M : ℕ) :
    ∑ k ∈ Ico 2 M, Real.log p / (p : ℝ) ^ k ≤ 4 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
  rcases Nat.lt_or_ge p 2 with hp | hp
  · have h0 : Real.log (p : ℝ) = 0 := by interval_cases p <;> simp
    rw [Finset.sum_eq_zero (fun k _ => by rw [h0, zero_div])]
    positivity
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hp0 : (0 : ℝ) < p := by linarith
    set r : ℝ := (p : ℝ)⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.2 hp0.le
    have hr2 : r ≤ 1 / 2 := by
      rw [hr, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
    have hlog0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hlog : Real.log p ≤ 2 * (p : ℝ) ^ ((1 / 2 : ℝ)) := by
      have := Real.log_le_rpow_div hp0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      linarith
    have hgeom : ∑ k ∈ Ico 2 M, r ^ k ≤ 2 * r ^ 2 := by
      refine (geom_sum_Ico_le_of_lt_one hr0 (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg r]
    have e : (p : ℝ) ^ (-(3 / 2) : ℝ) = (p : ℝ) ^ ((1 / 2 : ℝ)) * r ^ 2 := by
      rw [show (-(3 / 2) : ℝ) = 1 / 2 + (-2) by norm_num, Real.rpow_add hp0,
        Real.rpow_neg hp0.le, Real.rpow_two, hr, inv_pow]
    have hsq : 0 ≤ (p : ℝ) ^ ((1 / 2 : ℝ)) := Real.rpow_nonneg hp0.le _
    calc ∑ k ∈ Ico 2 M, Real.log p / (p : ℝ) ^ k
        = Real.log p * ∑ k ∈ Ico 2 M, r ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hr, inv_pow, div_eq_mul_inv]
      _ ≤ Real.log p * (2 * r ^ 2) := mul_le_mul_of_nonneg_left hgeom hlog0
      _ ≤ (2 * (p : ℝ) ^ ((1 / 2 : ℝ))) * (2 * r ^ 2) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = 4 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by rw [e]; ring

lemma sum_d_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, ∑ n ∈ Ioc 0 N, d n ≤ D := by
  have hs : Summable (fun p : ℕ => 4 * (p : ℝ) ^ (-(3 / 2) : ℝ)) :=
    (Real.summable_nat_rpow.2 (by norm_num)).mul_left 4
  have hnn : ∀ p : ℕ, 0 ≤ 4 * (p : ℝ) ^ (-(3 / 2) : ℝ) := fun p => by positivity
  refine ⟨∑' p : ℕ, 4 * (p : ℝ) ^ (-(3 / 2) : ℝ), tsum_nonneg hnn, fun N => ?_⟩
  calc ∑ n ∈ Ioc 0 N, d n
      ≤ ∑ p ∈ range (N + 1), ∑ k ∈ Ico 2 (N + 1), Real.log p / (p : ℝ) ^ k := sum_d_le N
    _ ≤ ∑ p ∈ range (N + 1), 4 * (p : ℝ) ^ (-(3 / 2) : ℝ) :=
        Finset.sum_le_sum fun p _ => geom_le p (N + 1)
    _ ≤ _ := hs.sum_le_tsum _ (fun p _ => hnn p)

/-- Mertens' first theorem over primes: Σ_{p ≤ t} log p / p = log t + O(1). -/
lemma R_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t → |R t| ≤ K := by
  obtain ⟨D, hD0, hD⟩ := sum_d_bound
  refine ⟨Real.log 4 + 4 + D, by have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith,
    fun t ht => ?_⟩
  have h1 := Zeta23.Cheb.mertensFirst ht
  have hA : A t = ∑ k ∈ Ioc 0 ⌊t⌋₊, c k := by
    unfold A
    symm
    refine Finset.sum_subset (fun k hk => ?_) (fun k hk hk' => ?_)
    · simp only [Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢; omega
    · have : k = 0 := by
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hk hk'; omega
      rw [this, c_zero]
    
  have hsplit : (∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n / (n : ℝ)) = A t + ∑ n ∈ Ioc 0 ⌊t⌋₊, d n := by
    rw [hA, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by unfold d; ring
  have hd0 : 0 ≤ ∑ n ∈ Ioc 0 ⌊t⌋₊, d n := Finset.sum_nonneg fun n _ => d_nonneg n
  have hd1 := hD ⌊t⌋₊
  rw [hsplit] at h1
  unfold R
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

lemma measurable_R : Measurable R := by
  unfold R A
  exact ((measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Icc 0 n, c k)).comp
    Nat.measurable_floor).sub Real.measurable_log

lemma h_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ h t :=
  inv_nonneg.2 (mul_nonneg ht (sq_nonneg _))

lemma log_pos' {t : ℝ} (ht : 1 < t) : 0 < Real.log t := Real.log_pos ht

lemma hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t : ℝ => (Real.log t)⁻¹) (-h t) t := by
  have h0 : t ≠ 0 := by linarith
  have hl : Real.log t ≠ 0 := (log_pos' ht).ne'
  convert (Real.hasDerivAt_log h0).inv hl using 1
  unfold h
  field_simp

lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t : ℝ => -(Real.log t)⁻¹) (h t) t := by
  have := (hasDerivAt_inv_log ht).neg
  rw [neg_neg] at this
  exact this

lemma tendsto_neg_inv_log : Tendsto (fun t : ℝ => -(Real.log t)⁻¹) atTop (𝓝 0) := by
  simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.neg

lemma h_integrableOn {a : ℝ} (ha : 1 < a) : IntegrableOn h (Set.Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (g := fun t : ℝ => -(Real.log t)⁻¹)
    (fun x hx => hasDerivAt_neg_inv_log (lt_of_lt_of_le ha hx))
    (fun x hx => h_nonneg (by have := Set.mem_Ioi.1 hx; linarith)) tendsto_neg_inv_log

lemma integral_h {a : ℝ} (ha : 1 < a) : ∫ t in Set.Ioi a, h t = (Real.log a)⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun t : ℝ => -(Real.log t)⁻¹)
    (fun x hx => hasDerivAt_neg_inv_log (lt_of_lt_of_le ha hx)) (h_integrableOn ha)
    tendsto_neg_inv_log]
  simp

lemma Rh_bound {K : ℝ} (hK : ∀ t : ℝ, 1 ≤ t → |R t| ≤ K) {a : ℝ} (ha : 1 < a) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi a)), ‖R t * h t‖ ≤ K * h t := by
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  have ht1 : 1 < t := lt_trans ha ht
  have hh : 0 ≤ h t := h_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_right (hK t ht1.le) hh

lemma Rh_integrableOn {K : ℝ} (hK : ∀ t : ℝ, 1 ≤ t → |R t| ≤ K) {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t => R t * h t) (Set.Ioi a) := by
  have hmeas : Measurable h := by
    unfold h
    exact (measurable_id.mul (Real.measurable_log.pow_const 2)).inv
  exact Integrable.mono' ((h_integrableOn ha).const_mul K)
    (measurable_R.mul hmeas).aestronglyMeasurable (Rh_bound hK ha)

lemma tail_bound {K : ℝ} (hK : ∀ t : ℝ, 1 ≤ t → |R t| ≤ K) {a : ℝ} (ha : 1 < a) :
    |∫ t in Set.Ioi a, R t * h t| ≤ K * (Real.log a)⁻¹ := by
  have := norm_integral_le_of_norm_le ((h_integrableOn ha).const_mul K) (Rh_bound hK ha)
  rwa [integral_const_mul, integral_h ha, Real.norm_eq_abs] at this

lemma hasDerivAt_log_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t : ℝ => Real.log (Real.log t)) (h t * Real.log t) t := by
  have h0 : t ≠ 0 := by linarith
  have hl : Real.log t ≠ 0 := (log_pos' ht).ne'
  have := (Real.hasDerivAt_log hl).comp t (Real.hasDerivAt_log h0)
  have e : h t * Real.log t = (Real.log t)⁻¹ * t⁻¹ := by unfold h; field_simp
  rw [e]; exact this

lemma hl_intervalIntegrable {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => h t * Real.log t) volume 2 x := by
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := fun t : ℝ => Real.log (Real.log t)) ?_ ?_ ?_
  · intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact (hasDerivAt_log_log (by linarith [ht.1])).continuousAt.continuousWithinAt
  · intro t ht
    rw [min_eq_left hx] at ht
    exact hasDerivAt_log_log (by linarith [ht.1])
  · intro t ht
    rw [min_eq_left hx] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    exact mul_nonneg (h_nonneg (by linarith)) (log_pos' ht1).le

lemma integral_hl {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in Set.Ioc 2 x, h t * Real.log t = Real.log (Real.log x) - Real.log (Real.log 2) := by
  rw [← intervalIntegral.integral_of_le hx]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Real.log (Real.log t))
    (fun t ht => ?_) (hl_intervalIntegrable hx)
  rw [Set.uIcc_of_le hx] at ht
  exact hasDerivAt_log_log (by linarith [ht.1])

lemma sum_primes_eq {x : ℝ} :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, 1 / (p : ℝ))
      = ∑ k ∈ Icc 0 ⌊x⌋₊, (Real.log k)⁻¹ * c k := by
  rw [Finset.sum_filter]
  have : ∑ k ∈ Icc 0 ⌊x⌋₊, (Real.log k)⁻¹ * c k = ∑ k ∈ Icc 1 ⌊x⌋₊, (Real.log k)⁻¹ * c k := by
    symm
    refine Finset.sum_subset (fun k hk => ?_) (fun k hk hk' => ?_)
    · simp only [Finset.mem_Icc] at hk ⊢; omega
    · have : k = 0 := by
        simp only [Finset.mem_Icc] at hk hk'; omega
      rw [this, c_zero, mul_zero]
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold c
  split_ifs with hk
  · have hk1 : (1 : ℝ) < k := by exact_mod_cast hk.one_lt
    have hl : Real.log k ≠ 0 := (log_pos' hk1).ne'
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    field_simp
  · simp

/-- the exact identity behind Mertens' second theorem. -/
lemma key_identity {K : ℝ} (hK : ∀ t : ℝ, 1 ≤ t → |R t| ≤ K) {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, 1 / (p : ℝ))
      = 1 + (Real.log x)⁻¹ * R x + Real.log (Real.log x) - Real.log (Real.log 2)
        + (∫ t in Set.Ioi 2, R t * h t) - ∫ t in Set.Ioi x, R t * h t := by
  have hx1 : 1 < x := by linarith
  have hlx : Real.log x ≠ 0 := (log_pos' hx1).ne'
  have hderiv : ∀ t : ℝ, 1 < t → deriv (fun t : ℝ => (Real.log t)⁻¹) t = -h t :=
    fun t ht => (hasDerivAt_inv_log ht).deriv
  have hint : IntegrableOn (deriv (fun t : ℝ => (Real.log t)⁻¹)) (Set.Icc 2 x) := by
    have h1 : IntegrableOn (fun t => -h t) (Set.Icc 2 x) :=
      ((h_integrableOn (a := 3 / 2) (by norm_num)).mono_set
        (fun t ht => by have := ht.1; simp only [Set.mem_Ioi]; linarith)).neg
    exact h1.congr_fun (fun t ht => (hderiv t (by linarith [ht.1])).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c c_zero c_one x
    (f := fun t : ℝ => (Real.log t)⁻¹)
    (fun t ht => (hasDerivAt_inv_log (by linarith [ht.1])).differentiableAt) hint
  rw [sum_primes_eq, habel]
  have hcongr : ∫ t in Set.Ioc 2 x, deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k
      = ∫ t in Set.Ioc 2 x, (-(h t * Real.log t) - R t * h t) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht1 : 1 < t := by linarith [ht.1]
    simp only [hderiv t ht1, R, A]
    ring
  have hRh2 := Rh_integrableOn hK (a := 2) (by norm_num)
  have hRhI : IntegrableOn (fun t => R t * h t) (Set.Ioc 2 x) :=
    hRh2.mono_set Set.Ioc_subset_Ioi_self
  have hlI : IntegrableOn (fun t => h t * Real.log t) (Set.Ioc 2 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 (hl_intervalIntegrable hx)
  have hsplit : ∫ t in Set.Ioc 2 x, R t * h t
      = (∫ t in Set.Ioi 2, R t * h t) - ∫ t in Set.Ioi x, R t * h t := by
    rw [intervalIntegral.integral_Ioi_sub_Ioi hRh2 hx, intervalIntegral.integral_of_le hx]
  rw [hcongr, integral_sub (f := fun t => -(h t * Real.log t)) (g := fun t => R t * h t)
    hlI.neg hRhI, integral_neg, integral_hl hx, hsplit]
  have hAx : (∑ k ∈ Icc 0 ⌊x⌋₊, c k) = Real.log x + R x := by unfold R A; ring
  rw [hAx]
  field_simp
  ring

end ChebyshevBias.Mertens2

namespace ChebyshevBias

open ChebyshevBias.Mertens2 in
/-- (G1) Mertens' second theorem with rate O(1/log x). -/
theorem mertens_second : Race4.StmtG1 := by
  unfold Race4.StmtG1
  obtain ⟨K, hK0, hK⟩ := R_bound
  refine ⟨1 - Real.log (Real.log 2) + ∫ t in Set.Ioi 2, R t * h t, 2 * K, fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  rw [key_identity hK hx]
  have e : 1 + (Real.log x)⁻¹ * R x + Real.log (Real.log x) - Real.log (Real.log 2)
        + (∫ t in Set.Ioi 2, R t * h t) - (∫ t in Set.Ioi x, R t * h t) - Real.log (Real.log x)
        - (1 - Real.log (Real.log 2) + ∫ t in Set.Ioi 2, R t * h t)
      = (Real.log x)⁻¹ * R x - ∫ t in Set.Ioi x, R t * h t := by ring
  rw [e]
  have h1 : |(Real.log x)⁻¹ * R x| ≤ K * (Real.log x)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hlx), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK x hx1.le) (inv_pos.2 hlx).le
  have h2 := tail_bound hK hx1
  calc |(Real.log x)⁻¹ * R x - ∫ t in Set.Ioi x, R t * h t|
      ≤ |(Real.log x)⁻¹ * R x| + |∫ t in Set.Ioi x, R t * h t| := abs_sub _ _
    _ ≤ K * (Real.log x)⁻¹ + K * (Real.log x)⁻¹ := add_le_add h1 h2
    _ = 2 * K / Real.log x := by rw [div_eq_mul_inv]; ring

end ChebyshevBias
