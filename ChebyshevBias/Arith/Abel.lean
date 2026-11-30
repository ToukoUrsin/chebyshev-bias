/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Arith/Abel.lean — partial summation: π(x; q, a) in terms of θ(x; q, a).

* `Abel.sum_inv_log_mul`            : Abel summation against `1/log` for a general coefficient sequence.
* `Abel.card_filter_eq`             : the same for the 0/1 indicator of a set of primes.
* `c_abel : Iface.C_abel`           : π(x;q,a) = θ(x;q,a)/log x + ∫₂ˣ θ(t;q,a)/(t log² t) dt  (x ≥ 2).
* `primeCounting_abel`              : the q-free version (Mathlib's theorem, same shape).
* `raceDiff`, `race_abel`           : D(t) = φ(q)·θ(t;q,a) − θ(t);
                                       φ(q)·π(x;q,a) − π(x) = D(x)/log x + ∫₂ˣ D(t)/(t log² t) dt.
* interval-integrability of the three integrands.
-/
import ChebyshevBias.Iface

set_option linter.all false

open Finset Real MeasureTheory

noncomputable section

namespace ChebyshevBias.Abel

/-- Local integrability of `(Σ_{n ≤ t} c n)/(t log² t)` on `[2, x]`. -/
theorem integrableOn_sum_div (c : ℕ → ℝ) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (∑ n ∈ Icc 0 ⌊t⌋₊, c n) / (t * log t ^ 2)) (Set.Icc 2 x) volume := by
  conv => arg 1; ext; rw [div_eq_mul_one_div, mul_comm]
  refine integrableOn_mul_sum_Icc _ (by simp) <| ContinuousOn.integrableOn_Icc fun x hx ↦
    ContinuousAt.continuousWithinAt ?_
  have : x ≠ 0 := by linarith [hx.1]
  have : x * log x ^ 2 ≠ 0 := mul_ne_zero this <| by simp; grind
  fun_prop

/-- Abel summation against `1/log`, for a general coefficient sequence vanishing at `0` and `1`. -/
theorem sum_inv_log_mul (c : ℕ → ℝ) (hc0 : c 0 = 0) (hc1 : c 1 = 0) {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * c n =
      (∑ n ∈ Icc 0 ⌊x⌋₊, c n) / log x
        + ∫ t in (2:ℝ)..x, (∑ n ∈ Icc 0 ⌊t⌋₊, c n) / (t * log t ^ 2) := by
  rw [sum_mul_eq_sub_integral_mul₁ c (f := fun n ↦ (log n)⁻¹) hc0 hc1,
    ← intervalIntegral.integral_of_le hx]
  · have int_deriv (f : ℝ → ℝ) :
        ∫ u in (2:ℝ)..x, deriv (fun x ↦ (log x)⁻¹) u * f u =
        ∫ u in (2:ℝ)..x, f u * -(u * log u ^ 2)⁻¹ :=
      intervalIntegral.integral_congr fun u _ ↦ by simp [field]
    have int_neg (f : ℝ → ℝ) :
        ∫ u in (2:ℝ)..x, f u * -(u * log u ^ 2)⁻¹ = -∫ u in (2:ℝ)..x, f u / (u * log u ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ ↦ by beta_reduce; ring
    rw [int_deriv, int_neg]
    ring
  · intro z ⟨_, _⟩
    have : z ≠ 0 := by linarith
    have : log z ≠ 0 := by apply log_ne_zero_of_pos_of_ne_one <;> linarith
    fun_prop
  · refine ContinuousOn.integrableOn_Icc fun z ⟨_, _⟩ ↦ ContinuousWithinAt.congr ?_
      (fun _ _ ↦ deriv_inv_log_apply) deriv_inv_log_apply
    have : z ≠ 0 := by linarith
    have : log z ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 <| log_ne_zero_of_pos_of_ne_one ?_ ?_ <;> linarith
    exact ContinuousAt.continuousWithinAt <| by fun_prop

/-- For a set of primes, `Ioc 0 N` and `Icc 0 N` give the same filtered set. -/
theorem filter_Ioc_eq_filter_Icc (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P n → n.Prime)
    (N : ℕ) : (Ioc 0 N).filter P = (Icc 0 N).filter P := by
  ext n
  simp only [mem_filter, mem_Ioc, mem_Icc]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨⟨Nat.zero_le _, h2⟩, h3⟩
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨⟨(hP n h3).pos, h2⟩, h3⟩

/-- Partial summation for the counting function of an arbitrary (decidable) set of primes:
`#{p ≤ x : P p} = (Σ_{p ≤ x, P p} log p)/log x + ∫₂ˣ (Σ_{p ≤ t, P p} log p)/(t log² t) dt`. -/
theorem card_filter_eq (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P n → n.Prime) {x : ℝ}
    (hx : 2 ≤ x) :
    (((Icc 0 ⌊x⌋₊).filter P).card : ℝ) =
      (∑ n ∈ (Icc 0 ⌊x⌋₊).filter P, log (n : ℝ)) / log x
        + ∫ t in (2:ℝ)..x, (∑ n ∈ (Icc 0 ⌊t⌋₊).filter P, log (n : ℝ)) / (t * log t ^ 2) := by
  let c : ℕ → ℝ := fun n ↦ if P n then log (n : ℝ) else 0
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c]
  have hS : ∀ t : ℝ, ∑ n ∈ (Icc 0 ⌊t⌋₊).filter P, log (n : ℝ) = ∑ n ∈ Icc 0 ⌊t⌋₊, c n :=
    fun t ↦ by rw [sum_filter]
  have hL : (((Icc 0 ⌊x⌋₊).filter P).card : ℝ) = ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * c n := by
    rw [card_eq_sum_ones, sum_filter]
    push_cast
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases h : P n
    · have hp := hP n h
      have : log (n : ℝ) ≠ 0 :=
        log_ne_zero_of_pos_of_ne_one (mod_cast hp.pos) (mod_cast hp.ne_one)
      simp [c, h, this]
    · simp [c, h]
  simp only [hS]
  rw [hL]
  exact sum_inv_log_mul c hc0 hc1 hx

/-- `θ(t; q, a)` as a sum over `Icc 0 ⌊t⌋₊`. -/
theorem thetaMod_eq_sum_Icc (q : ℕ) (a : ZMod q) (t : ℝ) :
    thetaMod q a t =
      ∑ n ∈ (Icc 0 ⌊t⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod q) = a), log (n : ℝ) := by
  unfold thetaMod
  rw [filter_Ioc_eq_filter_Icc _ (fun n h ↦ h.1)]

/-- `π(x; q, a)` as the cardinality of a filter of `Icc 0 ⌊x⌋₊`. -/
theorem primeCountingMod_eq_card (q : ℕ) (a : ZMod q) (x : ℝ) :
    primeCountingMod x q a =
      ((Icc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod q) = a)).card := by
  unfold primeCountingMod Nat.primeCountingMod
  rw [Nat.range_succ_eq_Icc_zero]

/-- Sanity: `π(x; q, a) ≤ π(x)`. -/
theorem primeCountingMod_le_primeCounting (q : ℕ) (a : ZMod q) (x : ℝ) :
    primeCountingMod x q a ≤ Nat.primeCounting ⌊x⌋₊ := by
  rw [primeCountingMod_eq_card]
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [Nat.range_succ_eq_Icc_zero]
  exact card_le_card fun n hn ↦ by
    simp only [mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩

/-- `θ(t; q, a)/(t log² t)` is integrable on `[2, x]`. -/
theorem integrableOn_thetaMod_div (q : ℕ) (a : ZMod q) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ thetaMod q a t / (t * log t ^ 2)) (Set.Icc 2 x) volume := by
  have h := integrableOn_sum_div
    (fun n : ℕ ↦ if n.Prime ∧ (n : ZMod q) = a then log (n : ℝ) else 0) x
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
  beta_reduce
  rw [thetaMod_eq_sum_Icc, sum_filter]

/-- `θ(t; q, a)/(t log² t)` is interval integrable between any two points `≥ 2`. -/
theorem intervalIntegrable_thetaMod_div (q : ℕ) (a : ZMod q) {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    IntervalIntegrable (fun t : ℝ ↦ thetaMod q a t / (t * log t ^ 2)) volume u v :=
  IntegrableOn.intervalIntegrable <|
    (integrableOn_thetaMod_div q a (max u v)).mono_set (Set.Icc_subset_Icc (le_inf hu hv) le_rfl)

/-- `θ(t)/(t log² t)` is interval integrable between any two points `≥ 2`. -/
theorem intervalIntegrable_theta_div {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * log t ^ 2)) volume u v :=
  IntegrableOn.intervalIntegrable <|
    (Chebyshev.integrableOn_theta_div_id_mul_log_sq (max u v)).mono_set
      (Set.Icc_subset_Icc (le_inf hu hv) le_rfl)

end ChebyshevBias.Abel

namespace ChebyshevBias

open Abel

/-- **Partial summation in a residue class** (`Iface.C_abel`):
`π(x; q, a) = θ(x; q, a)/log x + ∫₂ˣ θ(t; q, a)/(t log² t) dt` for `x ≥ 2`. -/
theorem c_abel : Iface.C_abel := by
  unfold Iface.C_abel
  intro q _ a x hx
  rw [primeCountingMod_eq_card]
  simp only [thetaMod_eq_sum_Icc]
  exact card_filter_eq _ (fun n h ↦ h.1) hx

/-- The same without the `NeZero q` instance (it is not needed). -/
theorem primeCountingMod_abel (q : ℕ) (a : ZMod q) {x : ℝ} (hx : 2 ≤ x) :
    (primeCountingMod x q a : ℝ)
      = thetaMod q a x / Real.log x + ∫ t in (2:ℝ)..x, thetaMod q a t / (t * Real.log t ^ 2) := by
  rw [primeCountingMod_eq_card]
  simp only [thetaMod_eq_sum_Icc]
  exact card_filter_eq _ (fun n h ↦ h.1) hx

/-- The `q`-free version, in the same shape (this is Mathlib's
`Chebyshev.primeCounting_eq_theta_div_log_add_integral`). -/
theorem primeCounting_abel {x : ℝ} (hx : 2 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ)
      = Chebyshev.theta x / Real.log x
        + ∫ t in (2:ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) :=
  Chebyshev.primeCounting_eq_theta_div_log_add_integral hx

/-- `D(t) = φ(q)·θ(t; q, a) − θ(t)`. -/
def raceDiff (q : ℕ) (a : ZMod q) (t : ℝ) : ℝ :=
  (q.totient : ℝ) * thetaMod q a t - Chebyshev.theta t

/-- `D(t)/(t log² t)` is interval integrable between any two points `≥ 2`. -/
theorem intervalIntegrable_raceDiff_div (q : ℕ) (a : ZMod q) {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    IntervalIntegrable (fun t : ℝ ↦ raceDiff q a t / (t * Real.log t ^ 2)) volume u v := by
  have h := ((intervalIntegrable_thetaMod_div q a hu hv).const_mul (q.totient : ℝ)).sub
    (intervalIntegrable_theta_div hu hv)
  have e : (fun t : ℝ ↦ raceDiff q a t / (t * Real.log t ^ 2)) = fun t : ℝ ↦
      (q.totient : ℝ) * (thetaMod q a t / (t * Real.log t ^ 2))
        - Chebyshev.theta t / (t * Real.log t ^ 2) := by
    funext t
    simp only [raceDiff]
    ring
  rw [e]
  exact h

/-- The integral of `D(t)/(t log² t)` splits. -/
theorem integral_raceDiff_div (q : ℕ) (a : ZMod q) {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    ∫ t in u..v, raceDiff q a t / (t * Real.log t ^ 2)
      = (q.totient : ℝ) * (∫ t in u..v, thetaMod q a t / (t * Real.log t ^ 2))
        - ∫ t in u..v, Chebyshev.theta t / (t * Real.log t ^ 2) := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((intervalIntegrable_thetaMod_div q a hu hv).const_mul _) (intervalIntegrable_theta_div hu hv)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [raceDiff]
  ring

/-- **Difference form**: `φ(q)·π(x; q, a) − π(x) = D(x)/log x + ∫₂ˣ D(t)/(t log² t) dt` for `x ≥ 2`,
where `D(t) = φ(q)·θ(t; q, a) − θ(t)`. -/
theorem race_abel (q : ℕ) (a : ZMod q) {x : ℝ} (hx : 2 ≤ x) :
    (q.totient : ℝ) * (primeCountingMod x q a : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)
      = raceDiff q a x / Real.log x
        + ∫ t in (2:ℝ)..x, raceDiff q a t / (t * Real.log t ^ 2) := by
  rw [integral_raceDiff_div q a le_rfl hx, primeCountingMod_abel q a hx, primeCounting_abel hx,
    raceDiff]
  ring

end ChebyshevBias
