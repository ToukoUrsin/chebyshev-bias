/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Arith/Sanity.lean — sanity and API lemmas for `ChebyshevBias/Arith/Defs.lean` (psiMod, thetaMod,
psiModE, sqrtCount) and for the arithmetic part of `ChebyshevBias/Defs.lean` (primeCountingMod,
raceVector, wintnerFun).  No hypotheses anywhere in this file.

Local boundedness is stated in the plain shape `∀ Y, ∃ C, ∀ y ∈ Set.Icc 0 Y, |F y| ≤ C`
(resp. `‖F y‖ ≤ C` for vectors), which is definitionally `ChebyshevBias.LocBdd F` of
`Abstract/Api.lean` (this file does not import it).

Everything lives in namespace `ChebyshevBias.Sanity` (several names also exist in `Abstract/Api.lean`
and in other namespaces; this file is self-contained on top of `Arith/Defs.lean`).
-/
import ChebyshevBias.Arith.Defs

set_option linter.all false

namespace ChebyshevBias.Sanity

/-- Any two elements of `ZMod 1` are equal. -/
theorem zmod_one_eq (a b : ZMod 1) : a = b := (ZMod.subsingleton_iff.2 rfl).elim a b

/-! ## 1. `Nat.primeCountingMod` and `primeCountingMod` -/

/-- `π(n; q, a)` counts the primes `≤ n` in the class `a`. -/
theorem natPrimeCountingMod_eq_card (n q : ℕ) (a : ZMod q) :
    Nat.primeCountingMod n q a
      = ((Nat.primesLE n).filter fun p : ℕ => (p : ZMod q) = a).card := by
  unfold Nat.primeCountingMod
  rw [Nat.primesLE_eq_filter_range, Finset.filter_filter]

theorem natPrimeCountingMod_le_primeCounting (n q : ℕ) (a : ZMod q) :
    Nat.primeCountingMod n q a ≤ Nat.primeCounting n := by
  rw [natPrimeCountingMod_eq_card, ← Nat.primesLE_card_eq_primeCounting]
  exact Finset.card_filter_le _ _

/-- Summing `π(n; q, a)` over all residue classes gives `π(n)`. -/
theorem sum_natPrimeCountingMod (n q : ℕ) [NeZero q] :
    ∑ a : ZMod q, Nat.primeCountingMod n q a = Nat.primeCounting n := by
  rw [← Nat.primesLE_card_eq_primeCounting,
    Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ => (p : ZMod q)) (s := Nat.primesLE n)
      (t := Finset.univ) (fun _ _ => by simp)]
  exact Finset.sum_congr rfl fun a _ => natPrimeCountingMod_eq_card n q a

theorem natPrimeCountingMod_one (n : ℕ) (a : ZMod 1) :
    Nat.primeCountingMod n 1 a = Nat.primeCounting n := by
  rw [natPrimeCountingMod_eq_card,
    Finset.filter_true_of_mem (fun _ _ => zmod_one_eq _ _),
    Nat.primesLE_card_eq_primeCounting]

theorem natPrimeCountingMod_mono (q : ℕ) (a : ZMod q) :
    Monotone (fun n : ℕ => Nat.primeCountingMod n q a) := by
  intro m n hmn
  unfold Nat.primeCountingMod
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_subset_range.2 (Nat.succ_le_succ hmn)))

/-- `π(x; 1, a) = π(⌊x⌋)`. -/
theorem primeCountingMod_one (x : ℝ) (a : ZMod 1) :
    primeCountingMod x 1 a = Nat.primeCounting ⌊x⌋₊ :=
  natPrimeCountingMod_one _ _

/-- `Σ_a π(x; q, a) = π(⌊x⌋)`. -/
theorem sum_primeCountingMod (q : ℕ) [NeZero q] (x : ℝ) :
    ∑ a : ZMod q, primeCountingMod x q a = Nat.primeCounting ⌊x⌋₊ :=
  sum_natPrimeCountingMod _ q

theorem primeCountingMod_le_primeCounting (q : ℕ) (a : ZMod q) (x : ℝ) :
    primeCountingMod x q a ≤ Nat.primeCounting ⌊x⌋₊ :=
  natPrimeCountingMod_le_primeCounting _ q a

theorem primeCountingMod_mono (q : ℕ) (a : ZMod q) :
    Monotone (fun x : ℝ => primeCountingMod x q a) :=
  fun x y hxy => natPrimeCountingMod_mono q a (Nat.floor_le_floor hxy)

theorem primeCounting_floor_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) :
    Nat.primeCounting ⌊x⌋₊ = 0 := by
  have h : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).2 (by exact_mod_cast hx)
  exact Nat.primeCounting_eq_zero_iff.2 (by omega)

theorem primeCountingMod_eq_zero_of_lt_two (q : ℕ) (a : ZMod q) {x : ℝ} (hx : x < 2) :
    primeCountingMod x q a = 0 :=
  Nat.le_zero.1 ((primeCountingMod_le_primeCounting q a x).trans
    (primeCounting_floor_eq_zero_of_lt_two hx).le)

/-! ## 2. `psiMod` and `thetaMod` -/

/-- The shape used in `Iface.B_smoothPsi_sandwich`:
`ψ(x; q, a) = Σ_{0 < n ≤ ⌊x⌋} Λ(n)·1_{n ≡ a (q)}`. -/
theorem psiMod_eq_sum_ite (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiMod q a x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      ArithmeticFunction.vonMangoldt n * (if (n : ZMod q) = a then 1 else 0) := by
  unfold psiMod
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp

theorem thetaMod_eq_sum_ite (q : ℕ) (a : ZMod q) (x : ℝ) :
    thetaMod q a x = ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊,
      (if p.Prime ∧ (p : ZMod q) = a then Real.log p else 0) := by
  unfold thetaMod
  rw [Finset.sum_filter]

theorem psiMod_one (a : ZMod 1) (x : ℝ) : psiMod 1 a x = Chebyshev.psi x := by
  unfold psiMod Chebyshev.psi
  rw [Finset.filter_true_of_mem fun _ _ => zmod_one_eq _ _]

theorem thetaMod_one (a : ZMod 1) (x : ℝ) : thetaMod 1 a x = Chebyshev.theta x := by
  unfold thetaMod Chebyshev.theta
  refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
  exact and_iff_left (zmod_one_eq _ _)

/-- `Σ_a ψ(x; q, a) = ψ(x)`. -/
theorem sum_psiMod (q : ℕ) [NeZero q] (x : ℝ) :
    ∑ a : ZMod q, psiMod q a x = Chebyshev.psi x := by
  unfold psiMod Chebyshev.psi
  exact Finset.sum_fiberwise _ _ _

/-- `Σ_a θ(x; q, a) = θ(x)`. -/
theorem sum_thetaMod (q : ℕ) [NeZero q] (x : ℝ) :
    ∑ a : ZMod q, thetaMod q a x = Chebyshev.theta x := by
  unfold thetaMod Chebyshev.theta
  rw [← Finset.sum_fiberwise ((Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime) (fun p : ℕ => (p : ZMod q))
    (fun p : ℕ => Real.log p)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.filter_filter]

theorem psiMod_floor (q : ℕ) (a : ZMod q) (x : ℝ) : psiMod q a (⌊x⌋₊ : ℝ) = psiMod q a x := by
  unfold psiMod
  rw [Nat.floor_natCast]

theorem thetaMod_floor (q : ℕ) (a : ZMod q) (x : ℝ) :
    thetaMod q a (⌊x⌋₊ : ℝ) = thetaMod q a x := by
  unfold thetaMod
  rw [Nat.floor_natCast]

theorem psiMod_nonneg (q : ℕ) (a : ZMod q) (x : ℝ) : 0 ≤ psiMod q a x :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem thetaMod_nonneg (q : ℕ) (a : ZMod q) (x : ℝ) : 0 ≤ thetaMod q a x :=
  Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _

theorem psiMod_mono (q : ℕ) (a : ZMod q) : Monotone (psiMod q a) := by
  intro x y hxy
  unfold psiMod
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc le_rfl (Nat.floor_le_floor hxy)))
    fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem thetaMod_mono (q : ℕ) (a : ZMod q) : Monotone (thetaMod q a) := by
  intro x y hxy
  unfold thetaMod
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc le_rfl (Nat.floor_le_floor hxy)))
    fun n _ _ => Real.log_natCast_nonneg _

/-- `θ(x; q, a) ≤ ψ(x; q, a)`. -/
theorem thetaMod_le_psiMod (q : ℕ) (a : ZMod q) (x : ℝ) : thetaMod q a x ≤ psiMod q a x := by
  unfold thetaMod psiMod
  have h : ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a), Real.log p
      = ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a),
          ArithmeticFunction.vonMangoldt p :=
    Finset.sum_congr rfl fun p hp =>
      (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2.1).symm
  rw [h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.2⟩

/-- `ψ(x; q, a) ≤ ψ(x)`. -/
theorem psiMod_le_psi (q : ℕ) (a : ZMod q) (x : ℝ) : psiMod q a x ≤ Chebyshev.psi x := by
  unfold psiMod Chebyshev.psi
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg

/-- `θ(x; q, a) ≤ θ(x)`. -/
theorem thetaMod_le_theta (q : ℕ) (a : ZMod q) (x : ℝ) : thetaMod q a x ≤ Chebyshev.theta x := by
  unfold thetaMod Chebyshev.theta
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    fun n _ _ => Real.log_natCast_nonneg _
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

/-- `0 ≤ θ(x; q, a) ≤ ψ(x; q, a) ≤ ψ(x)`. -/
theorem thetaMod_psiMod_chain (q : ℕ) (a : ZMod q) (x : ℝ) :
    0 ≤ thetaMod q a x ∧ thetaMod q a x ≤ psiMod q a x ∧ psiMod q a x ≤ Chebyshev.psi x :=
  ⟨thetaMod_nonneg q a x, thetaMod_le_psiMod q a x, psiMod_le_psi q a x⟩

/-- Chebyshev's bound: `ψ(x; q, a) ≤ (log 4 + 4)·x`. -/
theorem psiMod_le_const_mul_self (q : ℕ) (a : ZMod q) {x : ℝ} (hx : 0 ≤ x) :
    psiMod q a x ≤ (Real.log 4 + 4) * x :=
  (psiMod_le_psi q a x).trans (Chebyshev.psi_le_const_mul_self hx)

theorem psiMod_eq_zero_of_lt_two (q : ℕ) (a : ZMod q) {x : ℝ} (hx : x < 2) : psiMod q a x = 0 :=
  le_antisymm ((psiMod_le_psi q a x).trans (Chebyshev.psi_eq_zero_of_lt_two hx).le)
    (psiMod_nonneg q a x)

theorem thetaMod_eq_zero_of_lt_two (q : ℕ) (a : ZMod q) {x : ℝ} (hx : x < 2) :
    thetaMod q a x = 0 :=
  le_antisymm ((thetaMod_le_psiMod q a x).trans (psiMod_eq_zero_of_lt_two q a hx).le)
    (thetaMod_nonneg q a x)

/-- `psiModE 1 a` is Wintner's function. -/
theorem psiModE_one (a : ZMod 1) : psiModE 1 a = wintnerFun := by
  funext y
  simp [psiModE, wintnerFun, psiMod_one]

/-! ## 3. Measurability -/

theorem measurable_psiMod (q : ℕ) (a : ZMod q) : Measurable (psiMod q a) :=
  (psiMod_mono q a).measurable

theorem measurable_thetaMod (q : ℕ) (a : ZMod q) : Measurable (thetaMod q a) :=
  (thetaMod_mono q a).measurable

theorem measurable_psi : Measurable Chebyshev.psi := Chebyshev.psi_mono.measurable

theorem measurable_theta : Measurable Chebyshev.theta := Chebyshev.theta_mono.measurable

theorem measurable_primeCountingMod (q : ℕ) (a : ZMod q) :
    Measurable (fun x : ℝ => (primeCountingMod x q a : ℝ)) :=
  (show Monotone fun x : ℝ => (primeCountingMod x q a : ℝ) from
    fun x y h => Nat.cast_le.2 (primeCountingMod_mono q a h)).measurable

theorem measurable_primeCounting_floor :
    Measurable (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) :=
  (show Monotone fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) from
    fun x y h => Nat.cast_le.2 (Nat.monotone_primeCounting (Nat.floor_le_floor h))).measurable

theorem measurable_psiModE (q : ℕ) (a : ZMod q) : Measurable (psiModE q a) := by
  show Measurable fun y : ℝ =>
    Real.exp (-y / 2) * ((q.totient : ℝ) * psiMod q a (Real.exp y) - Real.exp y)
  have h1 : Measurable fun y : ℝ => Real.exp (-y / 2) :=
    Real.measurable_exp.comp ((measurable_id.neg).div_const 2)
  have h2 : Measurable fun y : ℝ => psiMod q a (Real.exp y) :=
    (measurable_psiMod q a).comp Real.measurable_exp
  exact h1.mul ((h2.const_mul _).sub Real.measurable_exp)

theorem measurable_wintnerFun : Measurable wintnerFun := by
  rw [← psiModE_one 0]
  exact measurable_psiModE 1 0

theorem measurable_raceVector (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) :
    Measurable (raceVector q a) := by
  refine measurable_pi_iff.2 fun i => ?_
  show Measurable fun x : ℝ => Real.log x / Real.sqrt x *
    ((q.totient : ℝ) * (primeCountingMod x q (a i) : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ))
  exact (Real.measurable_log.div Real.continuous_sqrt.measurable).mul
    (((measurable_primeCountingMod q (a i)).const_mul _).sub measurable_primeCounting_floor)

theorem measurable_raceVector_exp (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) :
    Measurable (fun y : ℝ => raceVector q a (Real.exp y)) :=
  (measurable_raceVector q a).comp Real.measurable_exp

/-! ## 4. Local boundedness on `[0, Y]` -/

theorem psiModE_locBdd (q : ℕ) (a : ZMod q) :
    ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) Y, |psiModE q a y| ≤ C := by
  intro Y
  refine ⟨(q.totient : ℝ) * psiMod q a (Real.exp Y) + Real.exp Y, fun y hy => ?_⟩
  have he : Real.exp (-y / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hy.1])
  have he0 : 0 < Real.exp (-y / 2) := Real.exp_pos _
  have hφ : (0 : ℝ) ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have hm : psiMod q a (Real.exp y) ≤ psiMod q a (Real.exp Y) :=
    psiMod_mono q a (Real.exp_le_exp.2 hy.2)
  have h0 : 0 ≤ psiMod q a (Real.exp y) := psiMod_nonneg q a _
  have hy' : Real.exp y ≤ Real.exp Y := Real.exp_le_exp.2 hy.2
  have hy0 : 0 < Real.exp y := Real.exp_pos y
  have h2 : |(q.totient : ℝ) * psiMod q a (Real.exp y) - Real.exp y|
      ≤ (q.totient : ℝ) * psiMod q a (Real.exp Y) + Real.exp Y := by
    rw [abs_le]
    constructor
    · linarith [mul_nonneg hφ h0, mul_nonneg hφ (h0.trans hm)]
    · linarith [mul_le_mul_of_nonneg_left hm hφ]
  unfold psiModE
  rw [abs_mul, abs_of_pos he0]
  calc Real.exp (-y / 2) * |(q.totient : ℝ) * psiMod q a (Real.exp y) - Real.exp y|
      ≤ 1 * ((q.totient : ℝ) * psiMod q a (Real.exp Y) + Real.exp Y) :=
        mul_le_mul he h2 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem wintnerFun_locBdd :
    ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) Y, |wintnerFun y| ≤ C := by
  have h := psiModE_locBdd 1 (0 : ZMod 1)
  rw [psiModE_one] at h
  exact h

/-- The race vector vanishes below the first prime. -/
theorem raceVector_eq_zero_of_lt_two (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) {x : ℝ} (hx : x < 2) :
    raceVector q a x = 0 := by
  funext i
  simp [raceVector, primeCountingMod_eq_zero_of_lt_two q (a i) hx,
    primeCounting_floor_eq_zero_of_lt_two hx]

/-- Trivial bound for the coordinates of the race vector. -/
theorem abs_raceVector_le (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) (i : Fin r) {x : ℝ}
    (hx : 1 ≤ x) :
    |raceVector q a x i|
      ≤ Real.log x * (((q.totient : ℝ) + 1) * (Nat.primeCounting ⌊x⌋₊ : ℝ)) := by
  have hs : 1 ≤ Real.sqrt x := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : |Real.log x / Real.sqrt x| ≤ Real.log x := by
    rw [abs_of_nonneg (div_nonneg hl (Real.sqrt_nonneg x))]
    exact div_le_self hl hs
  have hπ : (primeCountingMod x q (a i) : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
    Nat.cast_le.2 (primeCountingMod_le_primeCounting _ _ _)
  have h0 : (0 : ℝ) ≤ (primeCountingMod x q (a i) : ℝ) := Nat.cast_nonneg _
  have hφ : (0 : ℝ) ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
  have h2 : |(q.totient : ℝ) * (primeCountingMod x q (a i) : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)|
      ≤ ((q.totient : ℝ) + 1) * (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    rw [abs_le]
    constructor
    · linarith [mul_nonneg hφ h0, mul_nonneg hφ hP]
    · linarith [mul_le_mul_of_nonneg_left hπ hφ]
  show |Real.log x / Real.sqrt x *
    ((q.totient : ℝ) * (primeCountingMod x q (a i) : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ))| ≤ _
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) hl

theorem raceVector_locBdd (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) :
    ∀ Y : ℝ, ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) Y, ‖raceVector q a x‖ ≤ C := by
  intro Y
  refine ⟨|Real.log Y| * (((q.totient : ℝ) + 1) * (Nat.primeCounting ⌊Y⌋₊ : ℝ)), fun x hx => ?_⟩
  have hC : 0 ≤ |Real.log Y| * (((q.totient : ℝ) + 1) * (Nat.primeCounting ⌊Y⌋₊ : ℝ)) := by
    positivity
  rcases lt_or_ge x 2 with h2 | h2
  · rw [raceVector_eq_zero_of_lt_two q a h2, norm_zero]; exact hC
  · rw [pi_norm_le_iff_of_nonneg hC]
    intro i
    rw [Real.norm_eq_abs]
    refine (abs_raceVector_le q a i (by linarith)).trans ?_
    have hl : Real.log x ≤ |Real.log Y| :=
      (Real.log_le_log (by linarith) hx.2).trans (le_abs_self _)
    have hp : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Nat.primeCounting ⌊Y⌋₊ : ℝ) :=
      Nat.cast_le.2 (Nat.monotone_primeCounting (Nat.floor_le_floor hx.2))
    exact mul_le_mul hl (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
      (abs_nonneg _)

theorem raceVector_exp_locBdd (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) :
    ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) Y, ‖raceVector q a (Real.exp y)‖ ≤ C := by
  intro Y
  obtain ⟨C, hC⟩ := raceVector_locBdd q a (Real.exp Y)
  exact ⟨C, fun y hy => hC _ ⟨(Real.exp_pos y).le, Real.exp_le_exp.2 hy.2⟩⟩

/-- Coordinate form of `raceVector_locBdd`. -/
theorem raceVector_apply_locBdd (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) (i : Fin r) :
    ∀ Y : ℝ, ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) Y, |raceVector q a x i| ≤ C := by
  intro Y
  obtain ⟨C, hC⟩ := raceVector_locBdd q a Y
  exact ⟨C, fun x hx => (norm_le_pi_norm (raceVector q a x) i).trans (hC x hx)⟩

/-- Coordinate form of `raceVector_exp_locBdd`. -/
theorem raceVector_exp_apply_locBdd (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) (i : Fin r) :
    ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) Y, |raceVector q a (Real.exp y) i| ≤ C := by
  intro Y
  obtain ⟨C, hC⟩ := raceVector_exp_locBdd q a Y
  exact ⟨C, fun y hy => (norm_le_pi_norm (raceVector q a (Real.exp y)) i).trans (hC y hy)⟩

/-- Sanity: the race modulo `1` (every class against itself) is identically `0`. -/
theorem raceVector_one {r : ℕ} (a : Fin r → ZMod 1) (x : ℝ) : raceVector 1 a x = 0 := by
  funext i
  simp [raceVector, primeCountingMod_one]

/-! ## 5. `sqrtCount` -/

theorem sqrtCount_le (q : ℕ) [NeZero q] (a : ZMod q) : sqrtCount q a ≤ q := by
  unfold sqrtCount
  calc (Finset.univ.filter fun b : ZMod q => b ^ 2 = a).card
      ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_filter_le _ _
    _ = q := by rw [Finset.card_univ, ZMod.card]

/-- Every residue has exactly one square: `Σ_a sqrtCount q a = q`. -/
theorem sum_sqrtCount (q : ℕ) [NeZero q] : ∑ a : ZMod q, sqrtCount q a = q := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun b : ZMod q => b ^ 2)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => by simp)
  rw [Finset.card_univ, ZMod.card] at h
  exact h.symm

theorem sqrtCount_one_pos (q : ℕ) [NeZero q] : 0 < sqrtCount q 1 :=
  Finset.card_pos.2 ⟨1, by simp⟩

/-- The sum over square roots of a constant (the shape of `Iface.C_theta_psi`). -/
theorem sum_sqrt_const (q : ℕ) [NeZero q] (a : ZMod q) (c : ℝ) :
    ∑ b : ZMod q with b ^ 2 = a, c = (sqrtCount q a : ℝ) * c := by
  simp [sqrtCount]

/-! ## 6. Numerical examples -/

example : Nat.primeCountingMod 10 4 3 = 2 := by decide
example : Nat.primeCountingMod 10 4 1 = 1 := by decide
example : Nat.primeCountingMod 10 1 0 = 4 := by decide
example : sqrtCount 4 1 = 2 := by decide
example : sqrtCount 4 3 = 0 := by decide
example : sqrtCount 3 1 = 2 := by decide
example : sqrtCount 8 1 = 4 := by decide

example : primeCountingMod 10 4 3 = 2 := by
  have h : ⌊(10 : ℝ)⌋₊ = 10 := by simp
  rw [primeCountingMod, h]; decide

end ChebyshevBias.Sanity
