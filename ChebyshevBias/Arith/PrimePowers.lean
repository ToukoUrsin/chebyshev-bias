/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Arith/PrimePowers.lean — θ versus ψ in residue classes: the prime squares give the bias term,
higher prime powers are O(x^{1/3} log x).  Proves Iface.C_theta_psi (no hypotheses).
-/
import ChebyshevBias.Arith.Defs
import ChebyshevBias.Iface

set_option linter.all false

open Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_pow vonMangoldt_apply_prime
  vonMangoldt_nonneg vonMangoldt_eq_zero_iff)

noncomputable section

namespace ChebyshevBias.PrimePowers

/-- The contribution of the k-th powers of primes to ψ(x; q, a). -/
def layer (q : ℕ) (a : ZMod q) (x : ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊,
    if p.Prime then (if ((p ^ k : ℕ) : ZMod q) = a then vonMangoldt (p ^ k) else 0) else 0

theorem thetaMod_eq_sum_ite (q : ℕ) (b : ZMod q) (z : ℝ) :
    thetaMod q b z
      = ∑ p ∈ Ioc 0 ⌊z⌋₊, if p.Prime ∧ (p : ZMod q) = b then Real.log p else 0 := by
  unfold thetaMod
  rw [sum_filter]

theorem psiMod_eq_sum_ite (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiMod q a x
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, if (n : ZMod q) = a then vonMangoldt n else 0 := by
  unfold psiMod
  rw [sum_filter]

theorem psiMod_eq_sum_layer (q : ℕ) (a : ZMod q) {x : ℝ} (hx : 0 ≤ x) {N : ℕ}
    (hN : ⌊Real.log x / Real.log 2⌋₊ ≤ N) :
    psiMod q a x = ∑ k ∈ Icc 1 N, layer q a x k := by
  have h := Chebyshev.sum_PrimePow_eq_sum_sum'
    (fun n : ℕ => if (n : ZMod q) = a then vonMangoldt n else 0) hx hN
  simp only [sum_filter] at h
  rw [psiMod_eq_sum_ite]
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun n _ => ?_
    by_cases hpp : IsPrimePow n
    · rw [if_pos hpp]
    · rw [if_neg hpp, vonMangoldt_eq_zero_iff.mpr hpp, ite_self]
  · unfold layer
    refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => ?_
    rfl

theorem layer_one (q : ℕ) (a : ZMod q) (x : ℝ) : layer q a x 1 = thetaMod q a x := by
  rw [thetaMod_eq_sum_ite]
  unfold layer
  simp only [Nat.cast_one, div_one, Real.rpow_one, pow_one]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · by_cases ha : (p : ZMod q) = a
    · rw [if_pos hp, if_pos ha, if_pos ⟨hp, ha⟩, vonMangoldt_apply_prime hp]
    · rw [if_pos hp, if_neg ha, if_neg (fun h => ha h.2)]
  · rw [if_neg hp, if_neg (fun h => hp h.1)]

theorem layer_two (q : ℕ) [NeZero q] (a : ZMod q) (x : ℝ) :
    layer q a x 2 = ∑ b : ZMod q with b ^ 2 = a, thetaMod q b (Real.sqrt x) := by
  have h2 : x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]; norm_num
  simp only [thetaMod_eq_sum_ite]
  unfold layer
  rw [h2, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rw [if_pos hp, vonMangoldt_apply_pow (by norm_num), vonMangoldt_apply_prime hp]
    by_cases hsq : ((p : ZMod q)) ^ 2 = a
    · have hc : ((p ^ 2 : ℕ) : ZMod q) = a := by rw [Nat.cast_pow]; exact hsq
      rw [if_pos hc, Finset.sum_eq_single (p : ZMod q)]
      · rw [if_pos ⟨hp, rfl⟩]
      · intro b _ hb
        rw [if_neg (fun h => hb h.2.symm)]
      · intro h
        exact absurd (mem_filter.mpr ⟨mem_univ _, hsq⟩ : (p : ZMod q) ∈ univ.filter fun b : ZMod q => b ^ 2 = a) h
    · have hc : ¬ ((p ^ 2 : ℕ) : ZMod q) = a := by rw [Nat.cast_pow]; exact hsq
      rw [if_neg hc]
      symm
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [if_neg]
      rintro ⟨_, rfl⟩
      exact hsq (mem_filter.mp hb).2
  · rw [if_neg hp]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (fun h => hp h.1)]

theorem layer_nonneg (q : ℕ) (a : ZMod q) (x : ℝ) (k : ℕ) : 0 ≤ layer q a x k := by
  unfold layer
  refine sum_nonneg fun p _ => ?_
  split_ifs
  exacts [vonMangoldt_nonneg, le_rfl, le_rfl]

theorem layer_le_theta (q : ℕ) (a : ZMod q) (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    layer q a x k ≤ Chebyshev.theta (x ^ ((1 : ℝ) / k)) := by
  unfold layer Chebyshev.theta
  rw [sum_filter]
  refine sum_le_sum fun p _ => ?_
  by_cases hp : p.Prime
  · rw [if_pos hp, if_pos hp]
    split_ifs
    · rw [vonMangoldt_apply_pow hk, vonMangoldt_apply_prime hp]
    · exact Real.log_natCast_nonneg p
  · rw [if_neg hp, if_neg hp]

theorem tail_bound (q : ℕ) (a : ZMod q) {x : ℝ} (hx : 2 ≤ x) {N : ℕ}
    (hN : (N : ℝ) ≤ Real.log x / Real.log 2) :
    ∑ k ∈ Icc 3 (N + 2), layer q a x k ≤ 2 * x ^ ((1 : ℝ) / 3) * Real.log x := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h4' : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  calc ∑ k ∈ Icc 3 (N + 2), layer q a x k
      ≤ ∑ k ∈ Icc 3 (N + 2), Real.log 4 * x ^ ((1 : ℝ) / 3) := by
        refine sum_le_sum fun k hk => ?_
        have hk3 : 3 ≤ k := (mem_Icc.mp hk).1
        refine (layer_le_theta q a x (by omega)).trans ?_
        refine (Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 _)).trans ?_
        have hle : x ^ ((1 : ℝ) / k) ≤ x ^ ((1 : ℝ) / 3) := by
          apply Real.rpow_le_rpow_of_exponent_le hx1
          apply one_div_le_one_div_of_le (by norm_num)
          exact_mod_cast hk3
        exact mul_le_mul_of_nonneg_left hle h4
    _ = (N : ℝ) * (Real.log 4 * x ^ ((1 : ℝ) / 3)) := by
        rw [sum_const, Nat.card_Icc, show N + 2 + 1 - 3 = N by omega, nsmul_eq_mul]
    _ ≤ (Real.log x / Real.log 2) * (Real.log 4 * x ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_right hN (mul_nonneg h4 (Real.rpow_nonneg hx0 _))
    _ = 2 * x ^ ((1 : ℝ) / 3) * Real.log x := by
        rw [h4', div_mul_eq_mul_div, div_eq_iff hlog2.ne']
        ring

/-- **θ versus ψ in a residue class, explicit constant**: for x ≥ 2,
ψ(x;q,a) − θ(x;q,a) − Σ_{b² = a} θ(√x;q,b) lies in [0, 2·x^{1/3}·log x]. -/
theorem psiMod_sub_thetaMod_sub_sq (q : ℕ) [NeZero q] (a : ZMod q) {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ psiMod q a x - thetaMod q a x - ∑ b : ZMod q with b ^ 2 = a, thetaMod q b (Real.sqrt x)
    ∧ psiMod q a x - thetaMod q a x - ∑ b : ZMod q with b ^ 2 = a, thetaMod q b (Real.sqrt x)
      ≤ 2 * x ^ ((1 : ℝ) / 3) * Real.log x := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊Real.log x / Real.log 2⌋₊ := ⟨_, rfl⟩
  have hNle : (N : ℝ) ≤ Real.log x / Real.log 2 := by
    rw [hNdef]; exact Nat.floor_le (div_nonneg hlogx hlog2.le)
  have h := psiMod_eq_sum_layer q a hx0 (show ⌊Real.log x / Real.log 2⌋₊ ≤ N + 2 by omega)
  have hI : Icc 1 (N + 2) = insert 1 (insert 2 (Icc 3 (N + 2))) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  have h1 : (1 : ℕ) ∉ insert 2 (Icc 3 (N + 2)) := by
    simp only [mem_Icc, mem_insert]; omega
  have h2 : (2 : ℕ) ∉ Icc 3 (N + 2) := by
    simp only [mem_Icc]; omega
  rw [hI, sum_insert h1, sum_insert h2, layer_one, layer_two] at h
  have key : psiMod q a x - thetaMod q a x
      - ∑ b : ZMod q with b ^ 2 = a, thetaMod q b (Real.sqrt x)
      = ∑ k ∈ Icc 3 (N + 2), layer q a x k := by
    rw [h]; ring
  rw [key]
  exact ⟨sum_nonneg fun k _ => layer_nonneg q a x k, tail_bound q a hx hNle⟩

/-! ### Crude bounds -/

theorem thetaMod_nonneg (q : ℕ) (b : ZMod q) (z : ℝ) : 0 ≤ thetaMod q b z := by
  unfold thetaMod
  exact sum_nonneg fun p _ => Real.log_natCast_nonneg p

theorem psiMod_nonneg (q : ℕ) (a : ZMod q) (x : ℝ) : 0 ≤ psiMod q a x := by
  unfold psiMod
  exact sum_nonneg fun n _ => vonMangoldt_nonneg

/-- θ(z;q,b) ≤ θ(z). -/
theorem thetaMod_le_theta (q : ℕ) (b : ZMod q) (z : ℝ) : thetaMod q b z ≤ Chebyshev.theta z := by
  rw [thetaMod_eq_sum_ite]
  unfold Chebyshev.theta
  rw [sum_filter]
  refine sum_le_sum fun p _ => ?_
  by_cases hp : p.Prime
  · rw [if_pos hp]
    split_ifs
    · exact le_rfl
    · exact Real.log_natCast_nonneg p
  · rw [if_neg hp, if_neg (fun h => hp h.1)]

/-- θ(z;q,b) ≤ log 4 · z for z ≥ 0 (Chebyshev). -/
theorem thetaMod_le_log4_mul (q : ℕ) (b : ZMod q) {z : ℝ} (hz : 0 ≤ z) :
    thetaMod q b z ≤ Real.log 4 * z :=
  (thetaMod_le_theta q b z).trans (Chebyshev.theta_le_log4_mul_x hz)

/-- ψ(x;q,a) ≤ ψ(x). -/
theorem psiMod_le_psi (q : ℕ) (a : ZMod q) (x : ℝ) : psiMod q a x ≤ Chebyshev.psi x := by
  rw [psiMod_eq_sum_ite]
  unfold Chebyshev.psi
  refine sum_le_sum fun n _ => ?_
  split_ifs
  exacts [le_rfl, vonMangoldt_nonneg]

theorem psiMod_sub_thetaMod_eq (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiMod q a x - thetaMod q a x
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, if ¬ n.Prime ∧ (n : ZMod q) = a then vonMangoldt n else 0 := by
  rw [psiMod_eq_sum_ite, thetaMod_eq_sum_ite, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime
  · by_cases ha : (n : ZMod q) = a
    · rw [if_pos ha, if_pos ⟨hp, ha⟩, if_neg (fun h => h.1 hp), vonMangoldt_apply_prime hp,
        sub_self]
    · rw [if_neg ha, if_neg (fun h => ha h.2), if_neg (fun h => ha h.2), sub_self]
  · by_cases ha : (n : ZMod q) = a
    · rw [if_pos ha, if_neg (fun h => hp h.1), if_pos ⟨hp, ha⟩, sub_zero]
    · rw [if_neg ha, if_neg (fun h => hp h.1), if_neg (fun h => ha h.2), sub_self]

/-- 0 ≤ ψ(x;q,a) − θ(x;q,a). -/
theorem thetaMod_le_psiMod (q : ℕ) (a : ZMod q) (x : ℝ) : thetaMod q a x ≤ psiMod q a x := by
  rw [← sub_nonneg, psiMod_sub_thetaMod_eq]
  refine sum_nonneg fun n _ => ?_
  split_ifs
  exacts [vonMangoldt_nonneg, le_rfl]

/-- ψ(x;q,a) − θ(x;q,a) ≤ ψ(x) − θ(x). -/
theorem psiMod_sub_thetaMod_le_psi_sub_theta (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiMod q a x - thetaMod q a x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  rw [psiMod_sub_thetaMod_eq, Chebyshev.psi_sub_theta_eq_sum_not_prime, sum_filter]
  refine sum_le_sum fun n _ => ?_
  by_cases hp : n.Prime
  · rw [if_neg (fun h => h.1 hp), if_neg (not_not.mpr hp)]
  · rw [if_pos hp]
    split_ifs
    exacts [le_rfl, vonMangoldt_nonneg]

/-- ψ(x;q,a) − θ(x;q,a) ≤ 2·√x·log x for x ≥ 1. -/
theorem psiMod_sub_thetaMod_le (q : ℕ) (a : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    psiMod q a x - thetaMod q a x ≤ 2 * Real.sqrt x * Real.log x :=
  (psiMod_sub_thetaMod_le_psi_sub_theta q a x).trans (Chebyshev.psi_sub_theta_le hx)

end ChebyshevBias.PrimePowers

namespace ChebyshevBias

/-- Iface.C_theta_psi, with the explicit constant C = 2 (uniform in q, a). -/
theorem c_theta_psi : Iface.C_theta_psi := by
  unfold Iface.C_theta_psi
  intro q _ a
  refine ⟨2, fun x hx => ?_⟩
  obtain ⟨h0, h1⟩ := PrimePowers.psiMod_sub_thetaMod_sub_sq q a hx
  rw [abs_of_nonneg h0]
  exact h1

/-- The crude bound: 0 ≤ ψ(x;q,a) − θ(x;q,a) ≤ 2·√x·log x for x ≥ 2. -/
theorem psiMod_sub_thetaMod_crude : ∀ (q : ℕ) (a : ZMod q), ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    0 ≤ psiMod q a x - thetaMod q a x ∧
      psiMod q a x - thetaMod q a x ≤ C * Real.sqrt x * Real.log x :=
  fun q a => ⟨2, fun x hx => ⟨sub_nonneg.mpr (PrimePowers.thetaMod_le_psiMod q a x),
    PrimePowers.psiMod_sub_thetaMod_le q a (by linarith)⟩⟩

/-- θ(z;q,b) ≤ θ(z) ≤ log 4 · z for z ≥ 0. -/
theorem thetaMod_le_theta_le (q : ℕ) (b : ZMod q) {z : ℝ} (hz : 0 ≤ z) :
    thetaMod q b z ≤ Chebyshev.theta z ∧ Chebyshev.theta z ≤ Real.log 4 * z :=
  ⟨PrimePowers.thetaMod_le_theta q b z, Chebyshev.theta_le_log4_mul_x hz⟩

end ChebyshevBias
