/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of the proofs in this file are adapted from Zeta23
(https://github.com/anthropics/formal-math, directory zeta23/, commit db8472ee; files Zeta23/WeilEF/ZeroSummability.lean and Zeta23/ThmE/EFLitChi.lean),
Copyright (c) 2026 Anthropic, PBC, Apache License 2.0.
Adapted and modified 2026-11-29 by Touko Ursin.
-/
/-
EF/ZeroSums.lean — sums over zeros from the logarithmic local count; on-line facts.

Owns the interface statements
  Iface.B_zero_sums, Iface.B_localCount_zeta, Iface.B_localCount_chi,
  Iface.B_onLine_zeta, Iface.B_onLine_chi, Iface.B_rh_of_grh        (all without hypotheses)
and provides generic helpers (namespace ChebyshevBias.ZeroSums) for a `Zeta23.ZeroConfig` with
`LogLocalCount`: multiplicity bound, summability of m/(1+γ²)-type sums, finiteness of {|γ| ≤ T},
tails → 0, and the elementary on-line identities.
-/
import ChebyshevBias.Iface
import Zeta23.RvM.CountByIntegral

set_option linter.all false

noncomputable section

open Complex Filter Topology Zeta23 Zeta23.ThmE

namespace ChebyshevBias.ZeroSums

/-! ## elementary inequalities -/

lemma one_le_log (x : ℝ) : 1 ≤ Real.log (|x| + 3) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  linarith [abs_nonneg x]

/-- with n = key y (n < y ≤ n+1): log(|y|+3) ≤ 2 log(|n|+3). -/
lemma log_le_key (y : ℝ) :
    Real.log (|y| + 3) ≤ 2 * Real.log (|(WeilEF.key y : ℝ)| + 3) := by
  have h1 := WeilEF.key_lt y
  have h2 := WeilEF.le_key_add_one y
  have h3 : |y| ≤ |(WeilEF.key y : ℝ)| + 1 := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (WeilEF.key y : ℝ), neg_abs_le (WeilEF.key y : ℝ)]
  calc Real.log (|y| + 3) ≤ Real.log ((|(WeilEF.key y : ℝ)| + 3) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith [abs_nonneg (WeilEF.key y : ℝ)])
    _ = 2 * Real.log (|(WeilEF.key y : ℝ)| + 3) := by rw [Real.log_pow]; norm_num

lemma inv_le_key (y : ℝ) : 1 / (1 + y ^ 2) ≤ 4 / (1 + (WeilEF.key y : ℝ) ^ 2) := by
  have hge := WeilEF.one_add_sq_ge (WeilEF.key_lt y) (WeilEF.le_key_add_one y)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma log_cube_le (n : ℤ) (hn : n ≠ 0) :
    Real.log (|(n : ℝ)| + 3) ^ 3 / (1 + (n : ℝ) ^ 2) ≤ 432 * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hn0 : (0 : ℝ) < |(n : ℝ)| := by linarith
  have hlog0 : 0 ≤ Real.log (|(n : ℝ)| + 3) := Real.log_nonneg (by linarith)
  have h1 := Real.log_le_rpow_div (show (0:ℝ) ≤ |(n:ℝ)| + 3 by positivity)
    (show (0:ℝ) < 1/6 by norm_num)
  have h1' : Real.log (|(n : ℝ)| + 3) ≤ 6 * (|(n : ℝ)| + 3) ^ (1 / 6 : ℝ) := by
    have : (|(n : ℝ)| + 3) ^ (1 / 6 : ℝ) / (1 / 6) = 6 * (|(n : ℝ)| + 3) ^ (1 / 6 : ℝ) := by ring
    linarith
  have h3 : ((|(n : ℝ)| + 3) ^ (1 / 6 : ℝ)) ^ 3 = (|(n : ℝ)| + 3) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h2 : (|(n : ℝ)| + 3) ^ (1 / 2 : ℝ) ≤ (4 * |(n : ℝ)|) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have h4 : (4 * |(n : ℝ)|) ^ (1 / 2 : ℝ) = 2 * |(n : ℝ)| ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hn0.le, show (4:ℝ) ^ (1/2:ℝ) = 2 by
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
  have hA : Real.log (|(n : ℝ)| + 3) ^ 3 ≤ 432 * |(n : ℝ)| ^ (1 / 2 : ℝ) := by
    calc Real.log (|(n : ℝ)| + 3) ^ 3 ≤ (6 * (|(n : ℝ)| + 3) ^ (1 / 6 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ hlog0 h1' 3
      _ = 216 * (|(n : ℝ)| + 3) ^ (1 / 2 : ℝ) := by rw [mul_pow, h3]; norm_num
      _ ≤ 216 * (2 * |(n : ℝ)| ^ (1 / 2 : ℝ)) := by
          rw [← h4]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 432 * |(n : ℝ)| ^ (1 / 2 : ℝ) := by ring
  have hB : 1 / (1 + (n : ℝ) ^ 2) ≤ |(n : ℝ)| ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hn0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs,
      one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  calc Real.log (|(n : ℝ)| + 3) ^ 3 / (1 + (n : ℝ) ^ 2)
      = Real.log (|(n : ℝ)| + 3) ^ 3 * (1 / (1 + (n : ℝ) ^ 2)) := by ring
    _ ≤ (432 * |(n : ℝ)| ^ (1 / 2 : ℝ)) * |(n : ℝ)| ^ (-2 : ℝ) :=
        mul_le_mul hA hB (by positivity) (by positivity)
    _ = 432 * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hn0]; norm_num

lemma summable_log_cube :
    Summable (fun n : ℤ => Real.log (|(n : ℝ)| + 3) ^ 3 / (1 + (n : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow (show (1:ℝ) < 3/2 by norm_num)).mul_left 432) ?_
  filter_upwards [eventually_cofinite_ne 0] with n hn
  have h0 : 0 ≤ Real.log (|(n : ℝ)| + 3) ^ 3 / (1 + (n : ℝ) ^ 2) :=
    div_nonneg (pow_nonneg (Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)])) 3) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact log_cube_le n hn

/-! ## generic zero configurations with the logarithmic local count -/

variable {Z : ZeroConfig}

/-- Multiplicities grow at most logarithmically: m_ρ ≤ A·log(|γ|+3). -/
theorem mult_le_log (hZ : LogLocalCount Z) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ ρ ∈ Z.carrier, (Z.mult ρ : ℝ) ≤ A * Real.log (|ρ.im| + 3) := by
  classical
  obtain ⟨A₀, hA₀, hloc⟩ := hZ
  have hLC := Tail.LocalCount.ofWindowCount Z hA₀ hloc
  refine ⟨2 * A₀, by linarith, fun ρ hρ => ?_⟩
  have h := hLC.window (ρ.im - 1) {(⟨ρ, hρ⟩ : Z.carrier)} (fun σ hσ => by
    rw [Finset.mem_singleton] at hσ
    subst hσ
    constructor <;> simp)
  have h' : (Z.mult ρ : ℝ) ≤ A₀ * Real.log (|ρ.im - 1| + 3) := by simpa using h
  have h0 : |ρ.im - 1| ≤ |ρ.im| + 1 := by
    rw [abs_le]; constructor <;> linarith [le_abs_self ρ.im, neg_abs_le ρ.im]
  have h2 : Real.log (|ρ.im - 1| + 3) ≤ 2 * Real.log (|ρ.im| + 3) := by
    calc Real.log (|ρ.im - 1| + 3) ≤ Real.log ((|ρ.im| + 3) ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith [abs_nonneg ρ.im])
      _ = 2 * Real.log (|ρ.im| + 3) := by rw [Real.log_pow]; norm_num
  calc (Z.mult ρ : ℝ) ≤ A₀ * Real.log (|ρ.im - 1| + 3) := h'
    _ ≤ A₀ * (2 * Real.log (|ρ.im| + 3)) := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = 2 * A₀ * Real.log (|ρ.im| + 3) := by ring

/-- Window-keyed summation: if 0 ≤ g ρ ≤ w(key γ_ρ) and Σ_n w n·log(|n|+3) < ∞ then
Σ_ρ m_ρ·g ρ < ∞. -/
theorem summable_of_key (hZ : LogLocalCount Z) (g : Z.carrier → ℝ) (w : ℤ → ℝ)
    (hg0 : ∀ ρ, 0 ≤ g ρ) (hw0 : ∀ n, 0 ≤ w n)
    (hgw : ∀ ρ : Z.carrier, g ρ ≤ w (WeilEF.key (ρ : ℂ).im))
    (hw : Summable fun n : ℤ => w n * Real.log (|(n : ℝ)| + 3)) :
    Summable fun ρ : Z.carrier => (Z.mult ρ : ℝ) * g ρ := by
  classical
  obtain ⟨A₀, hA₀, hloc⟩ := hZ
  have hLC := Tail.LocalCount.ofWindowCount Z hA₀ hloc
  refine summable_of_sum_le (c := A₀ * ∑' n : ℤ, w n * Real.log (|(n : ℝ)| + 3))
    (fun ρ => mul_nonneg (Nat.cast_nonneg _) (hg0 ρ)) fun s => ?_
  set κ : Z.carrier → ℤ := fun ρ => WeilEF.key (ρ : ℂ).im with hκ
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := s.image κ)
    (fun ρ hρ => Finset.mem_image_of_mem κ hρ)]
  have hfiber : ∀ n ∈ s.image κ,
      ∑ ρ ∈ s with κ ρ = n, (Z.mult (ρ : ℂ) : ℝ) * g ρ
        ≤ A₀ * (w n * Real.log (|(n : ℝ)| + 3)) := by
    intro n _
    have hwin := hLC.window n (s.filter fun ρ => κ ρ = n) (fun ρ hρ => by
      simp only [Finset.mem_filter] at hρ
      rw [← hρ.2]; exact ⟨WeilEF.key_lt _, WeilEF.le_key_add_one _⟩)
    calc ∑ ρ ∈ s with κ ρ = n, (Z.mult (ρ : ℂ) : ℝ) * g ρ
        ≤ ∑ ρ ∈ s with κ ρ = n, w n * (Z.mult (ρ : ℂ) : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          simp only [Finset.mem_filter] at hρ
          have h1 : g ρ ≤ w n := by rw [← hρ.2]; exact hgw ρ
          have hm : (0:ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
          calc (Z.mult (ρ : ℂ) : ℝ) * g ρ ≤ (Z.mult (ρ : ℂ) : ℝ) * w n :=
                mul_le_mul_of_nonneg_left h1 hm
            _ = w n * (Z.mult (ρ : ℂ) : ℝ) := by ring
      _ = w n * ∑ ρ ∈ s with κ ρ = n, (Z.mult (ρ : ℂ) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ w n * (A₀ * Real.log (|(n : ℝ)| + 3)) := mul_le_mul_of_nonneg_left hwin (hw0 n)
      _ = A₀ * (w n * Real.log (|(n : ℝ)| + 3)) := by ring
  calc ∑ n ∈ s.image κ, ∑ ρ ∈ s with κ ρ = n, (Z.mult (ρ : ℂ) : ℝ) * g ρ
      ≤ ∑ n ∈ s.image κ, A₀ * (w n * Real.log (|(n : ℝ)| + 3)) := Finset.sum_le_sum hfiber
    _ = A₀ * ∑ n ∈ s.image κ, w n * Real.log (|(n : ℝ)| + 3) := by rw [Finset.mul_sum]
    _ ≤ A₀ * ∑' n : ℤ, w n * Real.log (|(n : ℝ)| + 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact hw.sum_le_tsum _ fun n _ =>
          mul_nonneg (hw0 n) (Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)]))

/-- Σ_ρ m_ρ·log²(|γ|+3)/(1+γ²) < ∞. -/
theorem summable_mult_log_sq (hZ : LogLocalCount Z) :
    Summable fun ρ : Z.carrier =>
      (Z.mult ρ : ℝ) * Real.log (|(ρ : ℂ).im| + 3) ^ 2 / (1 + (ρ : ℂ).im ^ 2) := by
  have h := summable_of_key hZ
    (fun ρ : Z.carrier => Real.log (|(ρ : ℂ).im| + 3) ^ 2 / (1 + (ρ : ℂ).im ^ 2))
    (fun n : ℤ => 16 * Real.log (|(n : ℝ)| + 3) ^ 2 / (1 + (n : ℝ) ^ 2))
    (fun ρ => by positivity) (fun n => by positivity) ?_ ?_
  · exact h.congr fun ρ => by ring
  · intro ρ
    have hL := log_le_key (ρ : ℂ).im
    have hI := inv_le_key (ρ : ℂ).im
    have hLγ : 0 ≤ Real.log (|(ρ : ℂ).im| + 3) := by linarith [one_le_log (ρ : ℂ).im]
    calc Real.log (|(ρ : ℂ).im| + 3) ^ 2 / (1 + (ρ : ℂ).im ^ 2)
        = Real.log (|(ρ : ℂ).im| + 3) ^ 2 * (1 / (1 + (ρ : ℂ).im ^ 2)) := by ring
      _ ≤ (2 * Real.log (|(WeilEF.key (ρ : ℂ).im : ℝ)| + 3)) ^ 2
            * (4 / (1 + (WeilEF.key (ρ : ℂ).im : ℝ) ^ 2)) :=
          mul_le_mul (pow_le_pow_left₀ hLγ hL 2) hI (by positivity) (by positivity)
      _ = 16 * Real.log (|(WeilEF.key (ρ : ℂ).im : ℝ)| + 3) ^ 2
            / (1 + (WeilEF.key (ρ : ℂ).im : ℝ) ^ 2) := by ring
  · exact (summable_log_cube.mul_left 16).congr fun n => by ring

/-- Σ_ρ m_ρ·log(|γ|+3)/(1+γ²) < ∞. -/
theorem summable_mult_log (hZ : LogLocalCount Z) :
    Summable fun ρ : Z.carrier =>
      (Z.mult ρ : ℝ) * Real.log (|(ρ : ℂ).im| + 3) / (1 + (ρ : ℂ).im ^ 2) := by
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) (summable_mult_log_sq hZ)
  · have := one_le_log (ρ : ℂ).im
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by positivity)
  · have h1 := one_le_log (ρ : ℂ).im
    have hm : (0:ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ hm
    nlinarith

/-- Σ_ρ m_ρ/(1+γ²) < ∞. -/
theorem summable_mult (hZ : LogLocalCount Z) :
    Summable fun ρ : Z.carrier => (Z.mult ρ : ℝ) / (1 + (ρ : ℂ).im ^ 2) := by
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) (summable_mult_log hZ)
  · exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  · have h1 := one_le_log (ρ : ℂ).im
    have hm : (0:ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith

/-- Σ_ρ m_ρ²·log(|γ|+3)/(1+γ²) < ∞  (the interface statement, for one configuration). -/
theorem summable_mult_sq_log (hZ : LogLocalCount Z) :
    Summable fun ρ : Z.carrier =>
      (Z.mult ρ : ℝ) ^ 2 * Real.log (|(ρ : ℂ).im| + 3) / (1 + (ρ : ℂ).im ^ 2) := by
  obtain ⟨A, hA, hm⟩ := mult_le_log hZ
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
    ((summable_mult_log_sq hZ).mul_left A)
  · have := one_le_log (ρ : ℂ).im
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  · have h1 := one_le_log (ρ : ℂ).im
    have hm0 : (0:ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
    have hm' := hm ρ ρ.2
    have hL0 : 0 ≤ Real.log (|(ρ : ℂ).im| + 3) := by linarith
    have key : (Z.mult (ρ : ℂ) : ℝ) ^ 2 * Real.log (|(ρ : ℂ).im| + 3)
        ≤ A * ((Z.mult (ρ : ℂ) : ℝ) * Real.log (|(ρ : ℂ).im| + 3) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hm' (mul_nonneg hm0 hL0)
      nlinarith
    calc (Z.mult (ρ : ℂ) : ℝ) ^ 2 * Real.log (|(ρ : ℂ).im| + 3) / (1 + (ρ : ℂ).im ^ 2)
        ≤ A * ((Z.mult (ρ : ℂ) : ℝ) * Real.log (|(ρ : ℂ).im| + 3) ^ 2) / (1 + (ρ : ℂ).im ^ 2) :=
          div_le_div_of_nonneg_right key (by positivity)
      _ = A * ((Z.mult (ρ : ℂ) : ℝ) * Real.log (|(ρ : ℂ).im| + 3) ^ 2 / (1 + (ρ : ℂ).im ^ 2)) := by
          ring

/-! ## finiteness of low zeros, tails -/

/-- For every T only finitely many zeros have |γ| ≤ T (subtype form). -/
theorem finite_abs_im_le (Z : ZeroConfig) (T : ℝ) :
    {ρ : Z.carrier | |(ρ : ℂ).im| ≤ T}.Finite := by
  have hfin : (Z.window (-T - 1) T).Finite := Z.finite_window _ _
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro ρ hρ
  have h := abs_le.mp (show |(ρ : ℂ).im| ≤ T from hρ)
  exact ⟨ρ.2, by linarith [h.1], h.2⟩

/-- For every T only finitely many zeros have |γ| ≤ T (set-of-ℂ form). -/
theorem finite_abs_im_le' (Z : ZeroConfig) (T : ℝ) :
    (Z.carrier ∩ {ρ : ℂ | |ρ.im| ≤ T}).Finite := by
  refine (Z.finite_window (-T - 1) T).subset ?_
  rintro ρ ⟨hρ, hT⟩
  have h := abs_le.mp (show |ρ.im| ≤ T from hT)
  exact ⟨hρ, by linarith [h.1], h.2⟩

/-- Tails of an absolutely summable family over the zeros tend to 0 (indicator form). -/
theorem tendsto_tail {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : Z.carrier → E) (hf : Summable fun ρ => ‖f ρ‖) :
    Tendsto (fun T : ℝ => ∑' ρ : Z.carrier,
      Set.indicator {ρ : Z.carrier | T < |(ρ : ℂ).im|} f ρ) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (T : ℝ) (ρ : Z.carrier) => Set.indicator {ρ : Z.carrier | T < |(ρ : ℂ).im|} f ρ)
    (g := fun _ => (0 : E)) (bound := fun ρ => ‖f ρ‖) hf ?_ ?_
  · simpa using h
  · intro ρ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |(ρ : ℂ).im|] with T hT
    rw [Set.indicator_of_notMem]
    exact fun h => absurd (show T < |(ρ : ℂ).im| from h) (not_lt.mpr hT)
  · exact Eventually.of_forall fun T ρ => norm_indicator_le_norm_self _ _

/-- Tails of an absolutely summable family over the zeros tend to 0 (if-then-else form). -/
theorem tendsto_tail_ite {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : Z.carrier → E) (hf : Summable fun ρ => ‖f ρ‖) :
    Tendsto (fun T : ℝ => ∑' ρ : Z.carrier, if T < |(ρ : ℂ).im| then f ρ else 0)
      atTop (𝓝 0) := by
  classical
  refine (tendsto_tail f hf).congr fun T => tsum_congr fun ρ => ?_
  simp [Set.indicator_apply]

/-- The tails Σ_{|γ|>T} m_ρ²·log(|γ|+3)/(1+γ²) tend to 0 as T → ∞. -/
theorem tendsto_tail_mult_sq_log (hZ : LogLocalCount Z) :
    Tendsto (fun T : ℝ => ∑' ρ : Z.carrier,
      Set.indicator {ρ : Z.carrier | T < |(ρ : ℂ).im|}
        (fun ρ : Z.carrier =>
          (Z.mult ρ : ℝ) ^ 2 * Real.log (|(ρ : ℂ).im| + 3) / (1 + (ρ : ℂ).im ^ 2)) ρ)
      atTop (𝓝 0) :=
  tendsto_tail _ (summable_mult_sq_log hZ).norm

/-- Same, if-then-else form. -/
theorem tendsto_tail_mult_sq_log_ite (hZ : LogLocalCount Z) :
    Tendsto (fun T : ℝ => ∑' ρ : Z.carrier, if T < |(ρ : ℂ).im| then
          (Z.mult ρ : ℝ) ^ 2 * Real.log (|(ρ : ℂ).im| + 3) / (1 + (ρ : ℂ).im ^ 2) else 0)
      atTop (𝓝 0) :=
  tendsto_tail_ite _ (summable_mult_sq_log hZ).norm

/-- The tails Σ_{|γ|>T} m_ρ/(1+γ²) tend to 0 as T → ∞. -/
theorem tendsto_tail_mult (hZ : LogLocalCount Z) :
    Tendsto (fun T : ℝ => ∑' ρ : Z.carrier, if T < |(ρ : ℂ).im| then
          (Z.mult ρ : ℝ) / (1 + (ρ : ℂ).im ^ 2) else 0)
      atTop (𝓝 0) :=
  tendsto_tail_ite _ (summable_mult hZ).norm

/-! ## on-line zeros -/

theorem onLine_ne_zero (h : OnLine Z) {ρ : ℂ} (hρ : ρ ∈ Z.carrier) : ρ ≠ 0 := by
  intro h0
  have := h ρ hρ
  rw [h0] at this
  norm_num at this

theorem onLine_eq (h : OnLine Z) {ρ : ℂ} (hρ : ρ ∈ Z.carrier) : ρ = 1 / 2 + ρ.im * I := by
  apply Complex.ext
  · simp [h ρ hρ]
  · simp

theorem onLine_norm_sq (h : OnLine Z) {ρ : ℂ} (hρ : ρ ∈ Z.carrier) :
    ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h ρ hρ]; ring

theorem onLine_half_le_norm (h : OnLine Z) {ρ : ℂ} (hρ : ρ ∈ Z.carrier) : 1 / 2 ≤ ‖ρ‖ := by
  have := Complex.abs_re_le_norm ρ
  rw [h ρ hρ] at this
  rwa [abs_of_pos (by norm_num)] at this

theorem onLine_gammaOf (h : OnLine Z) {ρ : ℂ} (hρ : ρ ∈ Z.carrier) :
    gammaOf ρ = (ρ.im : ℂ) := by
  apply Complex.ext
  · rw [WeilEF.gammaOf_re]; simp
  · rw [WeilEF.gammaOf_im, h ρ hρ]; simp

/-- e^{ρy} = e^{y/2}·e^{iγy} for an on-line zero. -/
theorem onLine_exp (h : OnLine Z) {ρ : ℂ} (hρ : ρ ∈ Z.carrier) (y : ℝ) :
    Complex.exp (ρ * y) = (Real.exp (y / 2) : ℂ) * Complex.exp (I * (ρ.im : ℂ) * y) := by
  have e := onLine_eq h hρ
  calc Complex.exp (ρ * y) = Complex.exp ((1 / 2 + ρ.im * I) * y) := by rw [← e]
    _ = (Real.exp (y / 2) : ℂ) * Complex.exp (I * (ρ.im : ℂ) * y) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        ring

/-- 1/‖ρ‖² ≤ 4/(1+γ²) on the line. -/
theorem onLine_inv_norm_sq_le (h : OnLine Z) {ρ : ℂ} (hρ : ρ ∈ Z.carrier) :
    1 / ‖ρ‖ ^ 2 ≤ 4 / (1 + ρ.im ^ 2) := by
  rw [onLine_norm_sq h hρ, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ρ.im]

/-- Σ_ρ m_ρ/‖ρ‖² < ∞ on the line. -/
theorem summable_mult_div_norm_sq (hZ : LogLocalCount Z) (h : OnLine Z) :
    Summable fun ρ : Z.carrier => (Z.mult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) ((summable_mult hZ).mul_left 4)
  · exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  · have hm : (0:ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left (onLine_inv_norm_sq_le h ρ.2) hm
    calc (Z.mult (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 = (Z.mult (ρ : ℂ) : ℝ) * (1 / ‖(ρ : ℂ)‖ ^ 2) := by ring
      _ ≤ (Z.mult (ρ : ℂ) : ℝ) * (4 / (1 + (ρ : ℂ).im ^ 2)) := this
      _ = 4 * ((Z.mult (ρ : ℂ) : ℝ) / (1 + (ρ : ℂ).im ^ 2)) := by ring

/-- Σ_ρ m_ρ²·log(|γ|+3)/‖ρ‖² < ∞ on the line. -/
theorem summable_mult_sq_log_div_norm_sq (hZ : LogLocalCount Z) (h : OnLine Z) :
    Summable fun ρ : Z.carrier =>
      (Z.mult ρ : ℝ) ^ 2 * Real.log (|(ρ : ℂ).im| + 3) / ‖(ρ : ℂ)‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
    ((summable_mult_sq_log hZ).mul_left 4)
  · have := one_le_log (ρ : ℂ).im
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  · have h1 := one_le_log (ρ : ℂ).im
    have hm : (0:ℝ) ≤ (Z.mult (ρ : ℂ) : ℝ) ^ 2 * Real.log (|(ρ : ℂ).im| + 3) :=
      mul_nonneg (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_left (onLine_inv_norm_sq_le h ρ.2) hm
    calc (Z.mult (ρ : ℂ) : ℝ) ^ 2 * Real.log (|(ρ : ℂ).im| + 3) / ‖(ρ : ℂ)‖ ^ 2
        = (Z.mult (ρ : ℂ) : ℝ) ^ 2 * Real.log (|(ρ : ℂ).im| + 3) * (1 / ‖(ρ : ℂ)‖ ^ 2) := by ring
      _ ≤ (Z.mult (ρ : ℂ) : ℝ) ^ 2 * Real.log (|(ρ : ℂ).im| + 3) * (4 / (1 + (ρ : ℂ).im ^ 2)) :=
          this
      _ = 4 * ((Z.mult (ρ : ℂ) : ℝ) ^ 2 * Real.log (|(ρ : ℂ).im| + 3) / (1 + (ρ : ℂ).im ^ 2)) := by
          ring

/-! ## ζ: every zero that is not trivial lies in the open strip -/

/-- A zero of ζ that is not a trivial zero −2(n+1) is a strip zero (0 < Re < 1). -/
theorem isNontrivialZero_of_zero {s : ℂ} (h0 : riemannZeta s = 0)
    (ht : ¬∃ n : ℕ, s = -2 * (n + 1)) : IsNontrivialZero s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at h0
    norm_num at h0
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at h0
  rcases h0 with h | h
  · exact Zeta23.RvM.completedRiemannZeta_eq_zero_iff.mp h
  · exfalso
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact hs0 (by simpa using hn)
    · refine ht ⟨n - 1, ?_⟩
      rw [hn, Nat.cast_pred hn0]
      ring

end ChebyshevBias.ZeroSums

namespace ChebyshevBias

open ZeroSums

/-- `Iface.B_zero_sums`. -/
theorem B_zero_sums : Iface.B_zero_sums := by
  unfold Iface.B_zero_sums
  intro Z hZ
  exact summable_mult_sq_log hZ

/-- `Iface.B_localCount_zeta`. -/
theorem B_localCount_zeta : Iface.B_localCount_zeta := by
  unfold Iface.B_localCount_zeta LogLocalCount
  exact Zeta23.RvM.zetaZeroConfig_local_count

/-- `Iface.B_localCount_chi`. -/
theorem B_localCount_chi : Iface.B_localCount_chi := by
  unfold Iface.B_localCount_chi
  intro q _ χ hq hprim
  obtain ⟨A₀, hA₀, h⟩ := localCountChi hq hprim
  exact ⟨A₀, hA₀, fun t => by rw [LZeros_N]; exact h t⟩

/-- `Iface.B_onLine_zeta`. -/
theorem B_onLine_zeta : Iface.B_onLine_zeta := by
  unfold Iface.B_onLine_zeta
  intro hRH ρ hρ
  have h : IsNontrivialZero ρ := by simpa using hρ
  exact Zeta23.RH_implies_on_line hRH h

/-- `Iface.B_onLine_chi`. -/
theorem B_onLine_chi : Iface.B_onLine_chi := by
  unfold Iface.B_onLine_chi
  intro hGRH q _ χ hq hprim ρ hρ
  have h : IsNontrivialZeroL χ ρ := hρ
  exact hGRH q χ hprim ρ h.2.1 h.2.2 h.1

/-- `Iface.B_rh_of_grh`: GRH for primitive characters at level 1 is RH (Mathlib's statement). -/
theorem B_rh_of_grh : Iface.B_rh_of_grh := by
  unfold Iface.B_rh_of_grh
  intro hGRH s h0 ht h1
  have h := isNontrivialZero_of_zero h0 ht
  refine hGRH 1 (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one s
    h.2.1 h.2.2 ?_
  have e : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = riemannZeta s := by
    convert congrFun (DirichletCharacter.LFunction_modOne_eq (χ := 1)) s
  rw [e]
  exact h.1

end ChebyshevBias

end

#print axioms ChebyshevBias.B_zero_sums
#print axioms ChebyshevBias.B_localCount_zeta
#print axioms ChebyshevBias.B_localCount_chi
#print axioms ChebyshevBias.B_onLine_zeta
#print axioms ChebyshevBias.B_onLine_chi
#print axioms ChebyshevBias.B_rh_of_grh
#print axioms ChebyshevBias.ZeroSums.tendsto_tail_mult_sq_log
#print axioms ChebyshevBias.ZeroSums.summable_mult_div_norm_sq
