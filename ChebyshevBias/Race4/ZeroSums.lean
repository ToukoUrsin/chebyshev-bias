/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of the proofs in this file are adapted from Zeta23
(https://github.com/anthropics/formal-math, directory zeta23/, commit db8472ee; files Zeta23/WeilEF/ZeroSummability.lean and Zeta23/ThmE/EFLitChi.lean),
Copyright (c) 2026 Anthropic, PBC, Apache License 2.0.
Adapted and modified 2026-11-29 by Touko Ursin.
-/
/-
Race4/ZeroSums.lean — theorem (3), outline §4.2 (B): sums over zeros from the local count,
generic in a Zeta23 ZeroConfig Z with N(t,t+1] ≤ A₀ log(|t|+3). No GRH; γ = Im ρ.

Proved here (no hypotheses beyond the local count):
 * B0  sum_mult_le_N        : Σ_{ρ ∈ F} m_ρ ≤ Z.N T₁ T₂ for a finset F of zeros with T₁ < γ ≤ T₂
 * B4  B4_explicit, B4      : Σ_{|γ| ≤ T} m·4/(1+|γ−t|) ≤ 360 A₀ log²T, uniformly in t  (Race4.StmtB4)
 * B1  B1_explicit, B1      : Σ_{1 ≤ |γ| ≤ T} m/|γ| ≤ 360 A₀ log²T                       (Race4.StmtB1)
 * B3  B3_closed, B3        : Σ_{U ≤ |γ| ≤ eU} m ≤ 48 A₀ U log U                         (Race4.StmtB3)
 * B3' B3'_explicit         : Σ_{U ≤ |γ| ≤ eU} m/γ² ≤ 48 A₀ log U / U
 * B2  summable_mult_div_sq : Σ m/γ² converges (no gap needed: m/0² = 0 in Lean, finitely many |γ| < 1);
       tail_inv_sq, tail_inv_sq_tsum : Σ_{|γ| > T} m/γ² ≤ 48 A₀ D log T / T, D = tailConst = Σ_j (2j+1)e^{-j}.
-/
import ChebyshevBias.Race4.Defs

set_option linter.all false

open MeasureTheory Filter Topology Real
open Zeta23

noncomputable section
namespace ChebyshevBias.Race4.ZeroSums

variable (Z : ZeroConfig) {A₀ : ℝ}

/-- (B0) a finset of distinct zeros inside a window has total multiplicity at most Z.N. -/
theorem sum_mult_le_N (F : Finset Z.carrier) (T₁ T₂ : ℝ)
    (hF : ∀ ρ ∈ F, T₁ < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T₂) :
    ∑ ρ ∈ F, Z.mult ρ ≤ Z.N T₁ T₂ := by
  classical
  have hfin : (Z.window T₁ T₂).Finite := Z.finite_window T₁ T₂
  unfold ZeroConfig.N
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hsub : F.map (Function.Embedding.subtype _) ⊆ hfin.toFinset := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨ρ, hρ, rfl⟩ := hx
    rw [Set.Finite.mem_toFinset]
    exact ⟨ρ.2, hF ρ hρ⟩
  have h := Finset.sum_le_sum_of_subset (f := Z.mult) hsub
  rw [Finset.sum_map] at h
  exact_mod_cast h

/-- one unit window (a, a+1], with the logarithm bounded through the zeros themselves. -/
lemma win1 (hA₀ : 1 ≤ A₀) (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (G : Finset Z.carrier) (a B : ℝ) (hB0 : 0 ≤ B)
    (hG : ∀ ρ ∈ G, a < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ a + 1)
    (hB : ∀ ρ ∈ G, Real.log (|(ρ : ℂ).im| + 4) ≤ B) :
    ∑ ρ ∈ G, (Z.mult ρ : ℝ) ≤ A₀ * B := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨ρ₀, h₀⟩
  · rw [Finset.sum_empty]; exact mul_nonneg (by linarith) hB0
  · have hLC := Tail.LocalCount.ofWindowCount Z hA₀ hloc
    have h1 : ∑ ρ ∈ G, (Z.mult ρ : ℝ) ≤ A₀ * Real.log (|a| + 3) := hLC.window a G hG
    have hγ := hG ρ₀ h₀
    have ha : |a| ≤ |(ρ₀ : ℂ).im| + 1 := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (ρ₀ : ℂ).im, neg_abs_le (ρ₀ : ℂ).im]
    have h2 : Real.log (|a| + 3) ≤ B :=
      (Real.log_le_log (by positivity) (by linarith)).trans (hB ρ₀ h₀)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))

open scoped Classical in
/-- multiplicity of ρ if a < γ ≤ a+1, else 0. -/
def Iw (a : ℝ) (ρ : Z.carrier) : ℝ :=
  if a < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ a + 1 then (Z.mult ρ : ℝ) else 0

lemma Iw_nonneg (a : ℝ) (ρ : Z.carrier) : 0 ≤ Iw Z a ρ := by
  unfold Iw; split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

lemma Iw_eq (a : ℝ) (ρ : Z.carrier) (h1 : a < (ρ : ℂ).im) (h2 : (ρ : ℂ).im ≤ a + 1) :
    Iw Z a ρ = (Z.mult ρ : ℝ) := by
  unfold Iw; rw [if_pos ⟨h1, h2⟩]

/-- zeros at distance in (s, s+1] from a centre c: three unit windows. -/
lemma win3 (hA₀ : 1 ≤ A₀) (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (G : Finset Z.carrier) (c s B : ℝ) (hB0 : 0 ≤ B)
    (hG : ∀ ρ ∈ G, s < |(ρ : ℂ).im - c| ∧ |(ρ : ℂ).im - c| ≤ s + 1)
    (hB : ∀ ρ ∈ G, Real.log (|(ρ : ℂ).im| + 4) ≤ B) :
    ∑ ρ ∈ G, (Z.mult ρ : ℝ) ≤ 3 * A₀ * B := by
  classical
  have hsum : ∀ a : ℝ, ∑ ρ ∈ G, Iw Z a ρ ≤ A₀ * B := by
    intro a
    unfold Iw
    rw [← Finset.sum_filter]
    exact win1 Z hA₀ hloc _ a B hB0 (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
      (fun ρ hρ => hB ρ (Finset.mem_filter.mp hρ).1)
  have hpt : ∀ ρ ∈ G, (Z.mult ρ : ℝ) ≤ Iw Z (c + s) ρ + Iw Z (c - s - 2) ρ + Iw Z (c - s - 1) ρ := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := hG ρ hρ
    have n1 := Iw_nonneg Z (c + s) ρ
    have n2 := Iw_nonneg Z (c - s - 2) ρ
    have n3 := Iw_nonneg Z (c - s - 1) ρ
    rcases le_or_gt 0 ((ρ : ℂ).im - c) with h | h
    · rw [abs_of_nonneg h] at h1 h2
      rw [Iw_eq Z (c + s) ρ (by linarith) (by linarith)]; linarith
    · rw [abs_of_neg h] at h1 h2
      rcases eq_or_lt_of_le (show c - s - 1 ≤ (ρ : ℂ).im by linarith) with h3 | h3
      · rw [Iw_eq Z (c - s - 2) ρ (by linarith) (by linarith)]; linarith
      · rw [Iw_eq Z (c - s - 1) ρ (by linarith) (by linarith)]; linarith
  calc ∑ ρ ∈ G, (Z.mult ρ : ℝ)
      ≤ ∑ ρ ∈ G, (Iw Z (c + s) ρ + Iw Z (c - s - 2) ρ + Iw Z (c - s - 1) ρ) := Finset.sum_le_sum hpt
    _ = ∑ ρ ∈ G, Iw Z (c + s) ρ + ∑ ρ ∈ G, Iw Z (c - s - 2) ρ + ∑ ρ ∈ G, Iw Z (c - s - 1) ρ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ A₀ * B + A₀ * B + A₀ * B := add_le_add (add_le_add (hsum _) (hsum _)) (hsum _)
    _ = 3 * A₀ * B := by ring

/-- master binning lemma: bin the zeros by k = ⌈|γ − c|⌉₊ (so k−1 < |γ−c| ≤ k). -/
theorem binned (hA₀ : 1 ≤ A₀) (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (F : Finset Z.carrier) (c : ℝ) (w : Z.carrier → ℝ) (W L : ℕ → ℝ) (S : Finset ℕ)
    (hW : ∀ k ∈ S, 0 ≤ W k) (hL : ∀ k ∈ S, 0 ≤ L k)
    (hS : ∀ ρ ∈ F, ⌈|(ρ : ℂ).im - c|⌉₊ ∈ S)
    (hw : ∀ ρ ∈ F, w ρ ≤ W ⌈|(ρ : ℂ).im - c|⌉₊)
    (hl : ∀ ρ ∈ F, Real.log (|(ρ : ℂ).im| + 4) ≤ L ⌈|(ρ : ℂ).im - c|⌉₊) :
    ∑ ρ ∈ F, (Z.mult ρ : ℝ) * w ρ ≤ 3 * A₀ * ∑ k ∈ S, W k * L k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : Z.carrier => ⌈|(ρ : ℂ).im - c|⌉₊) (t := S) hS,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h3 := win3 Z hA₀ hloc (F.filter fun ρ => ⌈|(ρ : ℂ).im - c|⌉₊ = k) c ((k : ℝ) - 1) (L k)
    (hL k hk)
    (fun ρ hρ => by
      obtain ⟨_, hk'⟩ := Finset.mem_filter.mp hρ
      have h1 := Nat.ceil_lt_add_one (abs_nonneg ((ρ : ℂ).im - c))
      have h2 := Nat.le_ceil (|(ρ : ℂ).im - c|)
      rw [hk'] at h1 h2
      constructor <;> linarith)
    (fun ρ hρ => by
      obtain ⟨hρF, hk'⟩ := Finset.mem_filter.mp hρ
      have := hl ρ hρF
      rwa [hk'] at this)
  calc ∑ ρ ∈ F.filter (fun ρ : Z.carrier => ⌈|(ρ : ℂ).im - c|⌉₊ = k), (Z.mult ρ : ℝ) * w ρ
      ≤ ∑ ρ ∈ F.filter (fun ρ : Z.carrier => ⌈|(ρ : ℂ).im - c|⌉₊ = k), W k * (Z.mult ρ : ℝ) := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        obtain ⟨hρF, hk'⟩ := Finset.mem_filter.mp hρ
        have := hw ρ hρF
        rw [hk'] at this
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    _ = W k * ∑ ρ ∈ F.filter (fun ρ : Z.carrier => ⌈|(ρ : ℂ).im - c|⌉₊ = k), (Z.mult ρ : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ W k * (3 * A₀ * L k) := mul_le_mul_of_nonneg_left h3 (hW k hk)
    _ = 3 * A₀ * (W k * L k) := by ring

lemma log_le_nat_mul_log (n : ℕ) {x T : ℝ} (hx : 0 < x) (h : x ≤ T ^ n) :
    Real.log x ≤ n * Real.log T :=
  (Real.log_le_log hx h).trans_eq (Real.log_pow T n)

lemma half_le_log {T : ℝ} (hT : 2 ≤ T) : 1 / 2 ≤ Real.log T := by
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
  linarith [Real.log_two_gt_d9]

lemma sum_inv_le (N : ℕ) : ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  have e : ((harmonic N : ℚ) : ℝ) = ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ := by
    simp [harmonic]
  rw [← e]; exact h

/-- (B4), explicit constant. -/
theorem B4_explicit (hA₀ : 1 ≤ A₀) (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (F : Finset Z.carrier) (T t : ℝ) (hT : 2 ≤ T) (hF : ∀ ρ ∈ F, |(ρ : ℂ).im| ≤ T) :
    ∑ ρ ∈ F, (Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - t|)) ≤ 360 * A₀ * (Real.log T) ^ 2 := by
  have hA0 : 0 ≤ A₀ := by linarith
  set c : ℝ := max (-T) (min t T) with hc
  have hcT : -T ≤ c ∧ c ≤ T := ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hclamp : ∀ γ : ℝ, |γ| ≤ T → |γ - c| ≤ |γ - t| := by
    intro γ hγ
    obtain ⟨g1, g2⟩ := abs_le.mp hγ
    rcases le_total t (-T) with h | h
    · have e : c = -T := by rw [hc, min_eq_left (by linarith), max_eq_left h]
      rw [e, abs_of_nonneg (by linarith)]
      exact le_trans (by linarith) (le_abs_self _)
    · rcases le_total t T with h' | h'
      · have e : c = t := by rw [hc, min_eq_left h', max_eq_right h]
        rw [e]
      · have e : c = T := by rw [hc, min_eq_right h', max_eq_right (by linarith)]
        rw [e, abs_of_nonpos (by linarith)]
        exact le_trans (by linarith) (neg_le_abs _)
  have hlogT := half_le_log hT
  have hT2 : 4 ≤ T ^ 2 := by nlinarith
  have hT3 : 4 * T ≤ T ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 hT2) (by linarith : (0:ℝ) ≤ T)]
  have ha : Real.log (T + 4) ≤ 3 * Real.log T := by
    have := log_le_nat_mul_log 3 (x := T + 4) (T := T) (by linarith) (by linarith)
    simpa using this
  have hb' : Real.log (2 * T + 2) ≤ 3 * Real.log T := by
    have := log_le_nat_mul_log 3 (x := 2 * T + 2) (T := T) (by linarith) (by linarith)
    simpa using this
  have hN : ((⌈2 * T⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * T + 2 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * T by linarith)
    push_cast; linarith
  have hH : ∑ k ∈ Finset.range (⌈2 * T⌉₊ + 1), ((k : ℝ) + 1)⁻¹ ≤ 5 * Real.log T := by
    refine (sum_inv_le _).trans ?_
    have : Real.log ((⌈2 * T⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log (2 * T + 2) :=
      Real.log_le_log (by positivity) hN
    linarith
  have hH0 : 0 ≤ ∑ k ∈ Finset.range (⌈2 * T⌉₊ + 1), ((k : ℝ) + 1)⁻¹ :=
    Finset.sum_nonneg fun k _ => by positivity
  have hL0 : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have hbin : ∑ ρ ∈ F, (Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - t|))
      ≤ 3 * A₀ * ∑ k ∈ Finset.range (⌈2 * T⌉₊ + 1), 8 / ((k : ℝ) + 1) * Real.log (T + 4) :=
    binned Z hA₀ hloc F c (fun ρ => 4 / (1 + |(ρ : ℂ).im - t|))
      (fun k => 8 / ((k : ℝ) + 1)) (fun _ => Real.log (T + 4)) (Finset.range (⌈2 * T⌉₊ + 1))
      (fun k _ => by positivity) (fun k _ => hL0)
      (fun ρ hρ => by
        rw [Finset.mem_range, Nat.lt_add_one_iff]
        apply Nat.ceil_mono
        obtain ⟨g1, g2⟩ := abs_le.mp (hF ρ hρ)
        rw [abs_le]; constructor <;> linarith [hcT.1, hcT.2])
      (fun ρ hρ => by
        have h1 := Nat.ceil_lt_add_one (abs_nonneg ((ρ : ℂ).im - c))
        have h2 := hclamp _ (hF ρ hρ)
        have h3 := abs_nonneg ((ρ : ℂ).im - t)
        have h4 : (0 : ℝ) ≤ (⌈|(ρ : ℂ).im - c|⌉₊ : ℝ) := Nat.cast_nonneg _
        show 4 / (1 + |(ρ : ℂ).im - t|) ≤ 8 / ((⌈|(ρ : ℂ).im - c|⌉₊ : ℝ) + 1)
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith)
      (fun ρ hρ => Real.log_le_log (by positivity) (by linarith [hF ρ hρ]))
  have hrew : ∑ k ∈ Finset.range (⌈2 * T⌉₊ + 1), 8 / ((k : ℝ) + 1) * Real.log (T + 4)
      = 8 * Real.log (T + 4) * ∑ k ∈ Finset.range (⌈2 * T⌉₊ + 1), ((k : ℝ) + 1)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h1 : 8 * Real.log (T + 4) * ∑ k ∈ Finset.range (⌈2 * T⌉₊ + 1), ((k : ℝ) + 1)⁻¹
      ≤ 8 * (3 * Real.log T) * (5 * Real.log T) :=
    mul_le_mul (by linarith) hH hH0 (by linarith)
  calc ∑ ρ ∈ F, (Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - t|))
      ≤ 3 * A₀ * (8 * Real.log (T + 4) * ∑ k ∈ Finset.range (⌈2 * T⌉₊ + 1), ((k : ℝ) + 1)⁻¹) := by
        rw [← hrew]; exact hbin
    _ ≤ 3 * A₀ * (8 * (3 * Real.log T) * (5 * Real.log T)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = 360 * A₀ * (Real.log T) ^ 2 := by ring

/-- (B1), explicit constant. -/
theorem B1_explicit (hA₀ : 1 ≤ A₀) (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (F : Finset Z.carrier) (T : ℝ) (hT : 2 ≤ T)
    (hF : ∀ ρ ∈ F, 1 ≤ |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ T) :
    ∑ ρ ∈ F, (Z.mult ρ : ℝ) / |(ρ : ℂ).im| ≤ 360 * A₀ * (Real.log T) ^ 2 := by
  refine le_trans (Finset.sum_le_sum fun ρ hρ => ?_)
    (B4_explicit Z hA₀ hloc F T 0 hT (fun ρ hρ => (hF ρ hρ).2))
  have h1 := (hF ρ hρ).1
  rw [sub_zero, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- (B3) with closed lower end, explicit constant. -/
theorem B3_closed (hA₀ : 1 ≤ A₀) (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (F : Finset Z.carrier) (U : ℝ) (hU : 2 ≤ U)
    (hF : ∀ ρ ∈ F, U ≤ |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * U) :
    ∑ ρ ∈ F, (Z.mult ρ : ℝ) ≤ 48 * A₀ * U * Real.log U := by
  have hA0 : 0 ≤ A₀ := by linarith
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h3 : ∀ ρ ∈ F, |(ρ : ℂ).im| ≤ 3 * U := fun ρ hρ =>
    (hF ρ hρ).2.trans (mul_le_mul_of_nonneg_right he (by linarith))
  have hL0 : 0 ≤ Real.log (3 * U + 4) := Real.log_nonneg (by linarith)
  have hbin : ∑ ρ ∈ F, (Z.mult ρ : ℝ) * 1
      ≤ 3 * A₀ * ∑ k ∈ Finset.range (⌈3 * U⌉₊ + 1), (1 : ℝ) * Real.log (3 * U + 4) :=
    binned Z hA₀ hloc F 0 (fun _ => 1) (fun _ => 1) (fun _ => Real.log (3 * U + 4))
      (Finset.range (⌈3 * U⌉₊ + 1)) (fun _ _ => zero_le_one) (fun _ _ => hL0)
      (fun ρ hρ => by
        rw [Finset.mem_range, Nat.lt_add_one_iff, sub_zero]
        exact Nat.ceil_mono (h3 ρ hρ))
      (fun _ _ => le_rfl)
      (fun ρ hρ => Real.log_le_log (by positivity) (by linarith [h3 ρ hρ]))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbin
  simp only [mul_one, one_mul] at hbin
  have hN : ((⌈3 * U⌉₊ + 1 : ℕ) : ℝ) ≤ 4 * U := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * U by linarith)
    push_cast; linarith
  have hU2 : 4 ≤ U ^ 2 := by nlinarith
  have hU4 : 4 * U ^ 2 ≤ U ^ 4 := by nlinarith [mul_nonneg (sub_nonneg.2 hU2) (sq_nonneg U)]
  have hU1 : 3 * U + 4 ≤ 4 * U ^ 2 := by nlinarith
  have hlog : Real.log (3 * U + 4) ≤ 4 * Real.log U := by
    have := log_le_nat_mul_log 4 (x := 3 * U + 4) (T := U) (by linarith) (by linarith)
    simpa using this
  have hlogU : 0 ≤ Real.log U := by linarith [half_le_log hU]
  have h1 : ((⌈3 * U⌉₊ + 1 : ℕ) : ℝ) * Real.log (3 * U + 4) ≤ (4 * U) * (4 * Real.log U) :=
    mul_le_mul hN hlog hL0 (by linarith)
  calc ∑ ρ ∈ F, (Z.mult ρ : ℝ)
      ≤ 3 * A₀ * (((⌈3 * U⌉₊ + 1 : ℕ) : ℝ) * Real.log (3 * U + 4)) := hbin
    _ ≤ 3 * A₀ * ((4 * U) * (4 * Real.log U)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = 48 * A₀ * U * Real.log U := by ring

/-- (B3'), explicit constant. -/
theorem B3'_explicit (hA₀ : 1 ≤ A₀) (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (F : Finset Z.carrier) (U : ℝ) (hU : 2 ≤ U)
    (hF : ∀ ρ ∈ F, U ≤ |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * U) :
    ∑ ρ ∈ F, (Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2 ≤ 48 * A₀ * Real.log U / U := by
  have hU0 : 0 < U := by linarith
  have h := B3_closed Z hA₀ hloc F U hU hF
  calc ∑ ρ ∈ F, (Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2
      ≤ ∑ ρ ∈ F, (Z.mult ρ : ℝ) / U ^ 2 := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        have h1 := (hF ρ hρ).1
        have h2 : U ^ 2 ≤ ((ρ : ℂ).im) ^ 2 := by
          rw [← sq_abs ((ρ : ℂ).im)]; exact pow_le_pow_left₀ hU0.le h1 2
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2
    _ = (∑ ρ ∈ F, (Z.mult ρ : ℝ)) / U ^ 2 := by rw [Finset.sum_div]
    _ ≤ (48 * A₀ * U * Real.log U) / U ^ 2 := div_le_div_of_nonneg_right h (by positivity)
    _ = 48 * A₀ * Real.log U / U := by
        rw [div_eq_div_iff (by positivity) hU0.ne']; ring

/-- (B2) Σ m/γ² converges. No gap hypothesis is needed: a zero with γ = 0 contributes m/0² = 0 in Lean,
and only finitely many zeros have |γ| < 1. -/
theorem summable_mult_div_sq (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) := by
  have hg := (WeilEF.zero_sum_inv_sq_gen Z hA₀ hloc).mul_left (9 / 4 : ℝ)
  refine Summable.of_norm_bounded_eventually hg ?_
  have hfin : (Z.window (-1) 1).Finite := Z.finite_window _ _
  have hSfin : ((fun ρ : Z.carrier => (ρ : ℂ)) ⁻¹' (Z.window (-1) 1)).Finite :=
    hfin.preimage Subtype.val_injective.injOn
  filter_upwards [hSfin.compl_mem_cofinite] with ρ hρ
  simp only [Set.mem_compl_iff, Set.mem_preimage, ZeroConfig.window, Set.mem_inter_iff,
    Set.mem_setOf_eq, not_and, not_le] at hρ
  have hρmem : (ρ : ℂ) ∈ Z.carrier := ρ.2
  have him : 1 ≤ |(ρ : ℂ).im| := by
    by_contra h
    rw [not_le, abs_lt] at h
    exact absurd (hρ hρmem h.1) (not_lt.mpr h.2.le)
  have hstrip := Z.strip _ hρmem
  have hsq : 1 ≤ ((ρ : ℂ).im) ^ 2 := by
    rw [← sq_abs ((ρ : ℂ).im)]; nlinarith
  have hns : Complex.normSq (gammaOf (ρ : ℂ)) ≤ ((ρ : ℂ).im) ^ 2 + 1 / 4 := by
    rw [Complex.normSq_apply, WeilEF.gammaOf_re, WeilEF.gammaOf_im]
    nlinarith [mul_nonneg hstrip.1 (sub_nonneg.2 hstrip.2)]
  have hN0 : 0 < 1 + Complex.normSq (gammaOf (ρ : ℂ)) := by
    linarith [Complex.normSq_nonneg (gammaOf (ρ : ℂ))]
  have hm : (0 : ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < ((ρ : ℂ).im) ^ 2 := by linarith
  calc ‖(Z.mult (ρ : ℂ) : ℝ) / ((ρ : ℂ).im) ^ 2‖
      = (Z.mult (ρ : ℂ) : ℝ) * (1 / ((ρ : ℂ).im) ^ 2) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hm hpos.le)]; ring
    _ ≤ (Z.mult (ρ : ℂ) : ℝ) * ((9 / 4) / (1 + Complex.normSq (gammaOf (ρ : ℂ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hm
        rw [div_le_div_iff₀ hpos hN0]; linarith
    _ = 9 / 4 * ((Z.mult (ρ : ℂ) : ℝ) / (1 + Complex.normSq (gammaOf (ρ : ℂ)))) := by ring

/-- the constant D = Σ_{j ≥ 0} (2j+1) e^{-j} of the tail bound. -/
def tailConst : ℝ := ∑' j : ℕ, (2 * (j : ℝ) + 1) * Real.exp (-(j : ℝ))

lemma summable_tailConst : Summable (fun j : ℕ => (2 * (j : ℝ) + 1) * Real.exp (-(j : ℝ))) := by
  have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 (zero_lt_one : (0 : ℝ) < 1)
  have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 (zero_lt_one : (0 : ℝ) < 1)
  refine ((h1.mul_left 2).add h0).congr fun j => ?_
  simp only [pow_one, pow_zero, neg_mul, one_mul]; ring

lemma tailConst_nonneg : 0 ≤ tailConst :=
  tsum_nonneg fun j => by positivity

/-- (B2, quantitative tail) Σ_{|γ| > T} m/γ² ≤ 48 A₀ D log T / T over any finset of zeros. -/
theorem tail_inv_sq (hA₀ : 1 ≤ A₀) (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (F : Finset Z.carrier) (T : ℝ) (hT : 2 ≤ T) (hF : ∀ ρ ∈ F, T < |(ρ : ℂ).im|) :
    ∑ ρ ∈ F, (Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2 ≤ 48 * A₀ * tailConst * Real.log T / T := by
  classical
  have hA0 : 0 ≤ A₀ := by linarith
  have hT0 : 0 < T := by linarith
  have hlogT := half_le_log hT
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun ρ : Z.carrier => ⌊Real.log (|(ρ : ℂ).im| / T)⌋₊)
    (t := F.image fun ρ : Z.carrier => ⌊Real.log (|(ρ : ℂ).im| / T)⌋₊)
    (fun ρ hρ => Finset.mem_image_of_mem _ hρ)]
  have hfib : ∀ j ∈ F.image (fun ρ : Z.carrier => ⌊Real.log (|(ρ : ℂ).im| / T)⌋₊),
      ∑ ρ ∈ F.filter (fun ρ : Z.carrier => ⌊Real.log (|(ρ : ℂ).im| / T)⌋₊ = j), (Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2
        ≤ 48 * A₀ * Real.log T / T * ((2 * (j : ℝ) + 1) * Real.exp (-(j : ℝ))) := by
    intro j _
    have hej : 1 ≤ Real.exp (j : ℝ) := Real.one_le_exp (Nat.cast_nonneg j)
    have hU2 : 2 ≤ Real.exp (j : ℝ) * T := by nlinarith
    have hmem : ∀ ρ ∈ F.filter (fun ρ : Z.carrier => ⌊Real.log (|(ρ : ℂ).im| / T)⌋₊ = j),
        Real.exp (j : ℝ) * T ≤ |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * (Real.exp (j : ℝ) * T) := by
      intro ρ hρ
      obtain ⟨hρF, hk⟩ := Finset.mem_filter.mp hρ
      have hγ := hF ρ hρF
      have hpos : 0 < |(ρ : ℂ).im| / T := div_pos (by linarith) hT0
      have hlog0 : 0 ≤ Real.log (|(ρ : ℂ).im| / T) :=
        Real.log_nonneg (by rw [le_div_iff₀ hT0]; linarith)
      have h1 : (j : ℝ) ≤ Real.log (|(ρ : ℂ).im| / T) := by
        have := Nat.floor_le hlog0; rwa [hk] at this
      have h2 : Real.log (|(ρ : ℂ).im| / T) < (j : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (Real.log (|(ρ : ℂ).im| / T)); rwa [hk] at this
      have e1 : Real.exp (j : ℝ) ≤ |(ρ : ℂ).im| / T := by
        calc Real.exp (j : ℝ) ≤ Real.exp (Real.log (|(ρ : ℂ).im| / T)) := Real.exp_le_exp.mpr h1
          _ = |(ρ : ℂ).im| / T := Real.exp_log hpos
      have e2 : |(ρ : ℂ).im| / T ≤ Real.exp ((j : ℝ) + 1) := by
        calc |(ρ : ℂ).im| / T = Real.exp (Real.log (|(ρ : ℂ).im| / T)) := (Real.exp_log hpos).symm
          _ ≤ Real.exp ((j : ℝ) + 1) := Real.exp_le_exp.mpr h2.le
      rw [le_div_iff₀ hT0] at e1
      rw [div_le_iff₀ hT0, Real.exp_add] at e2
      exact ⟨e1, e2.trans_eq (by ring)⟩
    have h3 := B3'_explicit Z hA₀ hloc _ (Real.exp (j : ℝ) * T) hU2 hmem
    have hlogU : Real.log (Real.exp (j : ℝ) * T) = j + Real.log T := by
      rw [Real.log_mul (Real.exp_pos _).ne' hT0.ne', Real.log_exp]
    have hjl : (j : ℝ) + Real.log T ≤ (2 * (j : ℝ) + 1) * Real.log T := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (by linarith : (0 : ℝ) ≤ 2 * Real.log T - 1)]
    calc ∑ ρ ∈ F.filter (fun ρ : Z.carrier => ⌊Real.log (|(ρ : ℂ).im| / T)⌋₊ = j), (Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2
        ≤ 48 * A₀ * Real.log (Real.exp (j : ℝ) * T) / (Real.exp (j : ℝ) * T) := h3
      _ = 48 * A₀ * ((j : ℝ) + Real.log T) / T * Real.exp (-(j : ℝ)) := by
          rw [hlogU, Real.exp_neg]; ring
      _ ≤ 48 * A₀ * ((2 * (j : ℝ) + 1) * Real.log T) / T * Real.exp (-(j : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hjl (by linarith : (0 : ℝ) ≤ 48 * A₀)) hT0.le)
            (Real.exp_pos _).le
      _ = 48 * A₀ * Real.log T / T * ((2 * (j : ℝ) + 1) * Real.exp (-(j : ℝ))) := by ring
  calc ∑ j ∈ F.image (fun ρ : Z.carrier => ⌊Real.log (|(ρ : ℂ).im| / T)⌋₊),
        ∑ ρ ∈ F.filter (fun ρ : Z.carrier => ⌊Real.log (|(ρ : ℂ).im| / T)⌋₊ = j), (Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2
      ≤ ∑ j ∈ F.image (fun ρ : Z.carrier => ⌊Real.log (|(ρ : ℂ).im| / T)⌋₊),
          48 * A₀ * Real.log T / T * ((2 * (j : ℝ) + 1) * Real.exp (-(j : ℝ))) :=
        Finset.sum_le_sum hfib
    _ = 48 * A₀ * Real.log T / T *
          ∑ j ∈ F.image (fun ρ : Z.carrier => ⌊Real.log (|(ρ : ℂ).im| / T)⌋₊),
            (2 * (j : ℝ) + 1) * Real.exp (-(j : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ 48 * A₀ * Real.log T / T * tailConst := by
        refine mul_le_mul_of_nonneg_left ?_
          (div_nonneg (mul_nonneg (by linarith) (by linarith)) hT0.le)
        exact summable_tailConst.sum_le_tsum _ (fun j _ => by positivity)
    _ = 48 * A₀ * tailConst * Real.log T / T := by ring

/-- the tail terms are summable. -/
theorem summable_tail (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) (T : ℝ) :
    Summable (fun ρ : Z.carrier =>
      if T < |(ρ : ℂ).im| then (Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0) := by
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) (summable_mult_div_sq Z hA₀ hloc)
  · split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- (B2, quantitative tail, tsum form) Σ'_{|γ| > T} m/γ² ≤ 48 A₀ D log T / T. -/
theorem tail_inv_sq_tsum (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) (T : ℝ) (hT : 2 ≤ T) :
    ∑' ρ : Z.carrier, (if T < |(ρ : ℂ).im| then (Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0)
      ≤ 48 * A₀ * tailConst * Real.log T / T := by
  classical
  refine Real.tsum_le_of_sum_le (fun ρ => ?_) (fun u => ?_)
  · simp only [Pi.zero_apply]
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    · exact le_rfl
  · rw [← Finset.sum_filter]
    exact tail_inv_sq Z hA₀ hloc _ T hT (fun ρ hρ => (Finset.mem_filter.mp hρ).2)

end ChebyshevBias.Race4.ZeroSums

namespace ChebyshevBias.Race4

/-- **(B1)** Race4.StmtB1, with C = 360 A₀. -/
theorem B1 : StmtB1 := by
  intro Z A₀ hA₀ hloc
  exact ⟨360 * A₀, fun F T hT hF => ZeroSums.B1_explicit Z hA₀ hloc F T hT hF⟩

/-- **(B3)** Race4.StmtB3, with C = 48 A₀. -/
theorem B3 : StmtB3 := by
  intro Z A₀ hA₀ hloc
  exact ⟨48 * A₀, fun F U hU hF =>
    ZeroSums.B3_closed Z hA₀ hloc F U hU (fun ρ hρ => ⟨(hF ρ hρ).1.le, (hF ρ hρ).2⟩)⟩

/-- **(B4)** Race4.StmtB4, with C = 360 A₀. -/
theorem B4 : StmtB4 := by
  intro Z A₀ hA₀ hloc
  exact ⟨360 * A₀, fun F T t hT hF => ZeroSums.B4_explicit Z hA₀ hloc F T t hT hF⟩

end ChebyshevBias.Race4
