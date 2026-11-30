/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Race4/Gallagher.lean — outline §4.6 (F0–F3): the Gallagher step for the zero sum
Szero.  Everything is proved for an abstract Zeta23.ZeroConfig and an abstract coefficient
family, then specialised to Z4 hprim and aCoef.
-/
import ChebyshevBias.Race4.Defs

set_option linter.all false

open MeasureTheory Filter Topology Real
open Zeta23 Zeta23.ThmE

noncomputable section
namespace ChebyshevBias.Race4.Gallagher

variable (Z : ZeroConfig)

/-! ### F0: dyadic blocks -/

/-- block index of a zero: 0 if |γ| ≤ e, and k ≥ 1 if e^k < |γ| ≤ e^(k+1). -/
def bidx (ρ : Z.carrier) : ℕ := ⌈Real.log |(ρ : ℂ).im|⌉₊ - 1

lemma abs_im_le_of_bidx {ρ : Z.carrier} {k : ℕ} (h : bidx Z ρ = k) :
    |(ρ : ℂ).im| ≤ Real.exp ((k : ℝ) + 1) := by
  have h1 : ⌈Real.log |(ρ : ℂ).im|⌉₊ ≤ k + 1 := by unfold bidx at h; omega
  have h2 : Real.log |(ρ : ℂ).im| ≤ ((k + 1 : ℕ) : ℝ) := Nat.ceil_le.mp h1
  rcases eq_or_ne ((ρ : ℂ).im) 0 with h0 | h0
  · rw [h0, abs_zero]; exact (Real.exp_pos _).le
  · have := (Real.log_le_iff_le_exp (abs_pos.mpr h0)).mp h2
    simpa using this

lemma lt_abs_im_of_bidx {ρ : Z.carrier} {k : ℕ} (hk : 1 ≤ k) (h : bidx Z ρ = k) :
    Real.exp (k : ℝ) < |(ρ : ℂ).im| := by
  have h1 : ¬ ⌈Real.log |(ρ : ℂ).im|⌉₊ ≤ k := by unfold bidx at h; omega
  have h2 : (k : ℝ) < Real.log |(ρ : ℂ).im| := by
    by_contra hc
    exact h1 (Nat.ceil_le.mpr (not_lt.mp hc))
  have h0 : (ρ : ℂ).im ≠ 0 := by
    intro h0
    rw [h0, abs_zero, Real.log_zero] at h2
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  exact (Real.lt_log_iff_exp_lt (abs_pos.mpr h0)).mp h2

lemma fiber_finite (k : ℕ) : {ρ : Z.carrier | bidx Z ρ = k}.Finite := by
  have hf := Z.finite_window (-Real.exp ((k : ℝ) + 1) - 1) (Real.exp ((k : ℝ) + 1))
  have hsub : {ρ : Z.carrier | bidx Z ρ = k} ⊆ Subtype.val ⁻¹'
      (Z.carrier ∩ {ρ | -Real.exp ((k : ℝ) + 1) - 1 < ρ.im ∧ ρ.im ≤ Real.exp ((k : ℝ) + 1)}) := by
    intro ρ hρ
    have h := abs_le.mp (abs_im_le_of_bidx Z hρ)
    exact ⟨ρ.2, by linarith [h.1], h.2⟩
  exact (hf.preimage Subtype.val_injective.injOn).subset hsub

/-- the k-th block as a finset. -/
def blk (k : ℕ) : Finset Z.carrier := (fiber_finite Z k).toFinset

lemma mem_blk {k : ℕ} {ρ : Z.carrier} : ρ ∈ blk Z k ↔ bidx Z ρ = k := by simp [blk]

/-- regrouping a summable family over the zeros into blocks. -/
lemma hasSum_blocks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Z.carrier → E) (hf : Summable f) :
    HasSum (fun k => ∑ ρ ∈ blk Z k, f ρ) (∑' ρ, f ρ) := by
  have h := hf.hasSum.tsum_fiberwise (bidx Z)
  have e : ∀ k, ∑' b : (bidx Z ⁻¹' {k} : Set Z.carrier), f b = ∑ ρ ∈ blk Z k, f ρ := by
    intro k
    have hs : (bidx Z ⁻¹' {k} : Set Z.carrier) = ↑(blk Z k) := by
      ext ρ; simp [mem_blk]
    rw [hs]
    exact Finset.tsum_subtype' _ _
  simpa only [e] using h

/-- one term of the zero sum with coefficients a. -/
def term (a : Z.carrier → ℂ) (y : ℝ) (ρ : Z.carrier) : ℂ :=
  (Z.mult ρ : ℂ) * a ρ * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * y)

lemma norm_term (a : Z.carrier → ℂ) (y : ℝ) (ρ : Z.carrier) :
    ‖term Z a y ρ‖ = (Z.mult ρ : ℝ) * ‖a ρ‖ := by
  unfold term
  rw [norm_mul, norm_mul, Complex.norm_exp]
  simp

/-- block sum. -/
def Tk (a : Z.carrier → ℂ) (k : ℕ) (y : ℝ) : ℂ := ∑ ρ ∈ blk Z k, term Z a y ρ
/-- block sum of absolute values. -/
def Uk (a : Z.carrier → ℂ) (k : ℕ) : ℝ := ∑ ρ ∈ blk Z k, (Z.mult ρ : ℝ) * ‖a ρ‖

lemma norm_Tk_le (a : Z.carrier → ℂ) (k : ℕ) (y : ℝ) : ‖Tk Z a k y‖ ≤ Uk Z a k := by
  unfold Tk Uk
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl (fun ρ _ => norm_term Z a y ρ)

lemma Uk_nonneg (a : Z.carrier → ℂ) (k : ℕ) : 0 ≤ Uk Z a k :=
  Finset.sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

lemma continuous_Tk (a : Z.carrier → ℂ) (k : ℕ) : Continuous (Tk Z a k) := by
  unfold Tk term
  fun_prop

lemma summable_Uk (a : Z.carrier → ℂ)
    (hs : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * ‖a ρ‖)) : Summable (Uk Z a) :=
  (hasSum_blocks Z _ hs).summable

lemma summable_term (a : Z.carrier → ℂ) (y : ℝ)
    (hs : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * ‖a ρ‖)) : Summable (term Z a y) := by
  have hsn : Summable (fun ρ => ‖term Z a y ρ‖) := by simpa only [norm_term] using hs
  exact hsn.of_norm

lemma hasSum_Tk (a : Z.carrier → ℂ) (y : ℝ)
    (hs : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * ‖a ρ‖)) :
    HasSum (fun k => Tk Z a k y) (∑' ρ, term Z a y ρ) :=
  hasSum_blocks Z (term Z a y) (summable_term Z a y hs)

lemma norm_tsum_le (a : Z.carrier → ℂ) (y : ℝ)
    (hs : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * ‖a ρ‖))
    (v : ℕ → ℝ) (hv : Summable v) (hle : ∀ k, ‖Tk Z a k y‖ ≤ v k) :
    ‖∑' ρ, term Z a y ρ‖ ≤ ∑' k, v k := by
  have h := hasSum_Tk Z a y hs
  have hn : Summable (fun k => ‖Tk Z a k y‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hv
  rw [← h.tsum_eq]
  exact (norm_tsum_le_tsum_norm hn).trans (hasSum_le hle hn.hasSum hv.hasSum)

lemma tsum_eq_zero_of_not (a : Z.carrier → ℂ) (y : ℝ)
    (hs : ¬ Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * ‖a ρ‖)) :
    ∑' ρ, term Z a y ρ = 0 := by
  apply tsum_eq_zero_of_not_summable
  intro h
  apply hs
  have := summable_norm_iff.mpr h
  simpa only [norm_term] using this

/-! ### block bounds from the local count -/

section blocks
variable {C₁ C₂ C₃ C₄ : ℝ}

lemma two_le_exp_nat {k : ℕ} (hk : 1 ≤ k) : (2 : ℝ) ≤ Real.exp (k : ℝ) := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := Real.add_one_le_exp (k : ℝ)
  linarith

lemma blk_mass
    (hB3 : ∀ (F : Finset Z.carrier) (U : ℝ), 2 ≤ U →
      (∀ ρ ∈ F, U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * U) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) ≤ C₃ * U * Real.log U)
    {k : ℕ} (hk : 1 ≤ k) : ∑ ρ ∈ blk Z k, (Z.mult ρ : ℝ) ≤ C₃ * Real.exp (k : ℝ) * k := by
  have hmem : ∀ ρ ∈ blk Z k, Real.exp (k : ℝ) < |(ρ : ℂ).im| ∧
      |(ρ : ℂ).im| ≤ Real.exp 1 * Real.exp (k : ℝ) := by
    intro ρ hρ
    have hb := (mem_blk Z).mp hρ
    refine ⟨lt_abs_im_of_bidx Z hk hb, ?_⟩
    have := abs_im_le_of_bidx Z hb
    rwa [Real.exp_add, mul_comm] at this
  have h := hB3 (blk Z k) (Real.exp (k : ℝ)) (two_le_exp_nat hk) hmem
  rwa [Real.log_exp] at h

/-- the constant bounding the lowest block. -/
def Dlow (C₁ : ℝ) : ℝ := ∑ ρ ∈ blk Z 0, (Z.mult ρ : ℝ) * (C₁ / |(ρ : ℂ).im|)

lemma Dlow_nonneg (hC₁ : 0 ≤ C₁) : 0 ≤ Dlow Z C₁ :=
  Finset.sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg hC₁ (abs_nonneg _))

lemma Uk_zero_le (a : Z.carrier → ℂ) (ha : ∀ ρ, ‖a ρ‖ ≤ C₁ / |(ρ : ℂ).im|) :
    Uk Z a 0 ≤ Dlow Z C₁ :=
  Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (ha ρ) (Nat.cast_nonneg _)

lemma Uk_le (hC₁ : 0 ≤ C₁)
    (hB3 : ∀ (F : Finset Z.carrier) (U : ℝ), 2 ≤ U →
      (∀ ρ ∈ F, U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * U) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) ≤ C₃ * U * Real.log U)
    (a : Z.carrier → ℂ) (ha : ∀ ρ, ‖a ρ‖ ≤ C₁ / |(ρ : ℂ).im|) {k : ℕ} (hk : 1 ≤ k) :
    Uk Z a k ≤ C₁ * C₃ * k := by
  have hE : 0 < Real.exp (k : ℝ) := Real.exp_pos _
  have h1 : ∀ ρ ∈ blk Z k, (Z.mult ρ : ℝ) * ‖a ρ‖ ≤ (C₁ / Real.exp (k : ℝ)) * (Z.mult ρ : ℝ) := by
    intro ρ hρ
    have hlt := lt_abs_im_of_bidx Z hk ((mem_blk Z).mp hρ)
    have h2 : ‖a ρ‖ ≤ C₁ / Real.exp (k : ℝ) :=
      (ha ρ).trans (div_le_div_of_nonneg_left hC₁ hE hlt.le)
    have hm : (0 : ℝ) ≤ Z.mult ρ := Nat.cast_nonneg _
    calc (Z.mult ρ : ℝ) * ‖a ρ‖ ≤ (Z.mult ρ : ℝ) * (C₁ / Real.exp (k : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hm
      _ = _ := mul_comm _ _
  calc Uk Z a k ≤ ∑ ρ ∈ blk Z k, (C₁ / Real.exp (k : ℝ)) * (Z.mult ρ : ℝ) := Finset.sum_le_sum h1
    _ = (C₁ / Real.exp (k : ℝ)) * ∑ ρ ∈ blk Z k, (Z.mult ρ : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (C₁ / Real.exp (k : ℝ)) * (C₃ * Real.exp (k : ℝ) * k) :=
        mul_le_mul_of_nonneg_left (blk_mass Z hB3 hk) (div_nonneg hC₁ hE.le)
    _ = C₁ * C₃ * k := by field_simp

lemma Uk_le' (hC₁ : 0 ≤ C₁)
    (hB3 : ∀ (F : Finset Z.carrier) (U : ℝ), 2 ≤ U →
      (∀ ρ ∈ F, U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * U) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) ≤ C₃ * U * Real.log U)
    (a : Z.carrier → ℂ) (ha : ∀ ρ, ‖a ρ‖ ≤ C₁ / |(ρ : ℂ).im|) (k : ℕ) :
    Uk Z a k ≤ Dlow Z C₁ + C₁ * C₃ * k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using Uk_zero_le Z a ha
  · have := Uk_le Z hC₁ hB3 a ha hk
    have := Dlow_nonneg Z hC₁
    linarith

lemma Uk_le2 (hC₂ : 0 ≤ C₂)
    (hB3 : ∀ (F : Finset Z.carrier) (U : ℝ), 2 ≤ U →
      (∀ ρ ∈ F, U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * U) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) ≤ C₃ * U * Real.log U)
    (a : Z.carrier → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ ρ, ‖a ρ‖ ≤ C₂ / ((ρ : ℂ).im ^ 2 * δ)) {k : ℕ} (hk : 1 ≤ k) :
    Uk Z a k ≤ C₂ * C₃ * k * Real.exp (-(k : ℝ)) / δ := by
  have hE : 0 < Real.exp (k : ℝ) := Real.exp_pos _
  have h1 : ∀ ρ ∈ blk Z k, (Z.mult ρ : ℝ) * ‖a ρ‖
      ≤ (C₂ / (Real.exp (k : ℝ) ^ 2 * δ)) * (Z.mult ρ : ℝ) := by
    intro ρ hρ
    have hlt := lt_abs_im_of_bidx Z hk ((mem_blk Z).mp hρ)
    have hsq : Real.exp (k : ℝ) ^ 2 ≤ (ρ : ℂ).im ^ 2 := by
      rw [← sq_abs ((ρ : ℂ).im)]
      exact pow_le_pow_left₀ hE.le hlt.le 2
    have h2 : ‖a ρ‖ ≤ C₂ / (Real.exp (k : ℝ) ^ 2 * δ) :=
      (ha ρ).trans (div_le_div_of_nonneg_left hC₂ (by positivity)
        (mul_le_mul_of_nonneg_right hsq hδ.le))
    have hm : (0 : ℝ) ≤ Z.mult ρ := Nat.cast_nonneg _
    calc (Z.mult ρ : ℝ) * ‖a ρ‖ ≤ (Z.mult ρ : ℝ) * (C₂ / (Real.exp (k : ℝ) ^ 2 * δ)) :=
          mul_le_mul_of_nonneg_left h2 hm
      _ = _ := mul_comm _ _
  calc Uk Z a k ≤ ∑ ρ ∈ blk Z k, (C₂ / (Real.exp (k : ℝ) ^ 2 * δ)) * (Z.mult ρ : ℝ) :=
        Finset.sum_le_sum h1
    _ = (C₂ / (Real.exp (k : ℝ) ^ 2 * δ)) * ∑ ρ ∈ blk Z k, (Z.mult ρ : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (C₂ / (Real.exp (k : ℝ) ^ 2 * δ)) * (C₃ * Real.exp (k : ℝ) * k) :=
        mul_le_mul_of_nonneg_left (blk_mass Z hB3 hk) (by positivity)
    _ = C₂ * C₃ * k * Real.exp (-(k : ℝ)) / δ := by
        rw [Real.exp_neg]; field_simp

/-- second moment of a block on a unit window (outline F-block, via StmtL2 + StmtB4). -/
lemma blk_L2 (hL2 : StmtL2) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hB3 : ∀ (F : Finset Z.carrier) (U : ℝ), 2 ≤ U →
      (∀ ρ ∈ F, U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * U) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) ≤ C₃ * U * Real.log U)
    (hB4 : ∀ (F : Finset Z.carrier) (T t : ℝ), 2 ≤ T → (∀ ρ ∈ F, |(ρ : ℂ).im| ≤ T) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - t|)) ≤ C₄ * (Real.log T) ^ 2)
    (a : Z.carrier → ℂ) (ha : ∀ ρ, ‖a ρ‖ ≤ C₁ / |(ρ : ℂ).im|) {k : ℕ} (hk : 1 ≤ k) (Y : ℝ) :
    ∫ y in Set.Icc Y (Y + 1), ‖Tk Z a k y‖ ^ 2
      ≤ C₁ ^ 2 * C₃ * C₄ * ((k : ℝ) + 1) ^ 3 * Real.exp (-(k : ℝ)) := by
  have h := hL2 Z.carrier (blk Z k) (fun ρ => (ρ : ℂ).im) (fun ρ => (Z.mult ρ : ℂ) * a ρ) Y
  have hE : 0 < Real.exp (k : ℝ) := Real.exp_pos _
  let m : Z.carrier → ℝ := fun ρ => (Z.mult ρ : ℝ)
  let n : Z.carrier → ℝ := fun ρ => ‖a ρ‖
  let w : Z.carrier → Z.carrier → ℝ := fun i j => 4 / (1 + |(i : ℂ).im - (j : ℂ).im|)
  have hm : ∀ ρ, 0 ≤ m ρ := fun ρ => Nat.cast_nonneg _
  have hn : ∀ ρ, 0 ≤ n ρ := fun ρ => norm_nonneg _
  have hw : ∀ i j, 0 ≤ w i j := fun i j => by
    show 0 ≤ 4 / (1 + |(i : ℂ).im - (j : ℂ).im|)
    positivity
  have hws : ∀ i j, w i j = w j i := fun i j => by
    show 4 / (1 + |(i : ℂ).im - (j : ℂ).im|) = 4 / (1 + |(j : ℂ).im - (i : ℂ).im|)
    rw [abs_sub_comm]
  let X : Z.carrier → Z.carrier → ℝ := fun i j => (1 / 2) * (m i * n i ^ 2 * (m j * w j i))
  have hterm : ∀ i j : Z.carrier, ‖(Z.mult i : ℂ) * a i‖ * ‖(Z.mult j : ℂ) * a j‖
      * (4 / (1 + |(i : ℂ).im - (j : ℂ).im|)) ≤ X i j + X j i := by
    intro i j
    have e1 : ‖(Z.mult i : ℂ) * a i‖ = m i * n i := by
      rw [norm_mul, Complex.norm_natCast]
    have e2 : ‖(Z.mult j : ℂ) * a j‖ = m j * n j := by
      rw [norm_mul, Complex.norm_natCast]
    rw [e1, e2]
    have h2 : n i * n j ≤ (n i ^ 2 + n j ^ 2) / 2 := by nlinarith [sq_nonneg (n i - n j)]
    have hpos : 0 ≤ m i * m j * w i j := mul_nonneg (mul_nonneg (hm i) (hm j)) (hw i j)
    have e3 : X i j + X j i = (m i * m j * w i j) * ((n i ^ 2 + n j ^ 2) / 2) := by
      show (1 / 2) * (m i * n i ^ 2 * (m j * w j i)) + (1 / 2) * (m j * n j ^ 2 * (m i * w i j))
        = (m i * m j * w i j) * ((n i ^ 2 + n j ^ 2) / 2)
      rw [hws j i]; ring
    rw [e3]
    calc m i * n i * (m j * n j) * (4 / (1 + |(i : ℂ).im - (j : ℂ).im|))
        = (m i * m j * w i j) * (n i * n j) := by
          show m i * n i * (m j * n j) * w i j = (m i * m j * w i j) * (n i * n j)
          ring
      _ ≤ (m i * m j * w i j) * ((n i ^ 2 + n j ^ 2) / 2) := mul_le_mul_of_nonneg_left h2 hpos
  have hsum : ∑ i ∈ blk Z k, ∑ j ∈ blk Z k, (X i j + X j i)
      = ∑ i ∈ blk Z k, m i * n i ^ 2 * ∑ j ∈ blk Z k, m j * w j i := by
    have hc : ∑ i ∈ blk Z k, ∑ j ∈ blk Z k, X j i = ∑ i ∈ blk Z k, ∑ j ∈ blk Z k, X i j :=
      Finset.sum_comm
    simp only [Finset.sum_add_distrib]
    rw [hc, ← two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show 2 * ((1 / 2) * (m i * n i ^ 2 * (m j * w j i))) = m i * n i ^ 2 * (m j * w j i)
    ring
  have hT : (2 : ℝ) ≤ Real.exp ((k : ℝ) + 1) := by
    have := Real.add_one_le_exp ((k : ℝ) + 1)
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hin : ∀ i, ∑ j ∈ blk Z k, m j * w j i ≤ C₄ * ((k : ℝ) + 1) ^ 2 := by
    intro i
    have := hB4 (blk Z k) (Real.exp ((k : ℝ) + 1)) ((i : ℂ).im) hT
      (fun ρ hρ => abs_im_le_of_bidx Z ((mem_blk Z).mp hρ))
    rw [Real.log_exp] at this
    exact this
  have hnb : ∀ i ∈ blk Z k, n i ^ 2 ≤ C₁ ^ 2 / Real.exp (k : ℝ) ^ 2 := by
    intro i hi
    have hlt := lt_abs_im_of_bidx Z hk ((mem_blk Z).mp hi)
    have h2 : n i ≤ C₁ / Real.exp (k : ℝ) :=
      (ha i).trans (div_le_div_of_nonneg_left hC₁ hE hlt.le)
    calc n i ^ 2 ≤ (C₁ / Real.exp (k : ℝ)) ^ 2 := pow_le_pow_left₀ (hn i) h2 2
      _ = _ := by rw [div_pow]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc ∫ y in Set.Icc Y (Y + 1), ‖Tk Z a k y‖ ^ 2
      ≤ ∑ i ∈ blk Z k, ∑ j ∈ blk Z k, ‖(Z.mult i : ℂ) * a i‖ * ‖(Z.mult j : ℂ) * a j‖
          * (4 / (1 + |(i : ℂ).im - (j : ℂ).im|)) := h
    _ ≤ ∑ i ∈ blk Z k, ∑ j ∈ blk Z k, (X i j + X j i) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ∑ i ∈ blk Z k, m i * n i ^ 2 * ∑ j ∈ blk Z k, m j * w j i := hsum
    _ ≤ ∑ i ∈ blk Z k, m i * (C₁ ^ 2 / Real.exp (k : ℝ) ^ 2) * (C₄ * ((k : ℝ) + 1) ^ 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h0 : 0 ≤ ∑ j ∈ blk Z k, m j * w j i :=
          Finset.sum_nonneg fun j _ => mul_nonneg (hm j) (hw j i)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hnb i hi) (hm i)) (hin i) h0
          (mul_nonneg (hm i) (by positivity))
    _ = (C₁ ^ 2 / Real.exp (k : ℝ) ^ 2) * (C₄ * ((k : ℝ) + 1) ^ 2) * ∑ i ∈ blk Z k, m i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ (C₁ ^ 2 / Real.exp (k : ℝ) ^ 2) * (C₄ * ((k : ℝ) + 1) ^ 2)
          * (C₃ * Real.exp (k : ℝ) * k) :=
        mul_le_mul_of_nonneg_left (blk_mass Z hB3 hk) (by positivity)
    _ = C₁ ^ 2 * C₃ * C₄ * (((k : ℝ) + 1) ^ 2 * k) * Real.exp (-(k : ℝ)) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ C₁ ^ 2 * C₃ * C₄ * ((k : ℝ) + 1) ^ 3 * Real.exp (-(k : ℝ)) := by
        have h3 : ((k : ℝ) + 1) ^ 2 * k ≤ ((k : ℝ) + 1) ^ 3 := by
          nlinarith [sq_nonneg ((k : ℝ) + 1)]
        have hc : 0 ≤ C₁ ^ 2 * C₃ * C₄ := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hc) (Real.exp_pos _).le

/-- Chebyshev on a block. -/
lemma meas_bad (hL2 : StmtL2) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hB3 : ∀ (F : Finset Z.carrier) (U : ℝ), 2 ≤ U →
      (∀ ρ ∈ F, U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * U) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) ≤ C₃ * U * Real.log U)
    (hB4 : ∀ (F : Finset Z.carrier) (T t : ℝ), 2 ≤ T → (∀ ρ ∈ F, |(ρ : ℂ).im| ≤ T) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - t|)) ≤ C₄ * (Real.log T) ^ 2)
    (a : Z.carrier → ℂ) (ha : ∀ ρ, ‖a ρ‖ ≤ C₁ / |(ρ : ℂ).im|) {k : ℕ} (hk : 1 ≤ k) (Y : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    volume ({y : ℝ | ε ≤ ‖Tk Z a k y‖ ^ 2} ∩ Set.Icc Y (Y + 1))
      ≤ ENNReal.ofReal (C₁ ^ 2 * C₃ * C₄ * ((k : ℝ) + 1) ^ 3 * Real.exp (-(k : ℝ)) / ε) := by
  have hcont : Continuous (fun y => ‖Tk Z a k y‖ ^ 2) := ((continuous_Tk Z a k).norm).pow 2
  have hmeas : MeasurableSet {y : ℝ | ε ≤ ‖Tk Z a k y‖ ^ 2} :=
    measurableSet_le measurable_const hcont.measurable
  have hint : Integrable (fun y => ‖Tk Z a k y‖ ^ 2) (volume.restrict (Set.Icc Y (Y + 1))) :=
    hcont.integrableOn_Icc
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Set.Icc Y (Y + 1)))
    (Filter.Eventually.of_forall fun y => by positivity) hint ε
  have h2 := blk_L2 Z hL2 hC₁ hC₃ hC₄ hB3 hB4 a ha hk Y
  have h3 : ((volume.restrict (Set.Icc Y (Y + 1))) {y : ℝ | ε ≤ ‖Tk Z a k y‖ ^ 2}).toReal
      ≤ C₁ ^ 2 * C₃ * C₄ * ((k : ℝ) + 1) ^ 3 * Real.exp (-(k : ℝ)) / ε := by
    rw [le_div_iff₀ hε, mul_comm]
    exact h1.trans h2
  rw [← Measure.restrict_apply hmeas]
  have hfin : (volume.restrict (Set.Icc Y (Y + 1))) {y : ℝ | ε ≤ ‖Tk Z a k y‖ ^ 2} ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal h3

end blocks

/-! ### numerical helpers -/

/-- q = e^(-1/4). -/
def q : ℝ := Real.exp (-(1 / 4))

lemma q_pos : 0 < q := Real.exp_pos _

lemma q_le : q ≤ 4 / 5 := by
  have h' : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
  calc q = (Real.exp (1 / 4))⁻¹ := by unfold q; rw [Real.exp_neg]
    _ ≤ (5 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h'
    _ = 4 / 5 := by norm_num

lemma q_pow (k : ℕ) : q ^ k = Real.exp (-(k : ℝ) / 4) := by
  unfold q
  rw [← Real.exp_nat_mul]
  congr 1; ring

lemma exp_neg_nat (k : ℕ) : Real.exp (-(k : ℝ)) = (q ^ k) ^ 4 := by
  rw [q_pow, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

lemma summable_shift (p : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ p * r ^ j) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one p (r := r)
    (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
  have h' := (summable_nat_add_iff 1).mpr h
  refine (h'.mul_left r⁻¹).congr (fun j => ?_)
  push_cast
  field_simp
  ring

lemma log_nat_gt {Y : ℕ} (hY : 2 ≤ Y) : (1 / 2 : ℝ) < Real.log Y := by
  have h2 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have := Real.log_le_log (by norm_num) h2
  have := Real.log_two_gt_d9
  linarith

/-! ### F1: the Gallagher step, abstract form -/

section core
variable {C₁ C₂ C₃ C₄ : ℝ}

theorem core_F1 (hL2 : StmtL2) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hB3 : ∀ (F : Finset Z.carrier) (U : ℝ), 2 ≤ U →
      (∀ ρ ∈ F, U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * U) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) ≤ C₃ * U * Real.log U)
    (hB4 : ∀ (F : Finset Z.carrier) (T t : ℝ), 2 ≤ T → (∀ ρ ∈ F, |(ρ : ℂ).im| ≤ T) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - t|)) ≤ C₄ * (Real.log T) ^ 2) :
    ∃ C : ℝ, ∀ a : Z.carrier → ℂ, (∀ ρ, ‖a ρ‖ ≤ C₁ / |(ρ : ℂ).im|) → ∀ Y : ℕ, 2 ≤ Y →
      ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ Set.Icc (Y : ℝ) (Y + 1) ∧
        volume B ≤ ENNReal.ofReal (C * (Real.log Y) ^ 3 / (Y : ℝ) ^ 2) ∧
        ∀ y ∈ Set.Icc (Y : ℝ) (Y + 1), y ∉ B →
          ‖∑' ρ : Z.carrier, term Z a y ρ‖ ≤ C * (Real.log Y) ^ 2 := by
  have hq2pos : 0 < q ^ 2 := pow_pos q_pos 2
  have hq2lt : q ^ 2 < 1 := by nlinarith [q_le, q_pos]
  have hD := summable_shift 3 hq2pos hq2lt
  set Dsum : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) ^ 3 * (q ^ 2) ^ j with hDsum
  have hDsum0 : 0 ≤ Dsum := tsum_nonneg fun j => by positivity
  set M : ℝ := C₁ ^ 2 * C₃ * C₄ with hM
  have hM0 : 0 ≤ M := by positivity
  have hDl := Dlow_nonneg Z hC₁
  have hCC : 0 ≤ C₁ * C₃ := mul_nonneg hC₁ hC₃
  set CA : ℝ := 36 * (Dlow Z C₁ + C₁ * C₃) + 20 with hCA
  set CB : ℝ := 512 * M * Dsum with hCB
  have hCA0 : 0 ≤ CA := by positivity
  have hCB0 : 0 ≤ CB := by positivity
  refine ⟨CA + CB, fun a ha Y hY => ?_⟩
  have hYr : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hYpos : (0 : ℝ) < Y := by linarith
  set L : ℝ := Real.log Y with hL
  have hLhalf : 1 / 2 < L := log_nat_gt hY
  by_cases hs : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * ‖a ρ‖)
  swap
  · refine ⟨∅, MeasurableSet.empty, Set.empty_subset _, by simp, fun y _ _ => ?_⟩
    rw [tsum_eq_zero_of_not Z a y hs, norm_zero]
    positivity
  set k₀ : ℕ := ⌈4 * L⌉₊ with hk₀
  have hk₀a : 4 * L ≤ k₀ := Nat.le_ceil _
  have hk₀b : (k₀ : ℝ) < 4 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk₀1 : 1 ≤ k₀ := by
    have : (1 : ℝ) ≤ k₀ := by linarith
    exact_mod_cast this
  have hk₀r : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀1
  -- the exceptional set
  let E : ℕ → Set ℝ := fun j =>
    {y : ℝ | (q ^ (k₀ + j)) ^ 2 ≤ ‖Tk Z a (k₀ + j) y‖ ^ 2} ∩ Set.Icc (Y : ℝ) (Y + 1)
  have hEmeas : ∀ j, MeasurableSet (E j) := fun j =>
    (measurableSet_le measurable_const
      (((continuous_Tk Z a (k₀ + j)).norm).pow 2).measurable).inter measurableSet_Icc
  have hEvol : ∀ j, volume (E j)
      ≤ ENNReal.ofReal (M * ((k₀ : ℝ) + 1) ^ 3 * (q ^ k₀) ^ 2 * (((j : ℝ) + 1) ^ 3 * (q ^ 2) ^ j)) := by
    intro j
    have hkj : 1 ≤ k₀ + j := le_trans hk₀1 (Nat.le_add_right _ _)
    have hε : 0 < (q ^ (k₀ + j)) ^ 2 := pow_pos (pow_pos q_pos _) 2
    refine (meas_bad Z hL2 hC₁ hC₃ hC₄ hB3 hB4 a ha hkj (Y : ℝ) hε).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [exp_neg_nat]
    have hqp : 0 < q ^ (k₀ + j) := pow_pos q_pos _
    have e1 : C₁ ^ 2 * C₃ * C₄ * (((k₀ + j : ℕ) : ℝ) + 1) ^ 3 * (q ^ (k₀ + j)) ^ 4 / (q ^ (k₀ + j)) ^ 2
        = M * (((k₀ + j : ℕ) : ℝ) + 1) ^ 3 * (q ^ (k₀ + j)) ^ 2 := by
      rw [hM]; field_simp
    rw [e1]
    have e2 : (q ^ (k₀ + j)) ^ 2 = (q ^ k₀) ^ 2 * (q ^ 2) ^ j := by ring
    have h3 : (((k₀ + j : ℕ) : ℝ) + 1) ^ 3 ≤ ((k₀ : ℝ) + 1) ^ 3 * ((j : ℝ) + 1) ^ 3 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      push_cast
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    rw [e2]
    calc M * (((k₀ + j : ℕ) : ℝ) + 1) ^ 3 * ((q ^ k₀) ^ 2 * (q ^ 2) ^ j)
        ≤ M * (((k₀ : ℝ) + 1) ^ 3 * ((j : ℝ) + 1) ^ 3) * ((q ^ k₀) ^ 2 * (q ^ 2) ^ j) := by
          gcongr
      _ = _ := by ring
  have hqk₀ : (q ^ k₀) ^ 2 ≤ 1 / (Y : ℝ) ^ 2 := by
    have h1 : q ^ k₀ ≤ 1 / (Y : ℝ) := by
      rw [q_pow, one_div, ← Real.exp_log hYpos, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      rw [← hL]; linarith
    calc (q ^ k₀) ^ 2 ≤ (1 / (Y : ℝ)) ^ 2 := pow_le_pow_left₀ (pow_pos q_pos _).le h1 2
      _ = 1 / (Y : ℝ) ^ 2 := by rw [div_pow, one_pow]
  have hk₀8 : (k₀ : ℝ) + 1 ≤ 8 * L := by linarith
  have hk₀6 : (k₀ : ℝ) ≤ 6 * L := by linarith
  refine ⟨⋃ j, E j, MeasurableSet.iUnion hEmeas,
    Set.iUnion_subset fun j => Set.inter_subset_right, ?_, ?_⟩
  · calc volume (⋃ j, E j) ≤ ∑' j, volume (E j) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal
            (M * ((k₀ : ℝ) + 1) ^ 3 * (q ^ k₀) ^ 2 * (((j : ℝ) + 1) ^ 3 * (q ^ 2) ^ j)) :=
          ENNReal.tsum_le_tsum hEvol
      _ = ENNReal.ofReal (∑' j : ℕ,
            M * ((k₀ : ℝ) + 1) ^ 3 * (q ^ k₀) ^ 2 * (((j : ℝ) + 1) ^ 3 * (q ^ 2) ^ j)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hD.mul_left _)).symm
      _ = ENNReal.ofReal (M * ((k₀ : ℝ) + 1) ^ 3 * (q ^ k₀) ^ 2 * Dsum) := by
          rw [tsum_mul_left]
      _ ≤ ENNReal.ofReal ((CA + CB) * L ^ 3 / (Y : ℝ) ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have h8 : ((k₀ : ℝ) + 1) ^ 3 ≤ 512 * L ^ 3 := by
            calc ((k₀ : ℝ) + 1) ^ 3 ≤ (8 * L) ^ 3 := pow_le_pow_left₀ (by positivity) hk₀8 3
              _ = 512 * L ^ 3 := by ring
          have hL3 : 0 ≤ L ^ 3 := by positivity
          have hY2 : 0 < (Y : ℝ) ^ 2 := by positivity
          calc M * ((k₀ : ℝ) + 1) ^ 3 * (q ^ k₀) ^ 2 * Dsum
              ≤ M * (512 * L ^ 3) * (1 / (Y : ℝ) ^ 2) * Dsum := by gcongr
            _ = CB * L ^ 3 / (Y : ℝ) ^ 2 := by rw [hCB]; ring
            _ ≤ (CA + CB) * L ^ 3 / (Y : ℝ) ^ 2 := by
                apply div_le_div_of_nonneg_right _ hY2.le
                nlinarith
  · intro y hy hyB
    have hsmall : ∀ j, ‖Tk Z a (k₀ + j) y‖ ≤ q ^ (k₀ + j) := by
      intro j
      by_contra hc
      rw [not_le] at hc
      apply hyB
      refine Set.mem_iUnion.mpr ⟨j, ⟨?_, hy⟩⟩
      exact pow_le_pow_left₀ (pow_pos q_pos _).le hc.le 2
    let v : ℕ → ℝ := fun k => (if k < k₀ then Uk Z a k else 0) + q ^ k
    have hv1 : HasSum (fun k => if k < k₀ then Uk Z a k else 0)
        (∑ k ∈ Finset.range k₀, if k < k₀ then Uk Z a k else 0) :=
      hasSum_sum_of_ne_finset_zero (fun k hk => by
        rw [Finset.mem_range] at hk
        simp [hk])
    have hv2 : HasSum (fun k : ℕ => q ^ k) (1 - q)⁻¹ :=
      hasSum_geometric_of_lt_one q_pos.le (by linarith [q_le])
    have hv : HasSum v ((∑ k ∈ Finset.range k₀, if k < k₀ then Uk Z a k else 0) + (1 - q)⁻¹) :=
      hv1.add hv2
    have hle : ∀ k, ‖Tk Z a k y‖ ≤ v k := by
      intro k
      show ‖Tk Z a k y‖ ≤ (if k < k₀ then Uk Z a k else 0) + q ^ k
      by_cases hk : k < k₀
      · rw [if_pos hk]
        have := norm_Tk_le Z a k y
        have := pow_pos q_pos k
        linarith
      · rw [if_neg hk, zero_add]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk)
        exact hsmall j
    have hmain := norm_tsum_le Z a y hs v hv.summable hle
    rw [hv.tsum_eq] at hmain
    have hhead : (∑ k ∈ Finset.range k₀, if k < k₀ then Uk Z a k else 0)
        ≤ (k₀ : ℝ) * (Dlow Z C₁ + C₁ * C₃ * k₀) := by
      calc (∑ k ∈ Finset.range k₀, if k < k₀ then Uk Z a k else 0)
          ≤ ∑ k ∈ Finset.range k₀, (Dlow Z C₁ + C₁ * C₃ * k₀) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_range] at hk
            rw [if_pos hk]
            have h1 := Uk_le' Z hC₁ hB3 a ha k
            have h2 : (k : ℝ) ≤ k₀ := by exact_mod_cast hk.le
            have := mul_le_mul_of_nonneg_left h2 hCC
            linarith
        _ = (k₀ : ℝ) * (Dlow Z C₁ + C₁ * C₃ * k₀) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hgeo : (1 - q)⁻¹ ≤ 5 := by
      have h1 : (1 / 5 : ℝ) ≤ 1 - q := by linarith [q_le]
      calc (1 - q)⁻¹ ≤ (1 / 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
        _ = 5 := by norm_num
    have hk₀sq : (k₀ : ℝ) ^ 2 ≤ 36 * L ^ 2 := by
      calc (k₀ : ℝ) ^ 2 ≤ (6 * L) ^ 2 := pow_le_pow_left₀ (by positivity) hk₀6 2
        _ = 36 * L ^ 2 := by ring
    have hkk : (k₀ : ℝ) ≤ (k₀ : ℝ) ^ 2 := by nlinarith
    have hL2' : (1 : ℝ) ≤ 4 * L ^ 2 := by nlinarith
    have hDC : 0 ≤ Dlow Z C₁ + C₁ * C₃ := by linarith
    calc ‖∑' ρ : Z.carrier, term Z a y ρ‖
        ≤ (k₀ : ℝ) * (Dlow Z C₁ + C₁ * C₃ * k₀) + 5 := by linarith
      _ = Dlow Z C₁ * k₀ + C₁ * C₃ * (k₀ : ℝ) ^ 2 + 5 := by ring
      _ ≤ Dlow Z C₁ * (k₀ : ℝ) ^ 2 + C₁ * C₃ * (k₀ : ℝ) ^ 2 + 5 := by
          have := mul_le_mul_of_nonneg_left hkk hDl
          linarith
      _ = (Dlow Z C₁ + C₁ * C₃) * (k₀ : ℝ) ^ 2 + 5 := by ring
      _ ≤ (Dlow Z C₁ + C₁ * C₃) * (36 * L ^ 2) + 20 * L ^ 2 := by
          have := mul_le_mul_of_nonneg_left hk₀sq hDC
          linarith
      _ = CA * L ^ 2 := by rw [hCA]; ring
      _ ≤ (CA + CB) * L ^ 2 := by
          have : 0 ≤ L ^ 2 := by positivity
          nlinarith

/-! ### F3: pointwise bound, abstract form -/

theorem core_F3 (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hB3 : ∀ (F : Finset Z.carrier) (U : ℝ), 2 ≤ U →
      (∀ ρ ∈ F, U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * U) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) ≤ C₃ * U * Real.log U) :
    ∃ C : ℝ, ∀ (a : Z.carrier → ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      (∀ ρ, ‖a ρ‖ ≤ C₁ / |(ρ : ℂ).im|) → (∀ ρ, ‖a ρ‖ ≤ C₂ / ((ρ : ℂ).im ^ 2 * δ)) →
      ∀ y : ℝ, ‖∑' ρ : Z.carrier, term Z a y ρ‖ ≤ C * (Real.log (1 / δ)) ^ 2 := by
  have hr0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hr1 : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0)
    rwa [Real.exp_zero] at this
  have hD := summable_shift 1 hr0 hr1
  set D₁ : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) ^ 1 * Real.exp (-1) ^ j with hD₁
  have hD₁0 : 0 ≤ D₁ := tsum_nonneg fun j => by positivity
  have hDl := Dlow_nonneg Z hC₁
  have hCC : 0 ≤ C₁ * C₃ := mul_nonneg hC₁ hC₃
  have hCC2 : 0 ≤ C₂ * C₃ := mul_nonneg hC₂ hC₃
  refine ⟨25 * (Dlow Z C₁ + C₁ * C₃) + 10 * (C₂ * C₃ * D₁), fun a δ hδ hδ2 ha1 ha2 y => ?_⟩
  set L : ℝ := Real.log (1 / δ) with hL
  have hLhalf : 1 / 2 < L := by
    have h2 : (2 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ]; linarith
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have hLδ : Real.exp (-L) = δ := by
    rw [hL, one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  by_cases hs : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * ‖a ρ‖)
  swap
  · rw [tsum_eq_zero_of_not Z a y hs, norm_zero]
    positivity
  have hU := summable_Uk Z a hs
  have hmain := norm_tsum_le Z a y hs (Uk Z a) hU (norm_Tk_le Z a · y)
  set K : ℕ := ⌈L⌉₊ with hK
  have hKa : L ≤ K := Nat.le_ceil _
  have hKb : (K : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hsplit := hU.sum_add_tsum_nat_add (K + 1)
  have hhead : ∑ k ∈ Finset.range (K + 1), Uk Z a k
      ≤ ((K : ℝ) + 1) * (Dlow Z C₁ + C₁ * C₃ * ((K : ℝ) + 1)) := by
    calc ∑ k ∈ Finset.range (K + 1), Uk Z a k
        ≤ ∑ k ∈ Finset.range (K + 1), (Dlow Z C₁ + C₁ * C₃ * ((K : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          have h1 := Uk_le' Z hC₁ hB3 a ha1 k
          have h2 : (k : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hk.le
          have := mul_le_mul_of_nonneg_left h2 hCC
          linarith
      _ = ((K : ℝ) + 1) * (Dlow Z C₁ + C₁ * C₃ * ((K : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have htailterm : ∀ j : ℕ, Uk Z a (j + (K + 1))
      ≤ C₂ * C₃ * ((K : ℝ) + 1) * (((j : ℝ) + 1) ^ 1 * Real.exp (-1) ^ j) := by
    intro j
    have hk1 : 1 ≤ j + (K + 1) := by omega
    have h1 := Uk_le2 Z hC₂ hB3 a hδ ha2 hk1
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have e1 : Real.exp (-((j + (K + 1) : ℕ) : ℝ)) = Real.exp (-1) ^ j * Real.exp (-((K : ℝ) + 1)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have h2 : Real.exp (-((K : ℝ) + 1)) ≤ δ := by
      rw [← hLδ]; apply Real.exp_le_exp.mpr; linarith
    have h3 : (((j + (K + 1) : ℕ) : ℝ)) ≤ ((K : ℝ) + 1) * ((j : ℝ) + 1) := by
      push_cast; nlinarith
    have hpj : 0 ≤ Real.exp (-1) ^ j := by positivity
    calc Uk Z a (j + (K + 1))
        ≤ C₂ * C₃ * ((j + (K + 1) : ℕ) : ℝ) * Real.exp (-((j + (K + 1) : ℕ) : ℝ)) / δ := h1
      _ = C₂ * C₃ * ((j + (K + 1) : ℕ) : ℝ) * Real.exp (-1) ^ j * (Real.exp (-((K : ℝ) + 1)) / δ) := by
          rw [e1]; ring
      _ ≤ C₂ * C₃ * (((K : ℝ) + 1) * ((j : ℝ) + 1)) * Real.exp (-1) ^ j * 1 := by
          have h4 : Real.exp (-((K : ℝ) + 1)) / δ ≤ 1 := by
            rw [div_le_one hδ]; exact h2
          have h5 : 0 ≤ Real.exp (-((K : ℝ) + 1)) / δ := by positivity
          gcongr
      _ = _ := by ring
  have htail : ∑' j : ℕ, Uk Z a (j + (K + 1)) ≤ C₂ * C₃ * ((K : ℝ) + 1) * D₁ := by
    have hsum1 : Summable (fun j : ℕ => Uk Z a (j + (K + 1))) := (summable_nat_add_iff (K + 1)).mpr hU
    have hsum2 := hD.mul_left (C₂ * C₃ * ((K : ℝ) + 1))
    have := hasSum_le htailterm hsum1.hasSum hsum2.hasSum
    rwa [tsum_mul_left] at this
  have hK5 : (K : ℝ) + 1 ≤ 5 * L := by linarith
  have hK25 : ((K : ℝ) + 1) ^ 2 ≤ 25 * L ^ 2 := by
    calc ((K : ℝ) + 1) ^ 2 ≤ (5 * L) ^ 2 := pow_le_pow_left₀ (by positivity) hK5 2
      _ = 25 * L ^ 2 := by ring
  have hK10 : (K : ℝ) + 1 ≤ 10 * L ^ 2 := by nlinarith
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  have hKK : (K : ℝ) + 1 ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith
  have hDC : 0 ≤ Dlow Z C₁ + C₁ * C₃ := by linarith
  have hCD : 0 ≤ C₂ * C₃ * D₁ := mul_nonneg hCC2 hD₁0
  calc ‖∑' ρ : Z.carrier, term Z a y ρ‖ ≤ ∑' k, Uk Z a k := hmain
    _ = ∑ k ∈ Finset.range (K + 1), Uk Z a k + ∑' j : ℕ, Uk Z a (j + (K + 1)) := hsplit.symm
    _ ≤ ((K : ℝ) + 1) * (Dlow Z C₁ + C₁ * C₃ * ((K : ℝ) + 1)) + C₂ * C₃ * ((K : ℝ) + 1) * D₁ :=
        add_le_add hhead htail
    _ = Dlow Z C₁ * ((K : ℝ) + 1) + C₁ * C₃ * ((K : ℝ) + 1) ^ 2 + C₂ * C₃ * D₁ * ((K : ℝ) + 1) := by
        ring
    _ ≤ Dlow Z C₁ * ((K : ℝ) + 1) ^ 2 + C₁ * C₃ * ((K : ℝ) + 1) ^ 2
          + C₂ * C₃ * D₁ * (10 * L ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hKK hDl
        have h2 := mul_le_mul_of_nonneg_left hK10 hCD
        linarith
    _ = (Dlow Z C₁ + C₁ * C₃) * ((K : ℝ) + 1) ^ 2 + C₂ * C₃ * D₁ * (10 * L ^ 2) := by ring
    _ ≤ (Dlow Z C₁ + C₁ * C₃) * (25 * L ^ 2) + C₂ * C₃ * D₁ * (10 * L ^ 2) := by
        have := mul_le_mul_of_nonneg_left hK25 hDC
        linarith
    _ = (25 * (Dlow Z C₁ + C₁ * C₃) + 10 * (C₂ * C₃ * D₁)) * L ^ 2 := by ring

end core

/-! ### F2: uniform mean square, abstract form -/

section coreF2
variable {C₁ C₃ C₄ : ℝ}

theorem core_F2 (hL2 : StmtL2) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hB3 : ∀ (F : Finset Z.carrier) (U : ℝ), 2 ≤ U →
      (∀ ρ ∈ F, U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * U) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) ≤ C₃ * U * Real.log U)
    (hB4 : ∀ (F : Finset Z.carrier) (T t : ℝ), 2 ≤ T → (∀ ρ ∈ F, |(ρ : ℂ).im| ≤ T) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - t|)) ≤ C₄ * (Real.log T) ^ 2) :
    ∃ C : ℝ, ∀ a : Z.carrier → ℂ, (∀ ρ, ‖a ρ‖ ≤ C₁ / |(ρ : ℂ).im|) → ∀ Y : ℝ,
      ∫ y in Set.Icc Y (Y + 1), ‖∑' ρ : Z.carrier, term Z a y ρ‖ ^ 2 ≤ C := by
  have hq := q_pos
  have hq3pos : 0 < q ^ 3 := pow_pos q_pos 3
  have hq3lt : q ^ 3 < 1 := by
    have h1 : q ^ 3 ≤ (4 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ q_pos.le q_le 3
    have h2 : (4 / 5 : ℝ) ^ 3 < 1 := by norm_num
    linarith
  have hD := summable_shift 3 hq3pos hq3lt
  set D₃ : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) ^ 3 * (q ^ 3) ^ j with hD₃
  have hD₃0 : 0 ≤ D₃ := tsum_nonneg fun j => by positivity
  have hM0 : 0 ≤ C₁ ^ 2 * C₃ * C₄ := by positivity
  have hDl := Dlow_nonneg Z hC₁
  set A : ℝ := Dlow Z C₁ ^ 2 + C₁ ^ 2 * C₃ * C₄ with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨5 * (A * D₃), fun a ha Y => ?_⟩
  have hC0 : 0 ≤ 5 * (A * D₃) := by positivity
  by_cases hs : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * ‖a ρ‖)
  swap
  · have h0 : ∀ y, ‖∑' ρ : Z.carrier, term Z a y ρ‖ ^ 2 = 0 := fun y => by
      rw [tsum_eq_zero_of_not Z a y hs]; simp
    simp only [h0, integral_zero]
    exact hC0
  have hcT : ∀ k, Continuous (fun y => ‖Tk Z a k y‖ ^ 2) := fun k =>
    ((continuous_Tk Z a k).norm).pow 2
  -- per-block bound
  have hblock : ∀ k, ∫ y in Set.Icc Y (Y + 1), ‖Tk Z a k y‖ ^ 2 / q ^ k
      ≤ A * (((k : ℝ) + 1) ^ 3 * (q ^ 3) ^ k) := by
    intro k
    rw [integral_div]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, div_one, Nat.cast_zero, zero_add, one_pow, mul_one]
      have h1 : ∫ y in Set.Icc Y (Y + 1), ‖Tk Z a 0 y‖ ^ 2
          ≤ ∫ y in Set.Icc Y (Y + 1), Dlow Z C₁ ^ 2 := by
        apply integral_mono (hcT 0).integrableOn_Icc (integrable_const _)
        intro y
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_Tk_le Z a 0 y).trans (Uk_zero_le Z a ha)) 2
      have h2 : ∫ y in Set.Icc Y (Y + 1), Dlow Z C₁ ^ 2 = Dlow Z C₁ ^ 2 := by
        rw [setIntegral_const]; simp
      linarith
    · have h1 := blk_L2 Z hL2 hC₁ hC₃ hC₄ hB3 hB4 a ha hk Y
      rw [exp_neg_nat] at h1
      have hqk : 0 < q ^ k := pow_pos q_pos k
      rw [div_le_iff₀ hqk]
      refine h1.trans ?_
      have e : A * (((k : ℝ) + 1) ^ 3 * (q ^ 3) ^ k) * q ^ k
          = A * ((k : ℝ) + 1) ^ 3 * (q ^ k) ^ 4 := by ring
      rw [e]
      have hDl2 : 0 ≤ Dlow Z C₁ ^ 2 := sq_nonneg _
      have hAle : C₁ ^ 2 * C₃ * C₄ ≤ A := by rw [hA]; linarith
      gcongr
  have hU := summable_Uk Z a hs
  have hlim : ∀ y, Tendsto (fun n => ‖∑ k ∈ Finset.range n, Tk Z a k y‖ ^ 2) atTop
      (𝓝 (‖∑' ρ : Z.carrier, term Z a y ρ‖ ^ 2)) := fun y =>
    (((hasSum_Tk Z a y hs).tendsto_sum_nat).norm).pow 2
  have hgeoS : HasSum (fun k : ℕ => q ^ k) (1 - q)⁻¹ :=
    hasSum_geometric_of_lt_one q_pos.le (by linarith [q_le])
  have hgeo : (1 - q)⁻¹ ≤ 5 := by
    have h1 : (1 / 5 : ℝ) ≤ 1 - q := by linarith [q_le]
    calc (1 - q)⁻¹ ≤ (1 / 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 5 := by norm_num
  have hpt : ∀ n y, ‖∑ k ∈ Finset.range n, Tk Z a k y‖ ^ 2
      ≤ 5 * ∑ k ∈ Finset.range n, ‖Tk Z a k y‖ ^ 2 / q ^ k := by
    intro n y
    have h1 : ‖∑ k ∈ Finset.range n, Tk Z a k y‖ ≤ ∑ k ∈ Finset.range n, ‖Tk Z a k y‖ :=
      norm_sum_le _ _
    have h2 : (∑ k ∈ Finset.range n, ‖Tk Z a k y‖) ^ 2
        ≤ (∑ k ∈ Finset.range n, q ^ k) * ∑ k ∈ Finset.range n, ‖Tk Z a k y‖ ^ 2 / q ^ k := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro k _; exact (pow_pos q_pos k).le
      · intro k _; positivity
      · intro k _
        have hqk : q ^ k ≠ 0 := (pow_pos q_pos k).ne'
        exact le_of_eq (by field_simp)
    have h3 : ∑ k ∈ Finset.range n, q ^ k ≤ 5 :=
      (sum_le_hasSum _ (fun k _ => (pow_pos q_pos k).le) hgeoS).trans hgeo
    have h4 : 0 ≤ ∑ k ∈ Finset.range n, ‖Tk Z a k y‖ ^ 2 / q ^ k :=
      Finset.sum_nonneg fun k _ => by positivity
    calc ‖∑ k ∈ Finset.range n, Tk Z a k y‖ ^ 2
        ≤ (∑ k ∈ Finset.range n, ‖Tk Z a k y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ k ∈ Finset.range n, q ^ k) * ∑ k ∈ Finset.range n, ‖Tk Z a k y‖ ^ 2 / q ^ k := h2
      _ ≤ 5 * ∑ k ∈ Finset.range n, ‖Tk Z a k y‖ ^ 2 / q ^ k :=
          mul_le_mul_of_nonneg_right h3 h4
  have hcS : ∀ n, Continuous (fun y => ‖∑ k ∈ Finset.range n, Tk Z a k y‖ ^ 2) := fun n =>
    ((continuous_finsetSum _ fun k _ => continuous_Tk Z a k).norm).pow 2
  have hint : ∀ n, ∫ y in Set.Icc Y (Y + 1), ‖∑ k ∈ Finset.range n, Tk Z a k y‖ ^ 2
      ≤ 5 * (A * D₃) := by
    intro n
    have hiT : ∀ k, IntegrableOn (fun y => ‖Tk Z a k y‖ ^ 2 / q ^ k) (Set.Icc Y (Y + 1)) :=
      fun k => ((hcT k).div_const _).integrableOn_Icc
    calc ∫ y in Set.Icc Y (Y + 1), ‖∑ k ∈ Finset.range n, Tk Z a k y‖ ^ 2
        ≤ ∫ y in Set.Icc Y (Y + 1), 5 * ∑ k ∈ Finset.range n, ‖Tk Z a k y‖ ^ 2 / q ^ k :=
          integral_mono (hcS n).integrableOn_Icc
            ((integrable_finsetSum _ fun k _ => hiT k).const_mul 5) (hpt n)
      _ = 5 * ∑ k ∈ Finset.range n, ∫ y in Set.Icc Y (Y + 1), ‖Tk Z a k y‖ ^ 2 / q ^ k := by
          rw [integral_const_mul, integral_finsetSum _ fun k _ => hiT k]
      _ ≤ 5 * ∑ k ∈ Finset.range n, A * (((k : ℝ) + 1) ^ 3 * (q ^ 3) ^ k) := by
          have := Finset.sum_le_sum (s := Finset.range n) fun k _ => hblock k
          linarith
      _ ≤ 5 * (A * D₃) := by
          have := sum_le_hasSum (Finset.range n) (fun k _ => by positivity)
            (hD.mul_left A).hasSum
          rw [tsum_mul_left] at this
          linarith
  have htend := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Icc Y (Y + 1)))
    (F := fun n y => ‖∑ k ∈ Finset.range n, Tk Z a k y‖ ^ 2)
    (f := fun y => ‖∑' ρ : Z.carrier, term Z a y ρ‖ ^ 2)
    (fun _ : ℝ => (∑' k, Uk Z a k) ^ 2)
    (fun n => (hcS n).aestronglyMeasurable) (integrable_const _)
    (fun n => Filter.Eventually.of_forall fun y => by
      have h1 : ‖∑ k ∈ Finset.range n, Tk Z a k y‖ ≤ ∑' k, Uk Z a k :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => norm_Tk_le Z a k y).trans
          (sum_le_hasSum _ (fun k _ => Uk_nonneg Z a k) hU.hasSum))
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (Filter.Eventually.of_forall hlim)
  exact le_of_tendsto' htend hint

end coreF2

end ChebyshevBias.Race4.Gallagher

/-! ### specialisation to Z4 hprim and aCoef -/

namespace ChebyshevBias.Race4
open Gallagher

namespace Gallagher

lemma aCoef_zero (δ : ℝ) : aCoef 0 δ = 0 := by simp [aCoef]

lemma coef_bound1 {Cc : ℝ}
    (hCc : ∀ γ δ : ℝ, γ ≠ 0 → 0 < δ →
      ‖aCoef γ δ‖ ≤ Cc / |γ| ∧ ‖aCoef γ δ‖ ≤ Cc / (γ ^ 2 * δ) ∧ ‖G1 γ‖ ≤ Cc / |γ|)
    (γ δ : ℝ) (hδ : 0 < δ) : ‖aCoef γ δ‖ ≤ |Cc| / |γ| := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp [aCoef_zero]
  · refine (hCc γ δ hγ hδ).1.trans ?_
    gcongr
    exact le_abs_self _

lemma coef_bound2 {Cc : ℝ}
    (hCc : ∀ γ δ : ℝ, γ ≠ 0 → 0 < δ →
      ‖aCoef γ δ‖ ≤ Cc / |γ| ∧ ‖aCoef γ δ‖ ≤ Cc / (γ ^ 2 * δ) ∧ ‖G1 γ‖ ≤ Cc / |γ|)
    (γ δ : ℝ) (hδ : 0 < δ) : ‖aCoef γ δ‖ ≤ |Cc| / (γ ^ 2 * δ) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp [aCoef_zero]
  · refine (hCc γ δ hγ hδ).2.1.trans ?_
    have : 0 < γ ^ 2 * δ := by positivity
    gcongr
    exact le_abs_self _

lemma abs_B3 {Z : ZeroConfig} {C : ℝ}
    (h : ∀ (F : Finset Z.carrier) (U : ℝ), 2 ≤ U →
      (∀ ρ ∈ F, U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * U) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) ≤ C * U * Real.log U) :
    ∀ (F : Finset Z.carrier) (U : ℝ), 2 ≤ U →
      (∀ ρ ∈ F, U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Real.exp 1 * U) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) ≤ |C| * U * Real.log U := by
  intro F U hU hF
  refine (h F U hU hF).trans ?_
  have h0 : 0 ≤ U * Real.log U := mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  calc C * U * Real.log U = C * (U * Real.log U) := by ring
    _ ≤ |C| * (U * Real.log U) := mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ = _ := by ring

lemma abs_B4 {Z : ZeroConfig} {C : ℝ}
    (h : ∀ (F : Finset Z.carrier) (T t : ℝ), 2 ≤ T → (∀ ρ ∈ F, |(ρ : ℂ).im| ≤ T) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - t|)) ≤ C * (Real.log T) ^ 2) :
    ∀ (F : Finset Z.carrier) (T t : ℝ), 2 ≤ T → (∀ ρ ∈ F, |(ρ : ℂ).im| ≤ T) →
      ∑ ρ ∈ F, (Z.mult ρ : ℝ) * (4 / (1 + |(ρ : ℂ).im - t|)) ≤ |C| * (Real.log T) ^ 2 := by
  intro F T t hT hF
  exact (h F T t hT hF).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))

end Gallagher

/-- **(F1)** the Gallagher step on one window, uniform in δ (outline §4.6).
(The hypothesis GRHchi4 of StmtF1 is not used: Szero is written with the ordinates ρ.im.) -/
theorem stmtF1 (hprim : chi4.IsPrimitive) (hC : StmtCoef) (hloc : StmtLocal hprim)
    (hB3 : StmtB3) (hB4 : StmtB4) (hL2 : StmtL2) : StmtF1 hprim := by
  intro _
  obtain ⟨Cc, hCc⟩ := hC
  obtain ⟨A₀, hA₀, hlocal⟩ := hloc
  obtain ⟨C₃, h3⟩ := hB3 (Z4 hprim) A₀ hA₀ hlocal
  obtain ⟨C₄, h4⟩ := hB4 (Z4 hprim) A₀ hA₀ hlocal
  obtain ⟨C, hCF⟩ := core_F1 (Z4 hprim) hL2 (abs_nonneg Cc) (abs_nonneg C₃) (abs_nonneg C₄)
    (abs_B3 h3) (abs_B4 h4)
  refine ⟨C, fun Y hY δ hδ hδ1 => ?_⟩
  exact hCF (fun ρ => aCoef (ρ : ℂ).im δ) (fun ρ => coef_bound1 hCc _ δ hδ) Y hY

/-- **(F3)** pointwise bound for the zero sum (outline §4.6). -/
theorem stmtF3 (hprim : chi4.IsPrimitive) (hC : StmtCoef) (hloc : StmtLocal hprim)
    (hB3 : StmtB3) : StmtF3 hprim := by
  intro _
  obtain ⟨Cc, hCc⟩ := hC
  obtain ⟨A₀, hA₀, hlocal⟩ := hloc
  obtain ⟨C₃, h3⟩ := hB3 (Z4 hprim) A₀ hA₀ hlocal
  obtain ⟨C, hCF⟩ := core_F3 (Z4 hprim) (abs_nonneg Cc) (abs_nonneg Cc) (abs_nonneg C₃) (abs_B3 h3)
  refine ⟨C, fun y δ hδ hδ2 => ?_⟩
  exact hCF (fun ρ => aCoef (ρ : ℂ).im δ) δ hδ hδ2 (fun ρ => coef_bound1 hCc _ δ hδ)
    (fun ρ => coef_bound2 hCc _ δ hδ) y

end ChebyshevBias.Race4

namespace ChebyshevBias.Race4
open Gallagher

/-- **(F2)** uniform mean square of the zero sum on unit windows (outline §4.6). -/
theorem stmtF2 (hprim : chi4.IsPrimitive) (hC : StmtCoef) (hloc : StmtLocal hprim)
    (hB3 : StmtB3) (hB4 : StmtB4) (hL2 : StmtL2) : StmtF2 hprim := by
  intro _
  obtain ⟨Cc, hCc⟩ := hC
  obtain ⟨A₀, hA₀, hlocal⟩ := hloc
  obtain ⟨C₃, h3⟩ := hB3 (Z4 hprim) A₀ hA₀ hlocal
  obtain ⟨C₄, h4⟩ := hB4 (Z4 hprim) A₀ hA₀ hlocal
  obtain ⟨C, hCF⟩ := core_F2 (Z4 hprim) hL2 (abs_nonneg Cc) (abs_nonneg C₃) (abs_nonneg C₄)
    (abs_B3 h3) (abs_B4 h4)
  refine ⟨C, fun Y hY δ hδ hδ1 => ?_⟩
  exact hCF (fun ρ => aCoef (ρ : ℂ).im δ) (fun ρ => coef_bound1 hCc _ δ hδ) (Y : ℝ)

end ChebyshevBias.Race4
