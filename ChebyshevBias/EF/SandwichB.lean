/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
EF/SandwichB.lean — the sandwich core (Iface.B_sandwich).
Monotone Φ sandwiched by smoothed Φs with an explicit formula over finitely many on-line zero
configurations ⇒ (a) B²-approximability, (b) block bound, (c) pointwise bound for
F(y) = e^{-y/2}(Φ(y) - e^y).
-/
import ChebyshevBias.Iface

set_option linter.all false

open MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

namespace ChebyshevBias.SandwichB

open Classical

/-! ### elementary facts -/

lemma one_le_log (t : ℝ) : 1 ≤ Real.log (|t| + 3) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have := abs_nonneg t
  linarith

lemma norm_cexp (γ y : ℝ) : ‖Complex.exp (Complex.I * (γ : ℂ) * (y : ℂ))‖ = 1 := by
  have : Complex.I * (γ : ℂ) * (y : ℂ) = ((γ * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma exp_online {ρ : ℂ} (h : ρ.re = 1 / 2) (t : ℝ) :
    ((Real.exp (-t / 2) : ℝ) : ℂ) * Complex.exp (ρ * t)
      = Complex.exp (Complex.I * (ρ.im : ℂ) * t) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext
  · simp [h]; ring
  · simp

lemma normsq_online {ρ : ℂ} (h : ρ.re = 1 / 2) : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, h]; ring

lemma norm_pos_online {ρ : ℂ} (h : ρ.re = 1 / 2) : 0 < ‖ρ‖ := by
  rw [norm_pos_iff]; intro h0; rw [h0] at h; norm_num at h

/-! ### one zero configuration -/

/-- the summable majorant of Iface.B_zero_sums -/
def g (Z : Zeta23.ZeroConfig) (ρ : Z.carrier) : ℝ :=
  (Z.mult ρ : ℝ) ^ 2 * Real.log (|(ρ : ℂ).im| + 3) / (1 + (ρ : ℂ).im ^ 2)

lemma g_nonneg (Z : Zeta23.ZeroConfig) (ρ : Z.carrier) : 0 ≤ g Z ρ := by
  unfold g
  have := one_le_log (ρ : ℂ).im
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)

/-- zero sum with coefficients a -/
def zsum (Z : Zeta23.ZeroConfig) (a : Z.carrier → ℂ) (y : ℝ) : ℂ :=
  ∑' ρ : Z.carrier, a ρ * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * (y : ℂ))

/-- coefficients m·w/ρ outside the finite set S -/
def coef (Z : Zeta23.ZeroConfig) (w : Z.carrier → ℂ) (S : Finset Z.carrier) (ρ : Z.carrier) : ℂ :=
  if ρ ∈ S then 0 else (Z.mult ρ : ℂ) * w ρ / (ρ : ℂ)

def tail (Z : Zeta23.ZeroConfig) (S : Finset Z.carrier) (ρ : Z.carrier) : ℝ :=
  if ρ ∈ S then 0 else g Z ρ

lemma term_norm (Z : Zeta23.ZeroConfig) (ρ : Z.carrier) (w : ℂ) :
    ‖(Z.mult ρ : ℂ) * w / (ρ : ℂ)‖ = (Z.mult ρ : ℝ) * ‖w‖ / ‖(ρ : ℂ)‖ := by
  rw [norm_div, norm_mul, Complex.norm_natCast]

lemma term_bound1 (Z : Zeta23.ZeroConfig) (hon : OnLine Z) (ρ : Z.carrier) (w : ℂ) {Cω δ : ℝ}
    (hδ : 0 < δ) (hw : ‖w‖ * (δ * ‖(ρ : ℂ)‖) ≤ Cω) :
    ‖(Z.mult ρ : ℂ) * w / (ρ : ℂ)‖ ≤ 4 * (Cω / δ) * g Z ρ := by
  have hre := hon ρ ρ.2
  have hr := norm_pos_online hre
  have hr2 := normsq_online hre
  have hm : (1 : ℝ) ≤ (Z.mult ρ : ℝ) := by exact_mod_cast Z.one_le_mult ρ ρ.2
  have hL := one_le_log (ρ : ℂ).im
  have hCω : 0 ≤ Cω := le_trans (by positivity) hw
  rw [term_norm]
  unfold g
  generalize (Z.mult ρ : ℝ) = m at *
  generalize ‖(ρ : ℂ)‖ = r at *
  generalize (ρ : ℂ).im = γ at *
  generalize Real.log (|γ| + 3) = L at *
  have hCδ : 0 ≤ Cω / δ := by positivity
  have h1 : ‖w‖ ≤ Cω / (δ * r) := by rw [le_div_iff₀ (by positivity)]; exact hw
  have h2 : m * ‖w‖ / r ≤ m * (Cω / (δ * r)) / r := by gcongr
  have h3 : m * (Cω / (δ * r)) / r = (Cω / δ) * (m / r ^ 2) := by field_simp
  have h4 : m / r ^ 2 ≤ 4 * (m ^ 2 * L / (1 + γ ^ 2)) := by
    rw [hr2]
    have h5 : m / (1 / 4 + γ ^ 2) ≤ 4 * m / (1 + γ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg γ, mul_nonneg (by linarith : (0:ℝ) ≤ m) (sq_nonneg γ)]
    have h6 : 4 * m / (1 + γ ^ 2) ≤ 4 * (m ^ 2 * L / (1 + γ ^ 2)) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hmL : 1 ≤ m * L := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hmL (by linarith : (0:ℝ) ≤ m)]
    linarith
  calc m * ‖w‖ / r ≤ (Cω / δ) * (m / r ^ 2) := by rw [← h3]; exact h2
    _ ≤ (Cω / δ) * (4 * (m ^ 2 * L / (1 + γ ^ 2))) := by gcongr
    _ = _ := by ring

lemma term_bound2 (Z : Zeta23.ZeroConfig) (hon : OnLine Z) (ρ : Z.carrier) (w : ℂ) {Cω : ℝ}
    (hw : ‖w‖ ≤ Cω) :
    ‖(Z.mult ρ : ℂ) * w / (ρ : ℂ)‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3) ≤ 4 * Cω ^ 2 * g Z ρ := by
  have hre := hon ρ ρ.2
  have hr := norm_pos_online hre
  have hr2 := normsq_online hre
  have hL := one_le_log (ρ : ℂ).im
  rw [term_norm]
  unfold g
  generalize (Z.mult ρ : ℝ) = m at *
  generalize ‖(ρ : ℂ)‖ = r at *
  generalize (ρ : ℂ).im = γ at *
  generalize Real.log (|γ| + 3) = L at *
  have hw2 : ‖w‖ ^ 2 ≤ Cω ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hmL : 0 ≤ m ^ 2 * L := mul_nonneg (sq_nonneg _) (by linarith)
  have e1 : (m * ‖w‖ / r) ^ 2 * L = (m ^ 2 * L) * ‖w‖ ^ 2 / r ^ 2 := by field_simp
  rw [e1, hr2]
  have h5 : (m ^ 2 * L) * ‖w‖ ^ 2 / (1 / 4 + γ ^ 2) ≤ (m ^ 2 * L) * Cω ^ 2 / (1 / 4 + γ ^ 2) := by
    gcongr
  have h6 : (m ^ 2 * L) * Cω ^ 2 / (1 / 4 + γ ^ 2) ≤ 4 * Cω ^ 2 * (m ^ 2 * L / (1 + γ ^ 2)) := by
    rw [show 4 * Cω ^ 2 * (m ^ 2 * L / (1 + γ ^ 2)) = (4 * Cω ^ 2 * (m ^ 2 * L)) / (1 + γ ^ 2) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h7 : 0 ≤ m ^ 2 * L * Cω ^ 2 := mul_nonneg hmL (sq_nonneg _)
    nlinarith [sq_nonneg γ, mul_nonneg h7 (sq_nonneg γ)]
  linarith

lemma coef_norm_le (Z : Zeta23.ZeroConfig) (hon : OnLine Z) (w : Z.carrier → ℂ) {Cω δ : ℝ}
    (hδ : 0 < δ) (hCω : 0 ≤ Cω) (hw : ∀ ρ, ‖w ρ‖ * (δ * ‖(ρ : ℂ)‖) ≤ Cω) (S : Finset Z.carrier)
    (ρ : Z.carrier) : ‖coef Z w S ρ‖ ≤ 4 * (Cω / δ) * g Z ρ := by
  unfold coef
  split_ifs
  · rw [norm_zero]
    have := g_nonneg Z ρ
    positivity
  · exact term_bound1 Z hon ρ (w ρ) hδ (hw ρ)

lemma coef_summable (Z : Zeta23.ZeroConfig) (hon : OnLine Z) (hg : Summable (g Z))
    (w : Z.carrier → ℂ) {Cω δ : ℝ} (hδ : 0 < δ) (hCω : 0 ≤ Cω)
    (hw : ∀ ρ, ‖w ρ‖ * (δ * ‖(ρ : ℂ)‖) ≤ Cω) (S : Finset Z.carrier) :
    Summable (fun ρ => ‖coef Z w S ρ‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (coef_norm_le Z hon w hδ hCω hw S)
    (hg.mul_left _)

lemma tail_nonneg (Z : Zeta23.ZeroConfig) (S : Finset Z.carrier) (ρ : Z.carrier) :
    0 ≤ tail Z S ρ := by
  unfold tail; split_ifs
  · exact le_rfl
  · exact g_nonneg Z ρ

lemma tail_le (Z : Zeta23.ZeroConfig) (S : Finset Z.carrier) (ρ : Z.carrier) :
    tail Z S ρ ≤ g Z ρ := by
  unfold tail; split_ifs
  · exact g_nonneg Z ρ
  · exact le_rfl

lemma tail_summable (Z : Zeta23.ZeroConfig) (hg : Summable (g Z)) (S : Finset Z.carrier) :
    Summable (tail Z S) :=
  Summable.of_nonneg_of_le (tail_nonneg Z S) (tail_le Z S) hg

lemma tail_tsum_nonneg (Z : Zeta23.ZeroConfig) (S : Finset Z.carrier) :
    0 ≤ ∑' ρ, tail Z S ρ := tsum_nonneg (tail_nonneg Z S)

lemma coef_sq_le (Z : Zeta23.ZeroConfig) (hon : OnLine Z) (w : Z.carrier → ℂ) {Cω : ℝ}
    (hw : ∀ ρ, ‖w ρ‖ ≤ Cω) (S : Finset Z.carrier) (ρ : Z.carrier) :
    ‖coef Z w S ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3) ≤ 4 * Cω ^ 2 * tail Z S ρ := by
  unfold coef tail
  split_ifs
  · simp
  · exact term_bound2 Z hon ρ (w ρ) (hw ρ)

lemma coef_sq_summable (Z : Zeta23.ZeroConfig) (hon : OnLine Z) (hg : Summable (g Z))
    (w : Z.carrier → ℂ) {Cω : ℝ} (hw : ∀ ρ, ‖w ρ‖ ≤ Cω) (S : Finset Z.carrier) :
    Summable (fun ρ : Z.carrier => ‖coef Z w S ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3)) :=
  Summable.of_nonneg_of_le
    (fun ρ => mul_nonneg (sq_nonneg _) (by linarith [one_le_log (ρ : ℂ).im]))
    (coef_sq_le Z hon w hw S) ((tail_summable Z hg S).mul_left _)

lemma coef_sq_tsum_le (Z : Zeta23.ZeroConfig) (hon : OnLine Z) (hg : Summable (g Z))
    (w : Z.carrier → ℂ) {Cω : ℝ} (hw : ∀ ρ, ‖w ρ‖ ≤ Cω) (S : Finset Z.carrier) :
    ∑' ρ : Z.carrier, ‖coef Z w S ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3)
      ≤ 4 * Cω ^ 2 * ∑' ρ, tail Z S ρ := by
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (coef_sq_le Z hon w hw S) (coef_sq_summable Z hon hg w hw S)
    ((tail_summable Z hg S).mul_left _)

lemma exists_tail_le (Z : Zeta23.ZeroConfig) (hg : Summable (g Z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset Z.carrier, ∑' ρ, tail Z S ρ ≤ ε := by
  have h : Tendsto (fun s : Finset Z.carrier => ∑ b ∈ s, g Z b) atTop (𝓝 (∑' b, g Z b)) :=
    hg.hasSum
  obtain ⟨S, hS⟩ := (h.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  refine ⟨S, ?_⟩
  have hsplit : ∑' ρ, g Z ρ = ∑ ρ ∈ S, g Z ρ + ∑' ρ, tail Z S ρ := by
    have h1 : ∀ ρ, g Z ρ = (if ρ ∈ S then g Z ρ else 0) + tail Z S ρ := by
      intro ρ; unfold tail; split_ifs <;> simp
    have hs1 : Summable (fun ρ : Z.carrier => if ρ ∈ S then g Z ρ else 0) :=
      summable_of_ne_finset_zero (s := S) (fun b hb => by simp [hb])
    rw [tsum_congr h1, hs1.tsum_add (tail_summable Z hg S),
      tsum_eq_sum (s := S) (fun b hb => by simp [hb])]
    congr 1
    exact Finset.sum_congr rfl (fun ρ hρ => by simp [hρ])
  linarith

lemma zsum_summable (Z : Zeta23.ZeroConfig) (a : Z.carrier → ℂ) (ha : Summable (fun ρ => ‖a ρ‖))
    (y : ℝ) :
    Summable (fun ρ : Z.carrier => a ρ * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * (y : ℂ))) := by
  apply Summable.of_norm
  simpa [norm_mul, norm_cexp] using ha

lemma zsum_norm_le (Z : Zeta23.ZeroConfig) (a : Z.carrier → ℂ) (ha : Summable (fun ρ => ‖a ρ‖))
    (y : ℝ) : ‖zsum Z a y‖ ≤ ∑' ρ, ‖a ρ‖ := by
  unfold zsum
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · simpa [norm_mul, norm_cexp] using ha
  · exact tsum_congr (fun ρ => by rw [norm_mul, norm_cexp, mul_one])

lemma zsum_continuous (Z : Zeta23.ZeroConfig) (a : Z.carrier → ℂ)
    (ha : Summable (fun ρ => ‖a ρ‖)) : Continuous (zsum Z a) := by
  unfold zsum
  refine continuous_tsum (fun ρ => by fun_prop) ha (fun ρ y => ?_)
  rw [norm_mul, norm_cexp, mul_one]

/-- splitting off the zeros in S, with w replaced by 1 there -/
lemma decomp (Z : Zeta23.ZeroConfig) (hon : OnLine Z) (hg : Summable (g Z)) (w : Z.carrier → ℂ)
    {Cω δ : ℝ} (hδ : 0 < δ) (hCω : 0 ≤ Cω)
    (hw2 : ∀ ρ, ‖w ρ - 1‖ ≤ Cω * δ * ‖(ρ : ℂ)‖)
    (hw3 : ∀ ρ, ‖w ρ‖ * (δ * ‖(ρ : ℂ)‖) ≤ Cω) (S : Finset Z.carrier) (y : ℝ) :
    ‖zsum Z (fun ρ => (Z.mult ρ : ℂ) * w ρ / (ρ : ℂ)) y
        - ∑ ρ ∈ S, ((Z.mult ρ : ℂ) / (ρ : ℂ))
            * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * (y : ℂ))‖
      ≤ Cω * δ * ∑ ρ ∈ S, (Z.mult ρ : ℝ) + ‖zsum Z (coef Z w S) y‖ := by
  have hsplit : zsum Z (fun ρ => (Z.mult ρ : ℂ) * w ρ / (ρ : ℂ)) y
      = ∑ ρ ∈ S, ((Z.mult ρ : ℂ) * w ρ / (ρ : ℂ))
            * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * (y : ℂ))
        + zsum Z (coef Z w S) y := by
    unfold zsum
    have h1 : ∀ ρ : Z.carrier, ((Z.mult ρ : ℂ) * w ρ / (ρ : ℂ))
          * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * (y : ℂ))
        = (if ρ ∈ S then ((Z.mult ρ : ℂ) * w ρ / (ρ : ℂ))
              * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * (y : ℂ)) else 0)
          + coef Z w S ρ * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * (y : ℂ)) := by
      intro ρ; unfold coef; split_ifs <;> simp
    have hs1 : Summable (fun ρ : Z.carrier => if ρ ∈ S then ((Z.mult ρ : ℂ) * w ρ / (ρ : ℂ))
              * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * (y : ℂ)) else 0) :=
      summable_of_ne_finset_zero (s := S) (fun b hb => by simp [hb])
    have hs2 : Summable (fun ρ : Z.carrier =>
        coef Z w S ρ * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * (y : ℂ))) :=
      zsum_summable Z _ (coef_summable Z hon hg w hδ hCω hw3 S) y
    rw [tsum_congr h1, hs1.tsum_add hs2, tsum_eq_sum (s := S) (fun b hb => by simp [hb])]
    congr 1
    exact Finset.sum_congr rfl (fun ρ hρ => by simp [hρ])
  rw [hsplit]
  have hre : ∑ ρ ∈ S, ((Z.mult ρ : ℂ) * w ρ / (ρ : ℂ))
            * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * (y : ℂ)) + zsum Z (coef Z w S) y
      - ∑ ρ ∈ S, ((Z.mult ρ : ℂ) / (ρ : ℂ)) * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * (y : ℂ))
      = ∑ ρ ∈ S, ((Z.mult ρ : ℂ) * (w ρ - 1) / (ρ : ℂ))
            * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * (y : ℂ)) + zsum Z (coef Z w S) y := by
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun ρ _ => by ring)
  rw [hre]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
  rw [norm_mul, term_norm, norm_cexp, mul_one]
  have hr := norm_pos_online (hon ρ ρ.2)
  rw [div_le_iff₀ hr]
  calc (Z.mult ρ : ℝ) * ‖w ρ - 1‖ ≤ (Z.mult ρ : ℝ) * (Cω * δ * ‖(ρ : ℂ)‖) := by
        gcongr; exact hw2 ρ
    _ = _ := by ring

/-- crude bound of the whole zero sum -/
lemma zsum_full_le (Z : Zeta23.ZeroConfig) (hon : OnLine Z) (hg : Summable (g Z))
    (w : Z.carrier → ℂ) {Cω δ : ℝ} (hδ : 0 < δ) (hCω : 0 ≤ Cω)
    (hw3 : ∀ ρ, ‖w ρ‖ * (δ * ‖(ρ : ℂ)‖) ≤ Cω) (y : ℝ) :
    ‖zsum Z (fun ρ => (Z.mult ρ : ℂ) * w ρ / (ρ : ℂ)) y‖ ≤ 4 * (Cω / δ) * ∑' ρ, g Z ρ := by
  have hs : Summable (fun ρ : Z.carrier => ‖(Z.mult ρ : ℂ) * w ρ / (ρ : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun ρ => term_bound1 Z hon ρ (w ρ) hδ (hw3 ρ)) (hg.mul_left _)
  refine (zsum_norm_le Z _ hs y).trans ?_
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun ρ => term_bound1 Z hon ρ (w ρ) hδ (hw3 ρ)) hs (hg.mul_left _)

/-! ### elementary real lemmas -/

lemma mono_abs_le {Φ : ℝ → ℝ} (hΦ : Monotone Φ) {A B y : ℝ} (hA : A ≤ y) (hB : y ≤ B) :
    |Φ y| ≤ |Φ A| + |Φ B| := by
  have h1 := hΦ hA
  have h2 := hΦ hB
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Φ A), abs_nonneg (Φ B)]
  · linarith [le_abs_self (Φ B), abs_nonneg (Φ A)]

lemma y_mul_exp_le {y : ℝ} (hy : 0 < y) : y * Real.exp (-y / 2) ≤ 8 / y := by
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ y / 2 by linarith)
  have hE : Real.exp (-y / 2) * Real.exp (y / 2) = 1 := by
    have : -y / 2 + y / 2 = 0 := by ring
    rw [← Real.exp_add, this, Real.exp_zero]
  have hEp := Real.exp_pos (-y / 2)
  rw [le_div_iff₀ hy]
  have h2 : y ^ 2 ≤ 8 * Real.exp (y / 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hEp.le]

lemma upper_arith {E Hh X A R C Cω δ y Φy Φsy : ℝ} (hE : 0 < E) (hHh : 0 < Hh)
    (hEH : E * Hh = 1) (hEX : E * X = Hh) (hy : 2 ≤ y) (hyE : y * E ≤ 8 / y) (hC : 0 ≤ C)
    (h1 : Φy ≤ Φsy) (h2 : Φsy - (X * A - R) ≤ C * (Hh / y + y)) (hA : A - 1 ≤ Cω * δ) :
    E * (Φy - X) ≤ Cω * δ * Hh + 9 * C / (y - 1) - E * R := by
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have h8 : 8 / y ≤ 8 / (y - 1) := div_le_div_of_nonneg_left (by norm_num) hy1 (by linarith)
  have h1y : 1 / y ≤ 1 / (y - 1) := div_le_div_of_nonneg_left (by norm_num) hy1 (by linarith)
  have h9 : 1 / (y - 1) + 8 / (y - 1) = 9 / (y - 1) := by ring
  have h3 : Φy - X ≤ X * A - R + C * (Hh / y + y) - X := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hE.le
  have h5 : E * (X * A - R + C * (Hh / y + y) - X)
      = (E * X) * (A - 1) - E * R + C * ((E * Hh) / y + y * E) := by ring
  rw [h5, hEX, hEH] at h4
  have h6 : C * (1 / y + y * E) ≤ C * (9 / (y - 1)) := mul_le_mul_of_nonneg_left (by linarith) hC
  have h7 : Hh * (A - 1) ≤ Hh * (Cω * δ) := mul_le_mul_of_nonneg_left hA hHh.le
  have h8' : C * (9 / (y - 1)) = 9 * C / (y - 1) := by ring
  linarith

lemma lower_arith {E Hh X X' H' D A R C Cω δ y Φy Φsy : ℝ} (hE : 0 < E) (hHh : 0 < Hh)
    (hEX : E * X = Hh) (hEX' : E * X' = Hh * D) (hEH' : E * H' ≤ 1) (hy : 2 ≤ y)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hyE : y * E ≤ 8 / y) (hC : 0 ≤ C)
    (h1 : Φsy ≤ Φy) (h2 : -(C * (H' / (y - δ) + (y - δ))) ≤ Φsy - (X' * A - R))
    (hA : -(Cω * δ) ≤ D * A - 1) :
    -(Cω * δ * Hh) - 9 * C / (y - 1) - E * R ≤ E * (Φy - X) := by
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have hyδ : 0 < y - δ := by linarith
  have h8 : 8 / y ≤ 8 / (y - 1) := div_le_div_of_nonneg_left (by norm_num) hy1 (by linarith)
  have h9 : 1 / (y - 1) + 8 / (y - 1) = 9 / (y - 1) := by ring
  have h3 : X' * A - R - C * (H' / (y - δ) + (y - δ)) - X ≤ Φy - X := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hE.le
  have h5 : E * (X' * A - R - C * (H' / (y - δ) + (y - δ)) - X)
      = (E * X') * A - E * X - E * R - C * ((E * H') / (y - δ) + (y - δ) * E) := by ring
  rw [h5, hEX, hEX'] at h4
  have h6 : E * H' / (y - δ) ≤ 1 / (y - 1) :=
    calc E * H' / (y - δ) ≤ 1 / (y - δ) := div_le_div_of_nonneg_right hEH' hyδ.le
      _ ≤ 1 / (y - 1) := div_le_div_of_nonneg_left (by norm_num) hy1 (by linarith)
  have h7 : (y - δ) * E ≤ 8 / (y - 1) :=
    calc (y - δ) * E ≤ y * E := mul_le_mul_of_nonneg_right (by linarith) hE.le
      _ ≤ 8 / y := hyE
      _ ≤ 8 / (y - 1) := h8
  have h10 : C * ((E * H') / (y - δ) + (y - δ) * E) ≤ C * (9 / (y - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have h11 : Hh * (-(Cω * δ)) ≤ Hh * (D * A - 1) := mul_le_mul_of_nonneg_left hA hHh.le
  have h12 : C * (9 / (y - 1)) = 9 * C / (y - 1) := by ring
  linarith

lemma cexp_eq (γ y : ℝ) : Complex.exp (Complex.I * (γ : ℂ) * (y : ℂ))
    = (Real.cos (γ * y) : ℂ) + (Real.sin (γ * y) : ℂ) * Complex.I := by
  have : Complex.I * (γ : ℂ) * (y : ℂ) = ((γ * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma re_mul_cexp (c : ℂ) (γ y : ℝ) : (c * Complex.exp (Complex.I * (γ : ℂ) * (y : ℂ))).re
    = c.re * Real.cos (γ * y) - c.im * Real.sin (γ * y) := by
  rw [cexp_eq, Complex.mul_re]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma int_bound {ι : Type} [Fintype ι] (n : ℝ) (u : ℝ → ℝ) (c0 : ℝ) (c : ι → ℝ)
    (p q : ι → ℝ → ℝ) (Pb Qb : ι → ℝ)
    (hu : IntervalIntegrable u volume n (n + 1)) (hc : ∀ j, 0 ≤ c j)
    (hp : ∀ j, Continuous (p j)) (hq : ∀ j, Continuous (q j))
    (hpb : ∀ j, ∫ y in n..(n + 1), p j y ≤ Pb j) (hqb : ∀ j, ∫ y in n..(n + 1), q j y ≤ Qb j)
    (h : ∀ y ∈ Set.Icc n (n + 1), u y ≤ c0 + ∑ j, c j * (p j y + q j y)) :
    ∫ y in n..(n + 1), u y ≤ c0 + ∑ j, c j * (Pb j + Qb j) := by
  have hcs : Continuous (fun y => ∑ j, c j * (p j y + q j y)) :=
    by fun_prop
  have hcont : Continuous (fun y => c0 + ∑ j, c j * (p j y + q j y)) := continuous_const.add hcs
  have h1 := intervalIntegral.integral_mono_on (by linarith : n ≤ n + 1) hu
    (hcont.intervalIntegrable _ _) h
  have h2 : ∫ y in n..(n + 1), (c0 + ∑ j, c j * (p j y + q j y))
      = c0 + ∑ j, c j * ((∫ y in n..(n + 1), p j y) + ∫ y in n..(n + 1), q j y) := by
    have hs : ∫ y in n..(n + 1), ∑ j, c j * (p j y + q j y)
        = ∑ j, ∫ y in n..(n + 1), c j * (p j y + q j y) :=
      intervalIntegral.integral_finsetSum
        (fun j _ => (continuous_const.mul ((hp j).add (hq j))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_add intervalIntegrable_const (hcs.intervalIntegrable _ _),
      intervalIntegral.integral_const, hs]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hp j).intervalIntegrable _ _)
          ((hq j).intervalIntegrable _ _)]
  rw [h2] at h1
  exact h1.trans (add_le_add_right (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (add_le_add (hpb j) (hqb j)) (hc j)) _)

/-! ### the sandwich -/

/-- F(y) = e^{-y/2}(Φ(y) - e^y) -/
def F (Φ : ℝ → ℝ) (y : ℝ) : ℝ := Real.exp (-y / 2) * (Φ y - Real.exp y)

lemma F_measurable {Φ : ℝ → ℝ} (hΦ : Monotone Φ) : Measurable (F Φ) := by
  have h1 : Measurable (fun y : ℝ => Real.exp (-y / 2)) :=
    (by fun_prop : Continuous fun y : ℝ => Real.exp (-y / 2)).measurable
  exact h1.mul (hΦ.measurable.sub Real.continuous_exp.measurable)

/-- (F - p)² is interval integrable for continuous p -/
lemma ii_sq {Φ : ℝ → ℝ} (hΦ : Monotone Φ) (p : ℝ → ℝ) (hp : Continuous p) (A B : ℝ) :
    IntervalIntegrable (fun y => (F Φ y - p y) ^ 2) volume A B := by
  have hm : Measurable (fun y => (F Φ y - p y) ^ 2) := ((F_measurable hΦ).sub hp.measurable).pow_const 2
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (min A B) (max A B)) (f := fun y : ℝ => Real.exp (-y / 2)) (by fun_prop)
  obtain ⟨M3, hM3⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (min A B) (max A B)) (f := fun y : ℝ => Real.exp (-y / 2) * Real.exp y + p y)
    (by fun_prop)
  set M : ℝ := M1 * (|Φ (min A B)| + |Φ (max A B)|) + M3 with hM
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := M ^ 2) measure_Ioc_lt_top.ne
    hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun y hy => ?_)
  have hy' : y ∈ Set.Icc (min A B) (max A B) := Set.Ioc_subset_Icc_self hy
  have h1 := hM1 y hy'
  have h3 := hM3 y hy'
  rw [Real.norm_eq_abs] at h1 h3
  have h2 := mono_abs_le hΦ hy'.1 hy'.2
  have hM1' : 0 ≤ M1 := le_trans (abs_nonneg _) h1
  have hΦ0 : 0 ≤ |Φ y| := abs_nonneg _
  have habs : |F Φ y - p y| ≤ M := by
    have e : F Φ y - p y = Real.exp (-y / 2) * Φ y - (Real.exp (-y / 2) * Real.exp y + p y) := by
      unfold F; ring
    rw [e]
    calc |Real.exp (-y / 2) * Φ y - (Real.exp (-y / 2) * Real.exp y + p y)|
        ≤ |Real.exp (-y / 2) * Φ y| + |Real.exp (-y / 2) * Real.exp y + p y| := abs_sub _ _
      _ = |Real.exp (-y / 2)| * |Φ y| + |Real.exp (-y / 2) * Real.exp y + p y| := by rw [abs_mul]
      _ ≤ M1 * (|Φ (min A B)| + |Φ (max A B)|) + M3 :=
          add_le_add (mul_le_mul h1 h2 hΦ0 hM1') h3
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (F Φ y - p y)]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- inner sum of the explicit formula -/
def S1 (Z : Zeta23.ZeroConfig) (δ y : ℝ) : ℂ :=
  ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ))

def wP (Z : Zeta23.ZeroConfig) (δ : ℝ) (ρ : Z.carrier) : ℂ := omega δ ρ
def wM (Z : Zeta23.ZeroConfig) (δ : ℝ) (ρ : Z.carrier) : ℂ :=
  Complex.exp (-((ρ : ℂ) * δ)) * omega δ ρ

/-- finite part of the zero sum -/
def Q (Z : Zeta23.ZeroConfig) (S : Finset Z.carrier) (y : ℝ) : ℂ :=
  ∑ ρ ∈ S, ((Z.mult ρ : ℂ) / (ρ : ℂ)) * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * (y : ℂ))

def Nn (Z : Zeta23.ZeroConfig) (S : Finset Z.carrier) : ℝ := ∑ ρ ∈ S, (Z.mult ρ : ℝ)

lemma Nn_nonneg (Z : Zeta23.ZeroConfig) (S : Finset Z.carrier) : 0 ≤ Nn Z S :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- the hypotheses of the sandwich, bundled -/
structure Hyp {ι : Type} [Fintype ι] (Z : ι → Zeta23.ZeroConfig) (b : ι → ℂ) (Φ : ℝ → ℝ)
    (Φs : ℝ → ℝ → ℝ) (C Cω : ℝ) : Prop where
  hon : ∀ j, OnLine (Z j)
  hg : ∀ j, Summable (g (Z j))
  mono : Monotone Φ
  sand : ∀ y δ : ℝ, 2 ≤ y → 0 < δ → δ ≤ 1 → Φs δ (y - δ) ≤ Φ y ∧ Φ y ≤ Φs δ y
  C0 : 0 ≤ C
  ef : ∀ y δ : ℝ, 1 ≤ y → 0 < δ → δ ≤ 1 →
      |Φs δ y - (Real.exp y * (omega δ 1).re - (∑ j, b j * S1 (Z j) δ y).re)|
        ≤ C * (Real.exp (y / 2) / y + y)
  Cω0 : 0 ≤ Cω
  om : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 →
    ‖omega δ s‖ ≤ Cω ∧ ‖omega δ s - 1‖ ≤ Cω * δ * ‖s‖ ∧ ‖omega δ s‖ * (δ * ‖s‖) ≤ Cω ∧
    ‖Complex.exp (-(s * δ)) * omega δ s - 1‖ ≤ Cω * δ * ‖s‖

variable {ι : Type} [Fintype ι] {Z : ι → Zeta23.ZeroConfig} {b : ι → ℂ} {Φ : ℝ → ℝ}
  {Φs : ℝ → ℝ → ℝ} {C Cω : ℝ}

/-- the trigonometric polynomial -/
def P (Z : ι → Zeta23.ZeroConfig) (b : ι → ℂ) (S : ∀ j, Finset (Z j).carrier) (y : ℝ) : ℝ :=
  -(∑ j, b j * Q (Z j) (S j) y).re

lemma P_continuous (Z : ι → Zeta23.ZeroConfig) (b : ι → ℂ) (S : ∀ j, Finset (Z j).carrier) :
    Continuous (P Z b S) := by
  unfold P Q
  fun_prop

lemma wP_bd (H : Hyp Z b Φ Φs C Cω) (j : ι) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ ρ, ‖wP (Z j) δ ρ‖ ≤ Cω) ∧ (∀ ρ, ‖wP (Z j) δ ρ - 1‖ ≤ Cω * δ * ‖(ρ : ℂ)‖) ∧
    (∀ ρ, ‖wP (Z j) δ ρ‖ * (δ * ‖(ρ : ℂ)‖) ≤ Cω) := by
  have h := fun ρ : (Z j).carrier => H.om δ hδ hδ1 (ρ : ℂ)
    (by rw [H.hon j ρ ρ.2]; norm_num) (by rw [H.hon j ρ ρ.2]; norm_num)
  exact ⟨fun ρ => (h ρ).1, fun ρ => (h ρ).2.1, fun ρ => (h ρ).2.2.1⟩

lemma wM_bd (H : Hyp Z b Φ Φs C Cω) (j : ι) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ ρ, ‖wM (Z j) δ ρ‖ ≤ Cω) ∧ (∀ ρ, ‖wM (Z j) δ ρ - 1‖ ≤ Cω * δ * ‖(ρ : ℂ)‖) ∧
    (∀ ρ, ‖wM (Z j) δ ρ‖ * (δ * ‖(ρ : ℂ)‖) ≤ Cω) := by
  have h := fun ρ : (Z j).carrier => H.om δ hδ hδ1 (ρ : ℂ)
    (by rw [H.hon j ρ ρ.2]; norm_num) (by rw [H.hon j ρ ρ.2]; norm_num)
  have hE : ∀ ρ : (Z j).carrier, ‖Complex.exp (-((ρ : ℂ) * δ))‖ ≤ 1 := by
    intro ρ
    rw [Complex.norm_exp]
    have : (-((ρ : ℂ) * (δ : ℂ))).re = -(δ / 2) := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, H.hon j ρ ρ.2]
      ring
    rw [this]
    calc Real.exp (-(δ / 2)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  refine ⟨fun ρ => ?_, fun ρ => (h ρ).2.2.2, fun ρ => ?_⟩
  · unfold wM
    rw [norm_mul]
    calc _ ≤ 1 * Cω := mul_le_mul (hE ρ) (h ρ).1 (norm_nonneg _) zero_le_one
      _ = Cω := one_mul _
  · unfold wM
    rw [norm_mul]
    calc ‖Complex.exp (-((ρ : ℂ) * δ))‖ * ‖omega δ ρ‖ * (δ * ‖(ρ : ℂ)‖)
        ≤ 1 * ‖omega δ ρ‖ * (δ * ‖(ρ : ℂ)‖) := by
          gcongr
          exact hE ρ
      _ = ‖omega δ ρ‖ * (δ * ‖(ρ : ℂ)‖) := by ring
      _ ≤ Cω := (h ρ).2.2.1

/-- the two-sided pointwise sandwich -/
lemma sandwich_pt (H : Hyp Z b Φ Φs C Cω) {y δ : ℝ} (hy : 2 ≤ y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    F Φ y ≤ Cω * δ * Real.exp (y / 2) + 9 * C / (y - 1)
        - (∑ j, b j * zsum (Z j) (fun ρ => ((Z j).mult ρ : ℂ) * wP (Z j) δ ρ / (ρ : ℂ)) y).re ∧
    -(Cω * δ * Real.exp (y / 2)) - 9 * C / (y - 1)
        - (∑ j, b j * zsum (Z j) (fun ρ => ((Z j).mult ρ : ℂ) * wM (Z j) δ ρ / (ρ : ℂ)) y).re
      ≤ F Φ y := by
  have hy0 : 0 < y := by linarith
  have hEp : 0 < Real.exp (-y / 2) := Real.exp_pos _
  have hHp : 0 < Real.exp (y / 2) := Real.exp_pos _
  have hEH : Real.exp (-y / 2) * Real.exp (y / 2) = 1 := by
    have : -y / 2 + y / 2 = 0 := by ring
    rw [← Real.exp_add, this, Real.exp_zero]
  have hEX : Real.exp (-y / 2) * Real.exp y = Real.exp (y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hyE := y_mul_exp_le hy0
  obtain ⟨hω1, hω2, hω3, hω4⟩ := H.om δ hδ hδ1 1 (by simp) (by simp)
  rw [norm_one, mul_one] at hω2 hω4
  constructor
  · have hU : ∀ j, ((Real.exp (-y / 2) : ℝ) : ℂ) * S1 (Z j) δ y
        = zsum (Z j) (fun ρ => ((Z j).mult ρ : ℂ) * wP (Z j) δ ρ / (ρ : ℂ)) y := by
      intro j
      unfold S1 zsum wP
      rw [← tsum_mul_left]
      refine tsum_congr fun ρ => ?_
      rw [← exp_online (H.hon j ρ ρ.2) y]
      ring
    have hsum : Real.exp (-y / 2) * (∑ j, b j * S1 (Z j) δ y).re
        = (∑ j, b j * zsum (Z j) (fun ρ => ((Z j).mult ρ : ℂ) * wP (Z j) δ ρ / (ρ : ℂ)) y).re := by
      rw [← Complex.re_ofReal_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hU j]; ring
    have h1 := (H.sand y δ hy hδ hδ1).2
    have h2 := (abs_le.mp (H.ef y δ (by linarith) hδ hδ1)).2
    have hA : (omega δ 1).re - 1 ≤ Cω * δ := by
      have h := Complex.abs_re_le_norm (omega δ 1 - 1)
      rw [Complex.sub_re, Complex.one_re] at h
      linarith [le_abs_self ((omega δ 1).re - 1)]
    rw [← hsum]
    exact upper_arith hEp hHp hEH hEX hy hyE H.C0 h1 h2 hA
  · have hL : ∀ j, ((Real.exp (-y / 2) : ℝ) : ℂ) * S1 (Z j) δ (y - δ)
        = zsum (Z j) (fun ρ => ((Z j).mult ρ : ℂ) * wM (Z j) δ ρ / (ρ : ℂ)) y := by
      intro j
      unfold S1 zsum wM
      rw [← tsum_mul_left]
      refine tsum_congr fun ρ => ?_
      have e1 : Complex.exp ((ρ : ℂ) * ((y - δ : ℝ) : ℂ))
          = Complex.exp ((ρ : ℂ) * y) * Complex.exp (-((ρ : ℂ) * δ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [e1, ← exp_online (H.hon j ρ ρ.2) y]
      ring
    have hsum : Real.exp (-y / 2) * (∑ j, b j * S1 (Z j) δ (y - δ)).re
        = (∑ j, b j * zsum (Z j) (fun ρ => ((Z j).mult ρ : ℂ) * wM (Z j) δ ρ / (ρ : ℂ)) y).re := by
      rw [← Complex.re_ofReal_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hL j]; ring
    have h1 := (H.sand y δ hy hδ hδ1).1
    have h2 := (abs_le.mp (H.ef (y - δ) δ (by linarith) hδ hδ1)).1
    have hA : -(Cω * δ) ≤ Real.exp (-δ) * (omega δ 1).re - 1 := by
      have e2 : Complex.exp (-((1 : ℂ) * (δ : ℂ))) = ((Real.exp (-δ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, Complex.ofReal_neg, one_mul]
      rw [e2] at hω4
      have h := Complex.abs_re_le_norm (((Real.exp (-δ) : ℝ) : ℂ) * omega δ 1 - 1)
      rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul] at h
      linarith [neg_abs_le (Real.exp (-δ) * (omega δ 1).re - 1)]
    have hEX' : Real.exp (-y / 2) * Real.exp (y - δ) = Real.exp (y / 2) * Real.exp (-δ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hEH' : Real.exp (-y / 2) * Real.exp ((y - δ) / 2) ≤ 1 := by
      rw [← Real.exp_add]
      calc Real.exp (-y / 2 + (y - δ) / 2) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    rw [← hsum]
    exact lower_arith hEp hHp hEX hEX' hEH' hy hδ hδ1 hyE H.C0 h1 h2 hA

lemma re_diff_le (H : Hyp Z b Φ Φs C Cω) (w : ∀ j, (Z j).carrier → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hw2 : ∀ j ρ, ‖w j ρ - 1‖ ≤ Cω * δ * ‖(ρ : ℂ)‖)
    (hw3 : ∀ j ρ, ‖w j ρ‖ * (δ * ‖(ρ : ℂ)‖) ≤ Cω) (S : ∀ j, Finset (Z j).carrier) (y : ℝ) :
    |(∑ j, b j * zsum (Z j) (fun ρ => ((Z j).mult ρ : ℂ) * w j ρ / (ρ : ℂ)) y).re
        - (∑ j, b j * Q (Z j) (S j) y).re|
      ≤ ∑ j, ‖b j‖ * (Cω * δ * Nn (Z j) (S j) + ‖zsum (Z j) (coef (Z j) (w j) (S j)) y‖) := by
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (decomp (Z j) (H.hon j) (H.hg j) (w j) hδ H.Cω0 (hw2 j) (hw3 j) (S j) y) (norm_nonneg _)

lemma abs_pt (H : Hyp Z b Φ Φs C Cω) (S : ∀ j, Finset (Z j).carrier) {y δ : ℝ} (hy : 2 ≤ y)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    |F Φ y - P Z b S y| ≤ Cω * δ * Real.exp (y / 2) + 9 * C / (y - 1)
      + ∑ j, ‖b j‖ * (Cω * δ * Nn (Z j) (S j)
          + ‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖
          + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖) := by
  obtain ⟨hup, hlo⟩ := sandwich_pt H hy hδ hδ1
  have hP := re_diff_le H (fun j => wP (Z j) δ) hδ (fun j => (wP_bd H j hδ hδ1).2.1)
    (fun j => (wP_bd H j hδ hδ1).2.2) S y
  have hM := re_diff_le H (fun j => wM (Z j) δ) hδ (fun j => (wM_bd H j hδ hδ1).2.1)
    (fun j => (wM_bd H j hδ hδ1).2.2) S y
  have hP' : ∑ j, ‖b j‖ * (Cω * δ * Nn (Z j) (S j)
        + ‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖)
      ≤ ∑ j, ‖b j‖ * (Cω * δ * Nn (Z j) (S j)
          + ‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖
          + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by linarith [norm_nonneg (zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y)]) (norm_nonneg _)
  have hM' : ∑ j, ‖b j‖ * (Cω * δ * Nn (Z j) (S j)
        + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖)
      ≤ ∑ j, ‖b j‖ * (Cω * δ * Nn (Z j) (S j)
          + ‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖
          + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by linarith [norm_nonneg (zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y)]) (norm_nonneg _)
  have hPa := abs_le.mp hP
  have hMa := abs_le.mp hM
  unfold P
  rw [abs_le]
  constructor <;> linarith [hPa.1, hPa.2, hMa.1, hMa.2]

/-- P is a real trigonometric polynomial -/
lemma P_trig (Z : ι → Zeta23.ZeroConfig) (b : ι → ℂ) (S : ∀ j, Finset (Z j).carrier) :
    ∃ (n : ℕ) (ω a c : Fin n → ℝ), ∀ y : ℝ,
      P Z b S y = ∑ k, (a k * Real.cos (ω k * y) + c k * Real.sin (ω k * y)) := by
  let K := Σ j, {ρ // ρ ∈ S j}
  let e := Fintype.equivFin K
  let cc : K → ℂ := fun k =>
    b k.1 * (((Z k.1).mult ((k.2 : (Z k.1).carrier) : ℂ) : ℂ) / ((k.2 : (Z k.1).carrier) : ℂ))
  let γ : K → ℝ := fun k => (((k.2 : (Z k.1).carrier) : ℂ)).im
  refine ⟨Fintype.card K, fun i => γ (e.symm i), fun i => -(cc (e.symm i)).re,
    fun i => (cc (e.symm i)).im, fun y => ?_⟩
  have hsum := Equiv.sum_comp e.symm (fun k : K =>
    -(cc k).re * Real.cos (γ k * y) + (cc k).im * Real.sin (γ k * y))
  refine Eq.trans ?_ hsum.symm
  rw [Fintype.sum_sigma]
  unfold P Q
  rw [Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_coe_sort (S j) _).symm ?_
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← mul_assoc, re_mul_cexp]
  ring

/-- block mean-square bound for F - P -/
lemma block_int (H : Hyp Z b Φ Φs C Cω) (CB : ι → ℝ) (hCB0 : ∀ j, 0 ≤ CB j)
    (hCB : ∀ j (a : (Z j).carrier → ℂ), Summable (fun ρ => ‖a ρ‖) →
      Summable (fun ρ : (Z j).carrier => ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3)) → ∀ n : ℝ,
        ∫ y in n..(n + 1), ‖zsum (Z j) a y‖ ^ 2
          ≤ CB j * ∑' ρ : (Z j).carrier, ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3))
    (S : ∀ j, Finset (Z j).carrier) {η n : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hn : 2 ≤ n) :
    ∫ y in n..(n + 1), (F Φ y - P Z b S y) ^ 2
      ≤ 2 * (Cω * η * (1 + ∑ j, ‖b j‖ * Nn (Z j) (S j)) + 9 * C / (n - 1)) ^ 2
        + 32 * (Fintype.card ι : ℝ) * Cω ^ 2
            * ∑ j, ‖b j‖ ^ 2 * (CB j * ∑' ρ, tail (Z j) (S j) ρ) := by
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = η * Real.exp (-(n + 1) / 2) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδη : δ ≤ η := by
    rw [hδdef]
    have : Real.exp (-(n + 1) / 2) ≤ 1 := by
      calc Real.exp (-(n + 1) / 2) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    nlinarith
  have hδ1 : δ ≤ 1 := hδη.trans hη1
  have hCω0 := H.Cω0
  have hC0 := H.C0
  have hn1 : 0 < n - 1 := by linarith
  have hsP : ∀ j, Summable (fun ρ => ‖coef (Z j) (wP (Z j) δ) (S j) ρ‖) := fun j =>
    coef_summable (Z j) (H.hon j) (H.hg j) _ hδ hCω0 (wP_bd H j hδ hδ1).2.2 (S j)
  have hsM : ∀ j, Summable (fun ρ => ‖coef (Z j) (wM (Z j) δ) (S j) ρ‖) := fun j =>
    coef_summable (Z j) (H.hon j) (H.hg j) _ hδ hCω0 (wM_bd H j hδ hδ1).2.2 (S j)
  have hD0 : 0 ≤ ∑ j, ‖b j‖ * Nn (Z j) (S j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (Nn_nonneg _ _)
  set A : ℝ := Cω * η * (1 + ∑ j, ‖b j‖ * Nn (Z j) (S j)) + 9 * C / (n - 1) with hA
  have hA0 : 0 ≤ A := by
    rw [hA]
    have : 0 ≤ 9 * C / (n - 1) := by positivity
    have : 0 ≤ Cω * η * (1 + ∑ j, ‖b j‖ * Nn (Z j) (S j)) := by positivity
    linarith
  -- pointwise bound on the block
  have hpt : ∀ y ∈ Set.Icc n (n + 1), (F Φ y - P Z b S y) ^ 2 ≤ 2 * A ^ 2
      + ∑ j, (4 * (Fintype.card ι : ℝ) * ‖b j‖ ^ 2)
          * (‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖ ^ 2
            + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖ ^ 2) := by
    intro y hy
    have hy2 : 2 ≤ y := le_trans hn hy.1
    have h0 := abs_pt H S hy2 hδ hδ1
    have h1 : Cω * δ * Real.exp (y / 2) ≤ Cω * η := by
      have : δ * Real.exp (y / 2) ≤ η := by
        rw [hδdef, mul_assoc, ← Real.exp_add]
        have : Real.exp (-(n + 1) / 2 + y / 2) ≤ 1 := by
          calc Real.exp (-(n + 1) / 2 + y / 2) ≤ Real.exp 0 :=
                Real.exp_le_exp.mpr (by linarith [hy.2])
            _ = 1 := Real.exp_zero
        nlinarith
      calc Cω * δ * Real.exp (y / 2) = Cω * (δ * Real.exp (y / 2)) := by ring
        _ ≤ Cω * η := mul_le_mul_of_nonneg_left this hCω0
    have h2 : 9 * C / (y - 1) ≤ 9 * C / (n - 1) :=
      div_le_div_of_nonneg_left (by positivity) hn1 (by linarith [hy.1])
    have h3 : ∑ j, ‖b j‖ * (Cω * δ * Nn (Z j) (S j)
          + ‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖
          + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖)
        ≤ Cω * η * ∑ j, ‖b j‖ * Nn (Z j) (S j)
          + ∑ j, ‖b j‖ * (‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖
            + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hbN : 0 ≤ ‖b j‖ * Nn (Z j) (S j) := mul_nonneg (norm_nonneg _) (Nn_nonneg _ _)
      have : Cω * δ * (‖b j‖ * Nn (Z j) (S j)) ≤ Cω * η * (‖b j‖ * Nn (Z j) (S j)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδη hCω0) hbN
      nlinarith
    set x : ι → ℝ := fun j => ‖b j‖ * (‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖
            + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖) with hx
    have h4 : |F Φ y - P Z b S y| ≤ A + ∑ j, x j := by
      rw [hA]; linarith
    have hx0 : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ =>
      mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have h5 : (F Φ y - P Z b S y) ^ 2 ≤ (A + ∑ j, x j) ^ 2 := by
      rw [← sq_abs (F Φ y - P Z b S y)]
      exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    have h6 : (∑ j, x j) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j, x j ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := x)
      simpa [Finset.card_univ] using this
    have h7 : ∑ j, x j ^ 2 ≤ ∑ j, 2 * ‖b j‖ ^ 2
        * (‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖ ^ 2
          + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖ ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hx]
      have hb2 : 0 ≤ ‖b j‖ ^ 2 := sq_nonneg _
      have : (‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖
            + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖) ^ 2
          ≤ 2 * (‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖ ^ 2
            + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖ ^ 2) := by
        nlinarith [sq_nonneg (‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖
            - ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖)]
      calc (‖b j‖ * (‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖
            + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖)) ^ 2
          = ‖b j‖ ^ 2 * (‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖
            + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖) ^ 2 := by ring
        _ ≤ ‖b j‖ ^ 2 * (2 * (‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖ ^ 2
            + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left this hb2
        _ = _ := by ring
    have hcard : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    have h8 : (A + ∑ j, x j) ^ 2 ≤ 2 * A ^ 2 + 2 * (∑ j, x j) ^ 2 := by
      nlinarith [sq_nonneg (A - ∑ j, x j)]
    have h9 : (Fintype.card ι : ℝ) * ∑ j, x j ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j, 2 * ‖b j‖ ^ 2
        * (‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖ ^ 2
          + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h7 hcard
    have h10 : ∑ j, (4 * (Fintype.card ι : ℝ) * ‖b j‖ ^ 2)
          * (‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖ ^ 2
            + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖ ^ 2)
        = 2 * ((Fintype.card ι : ℝ) * ∑ j, 2 * ‖b j‖ ^ 2
        * (‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖ ^ 2
          + ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖ ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h10]
    linarith
  have hI := int_bound n (fun y => (F Φ y - P Z b S y) ^ 2) (2 * A ^ 2)
    (fun j => 4 * (Fintype.card ι : ℝ) * ‖b j‖ ^ 2)
    (fun j y => ‖zsum (Z j) (coef (Z j) (wP (Z j) δ) (S j)) y‖ ^ 2)
    (fun j y => ‖zsum (Z j) (coef (Z j) (wM (Z j) δ) (S j)) y‖ ^ 2)
    (fun j => CB j * (4 * Cω ^ 2 * ∑' ρ, tail (Z j) (S j) ρ))
    (fun j => CB j * (4 * Cω ^ 2 * ∑' ρ, tail (Z j) (S j) ρ))
    (ii_sq H.mono _ (P_continuous Z b S) _ _)
    (fun j => by positivity)
    (fun j => ((zsum_continuous (Z j) _ (hsP j)).norm.pow 2))
    (fun j => ((zsum_continuous (Z j) _ (hsM j)).norm.pow 2))
    (fun j => (hCB j _ (hsP j)
        (coef_sq_summable (Z j) (H.hon j) (H.hg j) _ (wP_bd H j hδ hδ1).1 (S j)) n).trans
      (mul_le_mul_of_nonneg_left
        (coef_sq_tsum_le (Z j) (H.hon j) (H.hg j) _ (wP_bd H j hδ hδ1).1 (S j)) (hCB0 j)))
    (fun j => (hCB j _ (hsM j)
        (coef_sq_summable (Z j) (H.hon j) (H.hg j) _ (wM_bd H j hδ hδ1).1 (S j)) n).trans
      (mul_le_mul_of_nonneg_left
        (coef_sq_tsum_le (Z j) (H.hon j) (H.hg j) _ (wM_bd H j hδ hδ1).1 (S j)) (hCB0 j)))
    hpt
  refine hI.trans (le_of_eq ?_)
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- (c): pointwise bound -/
theorem part_c (H : Hyp Z b Φ Φs C Cω) :
    ∃ C' : ℝ, ∀ y : ℝ, 1 ≤ y → |Φ y - Real.exp y| ≤ C' * Real.exp (3 * y / 4) := by
  have hCω0 := H.Cω0
  have hC0 := H.C0
  have hG0 : ∀ j, 0 ≤ ∑' ρ, g (Z j) ρ := fun j => tsum_nonneg (g_nonneg (Z j))
  set K : ℝ := ∑ j, ‖b j‖ * (4 * ∑' ρ, g (Z j) ρ) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (hG0 j))
  refine ⟨(Cω + 9 * C + Cω * K) + (|Φ 1| + |Φ 2| + Real.exp 2), fun y hy1 => ?_⟩
  have hT1 : 1 ≤ Real.exp (3 * y / 4) := by
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (3 * y / 4) := Real.exp_le_exp.mpr (by linarith)
  have hTp : 0 < Real.exp (3 * y / 4) := Real.exp_pos _
  have hc1 : 0 ≤ Cω + 9 * C + Cω * K := by positivity
  have hc2 : 0 ≤ |Φ 1| + |Φ 2| + Real.exp 2 := by positivity
  rcases le_or_gt 2 y with hy | hy
  · obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = Real.exp (-y / 4) := ⟨_, rfl⟩
    have hδ : 0 < δ := by rw [hδdef]; exact Real.exp_pos _
    have hδ1 : δ ≤ 1 := by
      rw [hδdef]
      calc Real.exp (-y / 4) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    obtain ⟨hup, hlo⟩ := sandwich_pt H hy hδ hδ1
    have hzP : |(∑ j, b j * zsum (Z j)
        (fun ρ => ((Z j).mult ρ : ℂ) * wP (Z j) δ ρ / (ρ : ℂ)) y).re| ≤ Cω / δ * K := by
      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      rw [hK, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      calc ‖b j‖ * ‖zsum (Z j) (fun ρ => ((Z j).mult ρ : ℂ) * wP (Z j) δ ρ / (ρ : ℂ)) y‖
          ≤ ‖b j‖ * (4 * (Cω / δ) * ∑' ρ, g (Z j) ρ) :=
            mul_le_mul_of_nonneg_left (zsum_full_le (Z j) (H.hon j) (H.hg j) _ hδ hCω0
              (wP_bd H j hδ hδ1).2.2 y) (norm_nonneg _)
        _ = _ := by ring
    have hzM : |(∑ j, b j * zsum (Z j)
        (fun ρ => ((Z j).mult ρ : ℂ) * wM (Z j) δ ρ / (ρ : ℂ)) y).re| ≤ Cω / δ * K := by
      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      rw [hK, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      calc ‖b j‖ * ‖zsum (Z j) (fun ρ => ((Z j).mult ρ : ℂ) * wM (Z j) δ ρ / (ρ : ℂ)) y‖
          ≤ ‖b j‖ * (4 * (Cω / δ) * ∑' ρ, g (Z j) ρ) :=
            mul_le_mul_of_nonneg_left (zsum_full_le (Z j) (H.hon j) (H.hg j) _ hδ hCω0
              (wM_bd H j hδ hδ1).2.2 y) (norm_nonneg _)
        _ = _ := by ring
    have h9 : 9 * C / (y - 1) ≤ 9 * C := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hF : |F Φ y| ≤ Cω * δ * Real.exp (y / 2) + 9 * C + Cω / δ * K := by
      have hPa := abs_le.mp hzP
      have hMa := abs_le.mp hzM
      rw [abs_le]
      constructor <;> linarith [hPa.1, hPa.2, hMa.1, hMa.2]
    have hHp : 0 < Real.exp (y / 2) := Real.exp_pos _
    have e1 : Φ y - Real.exp y = Real.exp (y / 2) * F Φ y := by
      unfold F
      rw [← mul_assoc, ← Real.exp_add]
      have : y / 2 + -y / 2 = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have f1 : Real.exp (y / 2) * (δ * Real.exp (y / 2)) = Real.exp (3 * y / 4) := by
      rw [hδdef, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have f2 : Real.exp (y / 2) / δ = Real.exp (3 * y / 4) := by
      rw [div_eq_iff hδ.ne', hδdef, ← Real.exp_add]; congr 1; ring
    have f3 : Real.exp (y / 2) ≤ Real.exp (3 * y / 4) := Real.exp_le_exp.mpr (by linarith)
    rw [e1, abs_mul, abs_of_pos hHp]
    calc Real.exp (y / 2) * |F Φ y|
        ≤ Real.exp (y / 2) * (Cω * δ * Real.exp (y / 2) + 9 * C + Cω / δ * K) :=
          mul_le_mul_of_nonneg_left hF hHp.le
      _ = Cω * (Real.exp (y / 2) * (δ * Real.exp (y / 2))) + 9 * C * Real.exp (y / 2)
            + Cω * K * (Real.exp (y / 2) / δ) := by ring
      _ = Cω * Real.exp (3 * y / 4) + 9 * C * Real.exp (y / 2)
            + Cω * K * Real.exp (3 * y / 4) := by rw [f1, f2]
      _ ≤ Cω * Real.exp (3 * y / 4) + 9 * C * Real.exp (3 * y / 4)
            + Cω * K * Real.exp (3 * y / 4) := by
          have : 9 * C * Real.exp (y / 2) ≤ 9 * C * Real.exp (3 * y / 4) :=
            mul_le_mul_of_nonneg_left f3 (by positivity)
          linarith
      _ = (Cω + 9 * C + Cω * K) * Real.exp (3 * y / 4) := by ring
      _ ≤ ((Cω + 9 * C + Cω * K) + (|Φ 1| + |Φ 2| + Real.exp 2)) * Real.exp (3 * y / 4) :=
          mul_le_mul_of_nonneg_right (by linarith) hTp.le
  · have h1 := mono_abs_le H.mono hy1 hy.le
    have h2 : Real.exp y ≤ Real.exp 2 := Real.exp_le_exp.mpr hy.le
    have h3 : |Φ y - Real.exp y| ≤ |Φ 1| + |Φ 2| + Real.exp 2 := by
      calc |Φ y - Real.exp y| ≤ |Φ y| + |Real.exp y| := abs_sub _ _
        _ = |Φ y| + Real.exp y := by rw [abs_of_pos (Real.exp_pos y)]
        _ ≤ _ := by linarith
    calc |Φ y - Real.exp y| ≤ (|Φ 1| + |Φ 2| + Real.exp 2) * 1 := by rw [mul_one]; exact h3
      _ ≤ (|Φ 1| + |Φ 2| + Real.exp 2) * Real.exp (3 * y / 4) :=
          mul_le_mul_of_nonneg_left hT1 hc2
      _ ≤ ((Cω + 9 * C + Cω * K) + (|Φ 1| + |Φ 2| + Real.exp 2)) * Real.exp (3 * y / 4) :=
          mul_le_mul_of_nonneg_right (by linarith) hTp.le

/-- (b): block bound -/
theorem part_b (H : Hyp Z b Φ Φs C Cω) (CB : ι → ℝ) (hCB0 : ∀ j, 0 ≤ CB j)
    (hCB : ∀ j (a : (Z j).carrier → ℂ), Summable (fun ρ => ‖a ρ‖) →
      Summable (fun ρ : (Z j).carrier => ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3)) → ∀ n : ℝ,
        ∫ y in n..(n + 1), ‖zsum (Z j) a y‖ ^ 2
          ≤ CB j * ∑' ρ : (Z j).carrier, ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3)) :
    ∃ B : ℝ, ∀ n : ℝ, 0 ≤ n → ∫ y in n..(n + 1), (F Φ y) ^ 2 ≤ B := by
  have hCω0 := H.Cω0
  have hC0 := H.C0
  have hP0 : ∀ y, P Z b (fun j => (∅ : Finset (Z j).carrier)) y = 0 := by
    intro y; simp [P, Q]
  have hN0 : ∀ j, Nn (Z j) (∅ : Finset (Z j).carrier) = 0 := by
    intro j; simp [Nn]
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℝ, B2 = 32 * (Fintype.card ι : ℝ) * Cω ^ 2
      * ∑ j, ‖b j‖ ^ 2 * (CB j * ∑' ρ, tail (Z j) (∅ : Finset (Z j).carrier) ρ) := ⟨_, rfl⟩
  have hB20 : 0 ≤ B2 := by
    rw [hB2]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (hCB0 j) (tail_tsum_nonneg _ _)))
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, M0 = |Φ 0| + |Φ 3| + Real.exp 3 := ⟨_, rfl⟩
  have hM00 : 0 ≤ M0 := by rw [hM0]; positivity
  refine ⟨2 * (Cω + 9 * C) ^ 2 + B2 + M0 ^ 2, fun n hn => ?_⟩
  rcases le_or_gt 2 n with h2 | h2
  · have hb := block_int H CB hCB0 hCB (fun j => (∅ : Finset (Z j).carrier)) one_pos le_rfl h2
    simp only [hP0, hN0, sub_zero, mul_zero, Finset.sum_const_zero, add_zero, mul_one] at hb
    rw [← hB2] at hb
    have h9 : 9 * C / (n - 1) ≤ 9 * C := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h90 : 0 ≤ 9 * C / (n - 1) := by
      have : 0 < n - 1 := by linarith
      positivity
    have hsq : (Cω + 9 * C / (n - 1)) ^ 2 ≤ (Cω + 9 * C) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [sq_nonneg M0]
  · have hb : ∀ y ∈ Set.uIoc n (n + 1), ‖(F Φ y) ^ 2‖ ≤ M0 ^ 2 := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      have hy0 : 0 ≤ y := by linarith [hy.1]
      have hy3 : y ≤ 3 := by linarith [hy.2]
      have h1 := mono_abs_le H.mono hy0 hy3
      have h2' : Real.exp y ≤ Real.exp 3 := Real.exp_le_exp.mpr hy3
      have hE1 : Real.exp (-y / 2) ≤ 1 := by
        calc Real.exp (-y / 2) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
          _ = 1 := Real.exp_zero
      have h3 : |Φ y - Real.exp y| ≤ M0 := by
        rw [hM0]
        calc |Φ y - Real.exp y| ≤ |Φ y| + |Real.exp y| := abs_sub _ _
          _ = |Φ y| + Real.exp y := by rw [abs_of_pos (Real.exp_pos y)]
          _ ≤ _ := by linarith
      have h4 : |F Φ y| ≤ M0 := by
        unfold F
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-y / 2) * |Φ y - Real.exp y| ≤ 1 * M0 :=
              mul_le_mul hE1 h3 (abs_nonneg _) zero_le_one
          _ = M0 := one_mul _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (F Φ y)]
      exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    have e : |n + 1 - n| = 1 := by simp
    rw [e, mul_one, Real.norm_eq_abs] at h
    have := (abs_le.mp h).2
    nlinarith [sq_nonneg (Cω + 9 * C)]

/-- (a): B²-approximability -/
theorem part_a (H : Hyp Z b Φ Φs C Cω) (CB : ι → ℝ) (hCB0 : ∀ j, 0 ≤ CB j)
    (hCB : ∀ j (a : (Z j).carrier → ℂ), Summable (fun ρ => ‖a ρ‖) →
      Summable (fun ρ : (Z j).carrier => ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3)) → ∀ n : ℝ,
        ∫ y in n..(n + 1), ‖zsum (Z j) a y‖ ^ 2
          ≤ CB j * ∑' ρ : (Z j).carrier, ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3))
    (hiff : Iface.A_b2R_iff) (hces : Iface.A_block_cesaro) : B2ApproxR (F Φ) := by
  apply (hiff (F Φ)).2
  intro ε hε
  have hCω0 := H.Cω0
  have hC0 := H.C0
  have hcard : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 32 * (Fintype.card ι : ℝ) * Cω ^ 2
      * ∑ j, ‖b j‖ ^ 2 * CB j := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (hCB0 j))
  have hε1 : 0 < ε / (4 * (Kc + 1)) := by positivity
  choose S hS using fun j => exists_tail_le (Z j) (H.hg j) hε1
  obtain ⟨N, ω, a, c, hP⟩ := P_trig Z b S
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = min 1 (ε / 8) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθdef]; exact lt_min one_pos (by linarith)
  have hθ1 : θ ≤ 1 := by rw [hθdef]; exact min_le_left _ _
  have hθε : θ ≤ ε / 8 := by rw [hθdef]; exact min_le_right _ _
  have hθ2 : θ ^ 2 ≤ ε / 8 := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 + ∑ j, ‖b j‖ * Nn (Z j) (S j) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    rw [hD]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) =>
      mul_nonneg (norm_nonneg (b j)) (Nn_nonneg (Z j) (S j)))]
  have hCD : 0 ≤ Cω * D := mul_nonneg hCω0 (by linarith)
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = θ / (2 * (Cω * D + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hη1 : η ≤ 1 := by
    rw [hηdef, div_le_one (by positivity)]
    linarith
  have hηD : Cω * η * D ≤ θ / 2 := by
    rw [hηdef]
    have e : Cω * (θ / (2 * (Cω * D + 1))) * D = (θ / 2) * ((Cω * D) / (Cω * D + 1)) := by
      field_simp
    rw [e]
    have : (Cω * D) / (Cω * D + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    nlinarith
  have hηD0 : 0 ≤ Cω * η * D := by
    have : 0 ≤ D := by linarith
    positivity
  have hblock : ∀ n : ℕ, ⌈18 * C / θ⌉₊ + 2 ≤ n →
      ∫ y in (n : ℝ)..(n + 1), (F Φ y - P Z b S y) ^ 2 ≤ ε / 2 := by
    intro n hn
    have hn' : ((⌈18 * C / θ⌉₊ + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at hn'
    have hceil : 18 * C / θ ≤ (⌈18 * C / θ⌉₊ : ℝ) := Nat.le_ceil _
    have hc0 : (0 : ℝ) ≤ (⌈18 * C / θ⌉₊ : ℝ) := Nat.cast_nonneg _
    have hn2 : (2 : ℝ) ≤ n := by linarith
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have h9 : 9 * C / ((n : ℝ) - 1) ≤ θ / 2 := by
      rw [div_le_iff₀ hn1]
      have h := (div_le_iff₀ hθ).mp (le_trans hceil (by linarith : (⌈18 * C / θ⌉₊ : ℝ) ≤ n - 1))
      linarith
    have h90 : 0 ≤ 9 * C / ((n : ℝ) - 1) := by positivity
    have hb := block_int H CB hCB0 hCB S hη hη1 hn2
    rw [← hD] at hb
    have hA : (Cω * η * D + 9 * C / ((n : ℝ) - 1)) ^ 2 ≤ θ ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hT : ∑ j, ‖b j‖ ^ 2 * (CB j * ∑' ρ, tail (Z j) (S j) ρ)
        ≤ (∑ j, ‖b j‖ ^ 2 * CB j) * (ε / (4 * (Kc + 1))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      calc ‖b j‖ ^ 2 * (CB j * ∑' ρ, tail (Z j) (S j) ρ)
          ≤ ‖b j‖ ^ 2 * (CB j * (ε / (4 * (Kc + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hS j) (hCB0 j)) (sq_nonneg _)
        _ = _ := by ring
    have h2nd : 32 * (Fintype.card ι : ℝ) * Cω ^ 2
        * ∑ j, ‖b j‖ ^ 2 * (CB j * ∑' ρ, tail (Z j) (S j) ρ) ≤ ε / 4 := by
      calc 32 * (Fintype.card ι : ℝ) * Cω ^ 2
            * ∑ j, ‖b j‖ ^ 2 * (CB j * ∑' ρ, tail (Z j) (S j) ρ)
          ≤ 32 * (Fintype.card ι : ℝ) * Cω ^ 2
            * ((∑ j, ‖b j‖ ^ 2 * CB j) * (ε / (4 * (Kc + 1)))) :=
            mul_le_mul_of_nonneg_left hT (by positivity)
        _ = Kc * (ε / (4 * (Kc + 1))) := by rw [hKc]; ring
        _ ≤ ε / 4 := by
            have e : Kc * (ε / (4 * (Kc + 1))) = (ε / 4) * (Kc / (Kc + 1)) := by field_simp
            rw [e]
            have : Kc / (Kc + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]
              linarith
            nlinarith
    linarith
  obtain ⟨Y₀, hY₀⟩ := hces (fun y => (F Φ y - P Z b S y) ^ 2) (ε / 2) (⌈18 * C / θ⌉₊ + 2)
    (by positivity) (fun y => sq_nonneg _)
    (fun A B => ii_sq H.mono _ (P_continuous Z b S) A B) hblock
  refine ⟨N, ω, a, c, Y₀, fun Y hY => ?_⟩
  have h := hY₀ Y hY
  have hfun : (fun y => (F Φ y - ∑ k, (a k * Real.cos (ω k * y) + c k * Real.sin (ω k * y))) ^ 2)
      = fun y => (F Φ y - P Z b S y) ^ 2 := by
    funext y; rw [hP y]
  rw [hfun]
  linarith

end ChebyshevBias.SandwichB

namespace ChebyshevBias

open SandwichB

/-- Iface.B_sandwich from the block L² bound, zero-sum summability, the omega bounds, and the two
abstract interface lemmas A_b2R_iff, A_block_cesaro. -/
theorem sandwich (hL2 : Iface.B_block_L2) (hzs : Iface.B_zero_sums) (hω : Iface.B_omega_bounds)
    (hiff : Iface.A_b2R_iff) (hces : Iface.A_block_cesaro) : Iface.B_sandwich := by
  unfold Iface.B_sandwich
  intro ι _ Z b hon hloc Φ Φs hmono hsand hef
  obtain ⟨C0, hC0⟩ := hef
  obtain ⟨Cω, hCω⟩ := hω
  have hCω0 : 0 ≤ Cω :=
    le_trans (norm_nonneg _) (hCω 1 one_pos le_rfl 0 (by simp) (by simp)).1
  have H : Hyp Z b Φ Φs |C0| Cω :=
    { hon := hon
      hg := fun j => hzs (Z j) (hloc j)
      mono := hmono
      sand := hsand
      C0 := abs_nonneg _
      ef := fun y δ hy hδ hδ1 => ((hC0 y δ hy hδ hδ1).2).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C0)
          (by have : 0 < y := by linarith
              positivity))
      Cω0 := hCω0
      om := fun δ hδ hδ1 s hs hs1 => by
        obtain ⟨h1, h2, h3, h4, _⟩ := hCω δ hδ hδ1 s hs hs1
        exact ⟨h1, h2, h3, h4⟩ }
  choose CB hCB using fun j => hL2 (Z j) (hloc j)
  have hCB' : ∀ j (a : (Z j).carrier → ℂ), Summable (fun ρ => ‖a ρ‖) →
      Summable (fun ρ : (Z j).carrier => ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3)) → ∀ n : ℝ,
        ∫ y in n..(n + 1), ‖zsum (Z j) a y‖ ^ 2
          ≤ |CB j| * ∑' ρ : (Z j).carrier, ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3) := by
    intro j a h1 h2 n
    exact (hCB j a h1 h2 n).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (tsum_nonneg fun ρ => mul_nonneg (sq_nonneg _) (by linarith [one_le_log (ρ : ℂ).im])))
  exact ⟨part_a H _ (fun j => abs_nonneg _) hCB' hiff hces,
    part_b H _ (fun j => abs_nonneg _) hCB', part_c H⟩

end ChebyshevBias
