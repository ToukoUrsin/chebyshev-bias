/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Cheb4/EFDecay.lean — StmtEFDecay (outline §5 (F1), §6 row F0): the Weil explicit
formula for χ₄ for C² test functions k with ‖k‖, ‖k'‖, ‖k''‖ ≤ C e^{-a|u|}, a > 1/2.
Unconditional; no axiom is used.

Proof: cut off k_m(u) = k(u) χ(u/(m+1)) (χ a fixed smooth bump), apply the compact-support explicit
formula Race4.stmtEF to k_m, and let m → ∞ with three dominated convergences:
 * zero side: ‖k̂_m(z)‖ ≤ 2M/(1+|z|²) uniformly in m on |Im z| ≤ 1/2 (two integrations by parts via
   Zeta23.paperFT_deriv_deriv), and Σ m_ρ/(1+|γ_ρ|²) < ∞ (Zeta23 zero_sum_inv_sq_gen + Race4.stmtLocal);
 * prime side: |k_m(±log n)| ≤ C n^{-a}, Σ Λ(n) n^{-1/2-a} < ∞;
 * Γ side: the same Fourier bound and Re ψ(3/4 + ir/2) ≪ log(2+|r|) (Zeta23 digamma_growth_wide).

Main exports (namespace ChebyshevBias.Cheb4):
  stmtEFDecay (hprim) : StmtEFDecay hprim
Helpers (namespace ChebyshevBias.Cheb4.EFDecay): Edec, Edec_integrable, norm_mul_cexp_le,
  norm_paperFT_le_decay, norm_paperFT_le_div_decay, continuous_paperFT_real, kcut, tendsto_kcut,
  tendsto_paperFT_kcut, norm_paperFT_kcut_le, zero_side, prime_side, gamma_side, Gdig, Gdig_continuous,
  Gdig_bound.
-/
import Mathlib
import ChebyshevBias.Cheb4.Defs
import ChebyshevBias.Race4.Chi4

set_option linter.all false

open MeasureTheory Filter Topology

noncomputable section
namespace ChebyshevBias.Cheb4

open ChebyshevBias.Race4 Zeta23 Zeta23.ThmE Zeta23.WeilEF

namespace EFDecay

/-! ### 1. the cut-off -/

/-- smooth bump: 1 on [-1,1], 0 outside (-2,2). -/
def chi0 (u : ℝ) : ℝ := Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u)

lemma chi0_contDiff : ContDiff ℝ 2 chi0 := by
  have h : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  unfold chi0
  exact (h.comp (f := fun u : ℝ => 2 - u) (by fun_prop)).mul
    (h.comp (f := fun u : ℝ => 2 + u) (by fun_prop))

lemma chi0_eq_one {u : ℝ} (hu : |u| ≤ 1) : chi0 u = 1 := by
  have h := abs_le.1 hu
  unfold chi0
  rw [Real.smoothTransition.one_of_one_le (by linarith [h.2]),
    Real.smoothTransition.one_of_one_le (by linarith [h.1]), mul_one]

lemma chi0_eq_zero {u : ℝ} (hu : 2 ≤ |u|) : chi0 u = 0 := by
  unfold chi0
  rcases le_abs.1 hu with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 - u) (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 + u) (by linarith), mul_zero]

lemma chi0_nonneg (u : ℝ) : 0 ≤ chi0 u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma chi0_le_one (u : ℝ) : chi0 u ≤ 1 := by
  unfold chi0
  calc Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u) ≤ 1 * 1 :=
        mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- the bump, complex-valued. -/
def chiC (u : ℝ) : ℂ := ((chi0 u : ℝ) : ℂ)

lemma chiC_contDiff : ContDiff ℝ 2 chiC := Complex.ofRealCLM.contDiff.comp chi0_contDiff

lemma chiC_hasCompactSupport : HasCompactSupport chiC := by
  refine HasCompactSupport.intro (K := Set.Icc (-2) 2) isCompact_Icc ?_
  intro u hu
  rw [Set.mem_Icc, not_and_or] at hu
  have h2 : 2 ≤ |u| := by
    rcases hu with h | h
    · exact le_abs.2 (Or.inr (by linarith [not_le.1 h]))
    · exact le_abs.2 (Or.inl (by linarith [not_le.1 h]))
  unfold chiC
  rw [chi0_eq_zero h2, Complex.ofReal_zero]

lemma chiC_bounds :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, ‖deriv chiC u‖ ≤ B ∧ ‖deriv (deriv chiC) u‖ ≤ B := by
  have h1 : ContDiff ℝ 1 (deriv chiC) := chiC_contDiff.deriv'
  obtain ⟨B1, hB1⟩ := (chiC_contDiff.continuous_deriv (by norm_num)).bounded_above_of_compact_support
    chiC_hasCompactSupport.deriv
  obtain ⟨B2, hB2⟩ := (h1.continuous_deriv le_rfl).bounded_above_of_compact_support
    chiC_hasCompactSupport.deriv.deriv
  refine ⟨max B1 B2, ?_, fun u => ⟨(hB1 u).trans (le_max_left _ _), (hB2 u).trans (le_max_right _ _)⟩⟩
  exact le_trans (le_trans (norm_nonneg _) (hB1 0)) (le_max_left _ _)

/-- the scale 1/(m+1). -/
def sc (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

lemma sc_pos (m : ℕ) : 0 < sc m := by unfold sc; positivity

lemma sc_le_one (m : ℕ) : sc m ≤ 1 := by
  unfold sc
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma abs_sc_mul (m : ℕ) (u : ℝ) : |sc m * u| = |u| / ((m : ℝ) + 1) := by
  rw [abs_mul, abs_of_pos (sc_pos m)]; unfold sc; ring

/-- the cut-off χ(u/(m+1)). -/
def cutC (m : ℕ) (u : ℝ) : ℂ := chiC (sc m * u)

lemma cutC_contDiff (m : ℕ) : ContDiff ℝ 2 (cutC m) := by
  unfold cutC
  exact chiC_contDiff.comp (f := fun u : ℝ => sc m * u) (by fun_prop)

lemma norm_cutC_le (m : ℕ) (u : ℝ) : ‖cutC m u‖ ≤ 1 := by
  unfold cutC chiC
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (chi0_nonneg _)]
  exact chi0_le_one _

lemma cutC_eq_one {m : ℕ} {u : ℝ} (h : |u| ≤ (m : ℝ) + 1) : cutC m u = 1 := by
  have h1 : |sc m * u| ≤ 1 := by
    rw [abs_sc_mul, div_le_one (by positivity)]; exact h
  unfold cutC chiC
  rw [chi0_eq_one h1, Complex.ofReal_one]

lemma cutC_hasCompactSupport (m : ℕ) : HasCompactSupport (cutC m) := by
  refine HasCompactSupport.intro
    (K := Set.Icc (-(2 * ((m : ℝ) + 1))) (2 * ((m : ℝ) + 1))) isCompact_Icc ?_
  intro u hu
  rw [Set.mem_Icc, not_and_or] at hu
  have h2 : 2 * ((m : ℝ) + 1) ≤ |u| := by
    rcases hu with h | h
    · exact le_abs.2 (Or.inr (by linarith [not_le.1 h]))
    · exact le_abs.2 (Or.inl (by linarith [not_le.1 h]))
  have h3 : 2 ≤ |sc m * u| := by
    rw [abs_sc_mul, le_div_iff₀ (by positivity)]; exact h2
  unfold cutC chiC
  rw [chi0_eq_zero h3, Complex.ofReal_zero]

lemma deriv_cutC (m : ℕ) (u : ℝ) : deriv (cutC m) u = sc m • deriv chiC (sc m * u) :=
  deriv_comp_mul_left (sc m) chiC u

lemma deriv2_cutC (m : ℕ) (u : ℝ) :
    deriv (deriv (cutC m)) u = sc m • (sc m • deriv (deriv chiC) (sc m * u)) := by
  have hfun : deriv (cutC m) = fun x => (sc m • deriv chiC) (sc m * x) :=
    funext (fun x => deriv_cutC m x)
  have h := deriv_comp_mul_left (sc m) (sc m • deriv chiC) u
  have hc1 : ContDiff ℝ 1 (deriv chiC) := chiC_contDiff.deriv'
  have hd : DifferentiableAt ℝ (deriv chiC) (sc m * u) := (hc1.differentiable (by norm_num)) _
  rw [deriv_const_smul (sc m) hd] at h
  rw [hfun]
  exact h

lemma norm_deriv_cutC_le {B : ℝ}
    (hB : ∀ u : ℝ, ‖deriv chiC u‖ ≤ B ∧ ‖deriv (deriv chiC) u‖ ≤ B) (m : ℕ) (u : ℝ) :
    ‖deriv (cutC m) u‖ ≤ B ∧ ‖deriv (deriv (cutC m)) u‖ ≤ B := by
  have h0 := (sc_pos m).le
  have h1 := sc_le_one m
  constructor
  · rw [deriv_cutC, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    calc sc m * ‖deriv chiC (sc m * u)‖ ≤ 1 * B :=
          mul_le_mul h1 (hB _).1 (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  · rw [deriv2_cutC, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    calc sc m * (sc m * ‖deriv (deriv chiC) (sc m * u)‖) ≤ 1 * (1 * B) :=
          mul_le_mul h1 (mul_le_mul h1 (hB _).2 (norm_nonneg _) zero_le_one)
            (mul_nonneg h0 (norm_nonneg _)) zero_le_one
      _ = B := by ring

/-! ### 2. Fourier bounds under exponential decay -/

/-- the majorant e^{-b|u|}. -/
def Edec (b u : ℝ) : ℝ := Real.exp (-b * |u|)

lemma Edec_integrable {b : ℝ} (hb : 0 < b) : Integrable (Edec b) := by
  have h1 : IntegrableOn (Edec b) (Set.Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 hb).congr_fun (fun u hu => ?_) measurableSet_Ioi
    show Real.exp (-b * u) = Real.exp (-b * |u|)
    rw [abs_of_pos (Set.mem_Ioi.1 hu)]
  have h2 : IntegrableOn (Edec b) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic hb 0).congr_fun (fun u hu => ?_) measurableSet_Iic
    show Real.exp (b * u) = Real.exp (-b * |u|)
    rw [abs_of_nonpos (Set.mem_Iic.1 hu)]
    congr 1; ring
  have h := h2.union h1
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at h

lemma norm_cexp_le {z : ℂ} (hz : |z.im| ≤ 1 / 2) (u : ℝ) :
    ‖Complex.exp (Complex.I * z * (u : ℂ))‖ ≤ Real.exp (|u| / 2) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have h0 : (Complex.I * z * (u : ℂ)).re = -(z.im * u) := by simp
  rw [h0]
  have h1 : |z.im * u| ≤ 1 / 2 * |u| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  linarith [neg_abs_le (z.im * u)]

lemma norm_mul_cexp_le {g : ℝ → ℂ} {a D : ℝ} (hg : ∀ u, ‖g u‖ ≤ D * Edec a u) {z : ℂ}
    (hz : |z.im| ≤ 1 / 2) (u : ℝ) :
    ‖g u * Complex.exp (Complex.I * z * (u : ℂ))‖ ≤ D * Edec (a - 1 / 2) u := by
  rw [norm_mul]
  have h1 := norm_cexp_le hz u
  have h2 := hg u
  have h3 : D * Edec a u * Real.exp (|u| / 2) = D * Edec (a - 1 / 2) u := by
    unfold Edec; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [← h3]
  exact mul_le_mul h2 h1 (norm_nonneg _) ((norm_nonneg _).trans h2)

/-- ‖ĝ(z)‖ ≤ D ∫ e^{-(a-1/2)|u|} du on the closed strip |Im z| ≤ 1/2. -/
lemma norm_paperFT_le_decay {g : ℝ → ℂ} {a D : ℝ} (ha : 1 / 2 < a)
    (hg : ∀ u, ‖g u‖ ≤ D * Edec a u) {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    ‖paperFT g z‖ ≤ D * ∫ u, Edec (a - 1 / 2) u := by
  unfold paperFT
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((Edec_integrable (by linarith)).const_mul D)
    (Eventually.of_forall (norm_mul_cexp_le hg hz))

/-- two integrations by parts: ‖ĝ(z)‖ ≤ 2DJ/(1+|z|²) for compactly supported C² g. -/
lemma norm_paperFT_le_div_decay {g : ℝ → ℂ} {a D : ℝ} (ha : 1 / 2 < a) (hg2 : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) (h0 : ∀ u, ‖g u‖ ≤ D * Edec a u)
    (h2 : ∀ u, ‖deriv (deriv g) u‖ ≤ D * Edec a u) {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    ‖paperFT g z‖ ≤ 2 * (D * ∫ u, Edec (a - 1 / 2) u) / (1 + Complex.normSq z) := by
  have hA := norm_paperFT_le_decay ha h0 hz
  have hB := norm_paperFT_le_decay ha h2 hz
  rw [paperFT_deriv_deriv hg2 hgc, norm_mul, norm_neg, norm_pow] at hB
  rw [le_div_iff₀ (by linarith [Complex.normSq_nonneg z]), Complex.normSq_eq_norm_sq]
  nlinarith

lemma continuous_paperFT_real {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (fun r : ℝ => paperFT f (r : ℂ)) := by
  unfold paperFT
  refine continuous_of_dominated (bound := fun u => ‖f u‖) (fun r => ?_) (fun r => ?_) hf.norm ?_
  · exact hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · refine Eventually.of_forall fun u => ?_
    rw [norm_mul, Complex.norm_exp]
    have h0 : (Complex.I * (r : ℂ) * (u : ℂ)).re = 0 := by simp
    rw [h0, Real.exp_zero, mul_one]
  · exact Eventually.of_forall fun u => by fun_prop

/-! ### 3. the truncated test functions -/

/-- k_m = k · χ(·/(m+1)). -/
def kcut (k : ℝ → ℂ) (m : ℕ) (u : ℝ) : ℂ := k u * cutC m u

lemma kcut_contDiff {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (m : ℕ) : ContDiff ℝ 2 (kcut k m) := by
  unfold kcut
  exact hk.mul (cutC_contDiff m)

lemma kcut_continuous {k : ℝ → ℂ} (hk : Continuous k) (m : ℕ) : Continuous (kcut k m) := by
  unfold kcut
  exact hk.mul (cutC_contDiff m).continuous

lemma kcut_hasCompactSupport (k : ℝ → ℂ) (m : ℕ) : HasCompactSupport (kcut k m) := by
  have h : HasCompactSupport (k * cutC m) := (cutC_hasCompactSupport m).mul_left
  exact h

lemma norm_kcut_le (k : ℝ → ℂ) (m : ℕ) (u : ℝ) : ‖kcut k m u‖ ≤ ‖k u‖ := by
  unfold kcut
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_cutC_le m u)

lemma kcut_eq {k : ℝ → ℂ} {m : ℕ} {u : ℝ} (h : |u| ≤ (m : ℝ) + 1) : kcut k m u = k u := by
  unfold kcut; rw [cutC_eq_one h, mul_one]

lemma tendsto_kcut (k : ℝ → ℂ) (u : ℝ) : Tendsto (fun m : ℕ => kcut k m u) atTop (𝓝 (k u)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|u|⌉₊] with m hm
  refine (kcut_eq ?_).symm
  have h1 : |u| ≤ (⌈|u|⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈|u|⌉₊ : ℝ) ≤ m := by exact_mod_cast hm
  linarith

lemma deriv2_mul {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (u : ℝ) :
    deriv (deriv (fun x => f x * g x)) u
      = deriv (deriv f) u * g u + 2 * (deriv f u * deriv g u) + f u * deriv (deriv g) u := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf1' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hg1' : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hf1 : Differentiable ℝ (deriv f) := hf1'.differentiable (by norm_num)
  have hg1 : Differentiable ℝ (deriv g) := hg1'.differentiable (by norm_num)
  have h1 : deriv (fun x => f x * g x) = fun x => deriv f x * g x + f x * deriv g x := by
    funext x
    exact deriv_fun_mul (hfd x) (hgd x)
  have e1 : DifferentiableAt ℝ (fun x => deriv f x * g x) u := (hf1 u).mul (hgd u)
  have e2 : DifferentiableAt ℝ (fun x => f x * deriv g x) u := (hfd u).mul (hg1 u)
  rw [h1, deriv_fun_add e1 e2, deriv_fun_mul (hf1 u) (hgd u), deriv_fun_mul (hfd u) (hg1 u)]
  ring

lemma norm_kcut_le_D {k : ℝ → ℂ} {a C B : ℝ} (hB0 : 0 ≤ B) (hb : ∀ u : ℝ, ‖k u‖ ≤ C * Edec a u)
    (m : ℕ) (u : ℝ) : ‖kcut k m u‖ ≤ (C * (1 + 3 * B)) * Edec a u := by
  have h1 := (norm_kcut_le k m u).trans (hb u)
  have hX : 0 ≤ C * Edec a u := (norm_nonneg _).trans (hb u)
  have h2 : C * (1 + 3 * B) * Edec a u = C * Edec a u + 3 * B * (C * Edec a u) := by ring
  rw [h2]
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hB0) hX]

lemma norm_deriv2_kcut_le {k : ℝ → ℂ} {a C B : ℝ} (hk : ContDiff ℝ 2 k)
    (hB : ∀ u : ℝ, ‖deriv chiC u‖ ≤ B ∧ ‖deriv (deriv chiC) u‖ ≤ B)
    (hb : ∀ u : ℝ, ‖k u‖ ≤ C * Edec a u ∧ ‖deriv k u‖ ≤ C * Edec a u
      ∧ ‖deriv (deriv k) u‖ ≤ C * Edec a u) (m : ℕ) (u : ℝ) :
    ‖deriv (deriv (kcut k m)) u‖ ≤ (C * (1 + 3 * B)) * Edec a u := by
  have h := deriv2_mul hk (cutC_contDiff m) u
  have hc := norm_deriv_cutC_le hB m u
  have h1 := norm_cutC_le m u
  obtain ⟨b0, b1, b2⟩ := hb u
  have hX : 0 ≤ C * Edec a u := (norm_nonneg _).trans b0
  have hrw : deriv (deriv (kcut k m)) u = deriv (deriv (fun x => k x * cutC m x)) u := rfl
  rw [hrw, h]
  have t1 := mul_le_mul b2 h1 (norm_nonneg _) hX
  have t2 := mul_le_mul b1 hc.1 (norm_nonneg _) hX
  have t3 := mul_le_mul b0 hc.2 (norm_nonneg _) hX
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  calc ‖deriv (deriv k) u * cutC m u + 2 * (deriv k u * deriv (cutC m) u)
          + k u * deriv (deriv (cutC m)) u‖
      ≤ ‖deriv (deriv k) u * cutC m u‖ + ‖2 * (deriv k u * deriv (cutC m) u)‖
          + ‖k u * deriv (deriv (cutC m)) u‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C * Edec a u * 1 + 2 * (C * Edec a u * B) + C * Edec a u * B := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, h2]
        linarith
    _ = (C * (1 + 3 * B)) * Edec a u := by ring

/-- the uniform Fourier bound for the truncations. -/
lemma norm_paperFT_kcut_le {k : ℝ → ℂ} {a C B : ℝ} (hk : ContDiff ℝ 2 k) (ha : 1 / 2 < a)
    (hB0 : 0 ≤ B) (hB : ∀ u : ℝ, ‖deriv chiC u‖ ≤ B ∧ ‖deriv (deriv chiC) u‖ ≤ B)
    (hb : ∀ u : ℝ, ‖k u‖ ≤ C * Edec a u ∧ ‖deriv k u‖ ≤ C * Edec a u
      ∧ ‖deriv (deriv k) u‖ ≤ C * Edec a u) (m : ℕ) {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    ‖paperFT (kcut k m) z‖
      ≤ 2 * (C * (1 + 3 * B) * ∫ u, Edec (a - 1 / 2) u) / (1 + Complex.normSq z) :=
  norm_paperFT_le_div_decay ha (kcut_contDiff hk m) (kcut_hasCompactSupport k m)
    (norm_kcut_le_D hB0 (fun u => (hb u).1) m) (norm_deriv2_kcut_le hk hB hb m) hz

lemma M_nonneg {k : ℝ → ℂ} {a C B : ℝ} (ha : 1 / 2 < a) (hB0 : 0 ≤ B)
    (hb : ∀ u : ℝ, ‖k u‖ ≤ C * Edec a u) : 0 ≤ C * (1 + 3 * B) * ∫ u, Edec (a - 1 / 2) u :=
  (norm_nonneg _).trans (norm_paperFT_le_decay (z := 0) ha (norm_kcut_le_D hB0 hb 0) (by simp))

/-- k̂_m(z) → k̂(z) on the closed strip. -/
lemma tendsto_paperFT_kcut {k : ℝ → ℂ} {a C : ℝ} (hk : Continuous k) (ha : 1 / 2 < a)
    (hb : ∀ u : ℝ, ‖k u‖ ≤ C * Edec a u) {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    Tendsto (fun m : ℕ => paperFT (kcut k m) z) atTop (𝓝 (paperFT k z)) := by
  unfold paperFT
  refine tendsto_integral_of_dominated_convergence (fun u => C * Edec (a - 1 / 2) u) (fun m => ?_)
    ((Edec_integrable (by linarith)).const_mul C) (fun m => Eventually.of_forall (fun u => ?_))
    (Eventually.of_forall (fun u => ?_))
  · exact ((kcut_continuous hk m).mul
      (by fun_prop : Continuous fun u : ℝ => Complex.exp (Complex.I * z * (u : ℂ)))).aestronglyMeasurable
  · exact norm_mul_cexp_le (g := kcut k m) (fun v => (norm_kcut_le k m v).trans (hb v)) hz u
  · exact (tendsto_kcut k u).mul_const _

/-! ### 4. the zero side -/

lemma zero_side (hprim : chi4.IsPrimitive) {k : ℝ → ℂ} {a C B : ℝ} (hk : ContDiff ℝ 2 k)
    (ha : 1 / 2 < a) (hB0 : 0 ≤ B)
    (hB : ∀ u : ℝ, ‖deriv chiC u‖ ≤ B ∧ ‖deriv (deriv chiC) u‖ ≤ B)
    (hb : ∀ u : ℝ, ‖k u‖ ≤ C * Edec a u ∧ ‖deriv k u‖ ≤ C * Edec a u
      ∧ ‖deriv (deriv k) u‖ ≤ C * Edec a u) :
    Summable (fun ρ : (Z4 hprim).carrier => ((Z4 hprim).mult ρ : ℂ) * paperFT k (gammaOf ρ)) ∧
    Tendsto (fun m : ℕ => ∑' ρ : (Z4 hprim).carrier,
        ((Z4 hprim).mult ρ : ℂ) * paperFT (kcut k m) (gammaOf ρ)) atTop
      (𝓝 (∑' ρ : (Z4 hprim).carrier, ((Z4 hprim).mult ρ : ℂ) * paperFT k (gammaOf ρ))) := by
  obtain ⟨A₀, hA₀, hl⟩ := Race4.stmtLocal hprim
  have hS := zero_sum_inv_sq_gen (Z4 hprim) hA₀ hl
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C * (1 + 3 * B) * ∫ u, Edec (a - 1 / 2) u := ⟨_, rfl⟩
  have hbound : Summable (fun ρ : (Z4 hprim).carrier =>
      2 * M * (((Z4 hprim).mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ)))) := hS.mul_left _
  have hz : ∀ ρ : (Z4 hprim).carrier, |(gammaOf (ρ : ℂ)).im| ≤ 1 / 2 :=
    fun ρ => abs_gammaOf_im_le ((Z4 hprim).strip ρ ρ.2)
  have hle : ∀ (m : ℕ) (ρ : (Z4 hprim).carrier),
      ‖((Z4 hprim).mult ρ : ℂ) * paperFT (kcut k m) (gammaOf ρ)‖
        ≤ 2 * M * (((Z4 hprim).mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))) := by
    intro m ρ
    have h := norm_paperFT_kcut_le hk ha hB0 hB hb m (hz ρ)
    rw [← hM] at h
    rw [norm_mul, Complex.norm_natCast]
    calc ((Z4 hprim).mult ρ : ℝ) * ‖paperFT (kcut k m) (gammaOf ρ)‖
        ≤ ((Z4 hprim).mult ρ : ℝ) * (2 * M / (1 + Complex.normSq (gammaOf ρ))) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = 2 * M * (((Z4 hprim).mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))) := by ring
  have hlim : ∀ ρ : (Z4 hprim).carrier,
      Tendsto (fun m : ℕ => ((Z4 hprim).mult ρ : ℂ) * paperFT (kcut k m) (gammaOf ρ)) atTop
        (𝓝 (((Z4 hprim).mult ρ : ℂ) * paperFT k (gammaOf ρ))) :=
    fun ρ => (tendsto_paperFT_kcut hk.continuous ha (fun u => (hb u).1) (hz ρ)).const_mul _
  refine ⟨?_, tendsto_tsum_of_dominated_convergence
    (f := fun (m : ℕ) (ρ : (Z4 hprim).carrier) =>
      ((Z4 hprim).mult ρ : ℂ) * paperFT (kcut k m) (gammaOf ρ))
    hbound hlim (Eventually.of_forall hle)⟩
  refine Summable.of_norm_bounded hbound (fun ρ => ?_)
  exact le_of_tendsto (tendsto_norm.comp (hlim ρ)) (Eventually.of_forall (fun m => hle m ρ))

/-! ### 5. the prime side -/

lemma prime_side {k : ℝ → ℂ} {a C : ℝ} (ha : 1 / 2 < a) (hb : ∀ u : ℝ, ‖k u‖ ≤ C * Edec a u)
    (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    Tendsto (fun m : ℕ => ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (c n * kcut k m (Real.log n) + (starRingEnd ℂ) (c n) * kcut k m (-Real.log n))) atTop
      (𝓝 (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (c n * k (Real.log n) + (starRingEnd ℂ) (c n) * k (-Real.log n)))) := by
  have hs0 : Summable (LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
      (((1 / 2 + a : ℝ)) : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by rw [Complex.ofReal_re]; linarith)
  have hs := (hs0.norm).mul_left (2 * C)
  refine tendsto_tsum_of_dominated_convergence
    (f := fun (m : ℕ) (n : ℕ) => ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (c n * kcut k m (Real.log n) + (starRingEnd ℂ) (c n) * kcut k m (-Real.log n)))
    hs (fun n => ?_) (Eventually.of_forall (fun m n => ?_))
  · exact (((tendsto_kcut k _).const_mul _).add ((tendsto_kcut k _).const_mul _)).const_mul _
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hx : (0 : ℝ) < n := by exact_mod_cast hn
      have hL : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (a * Real.log n) := ⟨_, rfl⟩
      have hpow : (n : ℝ) ^ (1 / 2 + a) = Real.sqrt n * e := by
        rw [Real.rpow_add hx, ← Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, mul_comm (Real.log _), he]
      have hE1 : Edec a (Real.log n) = e⁻¹ := by
        unfold Edec; rw [abs_of_nonneg hL, he, ← Real.exp_neg]; congr 1; ring
      have hE2 : Edec a (-Real.log n) = e⁻¹ := by
        unfold Edec; rw [abs_neg, abs_of_nonneg hL, he, ← Real.exp_neg]; congr 1; ring
      have k1 : ‖kcut k m (Real.log n)‖ ≤ C * e⁻¹ := by
        rw [← hE1]; exact (norm_kcut_le _ _ _).trans (hb _)
      have k2 : ‖kcut k m (-Real.log n)‖ ≤ C * e⁻¹ := by
        rw [← hE2]; exact (norm_kcut_le _ _ _).trans (hb _)
      have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt n :=
        div_nonneg hΛ0 (Real.sqrt_nonneg _)
      have tgt : ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
          (((1 / 2 + a : ℝ)) : ℂ) n‖ = ArithmeticFunction.vonMangoldt n / (Real.sqrt n * e) := by
        rw [LSeries.norm_term_eq, if_neg hn.ne', Complex.ofReal_re, hpow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hΛ0]
      have hin : ‖c n * kcut k m (Real.log n) + (starRingEnd ℂ) (c n) * kcut k m (-Real.log n)‖
          ≤ 2 * (C * e⁻¹) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_conj]
        have t1 := mul_le_mul (hc n) k1 (norm_nonneg _) zero_le_one
        have t2 := mul_le_mul (hc n) k2 (norm_nonneg _) zero_le_one
        linarith
      show ‖((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
          * (c n * kcut k m (Real.log n) + (starRingEnd ℂ) (c n) * kcut k m (-Real.log n))‖
        ≤ 2 * C * ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
          (((1 / 2 + a : ℝ)) : ℂ) n‖
      rw [tgt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ]
      calc ArithmeticFunction.vonMangoldt n / Real.sqrt n
            * ‖c n * kcut k m (Real.log n) + (starRingEnd ℂ) (c n) * kcut k m (-Real.log n)‖
          ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt n * (2 * (C * e⁻¹)) :=
            mul_le_mul_of_nonneg_left hin hΛ
        _ = 2 * C * (ArithmeticFunction.vonMangoldt n / (Real.sqrt n * e)) := by
            simp only [div_eq_mul_inv, mul_inv]; ring

/-! ### 6. the Γ side -/

lemma gamma_side {k : ℝ → ℂ} {a C B : ℝ} (hk : ContDiff ℝ 2 k) (ha : 1 / 2 < a) (hB0 : 0 ≤ B)
    (hB : ∀ u : ℝ, ‖deriv chiC u‖ ≤ B ∧ ‖deriv (deriv chiC) u‖ ≤ B)
    (hb : ∀ u : ℝ, ‖k u‖ ≤ C * Edec a u ∧ ‖deriv k u‖ ≤ C * Edec a u
      ∧ ‖deriv (deriv k) u‖ ≤ C * Edec a u)
    {G : ℝ → ℝ} (hG : Continuous G) {K : ℝ} (hGb : ∀ r : ℝ, |G r| ≤ K * (1 + |r|) ^ ((1 : ℝ) / 2)) :
    Tendsto (fun m : ℕ => ∫ r : ℝ, paperFT (kcut k m) (r : ℂ) * ((G r : ℝ) : ℂ)) atTop
      (𝓝 (∫ r : ℝ, paperFT k (r : ℂ) * ((G r : ℝ) : ℂ))) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C * (1 + 3 * B) * ∫ u, Edec (a - 1 / 2) u := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact M_nonneg ha hB0 (fun u => (hb u).1)
  have hint : Integrable (fun r : ℝ => (4 * M * K) * (1 + ‖r‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
      (by rw [Module.finrank_self]; norm_num)).const_mul _
  have hz0 : ∀ r : ℝ, |((r : ℂ)).im| ≤ 1 / 2 := by
    intro r; rw [Complex.ofReal_im, abs_zero]; norm_num
  refine tendsto_integral_of_dominated_convergence _ (fun m => ?_) hint
    (fun m => Eventually.of_forall (fun r => ?_)) (Eventually.of_forall (fun r => ?_))
  · exact ((continuous_paperFT_real ((kcut_continuous hk.continuous m).integrable_of_hasCompactSupport
      (kcut_hasCompactSupport k m))).mul (Complex.continuous_ofReal.comp hG)).aestronglyMeasurable
  · have h := norm_paperFT_kcut_le hk ha hB0 hB hb m (hz0 r)
    rw [← hM, Complex.normSq_ofReal] at h
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + |r| := ⟨_, rfl⟩
    have ht1 : 1 ≤ t := by rw [ht]; linarith [abs_nonneg r]
    have ht0 : 0 < t := by linarith
    have hg := hGb r
    rw [← ht] at hg
    have hrp : t ^ (-(3 / 2 : ℝ)) = t ^ ((1 : ℝ) / 2) / t ^ 2 := by
      rw [show (-(3 / 2 : ℝ)) = 1 / 2 - 2 by norm_num, Real.rpow_sub ht0, Real.rpow_two]
    have hKs : 0 ≤ K * t ^ ((1 : ℝ) / 2) := (abs_nonneg _).trans hg
    have hr2 : 0 < 1 + r * r := by nlinarith [mul_self_nonneg r]
    have e1 : 1 / (1 + r * r) ≤ 2 / t ^ 2 := by
      rw [div_le_div_iff₀ hr2 (by positivity), ht]
      nlinarith [sq_abs r, sq_nonneg (|r| - 1)]
    show ‖paperFT (kcut k m) (r : ℂ) * ((G r : ℝ) : ℂ)‖ ≤ 4 * M * K * (1 + |r|) ^ (-(3 / 2 : ℝ))
    rw [← ht, hrp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖paperFT (kcut k m) (r : ℂ)‖ * |G r|
        ≤ (2 * M / (1 + r * r)) * (K * t ^ ((1 : ℝ) / 2)) :=
          mul_le_mul h hg (abs_nonneg _) (div_nonneg (by linarith) hr2.le)
      _ = (2 * M * (K * t ^ ((1 : ℝ) / 2))) * (1 / (1 + r * r)) := by ring
      _ ≤ (2 * M * (K * t ^ ((1 : ℝ) / 2))) * (2 / t ^ 2) :=
          mul_le_mul_of_nonneg_left e1 (mul_nonneg (by linarith) hKs)
      _ = 4 * M * K * (t ^ ((1 : ℝ) / 2) / t ^ 2) := by ring
  · exact (tendsto_paperFT_kcut hk.continuous ha (fun u => (hb u).1) (hz0 r)).mul_const _

/-- the Γ-factor weight of literatureRHSchi 1 4. -/
def Gdig (r : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + ((1 : ℕ) : ℂ) / 2 + Complex.I * (r : ℂ) / 2)).re
    + Real.log (((4 : ℕ) : ℝ) / Real.pi)

lemma Gdig_arg_re (r : ℝ) :
    (1 / 4 + ((1 : ℕ) : ℂ) / 2 + Complex.I * (r : ℂ) / 2).re = 3 / 4 := by
  simp <;> norm_num

lemma Gdig_arg_im (r : ℝ) :
    (1 / 4 + ((1 : ℕ) : ℂ) / 2 + Complex.I * (r : ℂ) / 2).im = r / 2 := by
  simp <;> norm_num

lemma Gdig_continuous : Continuous Gdig := by
  have hw : Continuous (fun r : ℝ => (1 / 4 + ((1 : ℕ) : ℂ) / 2 + Complex.I * (r : ℂ) / 2)) := by
    fun_prop
  have hd : Continuous (fun r : ℝ =>
      Complex.digamma (1 / 4 + ((1 : ℕ) : ℂ) / 2 + Complex.I * (r : ℂ) / 2)) := by
    refine continuous_iff_continuousAt.2 (fun r => ?_)
    have h1 : ContinuousAt Complex.digamma (1 / 4 + ((1 : ℕ) : ℂ) / 2 + Complex.I * (r : ℂ) / 2) :=
      (Zeta23.ThmE.GammaChi.analyticAt_digamma' (by rw [Gdig_arg_re]; norm_num)).continuousAt
    exact ContinuousAt.comp (g := Complex.digamma)
      (f := fun r : ℝ => (1 / 4 + ((1 : ℕ) : ℂ) / 2 + Complex.I * (r : ℂ) / 2)) h1 hw.continuousAt
  unfold Gdig
  exact (Complex.continuous_re.comp hd).add continuous_const

lemma Gdig_bound : ∃ K : ℝ, ∀ r : ℝ, |Gdig r| ≤ K * (1 + |r|) ^ ((1 : ℝ) / 2) := by
  obtain ⟨Cg, hCg, hg⟩ := Zeta23.ThmE.digamma_growth_wide
  refine ⟨3 * Cg + |Real.log (((4 : ℕ) : ℝ) / Real.pi)|, fun r => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = 1 / 4 + ((1 : ℕ) : ℂ) / 2 + Complex.I * (r : ℂ) / 2 := ⟨_, rfl⟩
  have hre : w.re = 3 / 4 := by rw [hw]; exact Gdig_arg_re r
  have him : w.im = r / 2 := by rw [hw]; exact Gdig_arg_im r
  have h1 := hg w (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  rw [him] at h1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + |r| := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by rw [ht]; linarith [abs_nonneg r]
  have hs : 1 ≤ t ^ ((1 : ℝ) / 2) := Real.one_le_rpow ht1 (by norm_num)
  have hlog : Real.log (2 + |r / 2|) ≤ 3 * t ^ ((1 : ℝ) / 2) := by
    have h2 : 2 + |r / 2| ≤ 2 * t := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ht]; linarith [abs_nonneg r]
    have h3 : Real.log (2 + |r / 2|) ≤ Real.log (2 * t) :=
      Real.log_le_log (by positivity) h2
    have h4 : Real.log (2 * t) = Real.log 2 + Real.log t :=
      Real.log_mul (by norm_num) (by linarith)
    have h5 : Real.log t ≤ t ^ ((1 : ℝ) / 2) / (1 / 2) :=
      Real.log_le_rpow_div (by linarith) (by norm_num)
    have h6 := Real.log_two_lt_d9
    have h7 : t ^ ((1 : ℝ) / 2) / (1 / 2) = 2 * t ^ ((1 : ℝ) / 2) := by ring
    linarith
  have hre2 : |(Complex.digamma w).re| ≤ ‖Complex.digamma w‖ := Complex.abs_re_le_norm _
  unfold Gdig
  rw [← hw, ← ht]
  calc |(Complex.digamma w).re + Real.log (((4 : ℕ) : ℝ) / Real.pi)|
      ≤ |(Complex.digamma w).re| + |Real.log (((4 : ℕ) : ℝ) / Real.pi)| := abs_add_le _ _
    _ ≤ Cg * (3 * t ^ ((1 : ℝ) / 2))
          + |Real.log (((4 : ℕ) : ℝ) / Real.pi)| * t ^ ((1 : ℝ) / 2) := by
        have a1 := mul_le_mul_of_nonneg_left hlog hCg.le
        have a2 := mul_le_mul_of_nonneg_left hs (abs_nonneg (Real.log (((4 : ℕ) : ℝ) / Real.pi)))
        linarith
    _ = (3 * Cg + |Real.log (((4 : ℕ) : ℝ) / Real.pi)|) * t ^ ((1 : ℝ) / 2) := by ring

end EFDecay

/-- **Weil explicit formula for χ₄, exponentially decaying C² tests** (StmtEFDecay). -/
theorem stmtEFDecay (hprim : chi4.IsPrimitive) : StmtEFDecay hprim := by
  intro k hk hdec
  obtain ⟨a, C, ha, hb⟩ := hdec
  obtain ⟨B, hB0, hB⟩ := EFDecay.chiC_bounds
  have hb' : ∀ u : ℝ, ‖k u‖ ≤ C * EFDecay.Edec a u ∧ ‖deriv k u‖ ≤ C * EFDecay.Edec a u
      ∧ ‖deriv (deriv k) u‖ ≤ C * EFDecay.Edec a u := hb
  obtain ⟨hsum, hT1⟩ := EFDecay.zero_side hprim hk ha hB0 hB hb'
  refine ⟨hsum, ?_⟩
  have hT2 := EFDecay.prime_side ha (fun u => (hb' u).1) (coeff chi4)
    (fun n => DirichletCharacter.norm_le_one chi4 _)
  obtain ⟨K, hGb⟩ := EFDecay.Gdig_bound
  have hT3 := EFDecay.gamma_side hk ha hB0 hB hb' EFDecay.Gdig_continuous hGb
  have hEF := Race4.stmtEF hprim
  have hm : ∀ m : ℕ, ∑' ρ : (Z4 hprim).carrier,
      ((Z4 hprim).mult ρ : ℂ) * paperFT (EFDecay.kcut k m) (gammaOf ρ)
        = literatureRHSchi 1 4 (coeff chi4) (EFDecay.kcut k m) :=
    fun m => (hEF _ (EFDecay.kcut_contDiff hk m) (EFDecay.kcut_hasCompactSupport k m)).2
  refine tendsto_nhds_unique hT1 ?_
  have h := hT2.neg.add (hT3.const_mul (1 / (2 * Real.pi) : ℂ))
  refine Tendsto.congr (fun m => ?_) h
  rw [hm m]
  rfl

end ChebyshevBias.Cheb4

#print axioms ChebyshevBias.Cheb4.stmtEFDecay
