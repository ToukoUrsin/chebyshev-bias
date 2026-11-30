/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Cheb4/Kernel.lean — (F5) removing the log weight with a positive kernel (outline §5 (F5)).

Main results (namespace ChebyshevBias.Cheb4):
  stmtKernelId : StmtKernelId     chebSum x = ∫_{w>0} ∫_{t>0} t^(w-1)/Γ(w) · chebT (1/(t+1/x)) dt dw   (x > 0)
  stmtKernel   : StmtKernel       (∃ c C, 0 < c ∧ ∀ y > 0, chebT y ≤ C − c√y) → ChebAssertion
Helpers (namespace ChebyshevBias.Cheb4.Kernel):
  dser, dser_bound, dser_continuousOn, dser_mellin (general exponential series Σ c_i e^{-λ_i u}),
  cT, summable_cT, chebT_eq, G, inner_id, outer_id, T_bound, G_le, G_bound_all, G_bound_mid, chebSum_le.
Unconditional: no axiom is used.
-/
import ChebyshevBias.Cheb4.Basic

set_option linter.all false

open MeasureTheory Filter Topology Set

noncomputable section
namespace ChebyshevBias.Cheb4
namespace Kernel

/-! ## general exponential series Φ(u) = Σ_i c_i e^{-λ_i u} -/

/-- Φ(u) = Σ_i c_i e^{-λ_i u}. -/
def dser {ι : Type} (c lam : ι → ℝ) (u : ℝ) : ℝ := ∑' i, c i * Real.exp (-(lam i * u))

theorem dser_bound {ι : Type} {c lam : ι → ℝ} {l0 : ℝ} (hc : Summable fun i => |c i|)
    (hl : ∀ i, l0 ≤ lam i) {u : ℝ} (hu : 0 ≤ u) :
    |dser c lam u| ≤ (∑' i, |c i|) * Real.exp (-(l0 * u)) := by
  unfold dser
  rw [← Real.norm_eq_abs, ← tsum_mul_right]
  refine tsum_of_norm_bounded (hc.mul_right _).hasSum (fun i => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
  have := mul_le_mul_of_nonneg_right (hl i) hu
  linarith

theorem dser_continuousOn {ι : Type} {c lam : ι → ℝ} (hc : Summable fun i => |c i|)
    (hl : ∀ i, 0 ≤ lam i) : ContinuousOn (dser c lam) (Ici 0) := by
  show ContinuousOn (fun u : ℝ => ∑' i, c i * Real.exp (-(lam i * u))) (Ici 0)
  refine continuousOn_tsum (u := fun i => |c i|) (fun i => ?_) hc (fun i u hu => ?_)
  · exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).continuousOn
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have := mul_nonneg (hl i) (show (0 : ℝ) ≤ u from hu)
    linarith

theorem rpow_exp_integrable {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (w - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  by_contra hni
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi hw hr
  rw [integral_undef hni] at h1
  have : 0 < (1 / r) ^ w * Real.Gamma w :=
    mul_pos (Real.rpow_pos_of_pos (one_div_pos.2 hr) _) (Real.Gamma_pos_of_pos hw)
  linarith

/-- Mellin transform of the series, termwise: ∫₀^∞ t^{w-1} Φ(t) dt = Γ(w) Σ c_i λ_i^{-w}. -/
theorem dser_mellin {ι : Type} [Countable ι] {c lam : ι → ℝ} {l0 : ℝ}
    (hc : Summable fun i => |c i|) (hl : ∀ i, l0 ≤ lam i) (hl0 : 0 < l0) {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun t : ℝ => t ^ (w - 1) * dser c lam t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), t ^ (w - 1) * dser c lam t
      = Real.Gamma w * ∑' i, c i * (1 / lam i) ^ w := by
  have hlpos : ∀ i, 0 < lam i := fun i => hl0.trans_le (hl i)
  constructor
  · have hdom := (rpow_exp_integrable hw hl0).const_mul (∑' i, |c i|)
    refine Integrable.mono' hdom ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul ?_
        ((dser_continuousOn hc (fun i => (hlpos i).le)).mono Ioi_subset_Ici_self)
      exact fun t ht =>
        (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt ht))).continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht0 : (0 : ℝ) < t := ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      have := dser_bound hc hl ht0.le
      calc t ^ (w - 1) * |dser c lam t|
          ≤ t ^ (w - 1) * ((∑' i, |c i|) * Real.exp (-(l0 * t))) :=
            mul_le_mul_of_nonneg_left this (Real.rpow_pos_of_pos ht0 _).le
        _ = (∑' i, |c i|) * (t ^ (w - 1) * Real.exp (-(l0 * t))) := by ring
  · have hF_int : ∀ i, Integrable (fun t : ℝ => t ^ (w - 1) * (c i * Real.exp (-(lam i * t))))
        (volume.restrict (Ioi 0)) := by
      intro i
      have h := (rpow_exp_integrable hw (hlpos i)).const_mul (c i)
      refine h.congr (Eventually.of_forall fun t => ?_)
      show c i * (t ^ (w - 1) * Real.exp (-(lam i * t)))
        = t ^ (w - 1) * (c i * Real.exp (-(lam i * t)))
      ring
    have hnorm : ∀ i, ∫ t in Ioi (0 : ℝ), ‖t ^ (w - 1) * (c i * Real.exp (-(lam i * t)))‖
        = |c i| * ((1 / lam i) ^ w * Real.Gamma w) := by
      intro i
      rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hw (hlpos i), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      have ht0 : (0 : ℝ) < t := ht
      show ‖t ^ (w - 1) * (c i * Real.exp (-(lam i * t)))‖
        = |c i| * (t ^ (w - 1) * Real.exp (-(lam i * t)))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
        abs_of_pos (Real.exp_pos _)]
      ring
    have hsum : Summable
        (fun i => ∫ t in Ioi (0 : ℝ), ‖t ^ (w - 1) * (c i * Real.exp (-(lam i * t)))‖) := by
      simp_rw [hnorm]
      refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
        (hc.mul_right ((1 / l0) ^ w * Real.Gamma w))
      · exact mul_nonneg (abs_nonneg _) (mul_nonneg
          (Real.rpow_nonneg (one_div_pos.2 (hlpos i)).le _) (Real.Gamma_pos_of_pos hw).le)
      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine mul_le_mul_of_nonneg_right ?_ (Real.Gamma_pos_of_pos hw).le
        exact Real.rpow_le_rpow (one_div_pos.2 (hlpos i)).le
          (one_div_le_one_div_of_le hl0 (hl i)) hw.le
    have e2 : ∀ i, ∫ t in Ioi (0 : ℝ), t ^ (w - 1) * (c i * Real.exp (-(lam i * t)))
        = Real.Gamma w * (c i * (1 / lam i) ^ w) := by
      intro i
      have e : ∀ t : ℝ, t ^ (w - 1) * (c i * Real.exp (-(lam i * t)))
          = c i * (t ^ (w - 1) * Real.exp (-(lam i * t))) := fun t => by ring
      simp_rw [e]
      rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hw (hlpos i)]
      ring
    calc ∫ t in Ioi (0 : ℝ), t ^ (w - 1) * dser c lam t
        = ∫ t in Ioi (0 : ℝ), ∑' i, t ^ (w - 1) * (c i * Real.exp (-(lam i * t))) := by
          simp_rw [dser, tsum_mul_left]
      _ = ∑' i, ∫ t in Ioi (0 : ℝ), t ^ (w - 1) * (c i * Real.exp (-(lam i * t))) :=
          (integral_tsum_of_summable_integral_norm hF_int hsum).symm
      _ = ∑' i, Real.Gamma w * (c i * (1 / lam i) ^ w) := tsum_congr e2
      _ = Real.Gamma w * ∑' i, c i * (1 / lam i) ^ w := tsum_mul_left

/-! ## the two series attached to chebT -/

/-- coefficients χ₄(p) log p e^{-p/x}. -/
def cT (x : ℝ) (p : Nat.Primes) : ℝ :=
  chiR (p : ℕ) * Real.log ((p : ℕ) : ℝ) * Real.exp (-((p : ℕ) : ℝ) / x)

theorem prime_two_le (p : Nat.Primes) : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by
  exact_mod_cast p.2.two_le

theorem log_two_le (p : Nat.Primes) : Real.log 2 ≤ Real.log ((p : ℕ) : ℝ) :=
  Real.log_le_log (by norm_num) (prime_two_le p)

theorem summable_cT {x : ℝ} (hx : 0 < x) : Summable fun p : Nat.Primes => |cT x p| := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ 1 * Real.exp (-(1 / x) * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 1 (one_div_pos.2 hx)
  have h2 := h.comp_injective Nat.Primes.coe_nat_injective
  refine Summable.of_nonneg_of_le (fun p => abs_nonneg _) (fun p => ?_) h2
  show |cT x p| ≤ (((p : ℕ) : ℝ)) ^ 1 * Real.exp (-(1 / x) * ((p : ℕ) : ℝ))
  unfold cT
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), pow_one]
  have e : -((p : ℕ) : ℝ) / x = -(1 / x) * ((p : ℕ) : ℝ) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hp2 := prime_two_le p
  have hlog : |Real.log ((p : ℕ) : ℝ)| ≤ ((p : ℕ) : ℝ) := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc |chiR (p : ℕ)| * |Real.log ((p : ℕ) : ℝ)| ≤ 1 * ((p : ℕ) : ℝ) :=
        mul_le_mul (abs_chiR_le_one _) hlog (abs_nonneg _) zero_le_one
    _ = ((p : ℕ) : ℝ) := one_mul _

/-- chebT(1/(t+1/x)) = Σ_p (χ₄(p) log p e^{-p/x}) e^{-pt}. -/
theorem chebT_eq (x t : ℝ) :
    chebT (1 / (t + 1 / x)) = dser (cT x) (fun p : Nat.Primes => ((p : ℕ) : ℝ)) t := by
  unfold chebT dser cT
  refine tsum_congr fun p => ?_
  have e : Real.exp (-((p : ℕ) : ℝ) / (1 / (t + 1 / x)))
      = Real.exp (-((p : ℕ) : ℝ) / x) * Real.exp (-(((p : ℕ) : ℝ) * t)) := by
    rw [← Real.exp_add]
    congr 1
    rw [div_div_eq_mul_div, div_one]
    ring
  rw [e]
  ring

/-- G_x(w) = Σ_p χ₄(p) log p e^{-p/x} p^{-w}. -/
def G (x w : ℝ) : ℝ := ∑' p : Nat.Primes, cT x p * (1 / ((p : ℕ) : ℝ)) ^ w

theorem G_eq_dser (x w : ℝ) :
    G x w = dser (cT x) (fun p : Nat.Primes => Real.log ((p : ℕ) : ℝ)) w := by
  unfold G dser
  refine tsum_congr fun p => ?_
  have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith [prime_two_le p]
  rw [Real.rpow_def_of_pos (one_div_pos.2 hp), one_div, Real.log_inv, neg_mul]

/-- inner identity: ∫₀^∞ t^{w-1} T(1/(t+1/x)) dt = Γ(w) G_x(w). -/
theorem inner_id {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    IntegrableOn (fun t : ℝ => t ^ (w - 1) * chebT (1 / (t + 1 / x))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), t ^ (w - 1) * chebT (1 / (t + 1 / x)) = Real.Gamma w * G x w := by
  simp_rw [chebT_eq]
  exact dser_mellin (summable_cT hx) prime_two_le two_pos hw

/-- outer identity: ∫₀^∞ G_x(w) dw = chebSum x. -/
theorem outer_id {x : ℝ} (hx : 0 < x) :
    IntegrableOn (G x) (Ioi 0) ∧ ∫ w in Ioi (0 : ℝ), G x w = chebSum x := by
  have h := dser_mellin (summable_cT hx) log_two_le (Real.log_pos one_lt_two) (w := 1) one_pos
  have e : (fun t : ℝ => t ^ ((1 : ℝ) - 1)
      * dser (cT x) (fun p : Nat.Primes => Real.log ((p : ℕ) : ℝ)) t) = G x := by
    funext t
    rw [sub_self, Real.rpow_zero, one_mul, G_eq_dser]
  rw [e] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Real.Gamma_one, one_mul]
  unfold chebSum
  refine tsum_congr fun p => ?_
  have hl : Real.log ((p : ℕ) : ℝ) ≠ 0 :=
    (lt_of_lt_of_le (Real.log_pos one_lt_two) (log_two_le p)).ne'
  unfold cT
  rw [Real.rpow_one]
  calc chiR (p : ℕ) * Real.log ((p : ℕ) : ℝ) * Real.exp (-((p : ℕ) : ℝ) / x)
        * (1 / Real.log ((p : ℕ) : ℝ))
      = chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)
        * (Real.log ((p : ℕ) : ℝ) * (1 / Real.log ((p : ℕ) : ℝ))) := by ring
    _ = chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x) := by
        rw [mul_one_div_cancel hl, mul_one]

end Kernel

open Kernel

theorem stmtKernelId : StmtKernelId := by
  intro x hx
  rw [← (outer_id hx).2]
  refine setIntegral_congr_fun measurableSet_Ioi (fun w hw => ?_)
  have hw0 : (0 : ℝ) < w := hw
  have h := (inner_id hx hw0).2
  have e : (fun t : ℝ => t ^ (w - 1) / Real.Gamma w * chebT (1 / (t + 1 / x)))
      = fun t => (Real.Gamma w)⁻¹ * (t ^ (w - 1) * chebT (1 / (t + 1 / x))) := by
    funext t
    ring
  show G x w = ∫ t in Ioi (0 : ℝ), t ^ (w - 1) / Real.Gamma w * chebT (1 / (t + 1 / x))
  rw [e, integral_const_mul, h, inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hw0).ne']

namespace Kernel

/-! ## the divergence estimate -/

theorem T_bound {c C : ℝ} (hc : 0 < c)
    (hT : ∀ y : ℝ, 0 < y → chebT y ≤ C - c * Real.sqrt y) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ s : ℝ, 0 < s → chebT (1 / s) ≤ C1 * Real.exp (-(2 * s)) ∧
      (s ≤ 1 → chebT (1 / s) ≤ C1 * Real.exp (-(2 * s)) - c * Real.sqrt (1 / s)) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑' p : Nat.Primes, |cT 2 p| := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact tsum_nonneg fun p => abs_nonneg _
  have hA : 0 ≤ Real.exp 2 * |C| := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hB : 0 ≤ Real.exp 1 * S := mul_nonneg (Real.exp_pos _).le hS0
  refine ⟨Real.exp 2 * |C| + Real.exp 1 * S, add_nonneg hA hB, fun s hs => ?_⟩
  have hE : 0 < Real.exp (-(2 * s)) := Real.exp_pos _
  rcases le_or_gt s 1 with h1 | h1
  · have h := hT (1 / s) (one_div_pos.2 hs)
    have hsq : 0 ≤ c * Real.sqrt (1 / s) := mul_nonneg hc.le (Real.sqrt_nonneg _)
    have h2 : |C| ≤ Real.exp 2 * |C| * Real.exp (-(2 * s)) := by
      have h21 : (1 : ℝ) ≤ Real.exp 2 * Real.exp (-(2 * s)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc |C| = |C| * 1 := (mul_one _).symm
        _ ≤ |C| * (Real.exp 2 * Real.exp (-(2 * s))) :=
            mul_le_mul_of_nonneg_left h21 (abs_nonneg _)
        _ = Real.exp 2 * |C| * Real.exp (-(2 * s)) := by ring
    have h3 : 0 ≤ Real.exp 1 * S * Real.exp (-(2 * s)) := mul_nonneg hB hE.le
    have h4 : chebT (1 / s) ≤ (Real.exp 2 * |C| + Real.exp 1 * S) * Real.exp (-(2 * s))
        - c * Real.sqrt (1 / s) := by
      have h41 := le_abs_self C
      have h42 : (Real.exp 2 * |C| + Real.exp 1 * S) * Real.exp (-(2 * s))
          = Real.exp 2 * |C| * Real.exp (-(2 * s)) + Real.exp 1 * S * Real.exp (-(2 * s)) := by
        ring
      rw [h42]
      linarith
    exact ⟨by linarith, fun _ => h4⟩
  · have ht : (0 : ℝ) ≤ s - 1 / 2 := by linarith
    have e0 : s - 1 / 2 + 1 / 2 = s := by ring
    have e := chebT_eq 2 (s - 1 / 2)
    rw [e0] at e
    have hb := dser_bound (summable_cT (x := 2) two_pos) prime_two_le ht
    rw [← e, ← hS] at hb
    have e2 : Real.exp (-(2 * (s - 1 / 2))) = Real.exp 1 * Real.exp (-(2 * s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e2] at hb
    have h5 : chebT (1 / s) ≤ S * (Real.exp 1 * Real.exp (-(2 * s))) := (le_abs_self _).trans hb
    have h6 : 0 ≤ Real.exp 2 * |C| * Real.exp (-(2 * s)) := mul_nonneg hA hE.le
    have h42 : (Real.exp 2 * |C| + Real.exp 1 * S) * Real.exp (-(2 * s))
        = Real.exp 2 * |C| * Real.exp (-(2 * s)) + S * (Real.exp 1 * Real.exp (-(2 * s))) := by
      ring
    refine ⟨?_, fun h => absurd h (not_le.2 h1)⟩
    rw [h42]
    linarith

theorem indicator_Ioc_integral {a b K : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (indicator (Ioc a b) (fun _ : ℝ => K)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), indicator (Ioc a b) (fun _ : ℝ => K) t = (b - a) * K := by
  constructor
  · have h : IntegrableOn (fun _ : ℝ => K) (Ioc a b) := continuous_const.integrableOn_Ioc
    exact (h.integrable_indicator measurableSet_Ioc).integrableOn
  · rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)),
      setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]

/-- integrating a pointwise bound for T against the kernel t^{w-1}. -/
theorem G_le {x w C1 K : ℝ} (hx : 0 < x) (hw : 0 < w)
    (h0 : ∀ t : ℝ, 0 < t → t ^ (w - 1) * chebT (1 / (t + 1 / x))
      ≤ C1 * (t ^ (w - 1) * Real.exp (-(2 * t))))
    (hK : ∀ t : ℝ, t ∈ Ioc (1 / x) (2 / x) → t ^ (w - 1) * chebT (1 / (t + 1 / x))
      ≤ C1 * (t ^ (w - 1) * Real.exp (-(2 * t))) - K) :
    Real.Gamma w * G x w ≤ C1 * ((1 / 2) ^ w * Real.Gamma w) - 1 / x * K := by
  obtain ⟨hint, hval⟩ := inner_id hx hw
  have hx1 : (0 : ℝ) ≤ 1 / x := (one_div_pos.2 hx).le
  have hx2 : 1 / x ≤ 2 / x := by
    rw [show (2 : ℝ) / x = 2 * (1 / x) by ring]
    linarith
  obtain ⟨hi1, hi2⟩ := indicator_Ioc_integral (K := K) hx1 hx2
  have hI2 : IntegrableOn (fun t : ℝ => t ^ (w - 1) * Real.exp (-(2 * t))) (Ioi 0) :=
    rpow_exp_integrable hw two_pos
  have hg : IntegrableOn (fun t : ℝ => C1 * (t ^ (w - 1) * Real.exp (-(2 * t)))
      - indicator (Ioc (1 / x) (2 / x)) (fun _ : ℝ => K) t) (Ioi 0) :=
    (hI2.const_mul C1).sub' hi1
  have hpt : ∀ t ∈ Ioi (0 : ℝ), t ^ (w - 1) * chebT (1 / (t + 1 / x))
      ≤ C1 * (t ^ (w - 1) * Real.exp (-(2 * t)))
        - indicator (Ioc (1 / x) (2 / x)) (fun _ : ℝ => K) t := by
    intro t ht
    by_cases hm : t ∈ Ioc (1 / x) (2 / x)
    · rw [indicator_of_mem hm]
      exact hK t hm
    · rw [indicator_of_notMem hm, sub_zero]
      exact h0 t ht
  have hmono := setIntegral_mono_on hint hg measurableSet_Ioi hpt
  rw [hval, integral_sub (hI2.const_mul C1) hi1, integral_const_mul, hi2,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hw two_pos] at hmono
  have e : (2 : ℝ) / x - 1 / x = 1 / x := by ring
  rw [e] at hmono
  exact hmono

theorem Gamma_le_inv {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) : Real.Gamma w ≤ 1 / w := by
  have h2 : Real.Gamma (w + 1) ≤ 1 := by
    have h := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi (0 : ℝ) from mem_Ioi.2 one_pos)
      (show (2 : ℝ) ∈ Ioi (0 : ℝ) from mem_Ioi.2 two_pos) (show (0 : ℝ) ≤ 1 - w by linarith) hw.le
      (by ring)
    rw [Real.Gamma_one, Real.Gamma_two] at h
    simp only [smul_eq_mul] at h
    have e : (1 - w) * 1 + w * 2 = w + 1 := by ring
    rw [e] at h
    linarith
  rw [Real.Gamma_add_one hw.ne'] at h2
  rw [le_div_iff₀ hw]
  linarith [mul_comm w (Real.Gamma w)]

theorem alg {x w : ℝ} (hx : 3 ≤ x) (hw2 : w ≤ 1 / 4) :
    1 / 4 * x ^ ((1 : ℝ) / 4) ≤ 1 / x * ((2 / x) ^ (w - 1) * Real.sqrt (x / 3)) := by
  have hx0 : (0 : ℝ) < x := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = x ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← hq]
  have hq0 : 0 < q := by
    rw [hq]
    exact Real.rpow_pos_of_pos hx0 _
  have h2x : (0 : ℝ) < 2 / x := div_pos two_pos hx0
  have h2x1 : 2 / x ≤ 1 := by
    rw [div_le_one hx0]
    linarith
  have h1 : q⁻¹ ≤ (2 / x) ^ w := by
    have a1 : (2 / x) ^ ((1 : ℝ) / 4) ≤ (2 / x) ^ w :=
      Real.rpow_le_rpow_of_exponent_ge h2x h2x1 hw2
    have a2 : (x⁻¹) ^ ((1 : ℝ) / 4) ≤ (2 / x) ^ ((1 : ℝ) / 4) := by
      refine Real.rpow_le_rpow (inv_nonneg.2 hx0.le) ?_ (by norm_num)
      rw [div_eq_mul_inv]
      linarith [inv_pos.2 hx0]
    rw [Real.inv_rpow hx0.le, ← hq] at a2
    exact a2.trans a1
  have h2 : q * q / 2 ≤ Real.sqrt (x / 3) := by
    have e : q * q = Real.sqrt x := by
      rw [hq, ← Real.rpow_add hx0, Real.sqrt_eq_rpow]
      norm_num
    have e' : Real.sqrt x / 2 = Real.sqrt (x / 4) := by
      rw [Real.sqrt_div' x (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e, e']
    exact Real.sqrt_le_sqrt (by linarith)
  have e4 : (1 : ℝ) / x / (2 / x) = 1 / 2 := div_div_div_cancel_right₀ hx0.ne' 1 2
  have e3 : 1 / x * ((2 / x) ^ (w - 1) * Real.sqrt (x / 3))
      = (2 / x) ^ w / 2 * Real.sqrt (x / 3) := by
    rw [Real.rpow_sub_one h2x.ne']
    calc 1 / x * ((2 / x) ^ w / (2 / x) * Real.sqrt (x / 3))
        = (2 / x) ^ w * Real.sqrt (x / 3) * (1 / x / (2 / x)) := by ring
      _ = (2 / x) ^ w / 2 * Real.sqrt (x / 3) := by
          rw [e4]
          ring
  rw [e3]
  have hqq : 0 ≤ q * q / 2 := by
    have := mul_pos hq0 hq0
    linarith
  calc 1 / 4 * q = q⁻¹ / 2 * (q * q / 2) := by
        rw [show q⁻¹ / 2 * (q * q / 2) = (q⁻¹ * q) * q / 4 by ring, inv_mul_cancel₀ hq0.ne']
        ring
    _ ≤ (2 / x) ^ w / 2 * Real.sqrt (x / 3) :=
        mul_le_mul (by linarith) h2 hqq (div_nonneg (Real.rpow_nonneg h2x.le _) (by norm_num))

theorem G_bound_all {x w C1 : ℝ} (hx : 0 < x) (hw : 0 < w) (hC1 : 0 ≤ C1)
    (hT : ∀ s : ℝ, 0 < s → chebT (1 / s) ≤ C1 * Real.exp (-(2 * s))) :
    G x w ≤ C1 * (1 / 2) ^ w := by
  have hx1 : (0 : ℝ) < 1 / x := one_div_pos.2 hx
  have h0 : ∀ t : ℝ, 0 < t → t ^ (w - 1) * chebT (1 / (t + 1 / x))
      ≤ C1 * (t ^ (w - 1) * Real.exp (-(2 * t))) := by
    intro t ht
    have h1 := hT (t + 1 / x) (by linarith)
    have h2 : Real.exp (-(2 * (t + 1 / x))) ≤ Real.exp (-(2 * t)) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : chebT (1 / (t + 1 / x)) ≤ C1 * Real.exp (-(2 * t)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hC1)
    calc t ^ (w - 1) * chebT (1 / (t + 1 / x))
        ≤ t ^ (w - 1) * (C1 * Real.exp (-(2 * t))) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos ht _).le
      _ = C1 * (t ^ (w - 1) * Real.exp (-(2 * t))) := by ring
  have h := G_le (K := 0) hx hw h0 (fun t ht => by
    rw [sub_zero]
    exact h0 t (hx1.trans ht.1))
  rw [mul_zero, sub_zero] at h
  have hΓ := Real.Gamma_pos_of_pos hw
  refine le_of_mul_le_mul_left ?_ hΓ
  calc Real.Gamma w * G x w ≤ C1 * ((1 / 2) ^ w * Real.Gamma w) := h
    _ = Real.Gamma w * (C1 * (1 / 2) ^ w) := by ring

theorem G_bound_mid {x w c C1 : ℝ} (hx : 3 ≤ x) (hw1 : 1 / 8 < w) (hw2 : w ≤ 1 / 4)
    (hc : 0 < c) (hC1 : 0 ≤ C1)
    (hT : ∀ s : ℝ, 0 < s → chebT (1 / s) ≤ C1 * Real.exp (-(2 * s)) ∧
      (s ≤ 1 → chebT (1 / s) ≤ C1 * Real.exp (-(2 * s)) - c * Real.sqrt (1 / s))) :
    G x w ≤ C1 * (1 / 2) ^ w - c / 32 * x ^ ((1 : ℝ) / 4) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hw0 : (0 : ℝ) < w := by linarith
  have hx1 : (0 : ℝ) < 1 / x := one_div_pos.2 hx0
  have h2x : (0 : ℝ) < 2 / x := div_pos two_pos hx0
  have hR : 0 ≤ Real.sqrt (x / 3) := Real.sqrt_nonneg _
  have hr0 : 0 < (2 / x) ^ (w - 1) := Real.rpow_pos_of_pos h2x _
  have h0 : ∀ t : ℝ, 0 < t → t ^ (w - 1) * chebT (1 / (t + 1 / x))
      ≤ C1 * (t ^ (w - 1) * Real.exp (-(2 * t))) := by
    intro t ht
    have h1 := (hT (t + 1 / x) (by linarith)).1
    have h2 : Real.exp (-(2 * (t + 1 / x))) ≤ Real.exp (-(2 * t)) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : chebT (1 / (t + 1 / x)) ≤ C1 * Real.exp (-(2 * t)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hC1)
    calc t ^ (w - 1) * chebT (1 / (t + 1 / x))
        ≤ t ^ (w - 1) * (C1 * Real.exp (-(2 * t))) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos ht _).le
      _ = C1 * (t ^ (w - 1) * Real.exp (-(2 * t))) := by ring
  have hK : ∀ t : ℝ, t ∈ Ioc (1 / x) (2 / x) → t ^ (w - 1) * chebT (1 / (t + 1 / x))
      ≤ C1 * (t ^ (w - 1) * Real.exp (-(2 * t)))
        - c * Real.sqrt (x / 3) * (2 / x) ^ (w - 1) := by
    intro t ht
    have ht0 : 0 < t := hx1.trans ht.1
    have hs : 0 < t + 1 / x := by linarith
    have htx : t * x ≤ 2 := (le_div_iff₀ hx0).1 ht.2
    have h1x : 1 / x * x = 1 := one_div_mul_cancel hx0.ne'
    have hsx : (t + 1 / x) * x ≤ 3 := by
      rw [add_mul, h1x]
      linarith
    have hs1 : t + 1 / x ≤ 1 :=
      le_of_mul_le_mul_right (by rw [one_mul]; linarith) hx0
    have h1 := (hT (t + 1 / x) hs).2 hs1
    have h2 : Real.exp (-(2 * (t + 1 / x))) ≤ Real.exp (-(2 * t)) :=
      Real.exp_le_exp.2 (by linarith)
    have hsq : Real.sqrt (x / 3) ≤ Real.sqrt (1 / (t + 1 / x)) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ (by norm_num) hs]
      linarith [mul_comm x (t + 1 / x)]
    have h3 : chebT (1 / (t + 1 / x)) ≤ C1 * Real.exp (-(2 * t)) - c * Real.sqrt (x / 3) := by
      have a := mul_le_mul_of_nonneg_left h2 hC1
      have b := mul_le_mul_of_nonneg_left hsq hc.le
      linarith
    have hr : (2 / x) ^ (w - 1) ≤ t ^ (w - 1) :=
      Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by linarith)
    have hcR : 0 ≤ c * Real.sqrt (x / 3) := mul_nonneg hc.le hR
    calc t ^ (w - 1) * chebT (1 / (t + 1 / x))
        ≤ t ^ (w - 1) * (C1 * Real.exp (-(2 * t)) - c * Real.sqrt (x / 3)) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos ht0 _).le
      _ = C1 * (t ^ (w - 1) * Real.exp (-(2 * t))) - t ^ (w - 1) * (c * Real.sqrt (x / 3)) := by
          ring
      _ ≤ C1 * (t ^ (w - 1) * Real.exp (-(2 * t)))
            - (2 / x) ^ (w - 1) * (c * Real.sqrt (x / 3)) := by
          have := mul_le_mul_of_nonneg_right hr hcR
          linarith
      _ = C1 * (t ^ (w - 1) * Real.exp (-(2 * t)))
            - c * Real.sqrt (x / 3) * (2 / x) ^ (w - 1) := by ring
  have h := G_le hx0 hw0 h0 hK
  have ha := alg (w := w) hx hw2
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = x ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← hq] at ha ⊢
  have hq0 : 0 < q := by
    rw [hq]
    exact Real.rpow_pos_of_pos hx0 _
  have hΓ := Real.Gamma_pos_of_pos hw0
  have hΓ8 : Real.Gamma w ≤ 8 := by
    refine (Gamma_le_inv hw0 (by linarith)).trans ?_
    rw [div_le_iff₀ hw0]
    linarith
  have h7 : 1 / x * (c * Real.sqrt (x / 3) * (2 / x) ^ (w - 1))
      = c * (1 / x * ((2 / x) ^ (w - 1) * Real.sqrt (x / 3))) := by ring
  rw [h7] at h
  have h8 : c * (1 / 4 * q) ≤ c * (1 / x * ((2 / x) ^ (w - 1) * Real.sqrt (x / 3))) :=
    mul_le_mul_of_nonneg_left ha hc.le
  have key : Real.Gamma w * (G x w - C1 * (1 / 2) ^ w + c / 32 * q) ≤ 0 := by
    have h9 := mul_nonneg (mul_nonneg hc.le hq0.le) (sub_nonneg.2 hΓ8)
    have h10 : Real.Gamma w * (G x w - C1 * (1 / 2) ^ w + c / 32 * q)
        = Real.Gamma w * G x w - C1 * ((1 / 2) ^ w * Real.Gamma w)
          + c * q * Real.Gamma w / 32 := by ring
    have h11 : c * q * (8 - Real.Gamma w) = 8 * (c * q) - c * q * Real.Gamma w := by ring
    rw [h10]
    rw [h11] at h9
    linarith
  have h12 : G x w - C1 * (1 / 2) ^ w + c / 32 * q ≤ 0 := by
    by_contra hcon
    exact absurd key (not_le.2 (mul_pos hΓ (not_le.1 hcon)))
  linarith

theorem half_rpow_integrable : IntegrableOn (fun w : ℝ => (1 / 2 : ℝ) ^ w) (Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (a := Real.log (1 / 2))
    (Real.log_neg (by norm_num) (by norm_num)) 0
  refine h.congr_fun (fun w _ => ?_) measurableSet_Ioi
  exact (Real.rpow_def_of_pos (by norm_num) w).symm

/-- the quantitative form: f(x) ≤ C₁·∫₀^∞ 2^{-w} dw − (c/256)·x^{1/4} for x ≥ 3. -/
theorem chebSum_le {c C1 x : ℝ} (hx : 3 ≤ x) (hc : 0 < c) (hC1 : 0 ≤ C1)
    (hT : ∀ s : ℝ, 0 < s → chebT (1 / s) ≤ C1 * Real.exp (-(2 * s)) ∧
      (s ≤ 1 → chebT (1 / s) ≤ C1 * Real.exp (-(2 * s)) - c * Real.sqrt (1 / s))) :
    chebSum x ≤ C1 * (∫ w in Ioi (0 : ℝ), (1 / 2 : ℝ) ^ w)
      - 1 / 8 * (c / 32 * x ^ ((1 : ℝ) / 4)) := by
  have hx0 : (0 : ℝ) < x := by linarith
  obtain ⟨hGi, hGv⟩ := outer_id hx0
  obtain ⟨hi1, hi2⟩ := indicator_Ioc_integral (a := 1 / 8) (b := 1 / 4)
    (K := c / 32 * x ^ ((1 : ℝ) / 4)) (by norm_num) (by norm_num)
  have hP := half_rpow_integrable
  have hg : IntegrableOn (fun w : ℝ => C1 * (1 / 2 : ℝ) ^ w
      - indicator (Ioc (1 / 8 : ℝ) (1 / 4)) (fun _ : ℝ => c / 32 * x ^ ((1 : ℝ) / 4)) w)
      (Ioi 0) := (hP.const_mul C1).sub' hi1
  have hpt : ∀ w ∈ Ioi (0 : ℝ), G x w ≤ C1 * (1 / 2 : ℝ) ^ w
      - indicator (Ioc (1 / 8 : ℝ) (1 / 4)) (fun _ : ℝ => c / 32 * x ^ ((1 : ℝ) / 4)) w := by
    intro w hw
    by_cases hm : w ∈ Ioc (1 / 8 : ℝ) (1 / 4)
    · rw [indicator_of_mem hm]
      exact G_bound_mid hx hm.1 hm.2 hc hC1 hT
    · rw [indicator_of_notMem hm, sub_zero]
      exact G_bound_all hx0 hw hC1 (fun s hs => (hT s hs).1)
  have hmono := setIntegral_mono_on hGi hg measurableSet_Ioi hpt
  rw [hGv, integral_sub (hP.const_mul C1) hi1, integral_const_mul, hi2] at hmono
  have e : (1 / 4 : ℝ) - 1 / 8 = 1 / 8 := by norm_num
  rw [e] at hmono
  exact hmono

end Kernel

open Kernel

theorem stmtKernel : StmtKernel := by
  rintro ⟨c, C, hc, hT⟩
  obtain ⟨C1, hC1, hT1⟩ := T_bound hc hT
  unfold ChebAssertion
  have h1 : Tendsto (fun x : ℝ => c / 256 * x ^ ((1 : ℝ) / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul_atTop
      (div_pos hc (by norm_num))
  have hg : Tendsto (fun x : ℝ => C1 * (∫ w in Ioi (0 : ℝ), (1 / 2 : ℝ) ^ w)
      + -(c / 256 * x ^ ((1 : ℝ) / 4))) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp h1)
  rw [tendsto_atBot] at hg ⊢
  intro b
  filter_upwards [hg b, eventually_ge_atTop (3 : ℝ)] with x h2 h3
  have := chebSum_le h3 hc hC1 hT1
  linarith

end ChebyshevBias.Cheb4

#print axioms ChebyshevBias.Cheb4.stmtKernelId
#print axioms ChebyshevBias.Cheb4.stmtKernel
