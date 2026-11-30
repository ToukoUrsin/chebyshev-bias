/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Cheb4/Lorentz.lean — the Lorentzian-squared test function k_b(u) = (1 + b|u|) e^{-b|u|}
(outline §5 (N2), (N3) and the Fourier side of (N4)).  Unconditional, Mathlib only.
Main theorems: stmtGammaNorm, stmtMajorant, stmtLorFT, contDiff_lorK, lorK_decay.
-/
import Mathlib
import ChebyshevBias.Cheb4.Defs

set_option linter.all false

open MeasureTheory Filter Topology

noncomputable section
namespace ChebyshevBias.Cheb4

open Zeta23

namespace Lorentz

/-! ### (N2) |Γ(1/2+iγ)|² = π / cosh(πγ) -/

theorem gammaNorm (γ : ℝ) :
    ‖Complex.Gamma (1 / 2 + (γ : ℂ) * Complex.I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * γ) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + (γ : ℂ) * Complex.I)
  have h1 : (1 : ℂ) - (1 / 2 + (γ : ℂ) * Complex.I)
      = (starRingEnd ℂ) (1 / 2 + (γ : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp <;> norm_num
  have h2 : Complex.sin ((Real.pi : ℂ) * (1 / 2 + (γ : ℂ) * Complex.I))
      = ((Real.cosh (Real.pi * γ) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) * (1 / 2 + (γ : ℂ) * Complex.I)
        = ((Real.pi * γ : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 by push_cast; ring,
      Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [h1, Complex.Gamma_conj, Complex.mul_conj, h2] at h
  rw [← Complex.normSq_eq_norm_sq]
  exact_mod_cast h

/-! ### (N3) the majorant -/

lemma cosh_ge_poly (x : ℝ) :
    1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720 + x ^ 8 / 40320 ≤ Real.cosh x := by
  have hs := Real.hasSum_cosh x
  have h := sum_le_hasSum (Finset.range 5)
    (fun i _ => div_nonneg (Even.pow_nonneg (even_two_mul i) x) (Nat.cast_nonneg _)) hs
  have e : ∑ i ∈ Finset.range 5, x ^ (2 * i) / ((2 * i).factorial : ℝ)
      = 1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720 + x ^ 8 / 40320 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

theorem majorant (b r : ℝ) (hb : 3 / 2 ≤ b) :
    1 / Real.sqrt (Real.cosh (Real.pi * r)) ≤ (b ^ 2 / (b ^ 2 + r ^ 2)) ^ 2 := by
  have hb0 : 0 < b := by linarith
  have hb2 : 9 / 4 ≤ b ^ 2 := by nlinarith
  have ht : 0 ≤ r ^ 2 := sq_nonneg r
  have hpi : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hy : 9 * r ^ 2 ≤ (Real.pi * r) ^ 2 := by rw [mul_pow]; nlinarith
  have hy0 : 0 ≤ 9 * r ^ 2 := by positivity
  have hc := cosh_ge_poly (Real.pi * r)
  have e4 : (Real.pi * r) ^ 4 = ((Real.pi * r) ^ 2) ^ 2 := by ring
  have e6 : (Real.pi * r) ^ 6 = ((Real.pi * r) ^ 2) ^ 3 := by ring
  have e8 : (Real.pi * r) ^ 8 = ((Real.pi * r) ^ 2) ^ 4 := by ring
  have y2 : (9 * r ^ 2) ^ 2 ≤ ((Real.pi * r) ^ 2) ^ 2 := pow_le_pow_left₀ hy0 hy 2
  have y3 : (9 * r ^ 2) ^ 3 ≤ ((Real.pi * r) ^ 2) ^ 3 := pow_le_pow_left₀ hy0 hy 3
  have y4 : (9 * r ^ 2) ^ 4 ≤ ((Real.pi * r) ^ 2) ^ 4 := pow_le_pow_left₀ hy0 hy 4
  have hkey : (1 + 4 / 9 * r ^ 2) ^ 4 ≤ Real.cosh (Real.pi * r) := by
    rw [e4, e6, e8] at hc
    generalize (Real.pi * r) ^ 2 = Y at hy y2 y3 y4 hc
    generalize r ^ 2 = t at ht hy y2 y3 y4
    nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
  have hcosh : 0 < Real.cosh (Real.pi * r) := Real.cosh_pos _
  have hbne : b ≠ 0 := hb0.ne'
  have hsum : b ^ 2 + r ^ 2 ≠ 0 := by positivity
  rw [one_div_le (Real.sqrt_pos.mpr hcosh) (by positivity), Real.le_sqrt' (by positivity)]
  have e : (1 / (b ^ 2 / (b ^ 2 + r ^ 2)) ^ 2) ^ 2 = (1 + r ^ 2 / b ^ 2) ^ 4 := by
    have : 1 / (b ^ 2 / (b ^ 2 + r ^ 2)) ^ 2 = (1 + r ^ 2 / b ^ 2) ^ 2 := by
      field_simp
    rw [this]; ring
  have h1 : 1 + r ^ 2 / b ^ 2 ≤ 1 + 4 / 9 * r ^ 2 := by
    have : r ^ 2 / b ^ 2 ≤ 4 / 9 * r ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  rw [e]
  exact (pow_le_pow_left₀ (by positivity) h1 4).trans hkey

/-! ### derivatives of k_b and C² regularity -/

/-- k_b' -/
def k1 (b u : ℝ) : ℝ := -(b ^ 2 * u * Real.exp (-b * |u|))
/-- k_b'' -/
def k2 (b u : ℝ) : ℝ := -(b ^ 2 * (1 - b * |u|) * Real.exp (-b * |u|))

lemma hasDerivAt_lin_exp (p q s u : ℝ) :
    HasDerivAt (fun u : ℝ => (p + q * u) * Real.exp (s * u))
      ((q + s * (p + q * u)) * Real.exp (s * u)) u := by
  have h1 : HasDerivAt (fun u : ℝ => p + q * u) q u := by
    have := ((hasDerivAt_id' u).const_mul q).const_add p
    convert this using 1; ring
  have h2 : HasDerivAt (fun u : ℝ => Real.exp (s * u)) (Real.exp (s * u) * s) u := by
    have := ((hasDerivAt_id' u).const_mul s).exp
    convert this using 1; ring
  exact (h1.mul h2).congr_deriv (by ring)

/-- gluing two differentiable branches at 0 with matching derivative. -/
lemma glue {f f' fL fR fL' fR' : ℝ → ℝ} (hL : ∀ u, u ≤ 0 → f u = fL u)
    (hR : ∀ u, 0 ≤ u → f u = fR u) (dL : ∀ u, HasDerivAt fL (fL' u) u)
    (dR : ∀ u, HasDerivAt fR (fR' u) u) (eL : ∀ u, u ≤ 0 → f' u = fL' u)
    (eR : ∀ u, 0 ≤ u → f' u = fR' u) (u : ℝ) : HasDerivAt f (f' u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [eL u hu.le]
    exact (dL u).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hu] with v hv using hL v (Set.mem_Iio.mp hv).le)
  · have A : HasDerivWithinAt f (f' 0) (Set.Iic 0) 0 := by
      rw [eL 0 le_rfl]
      exact (dL 0).hasDerivWithinAt.congr (fun v hv => hL v hv) (hL 0 le_rfl)
    have B : HasDerivWithinAt f (f' 0) (Set.Ici 0) 0 := by
      rw [eR 0 le_rfl]
      exact (dR 0).hasDerivWithinAt.congr (fun v hv => hR v hv) (hR 0 le_rfl)
    have := A.union B
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [eR u hu.le]
    exact (dR u).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hu] with v hv using hR v (Set.mem_Ioi.mp hv).le)

theorem hasDerivAt_lorK (b u : ℝ) : HasDerivAt (lorK b) (k1 b u) u := by
  refine glue (f := lorK b) (f' := k1 b) ?_ ?_ (fun u => hasDerivAt_lin_exp 1 (-b) b u)
    (fun u => hasDerivAt_lin_exp 1 b (-b) u) ?_ ?_ u
  · intro v hv; simp only [lorK, abs_of_nonpos hv]; ring_nf
  · intro v hv; simp only [lorK, abs_of_nonneg hv]
  · intro v hv; simp only [k1, abs_of_nonpos hv]; ring_nf
  · intro v hv; simp only [k1, abs_of_nonneg hv]; ring_nf

theorem hasDerivAt_k1 (b u : ℝ) : HasDerivAt (k1 b) (k2 b u) u := by
  refine glue (f := k1 b) (f' := k2 b) ?_ ?_ (fun u => hasDerivAt_lin_exp 0 (-b ^ 2) b u)
    (fun u => hasDerivAt_lin_exp 0 (-b ^ 2) (-b) u) ?_ ?_ u
  · intro v hv; simp only [k1, abs_of_nonpos hv]; ring_nf
  · intro v hv; simp only [k1, abs_of_nonneg hv]; ring_nf
  · intro v hv; simp only [k2, abs_of_nonpos hv]; ring_nf
  · intro v hv; simp only [k2, abs_of_nonneg hv]; ring_nf

lemma continuous_k2 (b : ℝ) : Continuous (k2 b) := by
  unfold k2; fun_prop

lemma deriv_lorK (b : ℝ) : deriv (lorK b) = k1 b := funext fun u => (hasDerivAt_lorK b u).deriv
lemma deriv_k1 (b : ℝ) : deriv (k1 b) = k2 b := funext fun u => (hasDerivAt_k1 b u).deriv

theorem contDiff_lorK_real (b : ℝ) : ContDiff ℝ 2 (lorK b) := by
  have c1 : ContDiff ℝ 1 (k1 b) :=
    contDiff_one_iff_deriv.mpr
      ⟨fun u => (hasDerivAt_k1 b u).differentiableAt, (deriv_k1 b) ▸ continuous_k2 b⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from one_add_one_eq_two.symm, contDiff_succ_iff_deriv]
  exact ⟨fun u => (hasDerivAt_lorK b u).differentiableAt, by simp, (deriv_lorK b) ▸ c1⟩

lemma deriv_lorK_complex (b : ℝ) :
    deriv (fun u => ((lorK b u : ℝ) : ℂ)) = fun u => ((k1 b u : ℝ) : ℂ) :=
  funext fun u => (hasDerivAt_lorK b u).ofReal_comp.deriv

lemma deriv_k1_complex (b : ℝ) :
    deriv (fun u => ((k1 b u : ℝ) : ℂ)) = fun u => ((k2 b u : ℝ) : ℂ) :=
  funext fun u => (hasDerivAt_k1 b u).ofReal_comp.deriv

/-! ### exponential bounds -/

lemma exp_aux (b δ t : ℝ) (hδ : 0 < δ) (ht : 0 ≤ t) :
    Real.exp (-b * t) ≤ Real.exp (-(b - δ) * t) ∧
      t * Real.exp (-b * t) ≤ (1 / δ) * Real.exp (-(b - δ) * t) := by
  have e : Real.exp (-b * t) = Real.exp (-(b - δ) * t) * Real.exp (-(δ * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : δ * t + 1 ≤ Real.exp (δ * t) := Real.add_one_le_exp _
  have hE : 0 < Real.exp (-(b - δ) * t) := Real.exp_pos _
  have hδt : 0 ≤ δ * t := mul_nonneg hδ.le ht
  have h2 : t * Real.exp (-(δ * t)) ≤ 1 / δ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hδ]
    linarith
  have h3 : Real.exp (-(δ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  constructor
  · rw [e]; exact mul_le_of_le_one_right hE.le h3
  · rw [e]
    calc t * (Real.exp (-(b - δ) * t) * Real.exp (-(δ * t)))
        = Real.exp (-(b - δ) * t) * (t * Real.exp (-(δ * t))) := by ring
      _ ≤ Real.exp (-(b - δ) * t) * (1 / δ) := mul_le_mul_of_nonneg_left h2 hE.le
      _ = 1 / δ * Real.exp (-(b - δ) * t) := by ring

/-! ### Fourier transform -/

lemma norm_lin_exp_le (b : ℝ) (hb : 0 ≤ b) (c : ℂ) (hc : 0 < c.re) (u : ℝ) (hu : 0 ≤ u) :
    ‖(1 + (b : ℂ) * u) * Complex.exp (-c * u)‖
      ≤ (1 + b * (1 / (c.re / 2))) * Real.exp (-(c.re - c.re / 2) * u) := by
  obtain ⟨h0, h1⟩ := exp_aux c.re (c.re / 2) u (by positivity) hu
  rw [norm_mul, Complex.norm_exp]
  have hre : (-c * (u : ℂ)).re = -c.re * u := by simp
  rw [hre]
  have hn : ‖(1 : ℂ) + (b : ℂ) * u‖ = 1 + b * u := by
    rw [show (1 : ℂ) + (b : ℂ) * u = ((1 + b * u : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hn]
  have h2 := mul_le_mul_of_nonneg_left h1 hb
  generalize Real.exp (-c.re * u) = E0 at *
  generalize Real.exp (-(c.re - c.re / 2) * u) = E at *
  generalize (1 / (c.re / 2) : ℝ) = D at *
  nlinarith

lemma tendsto_lin_exp (b : ℝ) (hb : 0 ≤ b) (c : ℂ) (hc : 0 < c.re) :
    Tendsto (fun u : ℝ => (1 + (b : ℂ) * u) * Complex.exp (-c * u)) atTop (𝓝 0) := by
  have hE : Tendsto (fun u : ℝ => (1 + b * (1 / (c.re / 2))) * Real.exp (-(c.re - c.re / 2) * u))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -(c.re - c.re / 2) < 0))).const_mul
        (1 + b * (1 / (c.re / 2)))
    rw [mul_zero] at h
    exact h
  exact squeeze_zero_norm'
    ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => norm_lin_exp_le b hb c hc u hu) hE

lemma halfInt (b : ℝ) (hb : 0 ≤ b) (c : ℂ) (hc : 0 < c.re) :
    IntegrableOn (fun u : ℝ => (1 + (b : ℂ) * u) * Complex.exp (-c * u)) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), (1 + (b : ℂ) * u) * Complex.exp (-c * u) = 1 / c + b / c ^ 2 := by
  have hc0 : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
  have hint : IntegrableOn (fun u : ℝ => (1 + (b : ℂ) * u) * Complex.exp (-c * u)) (Set.Ioi 0) := by
    have hg : IntegrableOn
        (fun u : ℝ => (1 + b * (1 / (c.re / 2))) * Real.exp (-(c.re - c.re / 2) * u)) (Set.Ioi 0) :=
      Integrable.const_mul (exp_neg_integrableOn_Ioi 0 (by linarith : 0 < c.re - c.re / 2)) _
    refine Integrable.mono' hg (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun u hu => norm_lin_exp_le b hb c hc u (le_of_lt hu))
  refine ⟨hint, ?_⟩
  have hderiv : ∀ u : ℝ, HasDerivAt
      (fun u : ℝ => -((1 + (b : ℂ) * u) / c + b / c ^ 2) * Complex.exp (-c * u))
      ((1 + (b : ℂ) * u) * Complex.exp (-c * u)) u := by
    intro u
    have h1 : HasDerivAt (fun z : ℂ => -((1 + (b : ℂ) * z) / c + b / c ^ 2)) (-((b : ℂ) / c))
        (u : ℂ) := by
      have := (((((hasDerivAt_id' (u : ℂ)).const_mul (b : ℂ)).const_add 1).div_const c).add_const
        ((b : ℂ) / c ^ 2)).neg
      convert this using 1; ring
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-c * z)) (Complex.exp (-c * u) * (-c))
        (u : ℂ) := by
      have := ((hasDerivAt_id' (u : ℂ)).const_mul (-c)).cexp
      convert this using 1; ring
    exact (h1.mul h2).comp_ofReal.congr_deriv (by field_simp; ring)
  have htend : Tendsto (fun u : ℝ => -((1 + (b : ℂ) * u) / c + b / c ^ 2) * Complex.exp (-c * u))
      atTop (𝓝 0) := by
    have h := ((tendsto_lin_exp b hb c hc).const_mul (-(1 / c))).add
      ((tendsto_lin_exp 0 le_rfl c hc).const_mul (-((b : ℂ) / c ^ 2)))
    rw [mul_zero, mul_zero, add_zero] at h
    refine h.congr fun u => ?_
    push_cast; ring
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
    (hderiv 0).continuousAt.continuousWithinAt (fun u _ => hderiv u) hint htend
  rw [key]
  simp

theorem lorFT (b : ℝ) (hb : 0 < b) (r : ℝ) :
    paperFT (fun u => ((lorK b u : ℝ) : ℂ)) (r : ℂ)
      = ((4 * b ^ 3 / (b ^ 2 + r ^ 2) ^ 2 : ℝ) : ℂ) := by
  have hc1 : 0 < ((b : ℂ) - Complex.I * r).re := by simpa using hb
  have hc2 : 0 < ((b : ℂ) + Complex.I * r).re := by simpa using hb
  obtain ⟨i1, v1⟩ := halfInt b hb.le _ hc1
  obtain ⟨i2, v2⟩ := halfInt b hb.le _ hc2
  have h1 : ((b : ℂ) - Complex.I * r) ≠ 0 := fun h => by rw [h] at hc1; simp at hc1
  have h2 : ((b : ℂ) + Complex.I * r) ≠ 0 := fun h => by rw [h] at hc2; simp at hc2
  set G : ℝ → ℂ := fun u => ((lorK b u : ℝ) : ℂ) * Complex.exp (Complex.I * r * u) with hG
  have eR : Set.EqOn G
      (fun u : ℝ => (1 + (b : ℂ) * u) * Complex.exp (-((b : ℂ) - Complex.I * r) * u))
      (Set.Ioi 0) := by
    intro u hu
    have hu' : 0 < u := hu
    simp only [hG, lorK, abs_of_pos hu']
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    ring_nf
  have eL : Set.EqOn (fun u : ℝ => G (-u))
      (fun u : ℝ => (1 + (b : ℂ) * u) * Complex.exp (-((b : ℂ) + Complex.I * r) * u))
      (Set.Ioi 0) := by
    intro u hu
    have hu' : 0 < u := hu
    simp only [hG, lorK, abs_neg, abs_of_pos hu']
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    ring_nf
  have hIoi : IntegrableOn G (Set.Ioi 0) := i1.congr_fun eR.symm measurableSet_Ioi
  have hneg : IntegrableOn (fun u : ℝ => G (-u)) (Set.Ioi 0) :=
    i2.congr_fun eL.symm measurableSet_Ioi
  have hIio : IntegrableOn G (Set.Iio 0) := by
    have h := IntegrableOn.comp_neg_Iio (c := (0 : ℝ)) (f := fun u : ℝ => G (-u))
      (by simpa using hneg)
    simpa using h
  have hIic : IntegrableOn G (Set.Iic 0) := hIio.congr_set_ae Iio_ae_eq_Iic.symm
  have hsplit := intervalIntegral.integral_Iic_add_Ioi hIic hIoi
  have hL : ∫ u in Set.Iic 0, G u = ∫ u in Set.Ioi 0, G (-u) := by
    rw [integral_comp_neg_Ioi (0 : ℝ) G, neg_zero]
  have h3 : ((b : ℂ) ^ 2 + (r : ℂ) ^ 2) = ((b : ℂ) - Complex.I * r) * ((b : ℂ) + Complex.I * r) := by
    linear_combination ((r : ℂ) ^ 2) * Complex.I_sq
  have hFT : paperFT (fun u => ((lorK b u : ℝ) : ℂ)) (r : ℂ) = ∫ u : ℝ, G u := rfl
  rw [hFT, ← hsplit, hL, setIntegral_congr_fun measurableSet_Ioi eR,
    setIntegral_congr_fun measurableSet_Ioi eL, v1, v2]
  push_cast
  rw [h3]
  field_simp
  ring

end Lorentz

/-! ### main statements -/

/-- (N2) |Γ(1/2+iγ)|² = π / cosh(πγ). -/
theorem stmtGammaNorm : StmtGammaNorm := fun γ => Lorentz.gammaNorm γ

/-- (N3) the Lorentzian-squared majorant. -/
theorem stmtMajorant : StmtMajorant := fun b r hb => Lorentz.majorant b r hb

/-- Fourier transform of k_b in the paperFT normalisation. -/
theorem stmtLorFT : StmtLorFT := fun b hb r => Lorentz.lorFT b hb r

/-- k_b is C² (as a complex-valued function); holds for every real b. -/
theorem contDiff_lorK (b : ℝ) (hb : 0 < b) : ContDiff ℝ 2 (fun u => ((lorK b u : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Lorentz.contDiff_lorK_real b)

/-- exponential decay (rate > 1/2) of k_b, k_b', k_b'' for b > 1/2. -/
theorem lorK_decay (b : ℝ) (hb : 1 / 2 < b) :
    ∃ a C : ℝ, 1 / 2 < a ∧ ∀ u : ℝ, ‖((lorK b u : ℝ) : ℂ)‖ ≤ C * Real.exp (-a * |u|) ∧
      ‖deriv (fun u => ((lorK b u : ℝ) : ℂ)) u‖ ≤ C * Real.exp (-a * |u|) ∧
      ‖deriv (deriv (fun u => ((lorK b u : ℝ) : ℂ))) u‖ ≤ C * Real.exp (-a * |u|) := by
  have hb0 : 0 < b := by linarith
  have hδ : 0 < (b - 1 / 2) / 2 := by linarith
  obtain ⟨D, hD, hDe⟩ : ∃ D : ℝ, 0 < D ∧ D = 1 / ((b - 1 / 2) / 2) := ⟨_, by positivity, rfl⟩
  refine ⟨b - (b - 1 / 2) / 2, 1 + b * D + b ^ 2 * D + b ^ 2 + b ^ 3 * D, by linarith, fun u => ?_⟩
  obtain ⟨hB0, hB1⟩ := Lorentz.exp_aux b ((b - 1 / 2) / 2) |u| hδ (abs_nonneg u)
  rw [← hDe] at hB1
  have ht : 0 ≤ |u| := abs_nonneg u
  have hE0 : 0 < Real.exp (-b * |u|) := Real.exp_pos _
  have hE : 0 < Real.exp (-(b - (b - 1 / 2) / 2) * |u|) := Real.exp_pos _
  have habs : abs (1 - b * |u|) ≤ 1 + b * |u| := by
    have := mul_nonneg hb0.le ht
    rw [abs_le]; constructor <;> linarith
  have n0 : ‖((lorK b u : ℝ) : ℂ)‖ = (1 + b * |u|) * Real.exp (-b * |u|) := by
    rw [Complex.norm_real, Real.norm_eq_abs, lorK, abs_of_nonneg (by positivity)]
  have n1 : ‖((Lorentz.k1 b u : ℝ) : ℂ)‖ = b ^ 2 * |u| * Real.exp (-b * |u|) := by
    rw [Complex.norm_real, Real.norm_eq_abs, Lorentz.k1, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg b), abs_of_pos hE0]
  have n2 : ‖((Lorentz.k2 b u : ℝ) : ℂ)‖ = b ^ 2 * abs (1 - b * |u|) * Real.exp (-b * |u|) := by
    rw [Complex.norm_real, Real.norm_eq_abs, Lorentz.k2, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg b), abs_of_pos hE0]
  have s1 : b ^ 2 * abs (1 - b * |u|) * Real.exp (-b * |u|)
      ≤ b ^ 2 * (1 + b * |u|) * Real.exp (-b * |u|) := by gcongr
  have p1 := mul_le_mul_of_nonneg_left hB1 hb0.le
  have p2 := mul_le_mul_of_nonneg_left hB1 (sq_nonneg b)
  have p3 := mul_le_mul_of_nonneg_left hB1 (by positivity : (0 : ℝ) ≤ b ^ 3)
  have p4 := mul_le_mul_of_nonneg_left hB0 (sq_nonneg b)
  have q1 : 0 ≤ b * D * Real.exp (-(b - (b - 1 / 2) / 2) * |u|) := by positivity
  have q2 : 0 ≤ b ^ 2 * D * Real.exp (-(b - (b - 1 / 2) / 2) * |u|) := by positivity
  have q3 : 0 ≤ b ^ 2 * Real.exp (-(b - (b - 1 / 2) / 2) * |u|) := by positivity
  have q4 : 0 ≤ b ^ 3 * D * Real.exp (-(b - (b - 1 / 2) / 2) * |u|) := by positivity
  rw [Lorentz.deriv_lorK_complex, Lorentz.deriv_k1_complex, n0, n1, n2]
  generalize Real.exp (-b * |u|) = E0 at *
  generalize Real.exp (-(b - (b - 1 / 2) / 2) * |u|) = E at *
  generalize |u| = t at *
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

end ChebyshevBias.Cheb4

#print axioms ChebyshevBias.Cheb4.stmtGammaNorm
#print axioms ChebyshevBias.Cheb4.stmtMajorant
#print axioms ChebyshevBias.Cheb4.stmtLorFT
#print axioms ChebyshevBias.Cheb4.contDiff_lorK
#print axioms ChebyshevBias.Cheb4.lorK_decay
