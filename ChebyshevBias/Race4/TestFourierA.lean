/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Race4/TestFourierA.lean — outline §4.4, D2a (StmtCoef) and D2b (StmtFourier).
Self-contained (only the frozen definitions are imported).

Proof of D2b. With E(u) = e^{iγu}, η_y(u) = η((u-y)/δ), k = g·η_y:
  k̂(γ) + G₁(γ)/(iγ) - e^{iγy} a(γ,δ)/y = -(1/(iγ)) ∫ h E,   h := k' - g' - η_y'/y = ((g - 1/y)(η_y - 1))',
and one more integration by parts gives  = (1/(iγ))² ∫ h' E,  with ∫ |h'| ≤ (2‖η'‖_∞ + ‖η''‖_∞ + 3)/y².
-/
import ChebyshevBias.Race4.Defs

set_option linter.all false

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace ChebyshevBias.Race4.TestFourierA

/-! ### generic helpers -/

lemma normE (γ u : ℝ) : ‖Complex.exp (Complex.I * γ * u)‖ = 1 := by
  have : Complex.I * (γ : ℂ) * (u : ℂ) = ((γ * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma normC (γ : ℝ) : ‖-(1 / (Complex.I * (γ : ℂ)))‖ = 1 / |γ| := by
  rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

lemma rpow_m2 {u : ℝ} (hu : 0 < u) : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le, Real.rpow_natCast]

lemma rpow_m3 {u : ℝ} (hu : 0 < u) : u ^ (-3 : ℝ) = (u ^ 3)⁻¹ := by
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le, Real.rpow_natCast]

lemma hasDerivAt_E {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * γ * u) / (Complex.I * γ))
      (Complex.exp (Complex.I * γ * x)) x := by
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
  have hne : Complex.I * (γ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hγc
  have h1 : HasDerivAt (fun u : ℝ => Complex.I * (γ : ℂ) * (u : ℂ)) (Complex.I * γ * 1) x :=
    ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (γ : ℂ))
  have h2 := h1.cexp.div_const (Complex.I * (γ : ℂ))
  convert h2 using 1
  field_simp

lemma integrable_mulE {f : ℝ → ℝ} (hf : Integrable f) (γ : ℝ) :
    Integrable (fun u : ℝ => ((f u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)) := by
  have h1 : Integrable (fun u : ℝ => ((f u : ℝ) : ℂ)) := hf.ofReal
  have hc : Continuous (fun u : ℝ => Complex.exp (Complex.I * γ * u)) := by fun_prop
  refine Integrable.mono' hf.norm (h1.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (Eventually.of_forall fun u => ?_)
  rw [norm_mul, Complex.norm_real, normE, mul_one]

/-- integration by parts on ℝ against e^{iγu}. -/
lemma ibp {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hf : Integrable f)
    (hf' : Integrable f') {γ : ℝ} (hγ : γ ≠ 0) :
    ∫ u : ℝ, ((f u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)
      = -(1 / (Complex.I * γ)) * ∫ u : ℝ, ((f' u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u) := by
  have hI2 : Integrable (fun u : ℝ => ((f' u : ℝ) : ℂ)
      * (Complex.exp (Complex.I * γ * u) / (Complex.I * γ))) := by
    have := (integrable_mulE hf' γ).div_const (Complex.I * γ)
    refine this.congr (Eventually.of_forall fun u => ?_)
    dsimp only
    ring
  have hI3 : Integrable (fun u : ℝ => ((f u : ℝ) : ℂ)
      * (Complex.exp (Complex.I * γ * u) / (Complex.I * γ))) := by
    have := (integrable_mulE hf γ).div_const (Complex.I * γ)
    refine this.congr (Eventually.of_forall fun u => ?_)
    dsimp only
    ring
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun u : ℝ => ((f u : ℝ) : ℂ))
    (v := fun u : ℝ => Complex.exp (Complex.I * γ * u) / (Complex.I * γ))
    (u' := fun u : ℝ => ((f' u : ℝ) : ℂ))
    (v' := fun u : ℝ => Complex.exp (Complex.I * γ * u))
    (fun x _ => (hd x).ofReal_comp) (fun x _ => hasDerivAt_E hγ x)
    (integrable_mulE hf γ) hI2 hI3
  have e : (fun u : ℝ => ((f' u : ℝ) : ℂ) * (Complex.exp (Complex.I * γ * u) / (Complex.I * γ)))
      = fun u : ℝ => (1 / (Complex.I * γ)) * (((f' u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)) := by
    funext u; ring
  rw [e, integral_const_mul] at key
  rw [key]; ring

lemma norm_int_le (f : ℝ → ℝ) (γ : ℝ) :
    ‖∫ u : ℝ, ((f u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)‖ ≤ ∫ u : ℝ, |f u| := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, normE, mul_one, Real.norm_eq_abs]

lemma ibp_norm {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hf : Integrable f)
    (hf' : Integrable f') {γ : ℝ} (hγ : γ ≠ 0) :
    ‖∫ u : ℝ, ((f u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)‖ ≤ 1 / |γ| * ∫ u : ℝ, |f' u| := by
  rw [ibp hd hf hf' hγ, norm_mul, normC]
  exact mul_le_mul_of_nonneg_left (norm_int_le f' γ) (by positivity)

/-- a continuous function vanishing near -∞ and O(u^p), p < -1, near +∞ is integrable. -/
lemma integrable_of_tail {f : ℝ → ℝ} (hf : Continuous f) {a b C p : ℝ} (hp : p < -1)
    (h0 : ∀ u, u < a → f u = 0) (h1 : ∀ u, b < u → |f u| ≤ C * u ^ p) : Integrable f := by
  refine hf.locallyIntegrable.integrable_of_isBigO_atBot_atTop (g := fun _ => (0 : ℝ))
    (g' := fun u : ℝ => u ^ p) ?_ ?_ ?_ ?_
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_lt_atBot a] with u hu
    simp [h0 u hu]
  · exact ⟨Iic 0, Iic_mem_atBot 0, (integrable_zero ℝ ℝ volume).integrableOn⟩
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_gt_atTop b, eventually_gt_atTop 0] with u hu hu0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu0.le p)]
    exact h1 u hu
  · exact ⟨Ioi 1, Ioi_mem_atTop 1, integrableOn_Ioi_rpow_of_lt hp one_pos⟩

lemma deriv_zero_of_const_Iic {f : ℝ → ℝ} {a c : ℝ} (hf : DifferentiableAt ℝ f a)
    (h : ∀ x, x ≤ a → f x = c) : deriv f a = 0 := by
  have h1 : HasDerivWithinAt f (deriv f a) (Iic a) a := hf.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Iic a) a :=
    (hasDerivWithinAt_const a (Iic a) c).congr (fun x hx => h x hx) (h a le_rfl)
  exact (uniqueDiffWithinAt_Iic a).eq_deriv _ h1 h2

lemma deriv_zero_of_const_Ici {f : ℝ → ℝ} {a c : ℝ} (hf : DifferentiableAt ℝ f a)
    (h : ∀ x, a ≤ x → f x = c) : deriv f a = 0 := by
  have h1 : HasDerivWithinAt f (deriv f a) (Ici a) a := hf.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Ici a) a :=
    (hasDerivWithinAt_const a (Ici a) c).congr (fun x hx => h x hx) (h a le_rfl)
  exact (uniqueDiffWithinAt_Ici a).eq_deriv _ h1 h2

lemma deriv_eq_of_eqOn_open {f g : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (h : ∀ x ∈ S, f x = g x)
    {x : ℝ} (hx : x ∈ S) : deriv f x = deriv g x :=
  Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hS.mem_nhds hx) h)

lemma interval_eq_integral {F : ℝ → ℂ} (h : ∀ t, t ∉ Ioc (0 : ℝ) 1 → F t = 0) :
    ∫ t in (0 : ℝ)..1, F t = ∫ t : ℝ, F t := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero h

lemma integral_sub3 {A B D : ℝ → ℂ} (hA : Integrable A) (hB : Integrable B) (hD : Integrable D)
    (c : ℂ) : ∫ u : ℝ, (A u - B u - c * D u) = (∫ u : ℝ, A u) - (∫ u : ℝ, B u) - c * ∫ u : ℝ, D u := by
  have h1 := integral_sub (f := fun u : ℝ => A u - B u) (g := fun u : ℝ => c * D u)
    (hA.sub hB) (hD.const_mul c)
  have h2 := integral_sub hA hB
  rw [h1, h2, integral_const_mul]

/-! ### the cutoff η = cutW -/

lemma cutW_contDiff : ContDiff ℝ ∞ cutW := by
  show ContDiff ℝ ∞ (fun v : ℝ => Real.smoothTransition (1 - v))
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma dcutW_contDiff : ContDiff ℝ ∞ (deriv cutW) := (contDiff_infty_iff_deriv.1 cutW_contDiff).2
lemma ddcutW_contDiff : ContDiff ℝ ∞ (deriv (deriv cutW)) :=
  (contDiff_infty_iff_deriv.1 dcutW_contDiff).2

lemma hasDerivAt_cutW (t : ℝ) : HasDerivAt cutW (deriv cutW t) t :=
  ((contDiff_infty_iff_deriv.1 cutW_contDiff).1 t).hasDerivAt
lemma hasDerivAt_dcutW (t : ℝ) : HasDerivAt (deriv cutW) (deriv (deriv cutW) t) t :=
  ((contDiff_infty_iff_deriv.1 dcutW_contDiff).1 t).hasDerivAt

lemma cutW_one {t : ℝ} (ht : t ≤ 0) : cutW t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma cutW_zero {t : ℝ} (ht : 1 ≤ t) : cutW t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma cutW_nonneg (t : ℝ) : 0 ≤ cutW t := Real.smoothTransition.nonneg _
lemma cutW_le_one (t : ℝ) : cutW t ≤ 1 := Real.smoothTransition.le_one _

lemma dcutW_left {t : ℝ} (ht : t ≤ 0) : deriv cutW t = 0 :=
  deriv_zero_of_const_Iic (hasDerivAt_cutW t).differentiableAt (fun x hx => cutW_one (hx.trans ht))
lemma dcutW_right {t : ℝ} (ht : 1 ≤ t) : deriv cutW t = 0 :=
  deriv_zero_of_const_Ici (hasDerivAt_cutW t).differentiableAt (fun x hx => cutW_zero (ht.trans hx))
lemma ddcutW_left {t : ℝ} (ht : t ≤ 0) : deriv (deriv cutW) t = 0 :=
  deriv_zero_of_const_Iic (hasDerivAt_dcutW t).differentiableAt
    (fun x hx => dcutW_left (hx.trans ht))
lemma ddcutW_right {t : ℝ} (ht : 1 ≤ t) : deriv (deriv cutW) t = 0 :=
  deriv_zero_of_const_Ici (hasDerivAt_dcutW t).differentiableAt
    (fun x hx => dcutW_right (ht.trans hx))

lemma eta1_bdd : ∃ M : ℝ, ∀ t, |deriv cutW t| ≤ M := by
  obtain ⟨C, hC⟩ := dcutW_contDiff.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (fun x hx => by
      rw [mem_Icc, not_and_or] at hx
      rcases hx with h | h
      · exact dcutW_left (not_le.1 h).le
      · exact dcutW_right (not_le.1 h).le))
  exact ⟨C, fun t => by simpa [Real.norm_eq_abs] using hC t⟩

lemma eta2_bdd : ∃ M : ℝ, ∀ t, |deriv (deriv cutW) t| ≤ M := by
  obtain ⟨C, hC⟩ := ddcutW_contDiff.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (fun x hx => by
      rw [mem_Icc, not_and_or] at hx
      rcases hx with h | h
      · exact ddcutW_left (not_le.1 h).le
      · exact ddcutW_right (not_le.1 h).le))
  exact ⟨C, fun t => by simpa [Real.norm_eq_abs] using hC t⟩

lemma dcutW_int : Integrable (deriv cutW) :=
  integrable_of_tail (a := 0) (b := 1) (C := 0) (p := -2) dcutW_contDiff.continuous (by norm_num)
    (fun u hu => dcutW_left hu.le) (fun u hu => by rw [dcutW_right hu.le]; simp)
lemma ddcutW_int : Integrable (deriv (deriv cutW)) :=
  integrable_of_tail (a := 0) (b := 1) (C := 0) (p := -2) ddcutW_contDiff.continuous (by norm_num)
    (fun u hu => ddcutW_left hu.le) (fun u hu => by rw [ddcutW_right hu.le]; simp)

/-! ### g = gW -/

lemma cutLow_contDiff : ContDiff ℝ ∞ cutLow := by
  show ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition (4 * u - 1))
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma gW_zero {u : ℝ} (hu : u < 1 / 4) : gW u = 0 := by
  show Real.smoothTransition (4 * u - 1) / u = 0
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]

lemma gW_inv {u : ℝ} (hu : 1 / 2 < u) : gW u = u⁻¹ := by
  show Real.smoothTransition (4 * u - 1) / u = u⁻¹
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_div]

lemma gW_contDiff : ContDiff ℝ ∞ gW := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h : gW =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with u hu
      exact gW_zero hu
    exact contDiffAt_const.congr_of_eventuallyEq h
  · show ContDiffAt ℝ ∞ (fun u : ℝ => cutLow u / u) x
    exact cutLow_contDiff.contDiffAt.div contDiffAt_id hx

lemma g1_contDiff : ContDiff ℝ ∞ (deriv gW) := (contDiff_infty_iff_deriv.1 gW_contDiff).2
lemma g2_contDiff : ContDiff ℝ ∞ (deriv (deriv gW)) := (contDiff_infty_iff_deriv.1 g1_contDiff).2

lemma hasDerivAt_g (u : ℝ) : HasDerivAt gW (deriv gW u) u :=
  ((contDiff_infty_iff_deriv.1 gW_contDiff).1 u).hasDerivAt
lemma hasDerivAt_g1 (u : ℝ) : HasDerivAt (deriv gW) (deriv (deriv gW) u) u :=
  ((contDiff_infty_iff_deriv.1 g1_contDiff).1 u).hasDerivAt

lemma g1_zero {u : ℝ} (hu : u < 1 / 4) : deriv gW u = 0 := by
  rw [deriv_eq_of_eqOn_open (S := Iio (1 / 4 : ℝ)) (g := fun _ => (0 : ℝ)) isOpen_Iio (fun x hx => gW_zero hx)
    (show u ∈ Iio (1 / 4 : ℝ) from hu)]
  exact deriv_const _ _

lemma g2_zero {u : ℝ} (hu : u < 1 / 4) : deriv (deriv gW) u = 0 := by
  rw [deriv_eq_of_eqOn_open (S := Iio (1 / 4 : ℝ)) (g := fun _ => (0 : ℝ)) isOpen_Iio (fun x hx => g1_zero hx)
    (show u ∈ Iio (1 / 4 : ℝ) from hu)]
  exact deriv_const _ _

lemma g1_inv {u : ℝ} (hu : 1 / 2 < u) : deriv gW u = -(u ^ 2)⁻¹ := by
  rw [deriv_eq_of_eqOn_open (S := Ioi (1 / 2 : ℝ)) (g := fun v : ℝ => v⁻¹) isOpen_Ioi (fun x hx => gW_inv hx)
    (show u ∈ Ioi (1 / 2 : ℝ) from hu)]
  exact (hasDerivAt_inv (by linarith : u ≠ 0)).deriv

lemma g2_inv {u : ℝ} (hu : 1 / 2 < u) : deriv (deriv gW) u = 2 / u ^ 3 := by
  have hu0 : u ≠ 0 := by linarith
  rw [deriv_eq_of_eqOn_open (S := Ioi (1 / 2 : ℝ)) (g := fun v : ℝ => -(v ^ 2)⁻¹) isOpen_Ioi (fun x hx => g1_inv hx)
    (show u ∈ Ioi (1 / 2 : ℝ) from hu)]
  have h : HasDerivAt (fun v : ℝ => -(v ^ 2)⁻¹) (2 / u ^ 3) u := by
    have h0 := ((hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu0)).neg
    convert h0 using 1
    field_simp
    simp
  exact h.deriv

lemma g1_int : Integrable (deriv gW) :=
  integrable_of_tail (a := 1 / 4) (b := 1 / 2) (C := 1) (p := -2) g1_contDiff.continuous
    (by norm_num) (fun u hu => g1_zero hu) (fun u hu => by
      have hu0 : 0 < u := by linarith
      rw [g1_inv hu, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (u ^ 2)⁻¹), rpow_m2 hu0,
        one_mul])

lemma g2_int : Integrable (deriv (deriv gW)) :=
  integrable_of_tail (a := 1 / 4) (b := 1 / 2) (C := 2) (p := -3) g2_contDiff.continuous
    (by norm_num) (fun u hu => g2_zero hu) (fun u hu => by
      have hu0 : 0 < u := by linarith
      rw [g2_inv hu, abs_of_pos (by positivity : (0 : ℝ) < 2 / u ^ 3), rpow_m3 hu0,
        div_eq_mul_inv])

/-! ### D2a: the coefficient bounds -/

/-- the integrand of aCoef. -/
def Fk (γ δ t : ℝ) : ℂ := ((deriv cutW t : ℝ) : ℂ) * Complex.exp (Complex.I * γ * δ * t)

lemma aCoef_eq (γ δ : ℝ) :
    aCoef γ δ = -(1 / (Complex.I * γ)) * ∫ t in (0 : ℝ)..1, Fk γ δ t := rfl

lemma Fk_eq (γ δ t : ℝ) :
    Fk γ δ t = ((deriv cutW t : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ * δ : ℝ) : ℂ) * t) := by
  simp only [Fk, Complex.ofReal_mul, mul_assoc]

lemma not_Ioc {t : ℝ} (ht : t ∉ Ioc (0 : ℝ) 1) : t ≤ 0 ∨ 1 ≤ t := by
  by_cases h : t ≤ 0
  · exact Or.inl h
  · right
    by_contra h'
    exact ht ⟨not_le.1 h, (not_le.1 h').le⟩

lemma Fk_zero (γ δ : ℝ) : ∀ t, t ∉ Ioc (0 : ℝ) 1 → Fk γ δ t = 0 := by
  intro t ht
  have : deriv cutW t = 0 := (not_Ioc ht).elim dcutW_left dcutW_right
  simp [Fk, this]

lemma A_bound1 {M1 : ℝ} (hM1 : ∀ t, |deriv cutW t| ≤ M1) (γ δ : ℝ) :
    ‖∫ t in (0 : ℝ)..1, Fk γ δ t‖ ≤ M1 := by
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖Fk γ δ t‖ ≤ M1 := fun t _ => by
    rw [Fk_eq, norm_mul, Complex.norm_real, normE, mul_one]; exact hM1 t
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa using h

lemma A_bound2 {M2 : ℝ} (hM2 : ∀ t, |deriv (deriv cutW) t| ≤ M2) {γ δ : ℝ} (hγ : γ ≠ 0)
    (hδ : 0 < δ) : ‖∫ t in (0 : ℝ)..1, Fk γ δ t‖ ≤ 1 / |γ * δ| * M2 := by
  have e1 : ∫ t in (0 : ℝ)..1, Fk γ δ t
      = ∫ t : ℝ, ((deriv cutW t : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ * δ : ℝ) : ℂ) * t) := by
    rw [interval_eq_integral (Fk_zero γ δ)]
    exact integral_congr_ae (Eventually.of_forall fun t => Fk_eq γ δ t)
  have h0 : ∀ t, t ∉ Ioc (0 : ℝ) 1 → ((deriv (deriv cutW) t : ℝ) : ℂ)
      * Complex.exp (Complex.I * ((γ * δ : ℝ) : ℂ) * t) = 0 := by
    intro t ht
    have : deriv (deriv cutW) t = 0 := (not_Ioc ht).elim ddcutW_left ddcutW_right
    simp [this]
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖((deriv (deriv cutW) t : ℝ) : ℂ)
      * Complex.exp (Complex.I * ((γ * δ : ℝ) : ℂ) * t)‖ ≤ M2 := fun t _ => by
    rw [norm_mul, Complex.norm_real, normE, mul_one]; exact hM2 t
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [e1, ibp hasDerivAt_dcutW dcutW_int ddcutW_int (mul_ne_zero hγ hδ.ne'), norm_mul, normC,
    ← interval_eq_integral h0]
  exact mul_le_mul_of_nonneg_left (by simpa using h) (by positivity)

/-! ### D2b: the Fourier decomposition -/

def eY (y δ u : ℝ) : ℝ := cutW ((u - y) / δ)
def e1 (y δ u : ℝ) : ℝ := deriv cutW ((u - y) / δ) / δ
def e2 (y δ u : ℝ) : ℝ := deriv (deriv cutW) ((u - y) / δ) / δ / δ
/-- k' -/
def k1 (y δ u : ℝ) : ℝ := deriv gW u * eY y δ u + gW u * e1 y δ u
/-- h = k' - g' - η_y'/y -/
def hF (y δ u : ℝ) : ℝ := deriv gW u * (eY y δ u - 1) + (gW u - 1 / y) * e1 y δ u
/-- h' -/
def hF1 (y δ u : ℝ) : ℝ :=
  deriv (deriv gW) u * (eY y δ u - 1) + 2 * deriv gW u * e1 y δ u + (gW u - 1 / y) * e2 y δ u

lemma hasDerivAt_arg (y δ u : ℝ) : HasDerivAt (fun u : ℝ => (u - y) / δ) (1 / δ) u :=
  ((hasDerivAt_id u).sub_const y).div_const δ

lemma hasDerivAt_eY (y δ u : ℝ) : HasDerivAt (eY y δ) (e1 y δ u) u := by
  have h := (hasDerivAt_cutW ((u - y) / δ)).comp u (hasDerivAt_arg y δ u)
  exact h.congr_deriv (by unfold e1; ring)

lemma hasDerivAt_e1 (y δ u : ℝ) : HasDerivAt (e1 y δ) (e2 y δ u) u := by
  have h := ((hasDerivAt_dcutW ((u - y) / δ)).comp u (hasDerivAt_arg y δ u)).div_const δ
  exact h.congr_deriv (by unfold e2; ring)

lemma arg_nonpos {y δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ y) : (u - y) / δ ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
lemma arg_one_le {y δ u : ℝ} (hδ : 0 < δ) (hu : y + δ ≤ u) : 1 ≤ (u - y) / δ := by
  rw [le_div_iff₀ hδ]; linarith

lemma eY_left {y δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ y) : eY y δ u = 1 := cutW_one (arg_nonpos hδ hu)
lemma eY_right {y δ u : ℝ} (hδ : 0 < δ) (hu : y + δ ≤ u) : eY y δ u = 0 :=
  cutW_zero (arg_one_le hδ hu)
lemma eY_nonneg (y δ u : ℝ) : 0 ≤ eY y δ u := cutW_nonneg _
lemma eY_le_one (y δ u : ℝ) : eY y δ u ≤ 1 := cutW_le_one _
lemma e1_left {y δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ y) : e1 y δ u = 0 := by
  unfold e1; rw [dcutW_left (arg_nonpos hδ hu), zero_div]
lemma e1_right {y δ u : ℝ} (hδ : 0 < δ) (hu : y + δ ≤ u) : e1 y δ u = 0 := by
  unfold e1; rw [dcutW_right (arg_one_le hδ hu), zero_div]
lemma e2_left {y δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ y) : e2 y δ u = 0 := by
  unfold e2; rw [ddcutW_left (arg_nonpos hδ hu), zero_div, zero_div]
lemma e2_right {y δ u : ℝ} (hδ : 0 < δ) (hu : y + δ ≤ u) : e2 y δ u = 0 := by
  unfold e2; rw [ddcutW_right (arg_one_le hδ hu), zero_div, zero_div]

lemma cont_arg (y δ : ℝ) : Continuous (fun u : ℝ => (u - y) / δ) := by fun_prop
lemma eY_cont (y δ : ℝ) : Continuous (eY y δ) := cutW_contDiff.continuous.comp (cont_arg y δ)
lemma e1_cont (y δ : ℝ) : Continuous (e1 y δ) :=
  (dcutW_contDiff.continuous.comp (cont_arg y δ)).div_const δ
lemma e2_cont (y δ : ℝ) : Continuous (e2 y δ) :=
  ((ddcutW_contDiff.continuous.comp (cont_arg y δ)).div_const δ).div_const δ

lemma hasDerivAt_k (y δ u : ℝ) : HasDerivAt (fun u : ℝ => gW u * eY y δ u) (k1 y δ u) u :=
  (hasDerivAt_g u).mul (hasDerivAt_eY y δ u)

lemma hasDerivAt_hF (y δ u : ℝ) : HasDerivAt (hF y δ) (hF1 y δ u) u := by
  have a := (hasDerivAt_g1 u).mul ((hasDerivAt_eY y δ u).sub_const 1)
  have b := ((hasDerivAt_g u).sub_const (1 / y)).mul (hasDerivAt_e1 y δ u)
  exact (a.add b).congr_deriv (by unfold hF1; ring)

lemma k_cont (y δ : ℝ) : Continuous (fun u : ℝ => gW u * eY y δ u) :=
  gW_contDiff.continuous.mul (eY_cont y δ)
lemma k1_cont (y δ : ℝ) : Continuous (k1 y δ) :=
  (g1_contDiff.continuous.mul (eY_cont y δ)).add (gW_contDiff.continuous.mul (e1_cont y δ))
lemma hF_cont (y δ : ℝ) : Continuous (hF y δ) :=
  (g1_contDiff.continuous.mul ((eY_cont y δ).sub continuous_const)).add
    ((gW_contDiff.continuous.sub continuous_const).mul (e1_cont y δ))
lemma hF1_cont (y δ : ℝ) : Continuous (hF1 y δ) :=
  ((g2_contDiff.continuous.mul ((eY_cont y δ).sub continuous_const)).add
    ((continuous_const.mul g1_contDiff.continuous).mul (e1_cont y δ))).add
    ((gW_contDiff.continuous.sub continuous_const).mul (e2_cont y δ))

lemma hF_left {y δ u : ℝ} (hδ : 0 < δ) (hu : u < y) : hF y δ u = 0 := by
  unfold hF; rw [eY_left hδ hu.le, e1_left hδ hu.le]; ring
lemma hF_right {y δ u : ℝ} (hy : 1 ≤ y) (hδ : 0 < δ) (hu : y + δ < u) :
    hF y δ u = (u ^ 2)⁻¹ := by
  unfold hF
  rw [eY_right hδ hu.le, e1_right hδ hu.le, g1_inv (by linarith)]; ring
lemma hF1_left {y δ u : ℝ} (hδ : 0 < δ) (hu : u < y) : hF1 y δ u = 0 := by
  unfold hF1; rw [eY_left hδ hu.le, e1_left hδ hu.le, e2_left hδ hu.le]; ring
lemma hF1_right {y δ u : ℝ} (hy : 1 ≤ y) (hδ : 0 < δ) (hu : y + δ < u) :
    hF1 y δ u = -(2 / u ^ 3) := by
  unfold hF1
  rw [eY_right hδ hu.le, e1_right hδ hu.le, e2_right hδ hu.le, g2_inv (by linarith)]; ring

lemma hF_int {y δ : ℝ} (hy : 1 ≤ y) (hδ : 0 < δ) : Integrable (hF y δ) :=
  integrable_of_tail (a := y) (b := y + δ) (C := 1) (p := -2) (hF_cont y δ) (by norm_num)
    (fun u hu => hF_left hδ hu) (fun u hu => by
      have hu0 : 0 < u := by linarith
      rw [hF_right hy hδ hu, abs_of_pos (by positivity : (0 : ℝ) < (u ^ 2)⁻¹), rpow_m2 hu0,
        one_mul])

lemma hF1_int {y δ : ℝ} (hy : 1 ≤ y) (hδ : 0 < δ) : Integrable (hF1 y δ) :=
  integrable_of_tail (a := y) (b := y + δ) (C := 2) (p := -3) (hF1_cont y δ) (by norm_num)
    (fun u hu => hF1_left hδ hu) (fun u hu => by
      have hu0 : 0 < u := by linarith
      rw [hF1_right hy hδ hu, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / u ^ 3),
        rpow_m3 hu0, div_eq_mul_inv])

lemma k_int {y δ : ℝ} (hδ : 0 < δ) : Integrable (fun u : ℝ => gW u * eY y δ u) :=
  integrable_of_tail (a := 1 / 4) (b := y + δ) (C := 0) (p := -2) (k_cont y δ) (by norm_num)
    (fun u hu => by rw [gW_zero hu, zero_mul])
    (fun u hu => by rw [eY_right hδ hu.le, mul_zero, abs_zero, zero_mul])

lemma k1_int {y δ : ℝ} (hδ : 0 < δ) : Integrable (k1 y δ) :=
  integrable_of_tail (a := 1 / 4) (b := y + δ) (C := 0) (p := -2) (k1_cont y δ) (by norm_num)
    (fun u hu => by unfold k1; rw [gW_zero hu, g1_zero hu]; ring)
    (fun u hu => by
      unfold k1; rw [eY_right hδ hu.le, e1_right hδ hu.le, mul_zero, mul_zero, add_zero, abs_zero,
        zero_mul])

lemma e1_int {y δ : ℝ} (hδ : 0 < δ) : Integrable (e1 y δ) :=
  integrable_of_tail (a := y) (b := y + δ) (C := 0) (p := -2) (e1_cont y δ) (by norm_num)
    (fun u hu => e1_left hδ hu.le)
    (fun u hu => by rw [e1_right hδ hu.le, abs_zero, zero_mul])

/-- pointwise domination of h'. -/
lemma hF1_bound {M1 M2 : ℝ} (hM1 : ∀ t, |deriv cutW t| ≤ M1)
    (hM2 : ∀ t, |deriv (deriv cutW) t| ≤ M2) {y δ : ℝ} (hy : 1 ≤ y) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (u : ℝ) :
    |hF1 y δ u| ≤ (Icc y (y + δ)).indicator (fun _ : ℝ => (2 + 2 * M1 + M2) / (δ * y ^ 2)) u
      + (Ioi y).indicator (fun v : ℝ => 2 * v ^ (-3 : ℝ)) u := by
  have hy0 : 0 < y := by linarith
  have hδne : δ ≠ 0 := hδ.ne'
  have hM1' : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have hM2' : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  have hn1 : 0 ≤ (Icc y (y + δ)).indicator (fun _ : ℝ => (2 + 2 * M1 + M2) / (δ * y ^ 2)) u :=
    Set.indicator_nonneg (fun _ _ => by positivity) u
  have hn2 : 0 ≤ (Ioi y).indicator (fun v : ℝ => 2 * v ^ (-3 : ℝ)) u :=
    Set.indicator_nonneg (fun v hv => by
      have : 0 < v := lt_trans hy0 hv
      positivity) u
  rcases lt_or_ge u y with hu | hu
  · rw [hF1_left hδ hu, abs_zero]
    exact add_nonneg hn1 hn2
  rcases le_or_gt u (y + δ) with hu' | hu'
  · have hu0 : 0 < u := by linarith
    have hu2 : (1 / 2 : ℝ) < u := by linarith
    have hu1 : 1 ≤ u := by linarith
    have h1 : u ∈ Icc y (y + δ) := ⟨hu, hu'⟩
    rw [Set.indicator_of_mem h1]
    have he : |eY y δ u - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [eY_nonneg y δ u, eY_le_one y δ u]
    have he1 : |e1 y δ u| ≤ M1 / δ := by
      unfold e1; rw [abs_div, abs_of_pos hδ]
      exact div_le_div_of_nonneg_right (hM1 _) hδ.le
    have he2 : |e2 y δ u| ≤ M2 / δ / δ := by
      unfold e2; rw [abs_div, abs_div, abs_of_pos hδ]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hM2 _) hδ.le) hδ.le
    have hyu2 : y ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hy0.le hu 2
    have hA : |deriv (deriv gW) u * (eY y δ u - 1)| ≤ 2 / (δ * y ^ 2) := by
      rw [abs_mul, g2_inv hu2, abs_of_pos (by positivity : (0 : ℝ) < 2 / u ^ 3)]
      have h3 : δ * y ^ 2 ≤ u ^ 3 := by
        have h4 : δ * y ^ 2 ≤ 1 * y ^ 2 := mul_le_mul_of_nonneg_right hδ1 (by positivity)
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u - 1) (sq_nonneg u)]
      calc 2 / u ^ 3 * |eY y δ u - 1| ≤ 2 / u ^ 3 * 1 :=
            mul_le_mul_of_nonneg_left he (by positivity)
        _ = 2 / u ^ 3 := mul_one _
        _ ≤ 2 / (δ * y ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
    have hB : |2 * deriv gW u * e1 y δ u| ≤ 2 * M1 / (δ * y ^ 2) := by
      rw [abs_mul, abs_mul, g1_inv hu2, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (u ^ 2)⁻¹),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h5 : (u ^ 2)⁻¹ ≤ (y ^ 2)⁻¹ := inv_anti₀ (by positivity) hyu2
      calc 2 * (u ^ 2)⁻¹ * |e1 y δ u| ≤ 2 * (y ^ 2)⁻¹ * (M1 / δ) :=
            mul_le_mul (by linarith) he1 (abs_nonneg _) (by positivity)
        _ = 2 * M1 / (δ * y ^ 2) := by ring
    have hC : |(gW u - 1 / y) * e2 y δ u| ≤ M2 / (δ * y ^ 2) := by
      rw [abs_mul, gW_inv hu2]
      have h4 : |u⁻¹ - 1 / y| ≤ δ / y ^ 2 := by
        have e : u⁻¹ - 1 / y = -((u - y) / (u * y)) := by
          field_simp <;> ring
        have h6 : 0 ≤ (u - y) / (u * y) := div_nonneg (by linarith) (by positivity)
        rw [e, abs_neg, abs_of_nonneg h6, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u - y) (sq_nonneg y),
          mul_nonneg (mul_nonneg hδ.le hy0.le) (by linarith : (0 : ℝ) ≤ u - y),
          mul_nonneg (by linarith : (0 : ℝ) ≤ δ - (u - y)) (sq_nonneg y)]
      calc |u⁻¹ - 1 / y| * |e2 y δ u| ≤ δ / y ^ 2 * (M2 / δ / δ) :=
            mul_le_mul h4 he2 (abs_nonneg _) (by positivity)
        _ = M2 / (δ * y ^ 2) := by field_simp
    calc |hF1 y δ u| ≤ |deriv (deriv gW) u * (eY y δ u - 1)| + |2 * deriv gW u * e1 y δ u|
          + |(gW u - 1 / y) * e2 y δ u| := abs_add_three _ _ _
      _ ≤ 2 / (δ * y ^ 2) + 2 * M1 / (δ * y ^ 2) + M2 / (δ * y ^ 2) :=
          add_le_add (add_le_add hA hB) hC
      _ = (2 + 2 * M1 + M2) / (δ * y ^ 2) := by ring
      _ ≤ _ := le_add_of_nonneg_right hn2
  · have hu0 : 0 < u := by linarith
    have h1 : u ∉ Icc y (y + δ) := fun h => absurd h.2 (not_le.2 hu')
    have h2 : u ∈ Ioi y := by simp only [mem_Ioi]; linarith
    have e : |hF1 y δ u| = 2 * u ^ (-3 : ℝ) := by
      rw [hF1_right hy hδ hu', abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / u ^ 3),
        rpow_m3 hu0, div_eq_mul_inv]
    rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
    exact e.le

lemma hF1_integral_le {M1 M2 : ℝ} (hM1 : ∀ t, |deriv cutW t| ≤ M1)
    (hM2 : ∀ t, |deriv (deriv cutW) t| ≤ M2) {y δ : ℝ} (hy : 1 ≤ y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ u : ℝ, |hF1 y δ u| ≤ (2 * M1 + M2 + 3) / y ^ 2 := by
  have hy0 : 0 < y := by linarith
  have hδne : δ ≠ 0 := hδ.ne'
  have hB1 : Integrable ((Icc y (y + δ)).indicator
      (fun _ : ℝ => (2 + 2 * M1 + M2) / (δ * y ^ 2))) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hB2' : IntegrableOn (fun v : ℝ => 2 * v ^ (-3 : ℝ)) (Ioi y) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hy0).const_mul 2
  have hB2 : Integrable ((Ioi y).indicator (fun v : ℝ => 2 * v ^ (-3 : ℝ))) :=
    hB2'.integrable_indicator measurableSet_Ioi
  have hI1 : ∫ u : ℝ, (Icc y (y + δ)).indicator (fun _ : ℝ => (2 + 2 * M1 + M2) / (δ * y ^ 2)) u
      = (2 + 2 * M1 + M2) / y ^ 2 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, add_sub_cancel_left]
    field_simp
  have hI2 : ∫ u : ℝ, (Ioi y).indicator (fun v : ℝ => 2 * v ^ (-3 : ℝ)) u = 1 / y ^ 2 := by
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hy0,
      show (-3 : ℝ) + 1 = -2 by norm_num, rpow_m2 hy0]
    ring
  calc ∫ u : ℝ, |hF1 y δ u|
      ≤ ∫ u : ℝ, ((Icc y (y + δ)).indicator (fun _ : ℝ => (2 + 2 * M1 + M2) / (δ * y ^ 2)) u
          + (Ioi y).indicator (fun v : ℝ => 2 * v ^ (-3 : ℝ)) u) :=
        integral_mono_of_nonneg (Eventually.of_forall fun u => abs_nonneg _) (hB1.add hB2)
          (Eventually.of_forall (hF1_bound hM1 hM2 hy hδ hδ1))
    _ = (∫ u : ℝ, (Icc y (y + δ)).indicator (fun _ : ℝ => (2 + 2 * M1 + M2) / (δ * y ^ 2)) u)
          + ∫ u : ℝ, (Ioi y).indicator (fun v : ℝ => 2 * v ^ (-3 : ℝ)) u := integral_add hB1 hB2
    _ = (2 * M1 + M2 + 3) / y ^ 2 := by rw [hI1, hI2]; ring

/-- the substitution u = y + δt in the η'-term. -/
lemma int_e1 (γ y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ u : ℝ, ((e1 y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)
      = Complex.exp (Complex.I * γ * y) * ∫ t in (0 : ℝ)..1, Fk γ δ t := by
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hpt : ∀ u : ℝ, ((e1 y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)
      = ((1 / δ : ℝ) : ℂ) * Complex.exp (Complex.I * γ * y) * Fk γ δ ((u - y) / δ) := by
    intro u
    have h1 : (δ : ℂ) * (((u - y) / δ : ℝ) : ℂ) = (u : ℂ) - (y : ℂ) := by
      push_cast; field_simp
    have h2 : Complex.I * (γ : ℂ) * (u : ℂ)
        = Complex.I * γ * y + Complex.I * γ * δ * (((u - y) / δ : ℝ) : ℂ) := by
      linear_combination (-(Complex.I * (γ : ℂ))) * h1
    unfold Fk e1
    rw [h2, Complex.exp_add]
    push_cast
    ring
  have hs : ∫ u : ℝ, Fk γ δ ((u - y) / δ) = ∫ v : ℝ, Fk γ δ (v / δ) :=
    integral_sub_right_eq_self (fun v : ℝ => Fk γ δ (v / δ)) y
  calc ∫ u : ℝ, ((e1 y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)
      = ∫ u : ℝ, ((1 / δ : ℝ) : ℂ) * Complex.exp (Complex.I * γ * y) * Fk γ δ ((u - y) / δ) :=
        integral_congr_ae (Eventually.of_forall hpt)
    _ = ((1 / δ : ℝ) : ℂ) * Complex.exp (Complex.I * γ * y) * ∫ u : ℝ, Fk γ δ ((u - y) / δ) :=
        integral_const_mul _ _
    _ = ((1 / δ : ℝ) : ℂ) * Complex.exp (Complex.I * γ * y) * ∫ v : ℝ, Fk γ δ (v / δ) := by
        rw [hs]
    _ = ((1 / δ : ℝ) : ℂ) * Complex.exp (Complex.I * γ * y) * (|δ| • ∫ t : ℝ, Fk γ δ t) := by
        rw [Measure.integral_comp_div (Fk γ δ) δ]
    _ = Complex.exp (Complex.I * γ * y) * ∫ t in (0 : ℝ)..1, Fk γ δ t := by
        rw [abs_of_pos hδ, interval_eq_integral (Fk_zero γ δ), Complex.real_smul]
        push_cast
        field_simp

lemma fourier_main {M1 M2 : ℝ} (hM1 : ∀ t, |deriv cutW t| ≤ M1)
    (hM2 : ∀ t, |deriv (deriv cutW) t| ≤ M2) {γ y δ : ℝ} (hγ : γ ≠ 0) (hy : 1 ≤ y) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ‖Zeta23.paperFT (kTest y δ) (γ : ℂ)
        - (-(G1 γ) / (Complex.I * γ) + Complex.exp (Complex.I * γ * y) * aCoef γ δ / y)‖
      ≤ (2 * M1 + M2 + 3) / (γ ^ 2 * y ^ 2) := by
  have hy0 : 0 < y := by linarith
  have hγ' : 0 < |γ| := abs_pos.2 hγ
  have hk : Zeta23.paperFT (kTest y δ) (γ : ℂ)
      = -(1 / (Complex.I * γ)) * ∫ u : ℝ, ((k1 y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u) :=
    ibp (f := fun u : ℝ => gW u * eY y δ u) (hasDerivAt_k y δ) (k_int hδ) (k1_int hδ) hγ
  have hpt : ∀ u : ℝ, ((hF y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)
      = ((k1 y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)
        - ((deriv gW u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)
        - (1 / (y : ℂ)) * (((e1 y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)) := by
    intro u
    unfold hF k1
    push_cast
    ring
  have hS2 : ∫ u : ℝ, ((hF y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)
      = (∫ u : ℝ, ((k1 y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)) - G1 γ
        - (1 / (y : ℂ)) * ∫ u : ℝ, ((e1 y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u) :=
    (integral_congr_ae (Eventually.of_forall hpt)).trans
      (integral_sub3 (integrable_mulE (k1_int hδ) γ) (integrable_mulE g1_int γ)
        (integrable_mulE (e1_int hδ) γ) _)
  have hS3 := int_e1 γ y hδ
  have hS5 : ∫ u : ℝ, ((hF y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)
      = -(1 / (Complex.I * γ))
        * ∫ u : ℝ, ((hF1 y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u) :=
    ibp (hasDerivAt_hF y δ) (hF_int hy hδ) (hF1_int hy hδ) hγ
  have hN : ‖∫ u : ℝ, ((hF1 y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)‖
      ≤ (2 * M1 + M2 + 3) / y ^ 2 :=
    (norm_int_le (hF1 y δ) γ).trans (hF1_integral_le hM1 hM2 hy hδ hδ1)
  have key : Zeta23.paperFT (kTest y δ) (γ : ℂ)
        - (-(G1 γ) / (Complex.I * γ) + Complex.exp (Complex.I * γ * y) * aCoef γ δ / y)
      = -(1 / (Complex.I * γ)) * (-(1 / (Complex.I * γ))
        * ∫ u : ℝ, ((hF1 y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)) := by
    rw [← hS5, hS2, hS3, hk, aCoef_eq]
    ring
  rw [key, norm_mul, norm_mul, normC]
  calc 1 / |γ| * (1 / |γ| * ‖∫ u : ℝ, ((hF1 y δ u : ℝ) : ℂ) * Complex.exp (Complex.I * γ * u)‖)
      ≤ 1 / |γ| * (1 / |γ| * ((2 * M1 + M2 + 3) / y ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN (by positivity)) (by positivity)
    _ = (2 * M1 + M2 + 3) / (γ ^ 2 * y ^ 2) := by rw [← sq_abs γ]; ring

end ChebyshevBias.Race4.TestFourierA

namespace ChebyshevBias.Race4
open TestFourierA

/-- **D2a** (StmtCoef). -/
theorem stmtCoefA : StmtCoef := by
  obtain ⟨M1, hM1⟩ := eta1_bdd
  obtain ⟨M2, hM2⟩ := eta2_bdd
  have hM1' : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have hM2' : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  have hC3 : 0 ≤ ∫ u : ℝ, |deriv (deriv gW) u| := integral_nonneg (fun u => abs_nonneg _)
  refine ⟨M1 + M2 + ∫ u : ℝ, |deriv (deriv gW) u|, fun γ δ hγ hδ => ?_⟩
  have hγ' : 0 < |γ| := abs_pos.2 hγ
  have hγ2 : 0 < γ ^ 2 := by have := pow_pos hγ' 2; rwa [sq_abs] at this
  have hna : ‖aCoef γ δ‖ = 1 / |γ| * ‖∫ t in (0 : ℝ)..1, Fk γ δ t‖ := by
    rw [aCoef_eq, norm_mul, normC]
  refine ⟨?_, ?_, ?_⟩
  · rw [hna]
    refine (mul_le_mul_of_nonneg_left (A_bound1 hM1 γ δ) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, one_mul]
    gcongr
    linarith
  · rw [hna]
    refine (mul_le_mul_of_nonneg_left (A_bound2 hM2 hγ hδ) (by positivity)).trans ?_
    have e : 1 / |γ| * (1 / |γ * δ| * M2) = M2 / (γ ^ 2 * δ) := by
      rw [abs_mul, abs_of_pos hδ, ← sq_abs γ]; ring
    rw [e]
    gcongr
    linarith
  · have h : ‖G1 γ‖ ≤ 1 / |γ| * ∫ u : ℝ, |deriv (deriv gW) u| :=
      ibp_norm hasDerivAt_g1 g1_int g2_int hγ
    refine h.trans ?_
    rw [div_mul_eq_mul_div, one_mul]
    gcongr
    linarith

/-- **D2b** (StmtFourier). -/
theorem stmtFourierA : StmtFourier := by
  obtain ⟨M1, hM1⟩ := eta1_bdd
  obtain ⟨M2, hM2⟩ := eta2_bdd
  exact ⟨2 * M1 + M2 + 3, fun γ y δ hγ hy hδ hδ1 => fourier_main hM1 hM2 hγ hy hδ hδ1⟩

end ChebyshevBias.Race4
