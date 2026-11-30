/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Cheb4/NoZeroA.lean — the core of the converse (outline §4 (N)):
a one-sided bound of Chebyshev's sum by x^θ pushes the zero-free region of L(s, χ₄) to
Re s > max θ (1/2).  Unconditional: no axiom; the inputs are interface statements of Cheb4/Defs.lean
taken as hypotheses.
-/
import Mathlib
import ChebyshevBias.Cheb4.Defs
import ChebyshevBias.Race4.Chi4

set_option linter.all false

open MeasureTheory Filter Topology ProbabilityTheory

noncomputable section
namespace ChebyshevBias.Cheb4
namespace NoZeroA

open ChebyshevBias.Race4

local notation "L4" => DirichletCharacter.LFunction chi4

/-! ## Definitions -/

/-- A(x) = x^θ − ε·f(x) (ε = 1: upper bound case, ε = −1: lower bound case). -/
def Afun (θ ε : ℝ) (x : ℝ) : ℝ := x ^ θ - ε * chebSum x

/-- the entire low part E_{x₀}(s) = ∫₀^{x₀} f(x) x^{−s−1} dx. -/
def Elow (x₀ : ℝ) (s : ℂ) : ℂ :=
  ∫ x in Set.Ioc (0 : ℝ) x₀, ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)

/-- H(s) = x₀^{θ−s}/(s−θ) = ∫_{x₀}^∞ x^{θ−s−1} dx. -/
def Hfun (θ x₀ : ℝ) (s : ℂ) : ℂ := (x₀ : ℂ) ^ ((θ : ℂ) - s) / (s - θ)

/-- the transform M(s) = ∫_{x₀}^∞ A(x) x^{−s−1} dx as a complex MGF. -/
def Mfun (θ ε x₀ : ℝ) (s : ℂ) : ℂ := complexMGF lX (lMeas (Afun θ ε) x₀) s

/-- Ψ = (E + ε(H − M))/Γ + R: equals P + R for large Re s, a logarithm of L. -/
def Psi (θ ε x₀ : ℝ) (R : ℂ → ℂ) (s : ℂ) : ℂ :=
  (Elow x₀ s + (ε : ℂ) * (Hfun θ x₀ s - Mfun θ ε x₀ s)) * (Complex.Gamma s)⁻¹ + R s

/-! ## Basic facts -/

theorem measurable_lX : Measurable lX := by
  unfold lX
  exact (Real.measurable_log.comp (measurable_id.max measurable_const)).neg

theorem lX_nonpos (y : ℝ) : lX y ≤ 0 := by
  unfold lX
  have := Real.log_nonneg (le_max_right y 1)
  linarith

theorem measurable_Afun (hmeas : Measurable chebSum) (θ ε : ℝ) : Measurable (Afun θ ε) := by
  unfold Afun
  exact (measurable_id.pow_const θ).sub (hmeas.const_mul ε)

/-- integrability of A(x) x^{−t−1} on (x₀,∞) puts t in the integrableExpSet. -/
theorem mem_integrableExpSet {A : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (hA : Measurable A)
    (hpos : ∀ x, x₀ < x → 0 ≤ A x) {t : ℝ}
    (hint : IntegrableOn (fun x : ℝ => ((A x : ℝ) : ℂ) * (x : ℂ) ^ (-(t : ℂ) - 1)) (Set.Ioi x₀)) :
    t ∈ integrableExpSet lX (lMeas A x₀) := by
  have hdm : Measurable (fun x : ℝ => ENNReal.ofReal (A x / x)) :=
    (hA.div measurable_id).ennreal_ofReal
  show Integrable (fun x => Real.exp (t * lX x)) (lMeas A x₀)
  unfold lMeas
  rw [integrable_withDensity_iff hdm (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine hint.norm.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  refine ae_of_all _ fun x hx => ?_
  have hx1 : 1 < x := lt_of_le_of_lt hx₀ hx
  have hx0 : 0 < x := by linarith
  have hA0 : 0 ≤ A x := hpos x hx
  show ‖((A x : ℝ) : ℂ) * (x : ℂ) ^ (-(t : ℂ) - 1)‖
    = Real.exp (t * lX x) * (ENNReal.ofReal (A x / x)).toReal
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_of_nonneg hA0,
    ENNReal.toReal_ofReal (div_nonneg hA0 hx0.le)]
  have hre : (-(t : ℂ) - 1).re = -t - 1 := by simp
  rw [hre, Real.rpow_sub_one hx0.ne', Real.rpow_def_of_pos hx0]
  unfold lX
  rw [max_eq_left hx1.le]
  have e : Real.log x * -t = t * -Real.log x := by ring
  rw [e]
  ring

/-- pointwise decomposition of the integrand. -/
theorem A_decomp (θ ε : ℝ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ((Afun θ ε x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)
      = (x : ℂ) ^ ((θ : ℂ) - s - 1) - (ε : ℂ) * (((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  unfold Afun
  have e : (θ : ℂ) - s - 1 = (θ : ℂ) + (-s - 1) := by ring
  rw [e, Complex.cpow_add _ _ hx', ← Complex.ofReal_cpow hx.le]
  push_cast
  ring

/-! ## Stage 1: integrability and explicit formula for M on Re s > max 1 θ -/

theorem integrableOn_A (hM : StmtMellin) (θ ε : ℝ) {x₀ : ℝ} (hx₀ : 1 ≤ x₀) {s : ℂ}
    (hs : max 1 θ < s.re) :
    IntegrableOn (fun x : ℝ => ((Afun θ ε x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi x₀) := by
  have hx0 : 0 < x₀ := by linarith
  have h1 : 1 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have h2 : θ < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have hre : ((θ : ℂ) - s - 1).re = θ - s.re - 1 := by simp
  have hI1 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ ((θ : ℂ) - s - 1)) (Set.Ioi x₀) :=
    integrableOn_Ioi_cpow_of_lt (by rw [hre]; linarith) hx0
  have hI2 : IntegrableOn (fun x : ℝ => ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi x₀) :=
    (hM s h1).1.mono_set (Set.Ioi_subset_Ioi hx0.le)
  have hI3 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ ((θ : ℂ) - s - 1)
      - (ε : ℂ) * (((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))) (Set.Ioi x₀) :=
    hI1.sub (hI2.const_mul (ε : ℂ))
  exact hI3.congr_fun (fun x hx => (A_decomp θ ε s (hx0.trans hx)).symm) measurableSet_Ioi

theorem Mfun_formula (hG : StmtMGF) (hM : StmtMellin) (hmeas : Measurable chebSum) (θ ε : ℝ)
    {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (hpos : ∀ x, x₀ < x → 0 ≤ Afun θ ε x) {s : ℂ}
    (hs : max 1 θ < s.re) :
    Mfun θ ε x₀ s = Hfun θ x₀ s - (ε : ℂ) * (Complex.Gamma s * primeDir s - Elow x₀ s) := by
  have hx0 : 0 < x₀ := by linarith
  have h1 : 1 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have h2 : θ < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have hre : ((θ : ℂ) - s - 1).re = θ - s.re - 1 := by simp
  have hI1 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ ((θ : ℂ) - s - 1)) (Set.Ioi x₀) :=
    integrableOn_Ioi_cpow_of_lt (by rw [hre]; linarith) hx0
  have hI0 := (hM s h1).1
  have hI2 : IntegrableOn (fun x : ℝ => ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi x₀) :=
    hI0.mono_set (Set.Ioi_subset_Ioi hx0.le)
  have hI3 : IntegrableOn (fun x : ℝ => ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioc 0 x₀) := hI0.mono_set Set.Ioc_subset_Ioi_self
  have hsplit : ∫ x in Set.Ioi x₀, ((chebSum x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)
      = Complex.Gamma s * primeDir s - Elow x₀ s := by
    have hu := setIntegral_union (Set.Ioc_disjoint_Ioi (le_refl x₀)) measurableSet_Ioi hI3 hI2
    rw [Set.Ioc_union_Ioi_eq_Ioi hx0.le, (hM s h1).2] at hu
    unfold Elow
    rw [hu]; ring
  have hne : (s - θ : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne' : ((θ : ℂ) - s) ≠ 0 := by
    intro h; apply hne; rw [← neg_sub, h, neg_zero]
  have key : -(x₀ : ℂ) ^ ((θ : ℂ) - s) / ((θ : ℂ) - s) = (x₀ : ℂ) ^ ((θ : ℂ) - s) / (s - θ) := by
    rw [div_eq_div_iff hne' hne]; ring
  have e : (θ : ℂ) - s - 1 + 1 = (θ : ℂ) - s := by ring
  unfold Mfun
  rw [hG (Afun θ ε) x₀ s hx₀ (measurable_Afun hmeas θ ε) hpos,
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => A_decomp θ ε s (hx0.trans hx)),
    integral_sub hI1 (hI2.const_mul _), integral_const_mul, hsplit,
    integral_Ioi_cpow_of_lt (by rw [hre]; linarith) hx0, e, key]
  rfl

theorem Ioi_subset_expSet (hM : StmtMellin) (hmeas : Measurable chebSum) (θ ε : ℝ) {x₀ : ℝ}
    (hx₀ : 1 ≤ x₀) (hpos : ∀ x, x₀ < x → 0 ≤ Afun θ ε x) :
    Set.Ioi (max 1 θ) ⊆ integrableExpSet lX (lMeas (Afun θ ε) x₀) := by
  intro t ht
  exact mem_integrableExpSet hx₀ (measurable_Afun hmeas θ ε) hpos
    (integrableOn_A hM θ ε hx₀ (s := (t : ℂ)) (by rw [Complex.ofReal_re]; exact ht))

/-! ## Stage 2: holomorphy of M -/

theorem differentiableOn_Mfun (θ ε x₀ : ℝ) {b : ℝ}
    (hb : Set.Ioi b ⊆ integrableExpSet lX (lMeas (Afun θ ε) x₀)) :
    DifferentiableOn ℂ (Mfun θ ε x₀) {s : ℂ | b < s.re} := by
  have h := differentiableOn_complexMGF (X := lX) (μ := lMeas (Afun θ ε) x₀)
  refine h.mono fun s hs => ?_
  exact interior_maximal hb isOpen_Ioi hs

/-! ## Stage 3: Ψ and exp Ψ = L -/

theorem differentiableAt_Hfun (θ : ℝ) {x₀ : ℝ} (hx0 : 0 < x₀) {s : ℂ} (hs : θ < s.re) :
    DifferentiableAt ℂ (Hfun θ x₀) s := by
  have hne : (s - θ : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have d1 : DifferentiableAt ℂ (fun s : ℂ => (x₀ : ℂ) ^ ((θ : ℂ) - s)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
  have d2 : DifferentiableAt ℂ (fun s : ℂ => s - (θ : ℂ)) s := by fun_prop
  exact d1.div d2 hne

theorem differentiableOn_Psi (hE : StmtLowEntire) (θ ε : ℝ) {x₀ : ℝ} (hx0 : 0 < x₀) {R : ℂ → ℂ}
    (hR : DifferentiableOn ℂ R {s : ℂ | 1 / 2 < s.re}) {b : ℝ} (hbc : max θ (1 / 2) ≤ b)
    (hb : Set.Ioi b ⊆ integrableExpSet lX (lMeas (Afun θ ε) x₀)) :
    DifferentiableOn ℂ (Psi θ ε x₀ R) {s : ℂ | b < s.re} := by
  have hopen : IsOpen {s : ℂ | b < s.re} := isOpen_lt continuous_const Complex.continuous_re
  intro s hs
  have hs' : b < s.re := hs
  have h1 : θ < s.re := lt_of_le_of_lt ((le_max_left _ _).trans hbc) hs'
  have h2 : 1 / 2 < s.re := lt_of_le_of_lt ((le_max_right _ _).trans hbc) hs'
  have dE : DifferentiableAt ℂ (Elow x₀) s := (hE x₀ hx0) s
  have dH : DifferentiableAt ℂ (Hfun θ x₀) s := differentiableAt_Hfun θ hx0 h1
  have dM : DifferentiableAt ℂ (Mfun θ ε x₀) s :=
    (differentiableOn_Mfun θ ε x₀ hb).differentiableAt (hopen.mem_nhds hs)
  have dG : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma s)⁻¹) s :=
    Complex.differentiable_one_div_Gamma s
  have dR : DifferentiableAt ℂ R s :=
    hR.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h2)
  have dc : DifferentiableAt ℂ (fun _ : ℂ => (ε : ℂ)) s := differentiableAt_const _
  have : DifferentiableAt ℂ (fun s : ℂ =>
      (Elow x₀ s + (ε : ℂ) * (Hfun θ x₀ s - Mfun θ ε x₀ s)) * (Complex.Gamma s)⁻¹ + R s) s :=
    ((dE.add (dc.mul (dH.sub dM))).mul dG).add dR
  exact this.differentiableWithinAt

theorem Psi_eq (hG : StmtMGF) (hM : StmtMellin) (hmeas : Measurable chebSum) (θ ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (hpos : ∀ x, x₀ < x → 0 ≤ Afun θ ε x)
    (R : ℂ → ℂ) {s : ℂ} (hs : max 1 θ < s.re) :
    Psi θ ε x₀ R s = primeDir s + R s := by
  have hf := Mfun_formula hG hM hmeas θ ε hx₀ hpos hs
  have hΓ : Complex.Gamma s ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by linarith [le_max_left 1 θ])
  have hε2 : (ε : ℂ) * (ε : ℂ) = 1 := by rcases hε with h | h <;> simp [h]
  unfold Psi
  rw [hf]
  have e : Elow x₀ s + (ε : ℂ) * (Hfun θ x₀ s
      - (Hfun θ x₀ s - (ε : ℂ) * (Complex.Gamma s * primeDir s - Elow x₀ s)))
      = Complex.Gamma s * primeDir s := by
    linear_combination (Complex.Gamma s * primeDir s - Elow x₀ s) * hε2
  rw [e, mul_comm (Complex.Gamma s), mul_assoc, mul_inv_cancel₀ hΓ, mul_one]

/-- on any half-plane Re s > b ≥ max θ (1/2) on which the transform converges, exp Ψ = L. -/
theorem exp_Psi_eq (hG : StmtMGF) (hM : StmtMellin) (hE : StmtLowEntire)
    (hmeas : Measurable chebSum) (θ ε : ℝ) (hε : ε = 1 ∨ ε = -1) {x₀ : ℝ} (hx₀ : 1 ≤ x₀)
    (hpos : ∀ x, x₀ < x → 0 ≤ Afun θ ε x) {R : ℂ → ℂ}
    (hR : DifferentiableOn ℂ R {s : ℂ | 1 / 2 < s.re})
    (hRL : ∀ s : ℂ, 1 < s.re → Complex.exp (primeDir s + R s) = L4 s)
    {b : ℝ} (hbc : max θ (1 / 2) ≤ b)
    (hb : Set.Ioi b ⊆ integrableExpSet lX (lMeas (Afun θ ε) x₀)) {s : ℂ} (hs : b < s.re) :
    Complex.exp (Psi θ ε x₀ R s) = L4 s := by
  have hx0 : 0 < x₀ := by linarith
  have hopen : IsOpen {s : ℂ | b < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd1 : DifferentiableOn ℂ (fun s => Complex.exp (Psi θ ε x₀ R s)) {s : ℂ | b < s.re} :=
    (differentiableOn_Psi hE θ ε hx0 hR hbc hb).cexp
  have hd2 : DifferentiableOn ℂ (L4) {s : ℂ | b < s.re} :=
    (DirichletCharacter.differentiable_LFunction chi4_ne_one).differentiableOn
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℝ, max 1 θ < m ∧ b < m :=
    ⟨max (max 1 θ) b + 1, by linarith [le_max_left (max 1 θ) b],
      by linarith [le_max_right (max 1 θ) b]⟩
  have hz : (m : ℂ) ∈ {s : ℂ | b < s.re} := by
    show b < ((m : ℝ) : ℂ).re
    rw [Complex.ofReal_re]; exact hm2
  have hev : (fun s => Complex.exp (Psi θ ε x₀ R s)) =ᶠ[𝓝 (m : ℂ)] L4 := by
    have ho : IsOpen {s : ℂ | max 1 θ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (m : ℂ) ∈ {s : ℂ | max 1 θ < s.re} := by
      show max 1 θ < ((m : ℝ) : ℂ).re
      rw [Complex.ofReal_re]; exact hm1
    filter_upwards [ho.mem_nhds hmem] with z hz'
    have hz1 : max 1 θ < z.re := hz'
    rw [Psi_eq hG hM hmeas θ ε hε hx₀ hpos R hz1]
    exact hRL z (lt_of_le_of_lt (le_max_left _ _) hz1)
  exact (hd1.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq (hd2.analyticOnNhd hopen)
    (convex_halfSpace_re_gt b).isPreconnected hz hev hs

/-! ## Stage 4: continuation across a real point b > max θ (1/2) -/

/-- a holomorphic function on a connected open set whose exponential is 1 is constant. -/
theorem const_of_exp_eq_one {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U) {h : ℂ → ℂ}
    (hD : DifferentiableOn ℂ h U) (hexp : ∀ s ∈ U, Complex.exp (h s) = 1) {x y : ℂ}
    (hx : x ∈ U) (hy : y ∈ U) : h x = h y := by
  have hderiv : Set.EqOn (deriv h) 0 U := by
    intro s hs
    have hd : DifferentiableAt ℂ h s := hD.differentiableAt (hUo.mem_nhds hs)
    have h1 : HasDerivAt (fun z => Complex.exp (h z)) (Complex.exp (h s) * deriv h s) s :=
      hd.hasDerivAt.cexp
    have h2 : (fun z => Complex.exp (h z)) =ᶠ[𝓝 s] fun _ => (1 : ℂ) := by
      filter_upwards [hUo.mem_nhds hs] with z hz using hexp z hz
    have h3 : deriv (fun z => Complex.exp (h z)) s = 0 := by
      rw [h2.deriv_eq]; exact deriv_const _ _
    rw [h1.deriv] at h3
    show deriv h s = 0
    exact (mul_eq_zero.mp h3).resolve_left (Complex.exp_ne_zero _)
  exact hUo.is_const_of_deriv_eq_zero hUc hD hderiv hx hy

theorem continuesAcross (hG : StmtMGF) (hM : StmtMellin) (hE : StmtLowEntire)
    (hmeas : Measurable chebSum) (θ ε : ℝ) (hε : ε = 1 ∨ ε = -1) {x₀ : ℝ} (hx₀ : 1 ≤ x₀)
    (hpos : ∀ x, x₀ < x → 0 ≤ Afun θ ε x) {R : ℂ → ℂ}
    (hR : DifferentiableOn ℂ R {s : ℂ | 1 / 2 < s.re})
    (hRL : ∀ s : ℂ, 1 < s.re → Complex.exp (primeDir s + R s) = L4 s)
    {b : ℝ} (hbc : max θ (1 / 2) < b)
    (hb : Set.Ioi b ⊆ integrableExpSet lX (lMeas (Afun θ ε) x₀)) :
    ContinuesAcross (lMeas (Afun θ ε) x₀) lX b := by
  have hx0 : 0 < x₀ := by linarith
  have hθc : θ ≤ max θ (1 / 2) := le_max_left _ _
  have hhc : (1 / 2 : ℝ) ≤ max θ (1 / 2) := le_max_right _ _
  have hb0 : 0 < b := by linarith
  have hLd : Differentiable ℂ (L4) := DirichletCharacter.differentiable_LFunction chi4_ne_one
  have hLb : L4 (b : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; exact Or.inl (LFunction_chi4_pos b hb0).1
  have hnh : (L4) ⁻¹' Complex.slitPlane ∈ 𝓝 (b : ℂ) :=
    hLd.continuous.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hLb)
  obtain ⟨r', hr', hball⟩ := Metric.mem_nhds_iff.mp hnh
  obtain ⟨r, hrpos, hrr', hrbc⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r' ∧ r ≤ b - max θ (1 / 2) :=
    ⟨min r' (b - max θ (1 / 2)), lt_min hr' (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hre : ∀ s ∈ Metric.ball (b : ℂ) r, max θ (1 / 2) < s.re := by
    intro s hs
    have h1 : ‖s - (b : ℂ)‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hs
    have h2 : |(s - (b : ℂ)).re| ≤ ‖s - (b : ℂ)‖ := Complex.abs_re_le_norm _
    have h3 : (s - (b : ℂ)).re = s.re - b := by simp
    rw [h3] at h2
    have h4 := (abs_le.mp h2).1
    linarith
  have hslit : ∀ s ∈ Metric.ball (b : ℂ) r, L4 s ∈ Complex.slitPlane := fun s hs =>
    hball (Metric.ball_subset_ball hrr' hs)
  have hWo : IsOpen {s : ℂ | b < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUo : IsOpen (Metric.ball (b : ℂ) r ∩ {s : ℂ | b < s.re}) := Metric.isOpen_ball.inter hWo
  have hUc : IsPreconnected (Metric.ball (b : ℂ) r ∩ {s : ℂ | b < s.re}) :=
    ((convex_ball (b : ℂ) r).inter (convex_halfSpace_re_gt b)).isPreconnected
  have hPsiD : DifferentiableOn ℂ (Psi θ ε x₀ R) {s : ℂ | b < s.re} :=
    differentiableOn_Psi hE θ ε hx0 hR hbc.le hb
  have hexp : ∀ s : ℂ, b < s.re → Complex.exp (Psi θ ε x₀ R s) = L4 s := fun s hs =>
    exp_Psi_eq hG hM hE hmeas θ ε hε hx₀ hpos hR hRL hbc.le hb hs
  have hhD : DifferentiableOn ℂ (fun s => Complex.log (L4 s) - Psi θ ε x₀ R s)
      (Metric.ball (b : ℂ) r ∩ {s : ℂ | b < s.re}) := by
    intro s hs
    have d1 : DifferentiableAt ℂ (fun s => Complex.log (L4 s)) s := (hLd s).clog (hslit s hs.1)
    have d2 : DifferentiableAt ℂ (Psi θ ε x₀ R) s := hPsiD.differentiableAt (hWo.mem_nhds hs.2)
    exact (d1.sub d2).differentiableWithinAt
  have hexph : ∀ s ∈ Metric.ball (b : ℂ) r ∩ {s : ℂ | b < s.re},
      Complex.exp ((fun s => Complex.log (L4 s) - Psi θ ε x₀ R s) s) = 1 := by
    intro s hs
    show Complex.exp (Complex.log (L4 s) - Psi θ ε x₀ R s) = 1
    rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (hslit s hs.1)), hexp s hs.2]
    exact div_self (Complex.slitPlane_ne_zero (hslit s hs.1))
  have hz₁ : ((b + r / 2 : ℝ) : ℂ) ∈ Metric.ball (b : ℂ) r ∩ {s : ℂ | b < s.re} := by
    constructor
    · rw [Metric.mem_ball, dist_eq_norm]
      have e : ((b + r / 2 : ℝ) : ℂ) - (b : ℂ) = ((r / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · show b < ((b + r / 2 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]; linarith
  obtain ⟨C, hC⟩ : ∃ C : ℂ, ∀ s ∈ Metric.ball (b : ℂ) r ∩ {s : ℂ | b < s.re},
      Complex.log (L4 s) - Psi θ ε x₀ R s = C :=
    ⟨_, fun s hs => const_of_exp_eq_one hUo hUc hhD hexph hs hz₁⟩
  refine ⟨r, hrpos, fun s => Hfun θ x₀ s
    - (ε : ℂ) * (Complex.Gamma s * (Complex.log (L4 s) - C - R s) - Elow x₀ s), ?_, ?_⟩
  · intro s hs
    have hsc : max θ (1 / 2) < s.re := hre s hs
    have dH : DifferentiableAt ℂ (Hfun θ x₀) s :=
      differentiableAt_Hfun θ hx0 (lt_of_le_of_lt hθc hsc)
    have dΓ : DifferentiableAt ℂ Complex.Gamma s := Complex.differentiableAt_Gamma s (fun m hm => by
      have h := congrArg Complex.re hm
      simp at h
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)
    have dl : DifferentiableAt ℂ (fun s => Complex.log (L4 s)) s := (hLd s).clog (hslit s hs)
    have dR : DifferentiableAt ℂ R s :=
      hR.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (lt_of_le_of_lt hhc hsc))
    have dE : DifferentiableAt ℂ (Elow x₀) s := (hE x₀ hx0) s
    have dc : DifferentiableAt ℂ (fun _ : ℂ => (ε : ℂ)) s := differentiableAt_const _
    have dC : DifferentiableAt ℂ (fun _ : ℂ => C) s := differentiableAt_const _
    have : DifferentiableAt ℂ (fun s => Hfun θ x₀ s
        - (ε : ℂ) * (Complex.Gamma s * (Complex.log (L4 s) - C - R s) - Elow x₀ s)) s :=
      dH.sub (dc.mul ((dΓ.mul ((dl.sub dC).sub dR)).sub dE))
    exact this.differentiableWithinAt
  · intro s hs hbs
    have key : Complex.log (L4 s) - Psi θ ε x₀ R s = C := hC s ⟨hs, hbs⟩
    have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hε2 : (ε : ℂ) * (ε : ℂ) = 1 := by rcases hε with h | h <;> simp [h]
    unfold Psi at key
    show Hfun θ x₀ s - (ε : ℂ) * (Complex.Gamma s * (Complex.log (L4 s) - C - R s) - Elow x₀ s)
      = Mfun θ ε x₀ s
    have h1 : Complex.log (L4 s) - C - R s
        = (Elow x₀ s + (ε : ℂ) * (Hfun θ x₀ s - Mfun θ ε x₀ s)) * (Complex.Gamma s)⁻¹ := by
      linear_combination key
    have h2 : Complex.Gamma s * ((Elow x₀ s + (ε : ℂ) * (Hfun θ x₀ s - Mfun θ ε x₀ s))
        * (Complex.Gamma s)⁻¹) = Elow x₀ s + (ε : ℂ) * (Hfun θ x₀ s - Mfun θ ε x₀ s) := by
      field_simp
    rw [h1, h2]
    linear_combination (Mfun θ ε x₀ s - Hfun θ x₀ s) * hε2

/-! ## Stage 5: conclusion -/

/-- both cases at once: ε·f(x) ≤ x^θ eventually (ε = ±1) ⇒ L(s,χ₄) ≠ 0 for Re s > max θ (1/2). -/
theorem core (hL : StmtLandau) (hG : StmtMGF) (hM : StmtMellin) (hE : StmtLowEntire)
    (hR : StmtLogL) (hmeas : Measurable chebSum) (θ ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hev : ∀ᶠ x in atTop, ε * chebSum x ≤ x ^ θ) (s : ℂ) (hs : max θ (1 / 2) < s.re) :
    L4 s ≠ 0 := by
  obtain ⟨R, hRd, hRL⟩ := hR
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hev
  have hx₀ : (1 : ℝ) ≤ max x₁ 1 := le_max_right _ _
  have hpos : ∀ x, max x₁ 1 < x → 0 ≤ Afun θ ε x := by
    intro x hx
    have := hx₁ x ((le_max_left x₁ 1).trans hx.le)
    unfold Afun; linarith
  have hS0 := Ioi_subset_expSet hM hmeas θ ε hx₀ hpos
  have hS : Set.Ioi (max θ (1 / 2)) ⊆ integrableExpSet lX (lMeas (Afun θ ε) (max x₁ 1)) :=
    hL (lMeas (Afun θ ε) (max x₁ 1)) lX (max θ (1 / 2)) (max 1 θ) measurable_lX lX_nonpos hS0
      (fun b hb hbS => continuesAcross hG hM hE hmeas θ ε hε hx₀ hpos hRd hRL hb hbS)
  have h := exp_Psi_eq hG hM hE hmeas θ ε hε hx₀ hpos hRd hRL le_rfl hS hs
  rw [← h]
  exact Complex.exp_ne_zero _

end NoZeroA

/-- **Core of the converse**: a one-sided bound of Chebyshev's sum by x^θ (eventually) implies
L(s,χ₄) ≠ 0 for Re s > max θ (1/2). -/
theorem stmtNoZero (hL : StmtLandau) (hG : StmtMGF) (hM : StmtMellin) (hE : StmtLowEntire)
    (hR : StmtLogL) (hmeas : Measurable chebSum) : StmtNoZero := by
  intro θ h s hs
  rcases h with h | h
  · exact NoZeroA.core hL hG hM hE hR hmeas θ 1 (Or.inl rfl)
      (h.mono fun x hx => by linarith) s hs
  · exact NoZeroA.core hL hG hM hE hR hmeas θ (-1) (Or.inr rfl)
      (h.mono fun x hx => by linarith) s hs

end ChebyshevBias.Cheb4

#print axioms ChebyshevBias.Cheb4.stmtNoZero
#print axioms ChebyshevBias.Cheb4.NoZeroA.core
#print axioms ChebyshevBias.Cheb4.NoZeroA.continuesAcross
#print axioms ChebyshevBias.Cheb4.NoZeroA.exp_Psi_eq
