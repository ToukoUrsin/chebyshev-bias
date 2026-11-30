/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
LimitA.lean — the abstract limiting-distribution theorem, by characteristic functions.

Main result: `ChebyshevBias.hasLimitingDistribution_of_b2Approx`.
A measurable, locally bounded `F : ℝ → ℝ^r` that is approximable by trigonometric polynomials in the
Besicovitch B² seminorm has a limiting distribution.

Route: the empirical measures `ν_Y = (1/Y)·(Lebesgue on (0,Y]).map F` are tight (second moments are
bounded), the means of `exp(i⟨t, F y⟩)` converge for every `t` (for a trigonometric polynomial by
expanding the exponential series; in general by B² approximation), so by Prokhorov + the fact that
characters separate points the `ν_Y` converge weakly.
-/
import ChebyshevBias.Defs

set_option linter.all false

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction ENNReal

namespace ChebyshevBias

namespace LimitA

/-- The mean of `h` over `[0, Y]`. -/
noncomputable def mean {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (h : ℝ → G) (Y : ℝ) : G :=
  (1 / Y) • ∫ y in (0:ℝ)..Y, h y

lemma mean_const (c : ℝ) {Y : ℝ} (hY : 0 < Y) : mean (fun _ : ℝ => c) Y = c := by
  rw [mean, intervalIntegral.integral_const, sub_zero, smul_smul, one_div, inv_mul_cancel₀ hY.ne',
    one_smul]

/-- A function `ℝ → ℂ` that is, for every `ε`, eventually `ε`-close to a convergent function,
converges. -/
lemma exists_tendsto_of_approx {m : ℝ → ℂ}
    (h : ∀ ε > 0, ∃ (m' : ℝ → ℂ) (L : ℂ) (Y₀ : ℝ), Tendsto m' atTop (𝓝 L) ∧
      ∀ Y ≥ Y₀, ‖m Y - m' Y‖ ≤ ε) :
    ∃ L, Tendsto m atTop (𝓝 L) := by
  have hc : Cauchy (map m atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨m', L, Y₀, hm', hY₀⟩ := h (ε / 4) (by positivity)
    obtain ⟨Y₁, hY₁⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hm') (ε / 4) (by positivity))
    refine ⟨m '' Ici (max Y₀ Y₁), image_mem_map (Ici_mem_atTop _), ?_⟩
    rintro _ ⟨Y, hY, rfl⟩ _ ⟨Y', hY', rfl⟩
    have h1 := hY₀ Y ((le_max_left _ _).trans hY)
    have h2 := hY₀ Y' ((le_max_left _ _).trans hY')
    have h3 := hY₁ Y ((le_max_right _ _).trans hY)
    have h4 := hY₁ Y' ((le_max_right _ _).trans hY')
    rw [dist_eq_norm] at h3 h4 ⊢
    have e : m Y - m Y' = (m Y - m' Y) + (m' Y - L) - (m' Y' - L) - (m Y' - m' Y') := by ring
    have h5 : ‖m Y - m Y'‖ ≤ ‖m Y - m' Y‖ + ‖m' Y - L‖ + ‖m' Y' - L‖ + ‖m Y' - m' Y'‖ := by
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    linarith
  exact CompleteSpace.complete hc

lemma norm_mean_sub_le {h h' : ℝ → ℂ} {b : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y)
    (hh : IntervalIntegrable h volume 0 Y) (hh' : IntervalIntegrable h' volume 0 Y)
    (hb : IntervalIntegrable b volume 0 Y) (hle : ∀ y, ‖h y - h' y‖ ≤ b y) :
    ‖mean h Y - mean h' Y‖ ≤ mean b Y := by
  unfold mean
  rw [← smul_sub, ← intervalIntegral.integral_sub hh hh', norm_smul,
    Real.norm_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le hY.le (ae_of_all _ fun y _ => hle y) hb)
    (by positivity)

lemma ii_of_bdd {G : Type*} [NormedAddCommGroup G] {g : ℝ → G} {Y C : ℝ}
    (hg : AEStronglyMeasurable g volume) (hY : 0 ≤ Y) (hb : ∀ y ∈ Icc (0:ℝ) Y, ‖g y‖ ≤ C) :
    IntervalIntegrable g volume 0 Y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
  exact Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hg
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun y hy => hb y (Ioc_subset_Icc_self hy)))

/-! ### Exponential polynomials `Σ c_j e^{iλ_j y}` and their means -/

/-- The character `y ↦ e^{iλy}`. -/
noncomputable def ech (l : ℝ) : ℝ → ℂ := fun y => Complex.exp (((l * y : ℝ) : ℂ) * Complex.I)

/-- The characters form a submonoid of `ℝ → ℂ`. -/
noncomputable def echMonoid : Submonoid (ℝ → ℂ) where
  carrier := Set.range ech
  mul_mem' := by
    rintro _ _ ⟨l, rfl⟩ ⟨l', rfl⟩
    refine ⟨l + l', ?_⟩
    ext y
    simp only [ech, Pi.mul_apply]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  one_mem' := ⟨0, by ext y; simp [ech]⟩

/-- The algebra of exponential polynomials. -/
noncomputable def TP : Subalgebra ℂ (ℝ → ℂ) := Algebra.adjoin ℂ (echMonoid : Set (ℝ → ℂ))

lemma ech_mem (l : ℝ) : ech l ∈ TP := Algebra.subset_adjoin ⟨l, rfl⟩

lemma mean_ech (l : ℝ) : ∃ L : ℂ, Tendsto (mean (ech l)) atTop (𝓝 L) := by
  by_cases hl : l = 0
  · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with Y hY
    have : ech 0 = fun _ => (1 : ℂ) := by ext y; simp [ech]
    rw [mean, hl, this, intervalIntegral.integral_const, sub_zero, smul_smul, one_div,
      inv_mul_cancel₀ hY.ne', one_smul]
  · refine ⟨0, squeeze_zero_norm' (a := fun Y => (2 / |l|) / Y) ?_
      (tendsto_const_nhds.div_atTop tendsto_id)⟩
    filter_upwards [eventually_gt_atTop 0] with Y hY
    have hc : (l : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hl) Complex.I_ne_zero
    have hint : ∫ y in (0:ℝ)..Y, ech l y =
        (Complex.exp ((l * Complex.I) * (Y : ℝ)) - Complex.exp ((l * Complex.I) * ((0:ℝ) : ℂ)))
          / (l * Complex.I) := by
      rw [← integral_exp_mul_complex hc]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [ech]
      congr 1
      push_cast
      ring
    have e1 : ‖Complex.exp ((l * Complex.I) * (Y : ℝ))‖ = 1 := by
      rw [show (l:ℂ) * Complex.I * (Y : ℝ) = ((l * Y : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have e2 : ‖Complex.exp ((l * Complex.I) * ((0:ℝ) : ℂ))‖ = 1 := by simp
    have h1 : ‖Complex.exp ((l * Complex.I) * (Y : ℝ)) -
        Complex.exp ((l * Complex.I) * ((0:ℝ) : ℂ))‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      linarith
    have h2 : ‖(l : ℂ) * Complex.I‖ = |l| := by simp
    have h3 : 0 < |l| := abs_pos.2 hl
    rw [mean, hint, norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1 / Y), norm_div, h2]
    calc 1 / Y * (‖Complex.exp ((l * Complex.I) * (Y : ℝ)) -
          Complex.exp ((l * Complex.I) * ((0:ℝ) : ℂ))‖ / |l|) ≤ 1 / Y * (2 / |l|) := by gcongr
      _ = 2 / |l| / Y := by ring

lemma span_mean {h : ℝ → ℂ} (hh : h ∈ Submodule.span ℂ (echMonoid : Set (ℝ → ℂ))) :
    Continuous h ∧ ∃ L : ℂ, Tendsto (mean h) atTop (𝓝 L) := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact ⟨by unfold ech; fun_prop, mean_ech l⟩
  | zero =>
    exact ⟨continuous_const, 0, tendsto_const_nhds.congr fun Y => by simp [mean]⟩
  | add x y _ _ hx hy =>
    obtain ⟨cx, Lx, hLx⟩ := hx
    obtain ⟨cy, Ly, hLy⟩ := hy
    refine ⟨cx.add cy, Lx + Ly, (hLx.add hLy).congr fun Y => ?_⟩
    simp only [mean, Pi.add_apply]
    rw [intervalIntegral.integral_add (cx.intervalIntegrable _ _) (cy.intervalIntegrable _ _),
      smul_add]
  | smul c x _ hx =>
    obtain ⟨cx, Lx, hLx⟩ := hx
    refine ⟨cx.const_smul c, c * Lx, (hLx.const_mul c).congr fun Y => ?_⟩
    simp only [mean, Pi.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, mul_smul_comm]

/-- Every exponential polynomial is continuous and has a mean value. -/
lemma TP_mean {h : ℝ → ℂ} (hh : h ∈ TP) :
    Continuous h ∧ ∃ L : ℂ, Tendsto (mean h) atTop (𝓝 L) := by
  apply span_mean
  rw [TP, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hh
  exact hh

lemma cos_mem (w : ℝ) : (fun y : ℝ => ((Real.cos (w * y) : ℝ) : ℂ)) ∈ TP := by
  have : (fun y : ℝ => ((Real.cos (w * y) : ℝ) : ℂ)) =
      (1 / 2 : ℂ) • ech w + (1 / 2 : ℂ) • ech (-w) := by
    ext y
    simp only [ech, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_cos, Complex.cos]
    rw [show ((-w * y : ℝ) : ℂ) = -((w * y : ℝ) : ℂ) by push_cast; ring]
    ring
  rw [this]
  exact add_mem (Subalgebra.smul_mem _ (ech_mem _) _) (Subalgebra.smul_mem _ (ech_mem _) _)

lemma sin_mem (w : ℝ) : (fun y : ℝ => ((Real.sin (w * y) : ℝ) : ℂ)) ∈ TP := by
  have : (fun y : ℝ => ((Real.sin (w * y) : ℝ) : ℂ)) =
      (-Complex.I / 2 : ℂ) • ech w + (Complex.I / 2 : ℂ) • ech (-w) := by
    ext y
    simp only [ech, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sin, Complex.sin]
    rw [show ((-w * y : ℝ) : ℂ) = -((w * y : ℝ) : ℂ) by push_cast; ring]
    ring
  rw [this]
  exact add_mem (Subalgebra.smul_mem _ (ech_mem _) _) (Subalgebra.smul_mem _ (ech_mem _) _)

/-- If `V` is a bounded exponential polynomial then `exp ∘ V` has a mean value. -/
lemma exists_mean_exp_TP {V : ℝ → ℂ} (hV : V ∈ TP) {C : ℝ} (hC : ∀ y, ‖V y‖ ≤ C) :
    ∃ L : ℂ, Tendsto (mean (fun y => Complex.exp (V y))) atTop (𝓝 L) := by
  have hVc : Continuous V := (TP_mean hV).1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  apply exists_tendsto_of_approx
  intro ε hε
  have h1 : ∀ᶠ N : ℕ in atTop, C ^ N / (N.factorial : ℝ) * 2 < ε := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop C).mul_const 2
    rw [zero_mul] at this
    exact (tendsto_order.1 this).2 ε hε
  have h2 : ∀ᶠ N : ℕ in atTop, C / (N.succ : ℝ) ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop ⌈2 * C⌉₊] with N hN
    rw [div_le_iff₀ (by positivity)]
    have : 2 * C ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    push_cast
    linarith
  obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
  have hSmem : (∑ m ∈ Finset.range N, ((1 / (m.factorial : ℂ)) • V ^ m)) ∈ TP :=
    sum_mem fun m _ => Subalgebra.smul_mem _ (pow_mem hV m) _
  obtain ⟨hSc, L, hL⟩ := TP_mean hSmem
  refine ⟨_, L, 1, hL, fun Y hY => ?_⟩
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY
  have hb : ∀ y, ‖Complex.exp (V y) -
      (∑ m ∈ Finset.range N, ((1 / (m.factorial : ℂ)) • V ^ m)) y‖ ≤ ε := fun y => by
    have hS' : (∑ m ∈ Finset.range N, ((1 / (m.factorial : ℂ)) • V ^ m)) y =
        ∑ m ∈ Finset.range N, V y ^ m / (m.factorial : ℂ) := by
      simp [Finset.sum_apply, div_eq_inv_mul]
    rw [hS']
    refine (Complex.exp_bound' ?_).trans ?_
    · exact (div_le_div_of_nonneg_right (hC y) (by positivity)).trans hN2
    · refine le_trans ?_ hN1.le
      gcongr
      exact hC y
  have := norm_mean_sub_le hY0 ((Complex.continuous_exp.comp hVc).intervalIntegrable _ _)
    (hSc.intervalIntegrable _ _) (intervalIntegrable_const (c := ε)) hb
  rwa [mean_const ε hY0] at this

/-! ### The pairing on `ℝ^r` and the characters `x ↦ e^{i⟨x,t⟩}` -/

/-- The dot product on `Fin r → ℝ` as a bilinear map. -/
noncomputable def pair (r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x t => ∑ i, x i * t i)
    (by intros; simp [add_mul, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_assoc])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_left_comm])

lemma pair_apply {r : ℕ} (x t : Fin r → ℝ) : pair r x t = ∑ i, x i * t i := rfl

lemma continuous_pair {r : ℕ} :
    Continuous fun p : (Fin r → ℝ) × (Fin r → ℝ) => pair r p.1 p.2 := by
  simp only [pair_apply]
  fun_prop

lemma abs_pair_le {r : ℕ} (x t : Fin r → ℝ) : |pair r x t| ≤ ‖x‖ * ∑ i, |t i| := by
  rw [pair_apply, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (abs_nonneg _)

/-- The character `x ↦ e^{i⟨x,t⟩}`. -/
noncomputable def chi {r : ℕ} (t x : Fin r → ℝ) : ℂ :=
  Complex.exp (((pair r x t : ℝ) : ℂ) * Complex.I)

lemma continuous_chi {r : ℕ} (t : Fin r → ℝ) : Continuous (chi t) := by
  unfold chi
  simp only [pair_apply]
  fun_prop

lemma norm_chi {r : ℕ} (t x : Fin r → ℝ) : ‖chi t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma norm_chi_sub_le {r : ℕ} (t x x' : Fin r → ℝ) :
    ‖chi t x - chi t x'‖ ≤ (∑ i, |t i|) * ‖x - x'‖ := by
  refine (norm_exp_sub_exp_le _ _).trans ?_
  rw [← LinearMap.sub_apply, ← map_sub, mul_comm]
  exact abs_pair_le _ _

/-! ### Trigonometric polynomials -/

lemma continuous_trigPoly {n r : ℕ} (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) :
    Continuous (trigPoly ω a b) := by
  unfold trigPoly
  fun_prop

lemma norm_trigPoly_le {n r : ℕ} (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) (y : ℝ) :
    ‖trigPoly ω a b y‖ ≤ ∑ k, (‖a k‖ + ‖b k‖) := by
  unfold trigPoly
  refine (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k _ => (norm_add_le _ _).trans (add_le_add ?_ ?_))
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

lemma pair_trigPoly_mem {n r : ℕ} (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ)) (t : Fin r → ℝ) :
    (fun y : ℝ => ((pair r (trigPoly ω a b y) t : ℝ) : ℂ)) ∈ TP := by
  have : (fun y : ℝ => ((pair r (trigPoly ω a b y) t : ℝ) : ℂ)) =
      ∑ i, ∑ k, ((((a k i * t i : ℝ) : ℂ)) • (fun y : ℝ => ((Real.cos (ω k * y) : ℝ) : ℂ)) +
        (((b k i * t i : ℝ) : ℂ)) • (fun y : ℝ => ((Real.sin (ω k * y) : ℝ) : ℂ))) := by
    ext y
    simp only [pair_apply, trigPoly, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [this]
  exact sum_mem fun i _ => sum_mem fun k _ =>
    add_mem (Subalgebra.smul_mem _ (cos_mem _) _) (Subalgebra.smul_mem _ (sin_mem _) _)

/-- (a) For a trigonometric polynomial `P`, the mean of `e^{i⟨P(y),t⟩}` converges. -/
lemma exists_mean_chi_trigPoly {n r : ℕ} (ω : Fin n → ℝ) (a b : Fin n → (Fin r → ℝ))
    (t : Fin r → ℝ) :
    ∃ L : ℂ, Tendsto (mean (fun y => chi t (trigPoly ω a b y))) atTop (𝓝 L) := by
  have hU := pair_trigPoly_mem ω a b t
  have hV : (fun y : ℝ => ((pair r (trigPoly ω a b y) t : ℝ) : ℂ) * Complex.I) ∈ TP := by
    have : (fun y : ℝ => ((pair r (trigPoly ω a b y) t : ℝ) : ℂ) * Complex.I) =
        Complex.I • (fun y : ℝ => ((pair r (trigPoly ω a b y) t : ℝ) : ℂ)) := by
      ext y
      simp [mul_comm]
    rw [this]
    exact Subalgebra.smul_mem _ hU _
  exact exists_mean_exp_TP hV (C := (∑ k, (‖a k‖ + ‖b k‖)) * ∑ i, |t i|) fun y => by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_pair_le _ _).trans (mul_le_mul_of_nonneg_right (norm_trigPoly_le _ _ _ _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))

/-! ### From trigonometric polynomials to `F` -/

lemma mean_le_of_sq {D : ℝ → ℝ} {Y η T : ℝ} (hY : 0 < Y) (hη : 0 < η) (hT : 0 ≤ T)
    (hD1 : IntervalIntegrable D volume 0 Y)
    (hD2 : IntervalIntegrable (fun y => D y ^ 2) volume 0 Y)
    (h2 : (1 / Y) * ∫ y in (0:ℝ)..Y, D y ^ 2 ≤ η ^ 2) :
    mean (fun y => T * D y) Y ≤ T * η := by
  have hAM : ∀ y, T * D y ≤ T * ((η + D y ^ 2 / η) / 2) := fun y => by
    refine mul_le_mul_of_nonneg_left ?_ hT
    rw [le_div_iff₀ two_pos, ← sub_nonneg]
    have : η + D y ^ 2 / η - D y * 2 = (η - D y) ^ 2 / η := by
      field_simp
      ring
    rw [this]
    positivity
  have hI : IntervalIntegrable (fun y => T * ((η + D y ^ 2 / η) / 2)) volume 0 Y :=
    ((intervalIntegrable_const.add (hD2.div_const η)).div_const 2).const_mul T
  calc mean (fun y => T * D y) Y ≤ mean (fun y => T * ((η + D y ^ 2 / η) / 2)) Y := by
        unfold mean
        simp only [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on hY.le (hD1.const_mul T) hI fun y _ => hAM y)
          (by positivity)
    _ = T * ((η + ((1 / Y) * ∫ y in (0:ℝ)..Y, D y ^ 2) / η) / 2) := by
        unfold mean
        simp only [smul_eq_mul]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
          intervalIntegral.integral_add intervalIntegrable_const (hD2.div_const η),
          intervalIntegral.integral_div, intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
        field_simp
    _ ≤ T * ((η + η ^ 2 / η) / 2) := by gcongr
    _ = T * η := by
        field_simp
        ring

section Main

variable {r : ℕ} {F : ℝ → (Fin r → ℝ)}

/-- (b) The mean of `e^{i⟨F(y),t⟩}` converges. -/
lemma exists_mean_chi (hF : Measurable F)
    (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C) (h : B2Approx F)
    (t : Fin r → ℝ) :
    ∃ L : ℂ, Tendsto (mean (fun y => chi t (F y))) atTop (𝓝 L) := by
  apply exists_tendsto_of_approx
  intro ε hε
  have hT0 : 0 ≤ ∑ i, |t i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hη0 : 0 < ε / ((∑ i, |t i|) + 1) := by positivity
  obtain ⟨n, ω, a, b, Y₀, hY₀⟩ := h ((ε / ((∑ i, |t i|) + 1)) ^ 2) (by positivity)
  obtain ⟨L, hL⟩ := exists_mean_chi_trigPoly ω a b t
  refine ⟨_, L, max Y₀ 1, hL, fun Y hY => ?_⟩
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hY)
  have hYY : Y₀ ≤ Y := (le_max_left _ _).trans hY
  have hDm : Measurable (fun y => ‖F y - trigPoly ω a b y‖) :=
    (hF.sub (continuous_trigPoly ω a b).measurable).norm
  obtain ⟨CF, hCF⟩ := hloc Y
  have hDb : ∀ y ∈ Icc (0:ℝ) Y,
      ‖F y - trigPoly ω a b y‖ ≤ CF + ∑ k, (‖a k‖ + ‖b k‖) := fun y hy =>
    (norm_sub_le _ _).trans (add_le_add (hCF y hy) (norm_trigPoly_le _ _ _ _))
  have hD1 : IntervalIntegrable (fun y => ‖F y - trigPoly ω a b y‖) volume 0 Y :=
    ii_of_bdd hDm.aestronglyMeasurable hY0.le (C := CF + ∑ k, (‖a k‖ + ‖b k‖)) fun y hy => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hDb y hy
  have hD2 : IntervalIntegrable (fun y => ‖F y - trigPoly ω a b y‖ ^ 2) volume 0 Y :=
    ii_of_bdd (hDm.pow_const 2).aestronglyMeasurable hY0.le
      (C := (CF + ∑ k, (‖a k‖ + ‖b k‖)) ^ 2) fun y hy => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hDb y hy) 2
  have hchiF : IntervalIntegrable (fun y => chi t (F y)) volume 0 Y :=
    ii_of_bdd ((continuous_chi t).measurable.comp hF).aestronglyMeasurable hY0.le (C := 1)
      fun y _ => (norm_chi t _).le
  have hchiP : IntervalIntegrable (fun y => chi t (trigPoly ω a b y)) volume 0 Y :=
    ((continuous_chi t).comp (continuous_trigPoly ω a b)).intervalIntegrable _ _
  have key := norm_mean_sub_le hY0 hchiF hchiP (hD1.const_mul (∑ i, |t i|))
    (fun y => norm_chi_sub_le t (F y) (trigPoly ω a b y))
  refine key.trans ((mean_le_of_sq hY0 hη0 hT0 hD1 hD2 (hY₀ Y hYY)).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- A uniform bound for the second moments `(1/Y)∫₀^Y ‖F‖²`. -/
lemma exists_second_moment_bound (hF : Measurable F)
    (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C) (h : B2Approx F) :
    ∃ Y₁ M : ℝ, 0 < Y₁ ∧ 0 ≤ M ∧ ∀ Y ≥ Y₁,
      mean (fun y => ‖F y‖ ^ 2) Y ≤ M ∧ IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume 0 Y := by
  obtain ⟨n, ω, a, b, Y₀, hY₀⟩ := h 1 one_pos
  refine ⟨max Y₀ 1, 2 + 2 * (∑ k, (‖a k‖ + ‖b k‖)) ^ 2, lt_of_lt_of_le one_pos (le_max_right _ _),
    by positivity, fun Y hY => ?_⟩
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hY)
  have hYY : Y₀ ≤ Y := (le_max_left _ _).trans hY
  obtain ⟨CF, hCF⟩ := hloc Y
  have hDm : Measurable (fun y => ‖F y - trigPoly ω a b y‖) :=
    (hF.sub (continuous_trigPoly ω a b).measurable).norm
  have hD2 : IntervalIntegrable (fun y => ‖F y - trigPoly ω a b y‖ ^ 2) volume 0 Y :=
    ii_of_bdd (hDm.pow_const 2).aestronglyMeasurable hY0.le
      (C := (CF + ∑ k, (‖a k‖ + ‖b k‖)) ^ 2) fun y hy => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hCF y hy) (norm_trigPoly_le _ _ _ _))) 2
  have hF2 : IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume 0 Y :=
    ii_of_bdd (hF.norm.pow_const 2).aestronglyMeasurable hY0.le (C := CF ^ 2) fun y hy => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hCF y hy) 2
  refine ⟨?_, hF2⟩
  have hpt : ∀ y, ‖F y‖ ^ 2 ≤
      2 * ‖F y - trigPoly ω a b y‖ ^ 2 + 2 * (∑ k, (‖a k‖ + ‖b k‖)) ^ 2 := fun y => by
    have h1 : ‖F y‖ ≤ ‖F y - trigPoly ω a b y‖ + ∑ k, (‖a k‖ + ‖b k‖) := by
      calc ‖F y‖ = ‖(F y - trigPoly ω a b y) + trigPoly ω a b y‖ := by rw [sub_add_cancel]
        _ ≤ ‖F y - trigPoly ω a b y‖ + ‖trigPoly ω a b y‖ := norm_add_le _ _
        _ ≤ _ := add_le_add le_rfl (norm_trigPoly_le _ _ _ _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖F y - trigPoly ω a b y‖ - ∑ k, (‖a k‖ + ‖b k‖))]
  have hI : IntervalIntegrable (fun y => 2 * ‖F y - trigPoly ω a b y‖ ^ 2 +
      2 * (∑ k, (‖a k‖ + ‖b k‖)) ^ 2) volume 0 Y :=
    (hD2.const_mul 2).add intervalIntegrable_const
  have h3 := hY₀ Y hYY
  calc mean (fun y => ‖F y‖ ^ 2) Y
      ≤ mean (fun y => 2 * ‖F y - trigPoly ω a b y‖ ^ 2 +
          2 * (∑ k, (‖a k‖ + ‖b k‖)) ^ 2) Y := by
        unfold mean
        simp only [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on hY0.le hF2 hI fun y _ => hpt y) (by positivity)
    _ = 2 * ((1 / Y) * ∫ y in (0:ℝ)..Y, ‖F y - trigPoly ω a b y‖ ^ 2) +
          2 * (∑ k, (‖a k‖ + ‖b k‖)) ^ 2 := by
        unfold mean
        simp only [smul_eq_mul]
        rw [intervalIntegral.integral_add (hD2.const_mul 2) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
        field_simp
    _ ≤ 2 + 2 * (∑ k, (‖a k‖ + ‖b k‖)) ^ 2 := by linarith

/-! ### Empirical measures -/

/-- The empirical measure of `F` on `(0, Y]`. -/
noncomputable def emp (F : ℝ → (Fin r → ℝ)) (Y : ℝ) : Measure (Fin r → ℝ) :=
  ENNReal.ofReal (1 / Y) • (volume.restrict (Ioc (0:ℝ) Y)).map F

lemma emp_prob (hF : Measurable F) {Y : ℝ} (hY : 0 < Y) : IsProbabilityMeasure (emp F Y) := by
  constructor
  rw [emp, Measure.smul_apply, Measure.map_apply hF MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hY.ne', ENNReal.ofReal_one]

lemma integral_emp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hF : Measurable F)
    {Y : ℝ} (hY : 0 < Y) {g : (Fin r → ℝ) → G} (hg : Continuous g) :
    ∫ x, g x ∂(emp F Y) = mean (fun y => g (F y)) Y := by
  rw [emp, integral_smul_measure, integral_map hF.aemeasurable hg.aestronglyMeasurable, mean,
    intervalIntegral.integral_of_le hY.le, ENNReal.toReal_ofReal (by positivity)]

lemma emp_compl_ball_le (hF : Measurable F) {Y M R : ℝ} (hY : 0 < Y) (hR : 0 < R)
    (hint : IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume 0 Y)
    (hM : mean (fun y => ‖F y‖ ^ 2) Y ≤ M) :
    emp F Y (Metric.closedBall 0 R)ᶜ ≤ ENNReal.ofReal (M / R ^ 2) := by
  haveI := emp_prob hF hY
  have hcont : Continuous fun x : Fin r → ℝ => ‖x‖ ^ 2 := by fun_prop
  have hI : Integrable (fun x : Fin r → ℝ => ‖x‖ ^ 2) (emp F Y) := by
    rw [emp]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [integrable_map_measure hcont.aestronglyMeasurable hF.aemeasurable]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le).1 hint
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := emp F Y) (f := fun x => ‖x‖ ^ 2)
    (ae_of_all _ fun x => by positivity) hI (R ^ 2)
  rw [integral_emp hF hY hcont] at hmk
  have hsub : (Metric.closedBall (0 : Fin r → ℝ) R)ᶜ ⊆ {x | R ^ 2 ≤ ‖x‖ ^ 2} := fun x hx => by
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact pow_le_pow_left₀ hR.le hx.le 2
  calc emp F Y (Metric.closedBall 0 R)ᶜ ≤ emp F Y {x | R ^ 2 ≤ ‖x‖ ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal ((emp F Y).real {x | R ^ 2 ≤ ‖x‖ ^ 2}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (M / R ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact hmk.trans hM

end Main

end LimitA

open LimitA in
/-- **Abstract limiting-distribution theorem.** A measurable, locally bounded `F : ℝ → ℝ^r` that
is approximable by trigonometric polynomials in the Besicovitch `B²` seminorm has a limiting
distribution. -/
theorem hasLimitingDistribution_of_b2Approx {r : ℕ} {F : ℝ → (Fin r → ℝ)} (hF : Measurable F)
    (hloc : ∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C) (h : B2Approx F) :
    ∃ μ : MeasureTheory.ProbabilityMeasure (Fin r → ℝ), HasLimitingDistribution F μ := by
  obtain ⟨Y₁, M, hY₁, hM, hb⟩ := exists_second_moment_bound hF hloc h
  have hpos : ∀ Y : ℝ, 0 < max Y Y₁ := fun Y => lt_of_lt_of_le hY₁ (le_max_right _ _)
  let ν : ℝ → ProbabilityMeasure (Fin r → ℝ) := fun Y => ⟨emp F (max Y Y₁), emp_prob hF (hpos Y)⟩
  have hν : ∀ Y, ((ν Y : ProbabilityMeasure (Fin r → ℝ)) : Measure (Fin r → ℝ)) =
      emp F (max Y Y₁) := fun Y => rfl
  -- tightness
  have h_tight : IsTightMeasureSet
      {((ν Y : ProbabilityMeasure (Fin r → ℝ)) : Measure (Fin r → ℝ)) | Y} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hε' : ε = ⊤
    · exact ⟨∅, isCompact_empty, fun μ _ => hε' ▸ le_top⟩
    · have hδ : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
      obtain ⟨R, hR, hRM⟩ : ∃ R : ℝ, 0 < R ∧ M / R ^ 2 ≤ ε.toReal := by
        refine ⟨Real.sqrt (M / ε.toReal) + 1, by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have h1 : M / ε.toReal ≤ (Real.sqrt (M / ε.toReal) + 1) ^ 2 := by
          nlinarith [Real.sq_sqrt (div_nonneg hM hδ.le), Real.sqrt_nonneg (M / ε.toReal)]
        calc M = (M / ε.toReal) * ε.toReal := by field_simp
          _ ≤ (Real.sqrt (M / ε.toReal) + 1) ^ 2 * ε.toReal := by gcongr
          _ = ε.toReal * (Real.sqrt (M / ε.toReal) + 1) ^ 2 := mul_comm _ _
      refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_⟩
      rintro _ ⟨Y, rfl⟩
      rw [hν]
      obtain ⟨hm, hint⟩ := hb (max Y Y₁) (le_max_right _ _)
      refine (emp_compl_ball_le hF (hpos Y) hR hint hm).trans ?_
      rw [← ENNReal.ofReal_toReal hε']
      exact ENNReal.ofReal_le_ofReal hRM
  -- a cluster point along an ultrafilter
  have h_compact : IsCompact (closure {ν Y | Y}) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using h_tight)
  let U : Ultrafilter ℝ := Ultrafilter.of atTop
  have hU : (U : Filter ℝ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨μ₀, -, hμ₀ : Tendsto ν U (𝓝 μ₀)⟩ := h_compact.ultrafilter_le_nhds (U.map ν)
    (.trans (by simp) (monotone_principal subset_closure))
  refine ⟨μ₀, ?_⟩
  -- characteristic functions converge
  have hchar : ∀ t : Fin r → ℝ, ∃ L : ℂ,
      Tendsto (fun Y => ∫ x, chi t x ∂(ν Y : Measure (Fin r → ℝ))) atTop (𝓝 L) := fun t => by
    obtain ⟨L, hL⟩ := exists_mean_chi hF hloc h t
    refine ⟨L, hL.congr' ?_⟩
    filter_upwards [eventually_ge_atTop Y₁] with Y hY
    rw [hν, max_eq_left hY, integral_emp hF (hY₁.trans_le hY) (continuous_chi t)]
  choose Lc hLc using hchar
  have hlim : Tendsto ν atTop (𝓝 μ₀) := by
    refine ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℂ h_tight
      (A := BoundedContinuousFunction.charPoly Real.continuous_probChar (L := pair r)
        continuous_pair) ?_ ?_
    · refine BoundedContinuousFunction.separatesPoints_charPoly Real.continuous_probChar
        Real.probChar_ne_one _ ?_
      intro v hv h0
      apply hv
      ext i
      have := congrArg (fun l : (Fin r → ℝ) →ₗ[ℝ] ℝ => l (Pi.single i 1)) h0
      simpa [pair_apply, Pi.single_apply] using this
    · intro g hg
      rw [BoundedContinuousFunction.mem_charPoly] at hg
      obtain ⟨w, hw⟩ := hg
      have hg' : ∀ x, g x = ∑ a ∈ w.coeff.support, w.coeff a * chi a x := fun x => congrFun hw x
      have h_eq (μ : Measure (Fin r → ℝ)) [IsProbabilityMeasure μ] :
          ∫ x, g x ∂μ = ∑ a ∈ w.coeff.support, w.coeff a * ∫ x, chi a x ∂μ := by
        rw [integral_congr_ae (ae_of_all _ hg'), integral_finsetSum]
        · exact Finset.sum_congr rfl fun a _ => integral_const_mul (w.coeff a) (fun x => chi a x)
        · exact fun a _ => ((integrable_const (1 : ℝ)).mono' (continuous_chi a).aestronglyMeasurable
            (ae_of_all _ fun x => (norm_chi a x).le)).const_mul _
      have h1 : Tendsto (fun Y => ∫ x, g x ∂(ν Y : Measure (Fin r → ℝ))) atTop
          (𝓝 (∑ a ∈ w.coeff.support, w.coeff a * Lc a)) :=
        (tendsto_finsetSum _ fun a _ => (hLc a).const_mul _).congr fun Y => (h_eq _).symm
      have h2 : Tendsto (fun Y => ∫ x, g x ∂(ν Y : Measure (Fin r → ℝ))) U
          (𝓝 (∫ x, g x ∂(μ₀ : Measure (Fin r → ℝ)))) :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hμ₀ g
      rw [← tendsto_nhds_unique (h1.mono_left hU) h2]
      exact h1
  -- unfold
  intro f
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) f).congr' ?_
  filter_upwards [eventually_ge_atTop Y₁] with Y hY
  rw [hν, max_eq_left hY, integral_emp hF (hY₁.trans_le hY) f.continuous, mean, smul_eq_mul]

end ChebyshevBias
