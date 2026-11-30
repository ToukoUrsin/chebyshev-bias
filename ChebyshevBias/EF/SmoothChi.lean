/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
EF/SmoothChi.lean — the smoothed explicit formula with remainder for a primitive Dirichlet character
(`Iface.B_smoothEF_chi`), from Zeta23's literature-form explicit formula `Zeta23.ThmE.EF_lit_chi_L`
applied to the test function `testK y δ`.

Bridging identities proved here (no normalisation mismatch with Zeta23 was found):
* `SmoothChi.prime_sum`  : the prime side of `literatureRHSchi` at `k = testK y δ` is `smoothPsi c δ y`;
* `SmoothChi.litRHS_eq`  : `literatureRHSchi κ q c (testK y δ) = -smoothPsi c δ y + gammaTerm κ q (testK y δ)`
  (the Γ-term of Zeta23 is `gammaTerm` on the nose).
-/
import ChebyshevBias.Iface
import Zeta23.WeilEF.ZeroSummability

set_option linter.all false

noncomputable section

open MeasureTheory Zeta23 Zeta23.ThmE

namespace ChebyshevBias
namespace SmoothChi

/-! ### Arithmetic side -/

lemma cutLow_log_eq_one {n : ℕ} (hn : 2 ≤ n) : cutLow (Real.log n) = 1 := by
  unfold cutLow
  apply Real.smoothTransition.one_of_one_le
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have := Real.log_two_gt_d9
  linarith

lemma cutLow_neg_log_eq_zero (n : ℕ) : cutLow (-Real.log n) = 0 := by
  unfold cutLow
  apply Real.smoothTransition.zero_of_nonpos
  have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  linarith

lemma prime_term (c : ℕ → ℂ) (y δ : ℝ) (n : ℕ) :
    ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (c n * testK y δ (Real.log n) + (starRingEnd ℂ) (c n) * testK y δ (-Real.log n))
    = (ArithmeticFunction.vonMangoldt n : ℂ) * c n * ((cutW ((Real.log n - y) / δ) : ℝ) : ℂ) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h0 : ArithmeticFunction.vonMangoldt n = 0 := by
      interval_cases n <;> simp
    simp [h0]
  · have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsq : Real.exp (Real.log n / 2) = Real.sqrt n := by
      rw [Real.exp_half, Real.exp_log hpos]
    have hs0 : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    simp only [testK, cutLow_log_eq_one hn, cutLow_neg_log_eq_zero, hsq, one_mul, zero_mul,
      Complex.ofReal_zero, mul_zero, add_zero]
    push_cast
    field_simp

/-- prime side of Zeta23's `literatureRHSchi` at `k = testK y δ` -/
lemma prime_sum (c : ℕ → ℂ) (y δ : ℝ) :
    ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (c n * testK y δ (Real.log n) + (starRingEnd ℂ) (c n) * testK y δ (-Real.log n))
    = smoothPsi c δ y := by
  unfold smoothPsi
  exact tsum_congr (prime_term c y δ)

/-- Zeta23's right-hand side at the test function `testK y δ`, in the project's terms. -/
lemma litRHS_eq (κ q : ℕ) (c : ℕ → ℂ) (y δ : ℝ) :
    literatureRHSchi κ q c (testK y δ) = - smoothPsi c δ y + gammaTerm κ q (testK y δ) := by
  rw [← prime_sum]; rfl

/-! ### Zero side -/

/-- `Σ_ρ m_ρ κ₀(ρ)/ρ` converges absolutely for every zero configuration with a log local count. -/
lemma summable_kappa0 (h3 : Iface.B_omega_bounds) (Z : ZeroConfig) (hZ : LogLocalCount Z) :
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * (kappa0 ρ / (ρ : ℂ))) := by
  obtain ⟨C, hC⟩ := h3
  obtain ⟨A₀, hA₀, hloc⟩ := hZ
  have hsum := (Zeta23.WeilEF.zero_sum_inv_sq_gen Z hA₀ hloc).mul_left (3 * C)
  refine Summable.of_norm_bounded_eventually hsum ?_
  have hfin : {ρ : Z.carrier | ¬ (1 ≤ |(ρ : ℂ).im|)}.Finite := by
    have hw := Z.finite_window (-2) 1
    refine (hw.preimage (Subtype.val_injective.injOn)).subset ?_
    intro ρ hρ
    simp only [Set.mem_setOf_eq, not_le, abs_lt] at hρ
    exact ⟨ρ.2, by constructor <;> linarith [hρ.1, hρ.2]⟩
  filter_upwards [hfin.compl_mem_cofinite] with ρ hρ
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hρ
  have hstrip := Z.strip ρ ρ.2
  have hk := (hC 1 one_pos le_rfl (ρ : ℂ) hstrip.1 hstrip.2).2.2.2.2
  have hr1 : 1 ≤ ‖(ρ : ℂ)‖ := le_trans hρ (Complex.abs_im_le_norm _)
  have hK0 : 0 ≤ ‖kappa0 (ρ : ℂ)‖ := norm_nonneg _
  have hN : Complex.normSq (gammaOf (ρ : ℂ)) ≤ (ρ : ℂ).im ^ 2 + 1 / 4 := by
    rw [Complex.normSq_apply, Zeta23.WeilEF.gammaOf_re, Zeta23.WeilEF.gammaOf_im]
    nlinarith [hstrip.1, hstrip.2]
  have him : (ρ : ℂ).im ^ 2 ≤ ‖(ρ : ℂ)‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have him1 : 1 ≤ (ρ : ℂ).im ^ 2 := by rw [← sq_abs]; nlinarith [hρ]
  have hN0 := Complex.normSq_nonneg (gammaOf (ρ : ℂ))
  have hm : (0:ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
  rw [norm_mul, norm_div, Complex.norm_natCast]
  have key : ‖kappa0 (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ ≤ 3 * C / (1 + Complex.normSq (gammaOf (ρ : ℂ))) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 : 1 + Complex.normSq (gammaOf (ρ : ℂ)) ≤ 3 * ((1 + ‖(ρ : ℂ)‖) * ‖(ρ : ℂ)‖) := by
      nlinarith
    calc ‖kappa0 (ρ : ℂ)‖ * (1 + Complex.normSq (gammaOf (ρ : ℂ)))
        ≤ ‖kappa0 (ρ : ℂ)‖ * (3 * ((1 + ‖(ρ : ℂ)‖) * ‖(ρ : ℂ)‖)) :=
          mul_le_mul_of_nonneg_left h1 hK0
      _ = 3 * (‖kappa0 (ρ : ℂ)‖ * (1 + ‖(ρ : ℂ)‖)) * ‖(ρ : ℂ)‖ := by ring
      _ ≤ 3 * C * ‖(ρ : ℂ)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  calc (Z.mult (ρ : ℂ) : ℝ) * (‖kappa0 (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
      ≤ (Z.mult (ρ : ℂ) : ℝ) * (3 * C / (1 + Complex.normSq (gammaOf (ρ : ℂ)))) :=
        mul_le_mul_of_nonneg_left key hm
    _ = 3 * C * ((Z.mult (ρ : ℂ) : ℝ) / (1 + Complex.normSq (gammaOf (ρ : ℂ)))) := by ring

/-! ### The smoothed explicit formula from a literature-form explicit formula without pole terms -/

/-- Generic step: a Zeta23 literature-form explicit formula `EF_lit_chi κ q c Z` (no pole terms)
for a zero configuration avoiding `0` with a log local count gives `SmoothEF c Z 0`. -/
theorem smoothEF_of_lit (h1 : Iface.B_testK_smooth) (h2 : Iface.B_paperFT_testK)
    (h3 : Iface.B_omega_bounds) (h4 : Iface.B_gammaTerm_bound)
    {κ q : ℕ} {c : ℕ → ℂ} {Z : ZeroConfig} (hκ : κ ≤ 1) (hq : 1 ≤ q)
    (hZ0 : ∀ ρ ∈ Z.carrier, ρ ≠ 0) (hloc : LogLocalCount Z) (hEF : EF_lit_chi κ q c Z) :
    SmoothEF c Z 0 := by
  have hB := summable_kappa0 h3 Z hloc
  obtain ⟨Cγ, hCγ⟩ := h4 κ q hκ hq
  unfold SmoothEF
  refine ⟨‖∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * (kappa0 ρ / (ρ : ℂ))‖ + |Cγ|, ?_⟩
  intro y δ hy hδ hδ1
  obtain ⟨hk2, hkc⟩ := h1 y δ hδ
  obtain ⟨hS, hEq⟩ := hEF (testK y δ) hk2 hkc
  have hterm : ∀ ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT (testK y δ) (gammaOf ρ)
      = (Z.mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ))
        - (Z.mult ρ : ℂ) * (kappa0 ρ / (ρ : ℂ)) := by
    intro ρ
    rw [h2 y δ hy hδ ρ (hZ0 ρ ρ.2)]
    ring
  have hS' : Summable (fun ρ : Z.carrier =>
      (Z.mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ))
        - (Z.mult ρ : ℂ) * (kappa0 ρ / (ρ : ℂ))) := (summable_congr hterm).mp hS
  have hA : Summable (fun ρ : Z.carrier =>
      (Z.mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ))) := by
    have := hS'.add hB
    simpa using this
  refine ⟨hA, ?_⟩
  rw [tsum_congr hterm, hA.tsum_sub hB, litRHS_eq] at hEq
  have key : ∀ t u : ℂ, smoothPsi c δ y - (0 * t * u
      - ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ)))
      = ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * (kappa0 ρ / (ρ : ℂ)) + gammaTerm κ q (testK y δ) :=
    fun t u => by linear_combination hEq
  rw [key]
  have he : 0 ≤ Real.exp (y / 2) / y := by positivity
  have hg := hCγ y δ hy hδ hδ1
  have hg' : Cγ * (Real.exp (y / 2) / y + 1) ≤ |Cγ| * (Real.exp (y / 2) / y + y) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  have hn : ‖∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * (kappa0 ρ / (ρ : ℂ))‖
      ≤ ‖∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * (kappa0 ρ / (ρ : ℂ))‖ * (Real.exp (y / 2) / y + y) :=
    le_mul_of_one_le_right (norm_nonneg _) (by linarith)
  calc ‖∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * (kappa0 ρ / (ρ : ℂ)) + gammaTerm κ q (testK y δ)‖
      ≤ ‖∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * (kappa0 ρ / (ρ : ℂ))‖ + ‖gammaTerm κ q (testK y δ)‖ :=
        norm_add_le _ _
    _ ≤ (‖∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * (kappa0 ρ / (ρ : ℂ))‖ + |Cγ|)
          * (Real.exp (y / 2) / y + y) := by
        rw [add_mul]; linarith

end SmoothChi

/-- **`Iface.B_smoothEF_chi`**: smoothed explicit formula with remainder for every primitive
Dirichlet character mod `q > 1` (unconditional; no pole term). -/
theorem smoothEF_chi (h1 : Iface.B_testK_smooth) (h2 : Iface.B_paperFT_testK)
    (h3 : Iface.B_omega_bounds) (h4 : Iface.B_gammaTerm_bound) : Iface.B_smoothEF_chi := by
  unfold Iface.B_smoothEF_chi
  intro q _ χ hq hprim
  have hloc : LogLocalCount (LZeros (LSeam_of hq hprim)) := by
    obtain ⟨A₀, hA₀, h⟩ := localCountChi hq hprim
    exact ⟨A₀, hA₀, fun t => by rw [LZeros_N]; exact h t⟩
  have hZ0 : ∀ ρ ∈ (LZeros (LSeam_of hq hprim)).carrier, ρ ≠ 0 := by
    intro ρ hρ h0
    have hpos : 0 < ρ.re := hρ.2.1
    rw [h0] at hpos
    simp at hpos
  exact SmoothChi.smoothEF_of_lit h1 h2 h3 h4 (parity_le_one' χ) hq.le hZ0 hloc
    (EF_lit_chi_L hq hprim)

end ChebyshevBias
