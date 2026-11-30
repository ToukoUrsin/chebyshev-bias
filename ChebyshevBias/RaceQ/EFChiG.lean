/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RaceQ/EFChiG.lean — outline §4.6 (Q6): explicit formula for the smoothed weighted sum of a
general primitive character, with a possible central zero. Twin of Race4/EFChi4.lean.
* stmtE3G : StmtE3G (unsmoothing, any character), unconditional.
* stmtE2G : StmtE2G, from the Weil explicit formula of Zeta23 (EF_lit_chi_L) at the test function kTest y δ,
  with hypotheses Race4.StmtFourier, Race4.StmtCoef, Race4.StmtGamma, StmtKhat0, StmtZLcentral, StmtZLlocal
  (interface statements owned by other files). StmtZgap is not needed: a zero with γ = 0 contributes
  m/0² = 0 to Σ m/γ², and its terms are handled exactly (central family gC).
-/
import ChebyshevBias.RaceQ.Defs
import ChebyshevBias.Race4.EFChi4
import ChebyshevBias.Race4.ZeroSums

set_option linter.all false

open MeasureTheory Filter Topology Real

noncomputable section
namespace ChebyshevBias.RaceQ.EFChiG

open ChebyshevBias.Race4 Zeta23 Zeta23.ThmE Zeta23.WeilEF

/-! ### the prime side, any character -/

section prime
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- summand of PiSmG. -/
def TG (y δ : ℝ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (coeff χ n * kTest y δ (Real.log n))

lemma PiSmG_eq (y δ : ℝ) : PiSmG χ y δ = ∑' n : ℕ, TG χ y δ n := rfl

lemma TG_of_le {y δ : ℝ} {n : ℕ} (hn : 2 ≤ n) (hδ : 0 < δ) (hle : (n : ℝ) ≤ Real.exp y) :
    TG χ y δ n = ((ArithmeticFunction.vonMangoldt n / (Real.sqrt n * Real.log n) : ℝ) : ℂ)
      * χ (n : ZMod N) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : Real.log n ≤ y := by
    rw [← Real.log_exp y]; exact Real.log_le_log hn0 hle
  have hk : kTest y δ (Real.log n) = ((1 / Real.log n : ℝ) : ℂ) := by
    rw [EFChi4.kTest_eq, EFChi4.gW_of_ge (EFChi4.half_le_log hn),
      EFChi4.cutW_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), mul_one]
  unfold TG
  rw [hk]
  show _ * (χ (n : ZMod N) * _) = _
  push_cast
  ring

lemma norm_TG_le {y δ : ℝ} {n : ℕ} (hn : 2 ≤ n) (hgt : Real.exp y < n) :
    ‖TG χ y δ n‖ ≤ Real.exp (-y / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h12 := EFChi4.half_le_log hn
  have hlogpos : 0 < Real.log n := by linarith
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  unfold TG
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hc : ‖coeff χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have hk : ‖kTest y δ (Real.log n)‖ ≤ 1 / Real.log n := by
    refine (EFChi4.norm_kTest_le _ _ _).trans ?_
    rw [EFChi4.gW_of_ge h12, abs_of_pos (by positivity)]
  have hΛ : |ArithmeticFunction.vonMangoldt n / Real.sqrt n| ≤ Real.log n / Real.sqrt n := by
    rw [abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hsq.le)]
    exact div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log hsq.le
  have h1 : ‖coeff χ n‖ * ‖kTest y δ (Real.log n)‖ ≤ 1 * (1 / Real.log n) :=
    mul_le_mul hc hk (norm_nonneg _) zero_le_one
  have h2 := mul_le_mul hΛ h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (div_nonneg hlogpos.le hsq.le)
  have h3 : Real.log n / Real.sqrt n * (1 * (1 / Real.log n)) = 1 / Real.sqrt n := by
    field_simp
  have h4 : 1 / Real.sqrt n ≤ Real.exp (-y / 2) := by
    rw [show -y / 2 = -(y / 2) by ring, Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt hgt.le
  linarith

end prime

/-! ### the Γ-kernel, any parity -/

lemma Wgam_bd (κ : ℕ) {u : ℝ} (hu : 1 / 4 ≤ u) :
    0 ≤ Wgam κ u ∧ Wgam κ u ≤ 3 * Real.exp (-(1 / 2) * u) := by
  have hd : (1 : ℝ) / 3 ≤ 1 - Real.exp (-2 * u) := by
    have h1 : Real.exp (-2 * u) ≤ Real.exp (-(1 / 2)) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      have hp : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h3 := Real.add_one_le_exp (1 / 2 : ℝ)
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
    linarith
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hn : Real.exp (-((1 / 2 + (κ : ℝ)) * u)) ≤ Real.exp (-(1 / 2) * u) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hκ (by linarith : (0 : ℝ) ≤ u)])
  unfold Wgam
  constructor
  · exact div_nonneg (Real.exp_pos _).le (by linarith)
  · rw [div_le_iff₀ (by linarith)]
    have := mul_nonneg (Real.exp_pos (-(1 / 2) * u)).le (sub_nonneg.2 hd)
    nlinarith

lemma integrableOn_mul_Wgam (κ : ℕ) {F : ℝ → ℝ} (hF : Measurable F) (hb : ∀ u, |F u| ≤ |gW u|) :
    IntegrableOn (fun u : ℝ => ((F u : ℝ) : ℂ) * ((Wgam κ u : ℝ) : ℂ)) (Set.Ioi 0) := by
  have hg : IntegrableOn (fun u : ℝ => 12 * Real.exp (-(1 / 2) * u)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) 0).const_mul 12
  refine Integrable.mono' hg ?_ ?_
  · exact ((Complex.measurable_ofReal.comp hF).mul
      (Complex.measurable_ofReal.comp (EFChi4.measurable_Wgam κ))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun u => ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hu : u ≤ 1 / 4
    · have h0 : F u = 0 := by
        have := hb u; rw [EFChi4.gW_of_le hu, abs_zero] at this; exact abs_nonpos_iff.1 this
      rw [h0, abs_zero, zero_mul]; positivity
    · push Not at hu
      obtain ⟨h0, h1⟩ := Wgam_bd κ hu.le
      rw [abs_of_nonneg h0]
      calc |F u| * Wgam κ u ≤ 4 * (3 * Real.exp (-(1 / 2) * u)) :=
            mul_le_mul ((hb u).trans (EFChi4.abs_gW_le u)) h1 h0 (by norm_num)
        _ = 12 * Real.exp (-(1 / 2) * u) := by ring

/-- the Γ-term of the test function is a constant up to O(1/y²), any parity κ. -/
lemma gamma_diff_bound (κ : ℕ) {y δ : ℝ} (hy : 1 ≤ y) (hδ : 0 < δ) :
    ‖(∫ u in Set.Ioi (0 : ℝ), kTest y δ u * ((Wgam κ u : ℝ) : ℂ))
        - ∫ u in Set.Ioi (0 : ℝ), ((gW u : ℝ) : ℂ) * ((Wgam κ u : ℝ) : ℂ)‖ ≤ 48 / y ^ 2 := by
  have hk : IntegrableOn (fun u : ℝ => kTest y δ u * ((Wgam κ u : ℝ) : ℂ)) (Set.Ioi 0) :=
    integrableOn_mul_Wgam κ (F := fun u => gW u * cutW ((u - y) / δ))
      (EFChi4.contDiff_kReal y δ).continuous.measurable (EFChi4.abs_kReal_le y δ)
  have hg := integrableOn_mul_Wgam κ (F := gW) EFChi4.measurable_gW (fun u => le_rfl)
  rw [← integral_sub hk hg]
  have hzero : ∀ u ∈ Set.Ioi (0 : ℝ) \ Set.Ioi y,
      kTest y δ u * ((Wgam κ u : ℝ) : ℂ) - ((gW u : ℝ) : ℂ) * ((Wgam κ u : ℝ) : ℂ) = 0 := by
    intro u hu
    have huy : u ≤ y := by simpa using hu.2
    rw [EFChi4.kTest_eq, EFChi4.cutW_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
      mul_one, sub_self]
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ y)) hzero]
  have hb : ∫ u in Set.Ioi y, 3 * Real.exp (-(1 / 2) * u) = 6 * Real.exp (-(1 / 2) * y) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) y]; ring
  refine (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) y).const_mul 3) ?_).trans ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun u hu => ?_))
    have hu1 : 1 ≤ u := hy.trans (le_of_lt hu)
    obtain ⟨h0, h1⟩ := Wgam_bd κ (by linarith : (1 / 4 : ℝ) ≤ u)
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, EFChi4.kTest_eq,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hle : |gW u * cutW ((u - y) / δ) - gW u| ≤ 1 := by
      rw [EFChi4.gW_of_ge (by linarith)]
      have c0 := EFChi4.cutW_nonneg ((u - y) / δ)
      have c1 := EFChi4.cutW_le_one ((u - y) / δ)
      have hu0 : 0 < 1 / u := by positivity
      have hu' : 1 / u ≤ 1 := by rw [div_le_one (by linarith)]; exact hu1
      rw [abs_le]; constructor <;> nlinarith
    calc |gW u * cutW ((u - y) / δ) - gW u| * Wgam κ u ≤ 1 * (3 * Real.exp (-(1 / 2) * u)) :=
          mul_le_mul hle h1 h0 zero_le_one
      _ = 3 * Real.exp (-(1 / 2) * u) := one_mul _
  · rw [hb]
    have h := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ y / 2)
    have hy2 : y ^ 2 ≤ 8 * Real.exp (y / 2) := by nlinarith [h]
    have hpos := Real.exp_pos (y / 2)
    have hinv : (Real.exp (y / 2))⁻¹ * Real.exp (y / 2) = 1 := inv_mul_cancel₀ hpos.ne'
    rw [le_div_iff₀ (by positivity), show -(1 / 2 : ℝ) * y = -(y / 2) by ring, Real.exp_neg]
    calc 6 * (Real.exp (y / 2))⁻¹ * y ^ 2 ≤ 6 * (Real.exp (y / 2))⁻¹ * (8 * Real.exp (y / 2)) :=
          mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = 48 := by linear_combination 48 * hinv

/-! ### the families over the zeros of an arbitrary zero configuration -/

lemma aCoef_zero (δ : ℝ) : aCoef 0 δ = 0 := by simp [aCoef]

section families
variable (Z : ZeroConfig)

def gG (ρ : Z.carrier) : ℂ :=
  (Z.mult ρ : ℂ) * (G1 (ρ : ℂ).im / (Complex.I * ((ρ : ℂ).im : ℂ)))
def gA (y δ : ℝ) (ρ : Z.carrier) : ℂ :=
  (Z.mult ρ : ℂ) * aCoef (ρ : ℂ).im δ * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * y)
def gK (y δ : ℝ) (ρ : Z.carrier) : ℂ :=
  (Z.mult ρ : ℂ) * paperFT (kTest y δ) (((ρ : ℂ).im : ℝ) : ℂ)
def gR (y δ : ℝ) (ρ : Z.carrier) : ℂ :=
  (Z.mult ρ : ℂ) * (paperFT (kTest y δ) (((ρ : ℂ).im : ℝ) : ℂ)
    - (-(G1 (ρ : ℂ).im) / (Complex.I * ((ρ : ℂ).im : ℂ))
      + Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * y) * aCoef (ρ : ℂ).im δ / y))
/-- the central family: m·K at the zeros with γ = 0, and 0 elsewhere. -/
def gC (m : ℕ) (K : ℂ) (ρ : Z.carrier) : ℂ := if (ρ : ℂ).im = 0 then (m : ℂ) * K else 0
/-- the remainder family with the central term removed. -/
def gD (m : ℕ) (y δ : ℝ) (ρ : Z.carrier) : ℂ :=
  gR Z y δ ρ - gC Z m (paperFT (kTest y δ) 0) ρ
/-- Σ m/γ² (a zero with γ = 0 contributes 0). -/
def sumInvSq : ℝ := ∑' ρ : Z.carrier, (Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2

lemma gR_eq (y δ : ℝ) (ρ : Z.carrier) :
    gR Z y δ ρ = gK Z y δ ρ + gG Z ρ - gA Z y δ ρ / y := by
  unfold gR gK gG gA; ring

lemma SzeroG_eq (y δ : ℝ) : SzeroG Z y δ = ∑' ρ : Z.carrier, gA Z y δ ρ := rfl

lemma gC_pos (m : ℕ) (K : ℂ) (ρ : Z.carrier) (h : (ρ : ℂ).im = 0) : gC Z m K ρ = (m : ℂ) * K := by
  unfold gC; exact if_pos h

lemma gC_neg (m : ℕ) (K : ℂ) (ρ : Z.carrier) (h : (ρ : ℂ).im ≠ 0) : gC Z m K ρ = 0 := by
  unfold gC; exact if_neg h

lemma gR_central (y δ : ℝ) (ρ : Z.carrier) (h : (ρ : ℂ).im = 0) :
    gR Z y δ ρ = (Z.mult ρ : ℂ) * paperFT (kTest y δ) 0 := by
  unfold gR
  rw [h, aCoef_zero]
  simp

lemma summable_gG (hC : StmtCoef)
    (hS : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2)) :
    Summable (gG Z) := by
  obtain ⟨CC, hCC⟩ := hC
  refine Summable.of_norm_bounded (hS.mul_left CC) (fun ρ => ?_)
  show ‖gG Z ρ‖ ≤ CC * ((Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2)
  by_cases hγ : (ρ : ℂ).im = 0
  · have h0 : gG Z ρ = 0 := by unfold gG; rw [hγ]; simp
    rw [h0, norm_zero, hγ]; simp
  · have h1 := (hCC (ρ : ℂ).im 1 hγ one_pos).2.2
    unfold gG
    rw [norm_mul, norm_div, EFChi4.norm_I_mul, Complex.norm_natCast]
    calc (Z.mult ρ : ℝ) * (‖G1 (ρ : ℂ).im‖ / |(ρ : ℂ).im|)
        ≤ (Z.mult ρ : ℝ) * ((CC / |(ρ : ℂ).im|) / |(ρ : ℂ).im|) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (abs_nonneg _))
            (Nat.cast_nonneg _)
      _ = CC * ((Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) := by
          rw [← sq_abs ((ρ : ℂ).im)]; ring

lemma summable_gA (hC : StmtCoef)
    (hS : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2))
    (y : ℝ) {δ : ℝ} (hδ : 0 < δ) : Summable (gA Z y δ) := by
  obtain ⟨CC, hCC⟩ := hC
  refine Summable.of_norm_bounded (hS.mul_left (CC / δ)) (fun ρ => ?_)
  show ‖gA Z y δ ρ‖ ≤ CC / δ * ((Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2)
  by_cases hγ : (ρ : ℂ).im = 0
  · have h0 : gA Z y δ ρ = 0 := by unfold gA; rw [hγ, aCoef_zero]; simp
    rw [h0, norm_zero, hγ]; simp
  · have h1 := (hCC (ρ : ℂ).im δ hγ hδ).2.1
    have he : Complex.I * (((ρ : ℂ).im : ℝ) : ℂ) * (y : ℂ)
        = (((ρ : ℂ).im * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    unfold gA
    rw [norm_mul, norm_mul, he, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_natCast]
    calc (Z.mult ρ : ℝ) * ‖aCoef (ρ : ℂ).im δ‖
        ≤ (Z.mult ρ : ℝ) * (CC / ((ρ : ℂ).im ^ 2 * δ)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = CC / δ * ((Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) := by ring

/-- the analytic core of (E2_G), for an abstract zero configuration: explicit formula hEF at the test
functions, central multiplicity m (hmult, hCsum). -/
theorem core (m κ : ℕ) (P : ℝ → ℝ → ℂ)
    (hF : StmtFourier) (hC : StmtCoef) (hKh : StmtKhat0)
    (hS : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2))
    (hEF : ∀ y δ : ℝ, 0 < δ → Summable (gK Z y δ) ∧
      ∑' ρ : Z.carrier, gK Z y δ ρ
        = -P y δ + -∫ u in Set.Ioi (0 : ℝ), kTest y δ u * ((Wgam κ u : ℝ) : ℂ))
    (hmult : ∀ ρ : Z.carrier, (ρ : ℂ).im = 0 → Z.mult ρ = m)
    (hCsum : ∀ K : ℂ, HasSum (gC Z m K) ((m : ℂ) * K)) :
    ∃ (C₂ : ℂ) (C : ℝ), ∀ y δ : ℝ, 1 ≤ y → 0 < δ → δ ≤ 1 →
      ‖P y δ - C₂ + (m : ℂ) * (Real.log y : ℂ) + SzeroG Z y δ / y‖ ≤ C / y ^ 2 + C * δ / y := by
  obtain ⟨CF, hCF⟩ := hF
  obtain ⟨cg, hcg⟩ := hKh
  have hCF0 : 0 ≤ CF := by
    have h := (norm_nonneg _).trans (hCF 1 1 1 one_ne_zero le_rfl one_pos le_rfl)
    simpa using h
  have hgG := summable_gG Z hC hS
  have hS0 : 0 ≤ sumInvSq Z :=
    tsum_nonneg (fun ρ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  refine ⟨(∑' ρ : Z.carrier, gG Z ρ)
      - (∫ u in Set.Ioi (0 : ℝ), ((gW u : ℝ) : ℂ) * ((Wgam κ u : ℝ) : ℂ))
      - (m : ℂ) * ((cg : ℝ) : ℂ),
    CF * sumInvSq Z + 48 + m, ?_⟩
  intro y δ hy hδ hδ1
  have hy0 : (0 : ℝ) < y := by linarith
  obtain ⟨hgK, hSK⟩ := hEF y δ hδ
  have hgA := summable_gA Z hC hS y hδ
  have hSR : ∑' ρ : Z.carrier, gR Z y δ ρ
      = (∑' ρ : Z.carrier, gK Z y δ ρ) + (∑' ρ : Z.carrier, gG Z ρ)
        - (∑' ρ : Z.carrier, gA Z y δ ρ) / y := by
    have h := ((hgK.hasSum.add hgG.hasSum).sub (hgA.hasSum.div_const (y : ℂ))).tsum_eq
    rw [← h]
    exact tsum_congr (fun ρ => gR_eq Z y δ ρ)
  have hDb : ∀ ρ : Z.carrier, ‖gD Z m y δ ρ‖
      ≤ CF / y ^ 2 * ((Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) := by
    intro ρ
    unfold gD
    by_cases hγ : (ρ : ℂ).im = 0
    · have h1 : gR Z y δ ρ - gC Z m (paperFT (kTest y δ) 0) ρ = 0 := by
        rw [gR_central Z y δ ρ hγ, gC_pos Z _ _ ρ hγ, hmult ρ hγ, sub_self]
      rw [h1, norm_zero, hγ]; simp
    · have h1 := hCF (ρ : ℂ).im y δ hγ hy hδ hδ1
      rw [gC_neg Z _ _ ρ hγ, sub_zero]
      unfold gR
      rw [norm_mul, Complex.norm_natCast]
      calc (Z.mult ρ : ℝ) * _ ≤ (Z.mult ρ : ℝ) * (CF / ((ρ : ℂ).im ^ 2 * y ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = CF / y ^ 2 * ((Z.mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) := by ring
  have hD : Summable (gD Z m y δ) := Summable.of_norm_bounded (hS.mul_left (CF / y ^ 2)) hDb
  have hDn : ‖∑' ρ : Z.carrier, gD Z m y δ ρ‖ ≤ CF / y ^ 2 * sumInvSq Z :=
    tsum_of_norm_bounded (hS.hasSum.mul_left (CF / y ^ 2)) hDb
  have hSR2 : ∑' ρ : Z.carrier, gR Z y δ ρ
      = (∑' ρ : Z.carrier, gD Z m y δ ρ) + (m : ℂ) * paperFT (kTest y δ) 0 := by
    have h := (hD.hasSum.add (hCsum (paperFT (kTest y δ) 0))).tsum_eq
    rw [← h]
    exact tsum_congr (fun ρ => by unfold gD; ring)
  have hΓb := gamma_diff_bound κ hy hδ (δ := δ)
  have hK1 := hcg y δ hy hδ hδ1
  rw [Complex.ofReal_add] at hK1
  have hSK' : ∑' ρ : Z.carrier, gK Z y δ ρ
      = (∑' ρ : Z.carrier, gD Z m y δ ρ) + (m : ℂ) * paperFT (kTest y δ) 0
        - (∑' ρ : Z.carrier, gG Z ρ) + (∑' ρ : Z.carrier, gA Z y δ ρ) / y := by
    linear_combination hSR2 - hSR
  have hP : P y δ = -(∑' ρ : Z.carrier, gK Z y δ ρ)
      - ∫ u in Set.Ioi (0 : ℝ), kTest y δ u * ((Wgam κ u : ℝ) : ℂ) := by
    rw [hSK]; ring
  have hkey : P y δ - ((∑' ρ : Z.carrier, gG Z ρ)
        - (∫ u in Set.Ioi (0 : ℝ), ((gW u : ℝ) : ℂ) * ((Wgam κ u : ℝ) : ℂ))
        - (m : ℂ) * ((cg : ℝ) : ℂ)) + (m : ℂ) * (Real.log y : ℂ) + SzeroG Z y δ / y
      = -(∑' ρ : Z.carrier, gD Z m y δ ρ)
        - ((∫ u in Set.Ioi (0 : ℝ), kTest y δ u * ((Wgam κ u : ℝ) : ℂ))
          - ∫ u in Set.Ioi (0 : ℝ), ((gW u : ℝ) : ℂ) * ((Wgam κ u : ℝ) : ℂ))
        - (m : ℂ) * (paperFT (kTest y δ) 0 - ((Real.log y : ℂ) + ((cg : ℝ) : ℂ))) := by
    rw [SzeroG_eq, hP, hSK']; ring
  rw [hkey]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn3 : ‖(m : ℂ) * (paperFT (kTest y δ) 0 - ((Real.log y : ℂ) + ((cg : ℝ) : ℂ)))‖
      ≤ m * (δ / y) := by
    rw [norm_mul, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left hK1 hm0
  have hA : 0 ≤ CF * sumInvSq Z + 48 := add_nonneg (mul_nonneg hCF0 hS0) (by norm_num)
  have e1 : 0 ≤ (m : ℝ) / y ^ 2 := div_nonneg hm0 (sq_nonneg y)
  have e2 : 0 ≤ (CF * sumInvSq Z + 48) * δ / y := div_nonneg (mul_nonneg hA hδ.le) hy0.le
  have e : (CF * sumInvSq Z + 48 + m) / y ^ 2 + (CF * sumInvSq Z + 48 + m) * δ / y
      = (CF / y ^ 2 * sumInvSq Z + 48 / y ^ 2) + m * (δ / y)
        + ((m : ℝ) / y ^ 2 + (CF * sumInvSq Z + 48) * δ / y) := by ring
  rw [e]
  have t1 := norm_sub_le
    (-(∑' ρ : Z.carrier, gD Z m y δ ρ)
        - ((∫ u in Set.Ioi (0 : ℝ), kTest y δ u * ((Wgam κ u : ℝ) : ℂ))
          - ∫ u in Set.Ioi (0 : ℝ), ((gW u : ℝ) : ℂ) * ((Wgam κ u : ℝ) : ℂ)))
    ((m : ℂ) * (paperFT (kTest y δ) 0 - ((Real.log y : ℂ) + ((cg : ℝ) : ℂ))))
  have t2 := norm_sub_le (-(∑' ρ : Z.carrier, gD Z m y δ ρ))
    ((∫ u in Set.Ioi (0 : ℝ), kTest y δ u * ((Wgam κ u : ℝ) : ℂ))
          - ∫ u in Set.Ioi (0 : ℝ), ((gW u : ℝ) : ℂ) * ((Wgam κ u : ℝ) : ℂ))
  rw [norm_neg] at t2
  linarith

end families

/-! ### zeros of L(s,ψ), ψ primitive mod f > 1, under GRH -/

section zeros
variable {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} {hf : 1 < f} {hprim : ψ.IsPrimitive}

lemma mem_carrier (ρ : (ZL ψ hf hprim).carrier) : IsNontrivialZeroL ψ (ρ : ℂ) := ρ.2

lemma re_eq_half (hGRH : GRHchar ψ) (ρ : (ZL ψ hf hprim).carrier) : (ρ : ℂ).re = 1 / 2 :=
  hGRH _ (mem_carrier ρ).2.1 (mem_carrier ρ).2.2 (mem_carrier ρ).1

lemma gammaOf_eq (hGRH : GRHchar ψ) (ρ : (ZL ψ hf hprim).carrier) :
    gammaOf (ρ : ℂ) = (((ρ : ℂ).im : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [gammaOf_re, Complex.ofReal_re]
  · rw [gammaOf_im, Complex.ofReal_im, re_eq_half hGRH ρ]; norm_num

lemma eq_half_of_im (hGRH : GRHchar ψ) (ρ : (ZL ψ hf hprim).carrier) (h : (ρ : ℂ).im = 0) :
    (ρ : ℂ) = 1 / 2 := by
  apply Complex.ext
  · rw [re_eq_half hGRH ρ]; simp
  · rw [h]; simp

/-- the central family sums to m_ψ·K, whether or not 1/2 is a zero. -/
lemma hasSum_gC (hGRH : GRHchar ψ) (hcen : StmtZLcentral) (K : ℂ) :
    HasSum (gC (ZL ψ hf hprim) (mOrd ψ) K) ((mOrd ψ : ℂ) * K) := by
  by_cases h : (1 / 2 : ℂ) ∈ (ZL ψ hf hprim).carrier
  · have h12 : ((1 / 2 : ℂ)).im = 0 := by simp
    have hs := hasSum_single (f := gC (ZL ψ hf hprim) (mOrd ψ) K)
      (⟨1 / 2, h⟩ : (ZL ψ hf hprim).carrier) (fun ρ hρ => by
        refine gC_neg _ _ _ ρ (fun him => ?_)
        exact hρ (Subtype.ext (eq_half_of_im hGRH ρ him)))
    have hv : gC (ZL ψ hf hprim) (mOrd ψ) K (⟨1 / 2, h⟩ : (ZL ψ hf hprim).carrier)
        = (mOrd ψ : ℂ) * K := gC_pos _ _ _ _ h12
    rw [hv] at hs
    exact hs
  · have hm : mOrd ψ = 0 := by
      by_contra hne
      exact h ((hcen f ψ hf hprim).2.2 hne)
    have hz : gC (ZL ψ hf hprim) (mOrd ψ) K = fun _ => 0 := by
      funext ρ; unfold gC; simp [hm]
    rw [hz, hm]
    simpa using (hasSum_zero : HasSum (fun _ : (ZL ψ hf hprim).carrier => (0 : ℂ)) 0)

end zeros

/-- the right-hand side of the Weil explicit formula at the test function. -/
lemma rhs_eq {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hf : 1 < f) (hΓ : StmtGamma)
    (y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    literatureRHSchi (parity ψ) f (coeff ψ) (kTest y δ)
      = -PiSmG ψ y δ + -∫ u in Set.Ioi (0 : ℝ), kTest y δ u * ((Wgam (parity ψ) u : ℝ) : ℂ) := by
  have hκ : parity ψ ≤ 1 := by unfold parity; split_ifs <;> norm_num
  have hgam := hΓ (parity ψ) f hκ hf.le (kTest y δ) (1 / 4) (by norm_num)
    (EFChi4.contDiff_kTest y δ) (EFChi4.hasCompactSupport_kTest hδ)
    (fun u hu => EFChi4.kTest_of_le hu.le)
  have hprime : ∀ n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (coeff ψ n * kTest y δ (Real.log n)
        + (starRingEnd ℂ) (coeff ψ n) * kTest y δ (-Real.log n)) = TG ψ y δ n := by
    intro n
    rw [EFChi4.kTest_of_le (u := -Real.log n) (by linarith [Real.log_natCast_nonneg n]), mul_zero,
      add_zero]
    rfl
  unfold literatureRHSchi
  rw [tsum_congr hprime, hgam]
  rfl

end ChebyshevBias.RaceQ.EFChiG

namespace ChebyshevBias.RaceQ

open ChebyshevBias.Race4 Zeta23 Zeta23.ThmE Zeta23.WeilEF EFChiG

/-- (E3_G) unsmoothing, any character: the smoothed sum differs from Π(e^y,χ) by at most
(2δe^y + 1)e^{-y/2}. -/
theorem stmtE3G : StmtE3G := by
  intro N _ χ y δ hy hδ hδ1
  have he2 : (2 : ℝ) ≤ Real.exp y := by
    have := Real.add_one_le_exp y; linarith
  have h2N1 : 2 ≤ ⌊Real.exp y⌋₊ := Nat.le_floor (by exact_mod_cast he2)
  have hN12 : ⌊Real.exp y⌋₊ ≤ ⌊Real.exp (y + δ)⌋₊ :=
    Nat.floor_le_floor (Real.exp_le_exp.2 (by linarith))
  have hfin : PiSmG χ y δ = ∑ n ∈ Finset.Icc 2 ⌊Real.exp (y + δ)⌋₊, TG χ y δ n := by
    rw [PiSmG_eq]
    refine tsum_eq_sum (fun n hn => ?_)
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with h | h
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp [TG]
    · push Not at h
      have h1 : Real.exp (y + δ) < n := Nat.lt_of_floor_lt h
      have h2 : y + δ ≤ Real.log n := by
        rw [← Real.log_exp (y + δ)]; exact Real.log_le_log (Real.exp_pos _) h1.le
      simp [TG, EFChi4.kTest_of_ge hδ h2]
  have hsplit : Finset.Icc 2 ⌊Real.exp (y + δ)⌋₊
      = Finset.Icc 2 ⌊Real.exp y⌋₊ ∪ Finset.Ioc ⌊Real.exp y⌋₊ ⌊Real.exp (y + δ)⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 2 ⌊Real.exp y⌋₊)
      (Finset.Ioc ⌊Real.exp y⌋₊ ⌊Real.exp (y + δ)⌋₊) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hfirst : ∑ n ∈ Finset.Icc 2 ⌊Real.exp y⌋₊, TG χ y δ n = PiChiG χ (Real.exp y) := by
    unfold PiChiG
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [Finset.mem_Icc] at hn
    exact TG_of_le χ hn.1 hδ ((Nat.cast_le.2 hn.2).trans (Nat.floor_le (Real.exp_pos _).le))
  rw [hfin, hsplit, Finset.sum_union hdisj, hfirst, add_sub_cancel_left]
  calc ‖∑ n ∈ Finset.Ioc ⌊Real.exp y⌋₊ ⌊Real.exp (y + δ)⌋₊, TG χ y δ n‖
      ≤ ∑ n ∈ Finset.Ioc ⌊Real.exp y⌋₊ ⌊Real.exp (y + δ)⌋₊, ‖TG χ y δ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc ⌊Real.exp y⌋₊ ⌊Real.exp (y + δ)⌋₊, Real.exp (-y / 2) :=
        Finset.sum_le_sum (fun n hn => by
          rw [Finset.mem_Ioc] at hn
          exact norm_TG_le χ (by omega) (Nat.lt_of_floor_lt hn.1))
    _ = ((⌊Real.exp (y + δ)⌋₊ : ℝ) - ⌊Real.exp y⌋₊) * Real.exp (-y / 2) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hN12]
    _ ≤ (2 * δ * Real.exp y + 1) * Real.exp (-y / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have a1 : (⌊Real.exp (y + δ)⌋₊ : ℝ) ≤ Real.exp (y + δ) := Nat.floor_le (Real.exp_pos _).le
        have a2 : Real.exp y < ⌊Real.exp y⌋₊ + 1 := Nat.lt_floor_add_one _
        have a3 : Real.exp δ ≤ 1 + 2 * δ := EFChi4.exp_le_one_add_two_mul hδ.le hδ1
        have a4 := mul_le_mul_of_nonneg_left a3 (Real.exp_pos y).le
        have a1' : (⌊Real.exp (y + δ)⌋₊ : ℝ) ≤ Real.exp y * Real.exp δ := by
          rw [← Real.exp_add]; exact a1
        linarith

/-- (E2_G) explicit formula for the smoothed sum, with the central zero: for ψ primitive mod f > 1 under
GRH for ψ, Π_δ(y,ψ) = C₂ − m_ψ log y − S(y,δ)/y + O(1/y² + δ/y) uniformly in 0 < δ ≤ 1. -/
theorem stmtE2G (hF : Race4.StmtFourier) (hC : Race4.StmtCoef) (hΓ : Race4.StmtGamma)
    (hK : StmtKhat0) (hcen : StmtZLcentral) (hloc : StmtZLlocal) : StmtE2G := by
  intro f _ ψ hf hprim hGRH
  obtain ⟨A₀, hA₀, hl⟩ := hloc f ψ hf hprim
  have hS := ZeroSums.summable_mult_div_sq (ZL ψ hf hprim) hA₀ hl
  have hEFL : EF_lit_chi (parity ψ) f (coeff ψ) (ZL ψ hf hprim) := EF_lit_chi_L hf hprim
  refine EFChiG.core (ZL ψ hf hprim) (mOrd ψ) (parity ψ) (PiSmG ψ) hF hC hK hS ?_ ?_ ?_
  · intro y δ hδ
    obtain ⟨hsum, htsum⟩ := hEFL (kTest y δ) (EFChi4.contDiff_kTest y δ)
      (EFChi4.hasCompactSupport_kTest hδ)
    refine ⟨hsum.congr (fun ρ => by unfold gK; rw [gammaOf_eq hGRH ρ]), ?_⟩
    rw [← rhs_eq ψ hf hΓ y hδ, ← htsum]
    exact tsum_congr (fun ρ => by unfold gK; rw [gammaOf_eq hGRH ρ])
  · intro ρ hγ
    rw [eq_half_of_im hGRH ρ hγ]
    exact (hcen f ψ hf hprim).1
  · intro K
    exact hasSum_gC hGRH hcen K

/-- the case m_ψ = 0 (L(1/2,ψ) ≠ 0), stated without the log y term. -/
theorem stmtE2G_of_mOrd_eq_zero (hE : StmtE2G) {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f)
    (hf : 1 < f) (hprim : ψ.IsPrimitive) (hGRH : GRHchar ψ) (hm : mOrd ψ = 0) :
    ∃ (C₂ : ℂ) (C : ℝ), ∀ y δ : ℝ, 1 ≤ y → 0 < δ → δ ≤ 1 →
      ‖PiSmG ψ y δ - C₂ + SzeroG (ZL ψ hf hprim) y δ / y‖ ≤ C / y ^ 2 + C * δ / y := by
  obtain ⟨C₂, C, h⟩ := hE f ψ hf hprim hGRH
  refine ⟨C₂, C, fun y δ hy hδ hδ1 => ?_⟩
  have := h y δ hy hδ hδ1
  rw [hm] at this
  simpa using this

end ChebyshevBias.RaceQ

#print axioms ChebyshevBias.RaceQ.stmtE3G
#print axioms ChebyshevBias.RaceQ.stmtE2G
#print axioms ChebyshevBias.RaceQ.stmtE2G_of_mOrd_eq_zero
