/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Cheb4/PsiExp.lean — forward direction, step (F1) of the outline, §5:
under GRH(χ₄), |ψ_e(y)| ≤ θ·√y + C for all y > 0, where ψ_e(y) = Σ Λ(n)χ₄(n)e^{-n/y} and θ bounds Σ_ρ m_ρ|Γ(ρ)|.

Main result (namespace ChebyshevBias.Cheb4):
  stmtPsiExp (hprim) (hEF : StmtEFDecay hprim) (hΓ : StmtGammaGen) : StmtPsiExp hprim.

Proof: Weil explicit formula (hypothesis hEF) for the C² test function
  psK y u = cutLow(u)·exp(u/2 − e^u/y)   (cutLow = 0 on (−∞,1/4], = 1 on [1/2,∞); log 2 > 1/2),
whose prime side is exactly ψ_e(y); its Fourier transform at a real γ is
  y^{1/2+iγ}Γ(1/2+iγ) − paperFT (psG y) γ,   psG y u = (1 − cutLow u)·exp(u/2 − e^u/y),
with ‖paperFT (psG y) γ‖ ≤ Cg/γ² uniformly in y > 0 (two integrations by parts); Σ m/γ² < ∞;
the Γ-term (hypothesis hΓ, general Barner form) is −∫₀^∞ psK·W₁, of norm ≤ 3 uniformly in y.
Helpers live in namespace ChebyshevBias.Cheb4.PsiExp. No axiom is used.
-/
import ChebyshevBias.Cheb4.Defs
import ChebyshevBias.Race4.Chi4
import ChebyshevBias.Race4.ZeroSums
import ChebyshevBias.EF.Cutoffs

set_option linter.all false

open MeasureTheory Filter Topology

noncomputable section
namespace ChebyshevBias.Cheb4

open ChebyshevBias.Race4 Zeta23 Zeta23.ThmE

namespace PsiExp

open ChebyshevBias.Cutoffs

/-! ## 1. The real function f_y(u) = exp(u/2 − e^u/y) and its derivatives -/

/-- f_y(u) = exp(u/2 − e^u/y). -/
def psF (y u : ℝ) : ℝ := Real.exp (u / 2 - Real.exp u / y)
/-- f_y'. -/
def psF1 (y u : ℝ) : ℝ := (1 / 2 - Real.exp u / y) * psF y u
/-- f_y''. -/
def psF2 (y u : ℝ) : ℝ := ((1 / 2 - Real.exp u / y) ^ 2 - Real.exp u / y) * psF y u

theorem psF_pos (y u : ℝ) : 0 < psF y u := Real.exp_pos _

theorem hasDerivAt_psF (y u : ℝ) : HasDerivAt (psF y) (psF1 y u) u := by
  have h1 : HasDerivAt (fun u : ℝ => u / 2 - Real.exp u / y) (1 / 2 - Real.exp u / y) u :=
    ((hasDerivAt_id' u).div_const 2).sub ((Real.hasDerivAt_exp u).div_const y)
  have h2 := h1.exp
  have e : psF1 y u = Real.exp (u / 2 - Real.exp u / y) * (1 / 2 - Real.exp u / y) := by
    unfold psF1 psF; ring
  rw [e]; exact h2

theorem hasDerivAt_psF1 (y u : ℝ) : HasDerivAt (psF1 y) (psF2 y u) u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 / 2 - Real.exp u / y) (-(Real.exp u / y)) u :=
    ((Real.hasDerivAt_exp u).div_const y).const_sub (1 / 2)
  have h2 := h1.mul (hasDerivAt_psF y u)
  have e : psF2 y u = -(Real.exp u / y) * psF y u + (1 / 2 - Real.exp u / y) * psF1 y u := by
    unfold psF2 psF1; ring
  rw [e]; exact h2

theorem continuous_z (y : ℝ) : Continuous (fun u : ℝ => Real.exp u / y) :=
  Real.continuous_exp.div_const y

theorem continuous_psF (y : ℝ) : Continuous (psF y) :=
  Real.continuous_exp.comp ((continuous_id.div_const 2).sub (continuous_z y))

theorem continuous_psF1 (y : ℝ) : Continuous (psF1 y) :=
  (continuous_const.sub (continuous_z y)).mul (continuous_psF y)

theorem continuous_psF2 (y : ℝ) : Continuous (psF2 y) :=
  (((continuous_const.sub (continuous_z y)).pow 2).sub (continuous_z y)).mul (continuous_psF y)

/-! ## 2. Products with a cut-off φ -/

def psH (φ : ℝ → ℝ) (y u : ℝ) : ℝ := φ u * psF y u
def psH1 (φ φ1 : ℝ → ℝ) (y u : ℝ) : ℝ := φ1 u * psF y u + φ u * psF1 y u
def psH2 (φ φ1 φ2 : ℝ → ℝ) (y u : ℝ) : ℝ :=
  φ2 u * psF y u + 2 * (φ1 u * psF1 y u) + φ u * psF2 y u

theorem hasDerivAt_psH {φ φ1 : ℝ → ℝ} {u : ℝ} (hφ : HasDerivAt φ (φ1 u) u) (y : ℝ) :
    HasDerivAt (psH φ y) (psH1 φ φ1 y u) u := hφ.mul (hasDerivAt_psF y u)

theorem hasDerivAt_psH1 {φ φ1 φ2 : ℝ → ℝ} {u : ℝ} (hφ : HasDerivAt φ (φ1 u) u)
    (hφ1 : HasDerivAt φ1 (φ2 u) u) (y : ℝ) :
    HasDerivAt (psH1 φ φ1 y) (psH2 φ φ1 φ2 y u) u := by
  have h := (hφ1.mul (hasDerivAt_psF y u)).add (hφ.mul (hasDerivAt_psF1 y u))
  have e : psH2 φ φ1 φ2 y u
      = φ2 u * psF y u + φ1 u * psF1 y u + (φ1 u * psF1 y u + φ u * psF2 y u) := by
    unfold psH2; ring
  rw [e]; exact h

theorem continuous_psH2 {φ φ1 φ2 : ℝ → ℝ} (c0 : Continuous φ) (c1 : Continuous φ1)
    (c2 : Continuous φ2) (y : ℝ) : Continuous (psH2 φ φ1 φ2 y) :=
  ((c2.mul (continuous_psF y)).add (continuous_const.mul (c1.mul (continuous_psF1 y)))).add
    (c0.mul (continuous_psF2 y))

/-! ## 3. Elementary bounds -/

theorem aux_le {z : ℝ} (hz : 0 ≤ z) (u : ℝ) :
    (1 + z) ^ 2 * Real.exp (u / 2 - z) ≤ 2 * Real.exp (u / 2) := by
  have h : (1 + z) ^ 2 ≤ 2 * Real.exp z := by nlinarith [Real.quadratic_le_exp_of_nonneg hz]
  have h' : (1 + z) ^ 2 * Real.exp (-z) ≤ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact h
  calc (1 + z) ^ 2 * Real.exp (u / 2 - z)
      = Real.exp (u / 2) * ((1 + z) ^ 2 * Real.exp (-z)) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ Real.exp (u / 2) * 2 := mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le
    _ = 2 * Real.exp (u / 2) := by ring

theorem aux_key {z : ℝ} (hz : 0 ≤ z) : (z * (1 + z)) ^ 2 ≤ 256 * Real.exp z := by
  have a1 : 1 + z / 4 ≤ Real.exp (z / 4) := by linarith [Real.add_one_le_exp (z / 4)]
  have a2 : z * (1 + z) ≤ 16 * (1 + z / 4) ^ 2 := by nlinarith
  have a3 : (1 + z / 4) ^ 4 ≤ Real.exp (z / 4) ^ 4 := pow_le_pow_left₀ (by linarith) a1 4
  have a4 : Real.exp (z / 4) ^ 4 = Real.exp z := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc (z * (1 + z)) ^ 2 ≤ (16 * (1 + z / 4) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hz (by linarith)) a2 2
    _ = 256 * (1 + z / 4) ^ 4 := by ring
    _ ≤ 256 * Real.exp z := by linarith

theorem aux_decay {y u z : ℝ} (hy : 0 < y) (hu : 0 ≤ u) (hz : z = Real.exp u / y) :
    (1 + z) ^ 2 * Real.exp (u / 2 - z) ≤ 256 * y ^ 2 * Real.exp (-u) := by
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hyz : y * z = Real.exp u := by rw [hz]; field_simp
  have e1 : Real.exp (u / 2 - z) = Real.exp (-u) * Real.exp (3 * u / 2 - z) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (3 * u / 2 - z) ≤ (y * z) ^ 2 * Real.exp (-z) := by
    rw [hyz, sq, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have e4 : (z * (1 + z)) ^ 2 * Real.exp (-z) ≤ 256 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact aux_key hz0
  calc (1 + z) ^ 2 * Real.exp (u / 2 - z)
      = Real.exp (-u) * ((1 + z) ^ 2 * Real.exp (3 * u / 2 - z)) := by rw [e1]; ring
    _ ≤ Real.exp (-u) * ((1 + z) ^ 2 * ((y * z) ^ 2 * Real.exp (-z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (sq_nonneg _)) (Real.exp_pos _).le
    _ = Real.exp (-u) * (y ^ 2 * ((z * (1 + z)) ^ 2 * Real.exp (-z))) := by ring
    _ ≤ Real.exp (-u) * (y ^ 2 * 256) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e4 (sq_nonneg _)) (Real.exp_pos _).le
    _ = 256 * y ^ 2 * Real.exp (-u) := by ring

/-- the common majorant (1+z)²·f_y(u), z = e^u/y, of |f_y|, |f_y'|, |f_y''|. -/
def psBz (y u : ℝ) : ℝ := (1 + Real.exp u / y) ^ 2 * psF y u

theorem psBz_le {y : ℝ} (hy : 0 < y) (u : ℝ) : psBz y u ≤ 2 * Real.exp (u / 2) :=
  aux_le (by positivity) u

theorem psBz_decay {y : ℝ} (hy : 0 < y) {u : ℝ} (hu : 0 ≤ u) :
    psBz y u ≤ 256 * y ^ 2 * Real.exp (-u) :=
  aux_decay hy hu rfl

theorem abs_mul_le_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem f_bounds {y : ℝ} (hy : 0 < y) (u : ℝ) :
    |psF y u| ≤ psBz y u ∧ |psF1 y u| ≤ psBz y u ∧ |psF2 y u| ≤ psBz y u := by
  have hE := psF_pos y u
  have hz : 0 ≤ Real.exp u / y := by positivity
  unfold psBz psF1 psF2
  generalize Real.exp u / y = z at hz ⊢
  generalize psF y u = E at hE ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos hE]
    nlinarith [mul_nonneg hz hE.le, mul_nonneg (mul_nonneg hz hz) hE.le]
  · rw [abs_mul, abs_of_pos hE]
    have : |1 / 2 - z| ≤ (1 + z) ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg z]
    exact mul_le_mul_of_nonneg_right this hE.le
  · rw [abs_mul, abs_of_pos hE]
    have : |(1 / 2 - z) ^ 2 - z| ≤ (1 + z) ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg z]
    exact mul_le_mul_of_nonneg_right this hE.le

theorem h_bounds {φ φ1 φ2 : ℝ → ℝ} {y u M : ℝ} (hy : 0 < y) (h0 : |φ u| ≤ M)
    (h1 : |φ1 u| ≤ M) (h2 : |φ2 u| ≤ M) :
    |psH φ y u| ≤ 4 * M * psBz y u ∧ |psH1 φ φ1 y u| ≤ 4 * M * psBz y u ∧
      |psH2 φ φ1 φ2 y u| ≤ 4 * M * psBz y u := by
  obtain ⟨b0, b1, b2⟩ := f_bounds hy u
  have hM : 0 ≤ M := (abs_nonneg _).trans h0
  have hB : 0 ≤ psBz y u := (abs_nonneg _).trans b0
  have hMB : 0 ≤ M * psBz y u := mul_nonneg hM hB
  have p00 := abs_mul_le_mul h0 b0
  have p10 := abs_mul_le_mul h1 b0
  have p01 := abs_mul_le_mul h0 b1
  have p20 := abs_mul_le_mul h2 b0
  have p11 := abs_mul_le_mul h1 b1
  have p02 := abs_mul_le_mul h0 b2
  refine ⟨?_, ?_, ?_⟩
  · unfold psH; linarith
  · unfold psH1
    obtain ⟨x1, x2⟩ := abs_le.1 p10
    obtain ⟨y1, y2⟩ := abs_le.1 p01
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · unfold psH2
    obtain ⟨x1, x2⟩ := abs_le.1 p20
    obtain ⟨y1, y2⟩ := abs_le.1 p11
    obtain ⟨z1, z2⟩ := abs_le.1 p02
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## 4. The cut-off -/

theorem hd_cut (u : ℝ) : HasDerivAt cutLow (deriv cutLow u) u :=
  (cutLow_differentiable u).hasDerivAt

theorem hd_cut1 (u : ℝ) : HasDerivAt (deriv cutLow) (deriv (deriv cutLow) u) u :=
  ((contDiff_infty_iff_deriv.mp deriv_cutLow_smooth).1 u).hasDerivAt

theorem exists_cut_bound : ∃ M : ℝ, ∀ u : ℝ,
    |cutLow u| ≤ M ∧ |deriv cutLow u| ≤ M ∧ |deriv (deriv cutLow) u| ≤ M := by
  have hc1 : HasCompactSupport (deriv cutLow) :=
    HasCompactSupport.intro (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 1 / 2)) (fun x hx => by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · exact deriv_cutLow_of_le h.le
      · exact deriv_cutLow_of_ge h.le)
  have hc2 : HasCompactSupport (deriv (deriv cutLow)) :=
    HasCompactSupport.intro (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 1 / 2)) (fun x hx => by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · exact deriv2_cutLow_of_le h.le
      · exact deriv2_cutLow_of_ge h.le)
  obtain ⟨C1, hC1⟩ := deriv_cutLow_continuous.bounded_above_of_compact_support hc1
  obtain ⟨C2, hC2⟩ := deriv2_cutLow_smooth.continuous.bounded_above_of_compact_support hc2
  refine ⟨1 + |C1| + |C2|, fun u => ⟨?_, ?_, ?_⟩⟩
  · rw [abs_of_nonneg (cutLow_nonneg u)]
    linarith [cutLow_le_one u, abs_nonneg C1, abs_nonneg C2]
  · have := hC1 u
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C1, abs_nonneg C2]
  · have := hC2 u
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C2, abs_nonneg C1]

/-- the complementary cut-off 1 − cutLow and its derivatives. -/
def phiG (u : ℝ) : ℝ := 1 - cutLow u
def phiG1 (u : ℝ) : ℝ := -deriv cutLow u
def phiG2 (u : ℝ) : ℝ := -deriv (deriv cutLow) u

theorem hd_phiG (u : ℝ) : HasDerivAt phiG (phiG1 u) u := (hd_cut u).const_sub 1
theorem hd_phiG1 (u : ℝ) : HasDerivAt phiG1 (phiG2 u) u := (hd_cut1 u).neg

/-! ## 5. The complex test functions -/

theorem norm_ofReal' (x : ℝ) : ‖(x : ℂ)‖ = |x| := by
  rw [Complex.norm_real, Real.norm_eq_abs]

def psC (φ : ℝ → ℝ) (y : ℝ) (u : ℝ) : ℂ := ((psH φ y u : ℝ) : ℂ)
/-- the test function k_y(u) = cutLow(u)·exp(u/2 − e^u/y). -/
def psK (y : ℝ) : ℝ → ℂ := psC cutLow y
/-- the complementary piece (1 − cutLow(u))·exp(u/2 − e^u/y). -/
def psG (y : ℝ) : ℝ → ℂ := psC phiG y
/-- the full function exp(u/2 − e^u/y). -/
def psFC (y : ℝ) (u : ℝ) : ℂ := ((psF y u : ℝ) : ℂ)

theorem psK_add_psG (y u : ℝ) : psK y u + psG y u = psFC y u := by
  unfold psK psG psC psFC psH phiG; push_cast; ring

theorem hasDerivAt_psC {φ φ1 : ℝ → ℝ} (hφ : ∀ u, HasDerivAt φ (φ1 u) u) (y u : ℝ) :
    HasDerivAt (psC φ y) ((psH1 φ φ1 y u : ℝ) : ℂ) u :=
  (hasDerivAt_psH (hφ u) y).ofReal_comp

theorem hasDerivAt_psC1 {φ φ1 φ2 : ℝ → ℝ} (hφ : ∀ u, HasDerivAt φ (φ1 u) u)
    (hφ1 : ∀ u, HasDerivAt φ1 (φ2 u) u) (y u : ℝ) :
    HasDerivAt (fun u : ℝ => ((psH1 φ φ1 y u : ℝ) : ℂ)) ((psH2 φ φ1 φ2 y u : ℝ) : ℂ) u :=
  (hasDerivAt_psH1 (hφ u) (hφ1 u) y).ofReal_comp

theorem deriv_psC {φ φ1 : ℝ → ℝ} (hφ : ∀ u, HasDerivAt φ (φ1 u) u) (y : ℝ) :
    deriv (psC φ y) = fun u : ℝ => ((psH1 φ φ1 y u : ℝ) : ℂ) :=
  funext fun u => (hasDerivAt_psC hφ y u).deriv

theorem deriv2_psC {φ φ1 φ2 : ℝ → ℝ} (hφ : ∀ u, HasDerivAt φ (φ1 u) u)
    (hφ1 : ∀ u, HasDerivAt φ1 (φ2 u) u) (y : ℝ) :
    deriv (deriv (psC φ y)) = fun u : ℝ => ((psH2 φ φ1 φ2 y u : ℝ) : ℂ) := by
  rw [deriv_psC hφ]
  exact funext fun u => (hasDerivAt_psC1 hφ hφ1 y u).deriv

theorem deriv_psK (y : ℝ) :
    deriv (psK y) = fun u : ℝ => ((psH1 cutLow (deriv cutLow) y u : ℝ) : ℂ) :=
  deriv_psC hd_cut y

theorem deriv2_psK (y : ℝ) : deriv (deriv (psK y))
    = fun u : ℝ => ((psH2 cutLow (deriv cutLow) (deriv (deriv cutLow)) y u : ℝ) : ℂ) :=
  deriv2_psC hd_cut hd_cut1 y

theorem psK_zero {y u : ℝ} (hu : u ≤ 1 / 4) : psK y u = 0 := by
  unfold psK psC psH; rw [cutLow_of_le hu]; simp

theorem contDiff_psK (y : ℝ) : ContDiff ℝ 2 (psK y) := by
  have h0 : ContDiff ℝ 2 cutLow :=
    cutLow_smooth.of_le (by
      first
      | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤)
      | simp
      | decide)
  have h : ContDiff ℝ 2 (fun u : ℝ => cutLow u * Real.exp (u / 2 - Real.exp u / y)) :=
    h0.mul (Real.contDiff_exp.comp ((contDiff_id.div_const 2).sub (Real.contDiff_exp.div_const y)))
  exact Complex.ofRealCLM.contDiff.comp h

/-- k_y, k_y', k_y'' vanish on (−∞,1/4] and are ≤ C e^{−u} on [0,∞). -/
theorem psK_decay {y : ℝ} (hy : 0 < y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
    (u ≤ 1 / 4 → psK y u = 0 ∧ deriv (psK y) u = 0 ∧ deriv (deriv (psK y)) u = 0) ∧
    (0 ≤ u → ‖psK y u‖ ≤ C * Real.exp (-u) ∧ ‖deriv (psK y) u‖ ≤ C * Real.exp (-u) ∧
      ‖deriv (deriv (psK y)) u‖ ≤ C * Real.exp (-u)) := by
  obtain ⟨M, hM⟩ := exists_cut_bound
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0).1
  refine ⟨4 * M * (256 * y ^ 2), mul_nonneg (mul_nonneg (by norm_num) hM0) (by positivity),
    fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · rw [deriv2_psK, deriv_psK]
    simp [psK, psC, psH, psH1, psH2, cutLow_of_le hu, deriv_cutLow_of_le hu,
      deriv2_cutLow_of_le hu]
  · have hb := h_bounds hy (hM u).1 (hM u).2.1 (hM u).2.2
    have hd := psBz_decay hy hu
    have hBz : 4 * M * psBz y u ≤ 4 * M * (256 * y ^ 2) * Real.exp (-u) := by
      calc 4 * M * psBz y u ≤ 4 * M * (256 * y ^ 2 * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left hd (by linarith)
        _ = 4 * M * (256 * y ^ 2) * Real.exp (-u) := by ring
    rw [deriv2_psK, deriv_psK]
    refine ⟨?_, ?_, ?_⟩
    · show ‖((psH cutLow y u : ℝ) : ℂ)‖ ≤ _
      rw [norm_ofReal']; exact hb.1.trans hBz
    · show ‖((psH1 cutLow (deriv cutLow) y u : ℝ) : ℂ)‖ ≤ _
      rw [norm_ofReal']; exact hb.2.1.trans hBz
    · show ‖((psH2 cutLow (deriv cutLow) (deriv (deriv cutLow)) y u : ℝ) : ℂ)‖ ≤ _
      rw [norm_ofReal']; exact hb.2.2.trans hBz

/-- the decay hypothesis of StmtEFDecay / StmtGammaGen for k_y (rate a = 1). -/
theorem psK_decay' {y : ℝ} (hy : 0 < y) : ∃ a C : ℝ, 1 / 2 < a ∧ ∀ u : ℝ,
    ‖psK y u‖ ≤ C * Real.exp (-a * |u|) ∧ ‖deriv (psK y) u‖ ≤ C * Real.exp (-a * |u|) ∧
      ‖deriv (deriv (psK y)) u‖ ≤ C * Real.exp (-a * |u|) := by
  obtain ⟨C, hC, h⟩ := psK_decay hy
  refine ⟨1, C, by norm_num, fun u => ?_⟩
  rcases le_or_gt u (1 / 4) with hu | hu
  · obtain ⟨e0, e1, e2⟩ := (h u).1 hu
    have hp : 0 ≤ C * Real.exp (-1 * |u|) := mul_nonneg hC (Real.exp_pos _).le
    rw [e0, e1, e2, norm_zero]
    exact ⟨hp, hp, hp⟩
  · have hu0 : 0 ≤ u := by linarith
    have e : Real.exp (-1 * |u|) = Real.exp (-u) := by rw [abs_of_nonneg hu0, neg_one_mul]
    rw [e]
    exact (h u).2 hu0

theorem integrable_psK {y : ℝ} (hy : 0 < y) : Integrable (psK y) := by
  obtain ⟨C, hC, h⟩ := psK_decay hy
  have hg : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) (fun u : ℝ => C * Real.exp (-u))) :=
    IntegrableOn.integrable_indicator (Integrable.const_mul (integrableOn_exp_neg_Ioi 0) C)
      measurableSet_Ioi
  refine hg.mono' (contDiff_psK y).continuous.aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hu]; exact ((h u).2 (le_of_lt hu)).1
  · rw [Set.indicator_of_notMem hu]
    rw [Set.mem_Ioi, not_lt] at hu
    rw [((h u).1 (by linarith)).1, norm_zero]

theorem psK_norm_le {y : ℝ} (hy : 0 < y) (u : ℝ) : ‖psK y u‖ ≤ Real.exp (u / 2) := by
  show ‖((cutLow u * psF y u : ℝ) : ℂ)‖ ≤ _
  rw [norm_ofReal', abs_mul, abs_of_nonneg (cutLow_nonneg u), abs_of_pos (psF_pos y u)]
  have hz : 0 ≤ Real.exp u / y := by positivity
  have h1 : psF y u ≤ Real.exp (u / 2) := Real.exp_le_exp.2 (by linarith)
  calc cutLow u * psF y u ≤ 1 * Real.exp (u / 2) :=
        mul_le_mul (cutLow_le_one u) h1 (psF_pos y u).le zero_le_one
    _ = Real.exp (u / 2) := one_mul _

/-! ## 6. The Γ-term -/

theorem exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h2 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]

theorem wgam_term_le {y : ℝ} (hy : 0 < y) {u : ℝ} (hu : 0 < u) :
    ‖(2 * psK y 0 - psK y u - psK y (-u)) * ((Wgam 1 u : ℝ) : ℂ)‖ ≤ 3 * Real.exp (-u) := by
  rw [psK_zero (by norm_num : (0 : ℝ) ≤ 1 / 4), psK_zero (by linarith : -u ≤ 1 / 4)]
  rcases le_or_gt u (1 / 4) with h | h
  · rw [psK_zero h, show (2 * (0 : ℂ) - 0 - 0) * ((Wgam 1 u : ℝ) : ℂ) = 0 by ring, norm_zero]
    positivity
  · have hk := psK_norm_le hy u
    have hden : (1 / 3 : ℝ) ≤ 1 - Real.exp (-2 * u) := by
      have : Real.exp (-2 * u) ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.2 (by linarith)
      linarith [exp_neg_half_le]
    have hWeq : Wgam 1 u = Real.exp (-(3 / 2 * u)) / (1 - Real.exp (-2 * u)) := by
      unfold Wgam; congr 2; push_cast; ring
    have hW0 : 0 ≤ Wgam 1 u := by
      rw [hWeq]; exact div_nonneg (Real.exp_pos _).le (by linarith)
    have hW : Wgam 1 u ≤ 3 * Real.exp (-(3 / 2 * u)) := by
      rw [hWeq, div_le_iff₀ (by linarith)]
      nlinarith [Real.exp_pos (-(3 / 2 * u))]
    have e0 : ‖2 * (0 : ℂ) - psK y u - 0‖ = ‖psK y u‖ := by simp
    rw [norm_mul, norm_ofReal', abs_of_nonneg hW0, e0]
    calc ‖psK y u‖ * Wgam 1 u ≤ Real.exp (u / 2) * (3 * Real.exp (-(3 / 2 * u))) :=
          mul_le_mul hk hW hW0 (Real.exp_pos _).le
      _ = 3 * Real.exp (-u) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

theorem gammaTerm_bound (hΓ : StmtGammaGen) {y : ℝ} (hy : 0 < y) :
    ‖ChebyshevBias.gammaTerm 1 4 (psK y)‖ ≤ 3 := by
  have key := hΓ 1 4 le_rfl (by norm_num) (psK y) (contDiff_psK y) (psK_decay' hy)
  have hI : ‖∫ u in Set.Ioi (0 : ℝ),
      (2 * psK y 0 - psK y u - psK y (-u)) * ((Wgam 1 u : ℝ) : ℂ)‖ ≤ 3 := by
    calc ‖∫ u in Set.Ioi (0 : ℝ), (2 * psK y 0 - psK y u - psK y (-u)) * ((Wgam 1 u : ℝ) : ℂ)‖
        ≤ ∫ u in Set.Ioi (0 : ℝ), 3 * Real.exp (-u) :=
          norm_integral_le_of_norm_le (Integrable.const_mul (integrableOn_exp_neg_Ioi 0) 3)
            ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => wgam_term_le hy hu)
      _ = 3 := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have e1 : ∀ X : ℂ, ‖psK y 0 * X‖ = 0 := fun X => by
    rw [psK_zero (by norm_num : (0 : ℝ) ≤ 1 / 4), zero_mul, norm_zero]
  rw [show ChebyshevBias.gammaTerm 1 4 (psK y) = _ from key]
  refine (norm_add_le _ _).trans ?_
  rw [e1, zero_add]
  exact hI

/-! ## 7. The prime side -/

theorem prime_term (y : ℝ) (n : ℕ) :
    ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (coeff chi4 n * psK y (Real.log n) + (starRingEnd ℂ) (coeff chi4 n) * psK y (-Real.log n))
    = ((ArithmeticFunction.vonMangoldt n * chiR n * Real.exp (-(n : ℝ) / y) : ℝ) : ℂ) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h0 : ArithmeticFunction.vonMangoldt n = 0 := by
      interval_cases n
      · simp
      · exact ArithmeticFunction.vonMangoldt_apply_one
    rw [h0]; simp
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hlog : 1 / 2 ≤ Real.log n := by
      have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      linarith [Real.log_two_gt_d9]
    have hs : Real.exp (Real.log n / 2) = Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0]; congr 1; ring
    have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
    have hk1 : psK y (Real.log n) = ((Real.sqrt n * Real.exp (-(n : ℝ) / y) : ℝ) : ℂ) := by
      show ((cutLow (Real.log n) * Real.exp (Real.log n / 2 - Real.exp (Real.log n) / y) : ℝ) : ℂ) = _
      rw [cutLow_of_ge hlog, Real.exp_log hn0, one_mul, sub_eq_add_neg, Real.exp_add, hs, neg_div]
    have hk2 : psK y (-Real.log n) = 0 := psK_zero (by linarith)
    have hsqC : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq
    rw [hk1, hk2, mul_zero, add_zero, coeff_chi4]
    unfold chiR
    push_cast
    first
    | (field_simp; done)
    | (field_simp; ring)

theorem prime_sum (y : ℝ) :
    ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (coeff chi4 n * psK y (Real.log n) + (starRingEnd ℂ) (coeff chi4 n) * psK y (-Real.log n))
    = ((psiExp y : ℝ) : ℂ) := by
  unfold psiExp
  rw [Complex.ofReal_tsum]
  exact tsum_congr (prime_term y)

theorem lit_eq (y : ℝ) : literatureRHSchi 1 4 (coeff chi4) (psK y)
    = -((psiExp y : ℝ) : ℂ) + ChebyshevBias.gammaTerm 1 4 (psK y) := by
  unfold literatureRHSchi
  rw [prime_sum]
  rfl

/-! ## 8. Fourier transforms -/

theorem norm_cexp_real (γ u : ℝ) : ‖Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))‖ = 1 := by
  rw [show Complex.I * (γ : ℂ) * (u : ℂ) = ((γ * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem integrable_mul_cexp {F : ℝ → ℂ} (hF : Integrable F) (γ : ℝ) (c : ℂ) :
    Integrable (fun u : ℝ => F u * (c * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)))) := by
  have hc : Continuous (fun u : ℝ => c * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))) := by
    fun_prop
  refine (hF.norm.const_mul ‖c‖).mono' (hF.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (Eventually.of_forall fun u => ?_)
  show ‖F u * (c * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)))‖ ≤ ‖c‖ * ‖F u‖
  rw [norm_mul, norm_mul, norm_cexp_real, mul_one]
  exact (mul_comm _ _).le

theorem integrable_mul_cexp' {F : ℝ → ℂ} (hF : Integrable F) (γ : ℝ) :
    Integrable (fun u : ℝ => F u * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))) := by
  have := integrable_mul_cexp hF γ 1
  simpa only [one_mul] using this

/-- one integration by parts on ℝ (no compact support needed, only integrability). -/
theorem ft_ibp {h h1 : ℝ → ℂ} (hd : ∀ u, HasDerivAt h (h1 u) u) (hi : Integrable h)
    (hi1 : Integrable h1) (γ : ℝ) :
    paperFT h1 γ = -(Complex.I * γ) * paperFT h γ := by
  have hv : ∀ x : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)))
      (Complex.I * γ * Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ))) x := by
    intro x
    have hlin : HasDerivAt (fun u : ℝ => Complex.I * (γ : ℂ) * (u : ℂ)) (Complex.I * γ * 1) x :=
      ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * γ)
    simpa [mul_comm] using hlin.cexp
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := h)
    (v := fun u : ℝ => Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))) (u' := h1)
    (v' := fun x : ℝ => Complex.I * γ * Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)))
    (fun x _ => hd x) (fun x _ => hv x)
    (integrable_mul_cexp hi γ (Complex.I * γ)) (integrable_mul_cexp' hi1 γ)
    (integrable_mul_cexp' hi γ)
  have e : (fun u : ℝ => h u * (Complex.I * γ * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))))
      = fun u : ℝ => (Complex.I * γ) * (h u * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))) := by
    funext u; ring
  rw [e, integral_const_mul] at key
  have key' : Complex.I * γ * paperFT h γ = -paperFT h1 γ := key
  linear_combination key'

/-- two integrations by parts: γ²·|ĥ(γ)| ≤ ‖h''‖₁. -/
theorem norm_paperFT_le_integral {h h1 h2 : ℝ → ℂ} (hd : ∀ u, HasDerivAt h (h1 u) u)
    (hd1 : ∀ u, HasDerivAt h1 (h2 u) u) (hi : Integrable h) (hi1 : Integrable h1)
    (hi2 : Integrable h2) (γ : ℝ) :
    ‖paperFT h γ‖ * γ ^ 2 ≤ ∫ u, ‖h2 u‖ := by
  have e2 : paperFT h2 γ = -(γ : ℂ) ^ 2 * paperFT h γ := by
    rw [ft_ibp hd1 hi1 hi2, ft_ibp hd hi hi1]
    linear_combination ((γ : ℂ) ^ 2 * paperFT h γ) * Complex.I_sq
  calc ‖paperFT h γ‖ * γ ^ 2 = ‖paperFT h2 γ‖ := by
        rw [e2, norm_mul, norm_neg, norm_pow, norm_ofReal', sq_abs, mul_comm]
    _ ≤ ∫ u, ‖h2 u * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ u, ‖h2 u‖ := by
        congr 1; funext u; rw [norm_mul, norm_cexp_real, mul_one]

/-- majorant of the complementary piece and its two derivatives (uniform in y). -/
def Gmaj (M : ℝ) (u : ℝ) : ℝ :=
  Set.indicator (Set.Iic (1 / 2 : ℝ)) (fun u : ℝ => 8 * M * Real.exp (1 / 2 * u)) u

theorem psG_pt {y M : ℝ} (hy : 0 < y)
    (hM : ∀ u : ℝ, |cutLow u| ≤ M ∧ |deriv cutLow u| ≤ M ∧ |deriv (deriv cutLow) u| ≤ M)
    (u : ℝ) :
    |psH phiG y u| ≤ Gmaj M u ∧ |psH1 phiG phiG1 y u| ≤ Gmaj M u ∧
      |psH2 phiG phiG1 phiG2 y u| ≤ Gmaj M u := by
  have hM1 : 1 ≤ M := by
    have := (hM 1).1
    rwa [cutLow_of_ge (by norm_num : (1 / 2 : ℝ) ≤ 1), abs_one] at this
  unfold Gmaj
  by_cases hu : u ∈ Set.Iic (1 / 2 : ℝ)
  · rw [Set.indicator_of_mem hu]
    have h0 : |phiG u| ≤ M := by
      unfold phiG
      rw [abs_of_nonneg (by linarith [cutLow_le_one u])]
      linarith [cutLow_nonneg u]
    have h1 : |phiG1 u| ≤ M := by unfold phiG1; rw [abs_neg]; exact (hM u).2.1
    have h2 : |phiG2 u| ≤ M := by unfold phiG2; rw [abs_neg]; exact (hM u).2.2
    obtain ⟨b0, b1, b2⟩ := h_bounds hy h0 h1 h2
    have hBz : 4 * M * psBz y u ≤ 8 * M * Real.exp (1 / 2 * u) := by
      calc 4 * M * psBz y u ≤ 4 * M * (2 * Real.exp (u / 2)) :=
            mul_le_mul_of_nonneg_left (psBz_le hy u) (by linarith)
        _ = 8 * M * Real.exp (1 / 2 * u) := by
            rw [show (1 : ℝ) / 2 * u = u / 2 by ring]; ring
    exact ⟨b0.trans hBz, b1.trans hBz, b2.trans hBz⟩
  · rw [Set.indicator_of_notMem hu]
    have h : 1 / 2 ≤ u := by
      rw [Set.mem_Iic, not_le] at hu; exact hu.le
    simp [psH, psH1, psH2, phiG, phiG1, phiG2, cutLow_of_ge h, deriv_cutLow_of_ge h,
      deriv2_cutLow_of_ge h]

/-- the complementary piece: integrable, and its transform is ≤ Cg/γ², uniformly in y > 0. -/
theorem exists_psG_bound : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ y : ℝ, 0 < y → Integrable (psG y) ∧
    ∀ γ : ℝ, γ ≠ 0 → ‖paperFT (psG y) γ‖ ≤ Cg / γ ^ 2 := by
  obtain ⟨M, hM⟩ := exists_cut_bound
  have hGi : Integrable (Gmaj M) :=
    IntegrableOn.integrable_indicator
      (Integrable.const_mul (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2))
        (8 * M)) measurableSet_Iic
  have hG0 : ∀ u, 0 ≤ Gmaj M u := fun u => (abs_nonneg _).trans (psG_pt one_pos hM u).1
  refine ⟨∫ u, Gmaj M u, integral_nonneg hG0, fun y hy => ?_⟩
  have hd := hasDerivAt_psC hd_phiG y
  have hd1 := hasDerivAt_psC1 hd_phiG hd_phiG1 y
  have cphi : Continuous phiG := continuous_iff_continuousAt.2 fun u => (hd_phiG u).continuousAt
  have cphi1 : Continuous phiG1 :=
    continuous_iff_continuousAt.2 fun u => (hd_phiG1 u).continuousAt
  have cphi2 : Continuous phiG2 := deriv2_cutLow_smooth.continuous.neg
  have c0 : Continuous (psC phiG y) := continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  have c1 : Continuous (fun u : ℝ => ((psH1 phiG phiG1 y u : ℝ) : ℂ)) :=
    continuous_iff_continuousAt.2 fun u => (hd1 u).continuousAt
  have c2 : Continuous (fun u : ℝ => ((psH2 phiG phiG1 phiG2 y u : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_psH2 cphi cphi1 cphi2 y)
  have pt := psG_pt hy hM
  have i0 : Integrable (psC phiG y) :=
    hGi.mono' c0.aestronglyMeasurable (Eventually.of_forall fun u => by
      show ‖((psH phiG y u : ℝ) : ℂ)‖ ≤ Gmaj M u
      rw [norm_ofReal']; exact (pt u).1)
  have i1 : Integrable (fun u : ℝ => ((psH1 phiG phiG1 y u : ℝ) : ℂ)) :=
    hGi.mono' c1.aestronglyMeasurable (Eventually.of_forall fun u => by
      show ‖((psH1 phiG phiG1 y u : ℝ) : ℂ)‖ ≤ Gmaj M u
      rw [norm_ofReal']; exact (pt u).2.1)
  have i2 : Integrable (fun u : ℝ => ((psH2 phiG phiG1 phiG2 y u : ℝ) : ℂ)) :=
    hGi.mono' c2.aestronglyMeasurable (Eventually.of_forall fun u => by
      show ‖((psH2 phiG phiG1 phiG2 y u : ℝ) : ℂ)‖ ≤ Gmaj M u
      rw [norm_ofReal']; exact (pt u).2.2)
  refine ⟨i0, fun γ hγ => ?_⟩
  have hb : ‖paperFT (psC phiG y) γ‖ * γ ^ 2
      ≤ ∫ u, ‖((psH2 phiG phiG1 phiG2 y u : ℝ) : ℂ)‖ :=
    norm_paperFT_le_integral hd hd1 i0 i1 i2 γ
  have hle : ∫ u, ‖((psH2 phiG phiG1 phiG2 y u : ℝ) : ℂ)‖ ≤ ∫ u, Gmaj M u :=
    integral_mono i2.norm hGi (fun u => by
      show ‖((psH2 phiG phiG1 phiG2 y u : ℝ) : ℂ)‖ ≤ Gmaj M u
      rw [norm_ofReal']; exact (pt u).2.2)
  have hγ2 : 0 < γ ^ 2 := by positivity
  rw [le_div_iff₀ hγ2]
  exact hb.trans hle

/-- ∫ exp(u/2 − e^u/y) e^{iγu} du = y^{1/2+iγ} Γ(1/2+iγ). -/
theorem paperFT_psFC {y : ℝ} (hy : 0 < y) (γ : ℝ) :
    paperFT (psFC y) γ
      = (y : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * γ) * Complex.Gamma (1 / 2 + Complex.I * γ) := by
  have hs : 0 < ((1 / 2 : ℂ) + Complex.I * γ).re := by simp
  have h1 := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs (one_div_pos.2 hy)
  have hpt : ∀ x : ℝ, psFC y x * Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ))
      = Real.exp x • (((Real.exp x : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * γ - 1)
          * Complex.exp (-(((1 / y : ℝ) : ℂ) * ((Real.exp x : ℝ) : ℂ)))) := by
    intro x
    have hx : ((Real.exp x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'
    rw [Complex.real_smul, Complex.cpow_def_of_ne_zero hx,
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
    unfold psFC psF
    push_cast
    simp only [← Complex.exp_add]
    congr 1
    ring
  have h3 : paperFT (psFC y) γ = ∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * γ - 1) * Complex.exp (-(((1 / y : ℝ) : ℂ) * (t : ℂ))) := by
    rw [← integral_comp_exp]
    exact integral_congr_ae (Eventually.of_forall hpt)
  have e : (1 / (((1 / y : ℝ)) : ℂ)) = (y : ℂ) := by
    push_cast; exact one_div_one_div _
  rw [h3]
  exact h1.trans (by rw [e])

theorem norm_paperFT_psFC {y : ℝ} (hy : 0 < y) (γ : ℝ) :
    ‖paperFT (psFC y) γ‖ = Real.sqrt y * ‖Complex.Gamma (1 / 2 + Complex.I * γ)‖ := by
  have hre : ((1 / 2 : ℂ) + Complex.I * γ).re = 1 / 2 := by simp
  rw [paperFT_psFC hy, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, hre, Real.sqrt_eq_rpow]

theorem paperFT_psK {y : ℝ} (hy : 0 < y) (hg : Integrable (psG y)) (γ : ℝ) :
    paperFT (psK y) γ = paperFT (psFC y) γ - paperFT (psG y) γ := by
  have hk := integrable_mul_cexp' (integrable_psK hy) γ
  have hgi := integrable_mul_cexp' hg γ
  have : paperFT (psFC y) γ = paperFT (psK y) γ + paperFT (psG y) γ := by
    unfold paperFT
    rw [← integral_add hk hgi]
    congr 1; funext u
    show psFC y u * _ = psK y u * _ + psG y u * _
    rw [← psK_add_psG]; ring
  rw [this]; ring

theorem abs_le_of_eq {ψ : ℝ} {S L : ℂ} {a b : ℝ} (h : S = -(ψ : ℂ) + L) (hS : ‖S‖ ≤ a)
    (hL : ‖L‖ ≤ b) : |ψ| ≤ a + b := by
  have e : (ψ : ℂ) = L - S := by rw [h]; ring
  rw [← norm_ofReal', e]
  exact (norm_sub_le _ _).trans (by linarith)

end PsiExp

open PsiExp in
/-- **(F1)** under GRH(χ₄): |ψ_e(y)| ≤ θ√y + C for all y > 0, θ any bound for Σ_ρ m_ρ|Γ(ρ)|. -/
theorem stmtPsiExp (hprim : chi4.IsPrimitive) (hEF : StmtEFDecay hprim) (hΓ : StmtGammaGen) :
    StmtPsiExp hprim := by
  intro hGRH θ hθ
  obtain ⟨Cg, hCg0, hg⟩ := exists_psG_bound
  obtain ⟨A₀, hA₀, hloc⟩ := stmtLocal hprim
  have hs2 : Summable (fun ρ : (Z4 hprim).carrier =>
      ((Z4 hprim).mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) :=
    ZeroSums.summable_mult_div_sq (Z4 hprim) hA₀ hloc
  have hnn : (0 : (Z4 hprim).carrier → ℝ) ≤ fun ρ : (Z4 hprim).carrier =>
      ((Z4 hprim).mult ρ : ℝ) * ‖Complex.Gamma (ρ : ℂ)‖ :=
    fun ρ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hs1 : Summable (fun ρ : (Z4 hprim).carrier =>
      ((Z4 hprim).mult ρ : ℝ) * ‖Complex.Gamma (ρ : ℂ)‖) := summable_of_sum_le hnn hθ
  have hT1 : ∑' ρ : (Z4 hprim).carrier, ((Z4 hprim).mult ρ : ℝ) * ‖Complex.Gamma (ρ : ℂ)‖ ≤ θ :=
    hs1.tsum_le_of_sum_le hθ
  refine ⟨Cg * (∑' ρ : (Z4 hprim).carrier, ((Z4 hprim).mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) + 3,
    fun y hy => ?_⟩
  obtain ⟨hgi, hgb⟩ := hg y hy
  obtain ⟨_, heq⟩ := hEF (psK y) (contDiff_psK y) (psK_decay' hy)
  rw [lit_eq] at heq
  have hS : ‖∑' ρ : (Z4 hprim).carrier, ((Z4 hprim).mult ρ : ℂ) * paperFT (psK y) (gammaOf ρ)‖
      ≤ Real.sqrt y * (∑' ρ : (Z4 hprim).carrier,
            ((Z4 hprim).mult ρ : ℝ) * ‖Complex.Gamma (ρ : ℂ)‖)
        + Cg * (∑' ρ : (Z4 hprim).carrier, ((Z4 hprim).mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) := by
    refine tsum_of_norm_bounded
      ((hs1.hasSum.mul_left (Real.sqrt y)).add (hs2.hasSum.mul_left Cg)) fun ρ => ?_
    have hρ : (ρ : ℂ) ∈ (Z4 hprim).carrier := ρ.2
    have hγ : (ρ : ℂ).im ≠ 0 := im_ne_zero_of_mem hprim hρ
    have h1 : ‖paperFT (psFC y) ((ρ : ℂ).im)‖ = Real.sqrt y * ‖Complex.Gamma (ρ : ℂ)‖ := by
      rw [norm_paperFT_psFC hy, ← eq_half_add_im hprim hGRH hρ]
    have h2 := hgb _ hγ
    have h3 : ‖paperFT (psFC y) ((ρ : ℂ).im) - paperFT (psG y) ((ρ : ℂ).im)‖
        ≤ Real.sqrt y * ‖Complex.Gamma (ρ : ℂ)‖ + Cg / ((ρ : ℂ).im) ^ 2 := by
      calc ‖paperFT (psFC y) ((ρ : ℂ).im) - paperFT (psG y) ((ρ : ℂ).im)‖
          ≤ ‖paperFT (psFC y) ((ρ : ℂ).im)‖ + ‖paperFT (psG y) ((ρ : ℂ).im)‖ := norm_sub_le _ _
        _ ≤ Real.sqrt y * ‖Complex.Gamma (ρ : ℂ)‖ + Cg / ((ρ : ℂ).im) ^ 2 := by
            rw [h1]; linarith
    show ‖((Z4 hprim).mult ρ : ℂ) * paperFT (psK y) (gammaOf ρ)‖
      ≤ Real.sqrt y * (((Z4 hprim).mult ρ : ℝ) * ‖Complex.Gamma (ρ : ℂ)‖)
        + Cg * (((Z4 hprim).mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2)
    rw [gammaOf_eq_im hprim hGRH hρ, paperFT_psK hy hgi, norm_mul, Complex.norm_natCast]
    calc ((Z4 hprim).mult ρ : ℝ) * ‖paperFT (psFC y) ((ρ : ℂ).im) - paperFT (psG y) ((ρ : ℂ).im)‖
        ≤ ((Z4 hprim).mult ρ : ℝ)
            * (Real.sqrt y * ‖Complex.Gamma (ρ : ℂ)‖ + Cg / ((ρ : ℂ).im) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = Real.sqrt y * (((Z4 hprim).mult ρ : ℝ) * ‖Complex.Gamma (ρ : ℂ)‖)
            + Cg * (((Z4 hprim).mult ρ : ℝ) / ((ρ : ℂ).im) ^ 2) := by ring
  have hfin := abs_le_of_eq heq hS (gammaTerm_bound hΓ hy)
  have hsq : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hmul := mul_le_mul_of_nonneg_left hT1 hsq
  linarith

end ChebyshevBias.Cheb4

#print axioms ChebyshevBias.Cheb4.stmtPsiExp
