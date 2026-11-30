/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Cheb4/LorentzSum.lean — the numeric input of the forward direction (outline §5 (N), (N4)).

Main results (namespace ChebyshevBias.Cheb4):
  stmtLorentzSum : StmtEFDecay hprim → StmtGammaGen → StmtLorFT → (C² and decay of lorK) → StmtLorentzSum hprim
  stmtGammaZeroBound : StmtLorentzSum hprim → StmtGammaNorm → StmtMajorant → StmtGammaZeroBound hprim
Method: Weil explicit formula for k_b(u) = (1 + b|u|) e^{-b|u|} at b = 5/2:
  Σ_ρ m_ρ 4b³/(b²+γ²)² = −(prime side) + ψ(3/4) + log(4/π) + ∫₀^∞ (2 − 2k_b(u)) W₁(u) du,
  ψ(3/4) + ∫ = 1 − γ_E − (5/4)(π²/6 − 1) (digamma series + termwise integration, telescoping),
  |prime side| ≤ 173/450 + 173/400 (Λ(n) ≤ log n, log x ≤ x/e, odd n only, telescoping);
  total ≤ 19/25 < 4/5 = 2/b, so Σ_ρ m_ρ (b²/(b²+γ²))² ≤ (19/20)/2.
Helpers (namespace ChebyshevBias.Cheb4.LorentzSum): hasSum_tele, hasSum_digamma_three_quarters,
  hasSum_inv_sq_shift, tj, hasSum_tj, integral_exp_neg, integral_mul_exp_neg, Fj, integral_Fj,
  hasSum_integral_Fj, core_bound, prime_side_bound, rhs_re_le.
Unconditional: no axiom is used.
-/
import ChebyshevBias.Cheb4.Defs
import ChebyshevBias.Cheb4.Basic
import ChebyshevBias.Race4.Chi4
import Zeta23.GammaFacts.Series

set_option linter.all false

open MeasureTheory Filter Topology

noncomputable section
namespace ChebyshevBias.Cheb4

open ChebyshevBias.Race4 Zeta23 Zeta23.ThmE

namespace LorentzSum

/-! ## series -/

/-- telescoping: Σ_n (1/(n+c) − 1/(n+c+1)) = 1/c. -/
theorem hasSum_tele (c : ℝ) (hc : 0 < c) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + c) - 1 / ((n : ℝ) + c + 1)) (1 / c) := by
  have hnn : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + c) - 1 / ((n : ℝ) + c + 1) := by
    intro n
    have h1 : 0 < (n : ℝ) + c := by positivity
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le h1 (by linarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + c) - 1 / ((i : ℝ) + c + 1))
      = 1 / c - 1 / ((N : ℝ) + c) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  simp_rw [hpart]
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) + c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + c)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
  have h3 := (tendsto_const_nhds (x := 1 / c)).sub h2
  simpa using h3

/-- the digamma series at 3/4 (real form). -/
theorem hasSum_digamma_three_quarters :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 3 / 4 + 1))
      ((Complex.digamma (1 / 4 + ((1 : ℕ) : ℂ) / 2)).re + Real.eulerMascheroniConstant + 4 / 3) := by
  have hz' : (1 / 4 + ((1 : ℕ) : ℂ) / 2) = ((3 / 4 : ℝ) : ℂ) := by push_cast; norm_num
  have hz : (1 / 4 + ((1 : ℕ) : ℂ) / 2) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have h := congrArg Complex.re hn
    rw [hz', Complex.intCast_re, Complex.ofReal_re] at h
    have h3 : (4 : ℝ) * n = 3 := by linarith
    have h4 : (4 : ℤ) * n = 3 := by exact_mod_cast h3
    omega
  have h := Complex.hasSum_re (Zeta23.DigammaSeries.hasSum_digamma_series hz)
  convert h using 1
  · funext n
    have : (1 / ((n : ℂ) + 1) - 1 / ((1 / 4 + ((1 : ℕ) : ℂ) / 2) + n + 1))
        = ((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 3 / 4 + 1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  · have : (1 : ℂ) / (1 / 4 + ((1 : ℕ) : ℂ) / 2) = ((4 / 3 : ℝ) : ℂ) := by push_cast; norm_num
    rw [Complex.add_re, Complex.add_re, this, Complex.ofReal_re, Complex.ofReal_re]

/-- Σ_{n ≥ 0} 1/(n+2)² = π²/6 − 1. -/
theorem hasSum_inv_sq_shift :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
  have h : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
      ((Real.pi ^ 2 / 6 - 1) + ∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2) := by
    convert hasSum_zeta_two using 1
    norm_num [Finset.sum_range_succ]
  have h2 := (hasSum_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 2).2 h
  convert h2 using 1
  funext n
  push_cast
  ring

/-- the termwise integrals of the Γ-side for b = 5/2. -/
def tj (j : ℕ) : ℝ :=
  2 / (2 * (j : ℝ) + 3 / 2) - 2 / (2 * (j : ℝ) + 4) - 5 / (2 * (j : ℝ) + 4) ^ 2

theorem tj_eq (j : ℕ) : tj j =
    (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 1 + 1)) + (1 / ((j : ℝ) + 3 / 4) - 1 / ((j : ℝ) + 3 / 4 + 1))
      - (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 3 / 4 + 1)) - 5 / 4 * (1 / ((j : ℝ) + 2) ^ 2) := by
  unfold tj
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e1 : 2 / (2 * (j : ℝ) + 3 / 2) = 1 / ((j : ℝ) + 3 / 4) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  have e2 : 2 / (2 * (j : ℝ) + 4) = 1 / ((j : ℝ) + 1 + 1) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  have e3 : 5 / (2 * (j : ℝ) + 4) ^ 2 = 5 / 4 * (1 / ((j : ℝ) + 2) ^ 2) := by
    rw [show (2 * (j : ℝ) + 4) ^ 2 = 4 * ((j : ℝ) + 2) ^ 2 by ring]
    rw [mul_one_div, div_div]
  rw [e1, e2, e3]; ring

theorem hasSum_tj : HasSum tj
    (1 - (Complex.digamma (1 / 4 + ((1 : ℕ) : ℂ) / 2)).re - Real.eulerMascheroniConstant
      - 5 / 4 * (Real.pi ^ 2 / 6 - 1)) := by
  have h1 := hasSum_tele 1 one_pos
  have h2 := hasSum_tele (3 / 4) (by norm_num)
  have h := ((h1.add h2).sub hasSum_digamma_three_quarters).sub
    (hasSum_inv_sq_shift.mul_left (5 / 4))
  convert h using 1
  · funext j
    exact tj_eq j
  · ring

/-! ## integrals -/

theorem integral_exp_neg (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => Real.exp (-(c * u))) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(c * u)) = 1 / c := by
  have h1 := integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0
  have h2 := integral_exp_mul_Ioi (a := -c) (by linarith) 0
  simp only [neg_mul] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2]
  simp

theorem integral_mul_exp_neg (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-(c * u))) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(c * u)) = 1 / c ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := c) (by norm_num) hc
  rw [Real.Gamma_two, mul_one, Real.rpow_two, show ((2 : ℝ) - 1) = 1 by norm_num] at h
  simp only [Real.rpow_one] at h
  have he : ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(c * u)) = 1 / c ^ 2 := by
    rw [h]; ring
  refine ⟨?_, he⟩
  have hne : ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(c * u)) ≠ 0 := by
    rw [he]; positivity
  exact Integrable.of_integral_ne_zero hne

/-- F_j(u) = (2 − 2 k_b(u)) e^{−(2j+3/2)u}, b = 5/2. -/
def Fj (j : ℕ) (u : ℝ) : ℝ :=
  (2 - 2 * lorK (5 / 2) u) * Real.exp (-((2 * (j : ℝ) + 3 / 2) * u))

theorem Fj_eq (j : ℕ) {u : ℝ} (hu : 0 < u) :
    Fj j u = 2 * Real.exp (-((2 * (j : ℝ) + 3 / 2) * u)) - 2 * Real.exp (-((2 * (j : ℝ) + 4) * u))
      - 5 * (u * Real.exp (-((2 * (j : ℝ) + 4) * u))) := by
  unfold Fj lorK
  rw [abs_of_pos hu]
  have : Real.exp (-((2 * (j : ℝ) + 4) * u))
      = Real.exp (-(5 / 2) * u) * Real.exp (-((2 * (j : ℝ) + 3 / 2) * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

theorem Fj_nonneg (j : ℕ) {u : ℝ} (hu : 0 < u) : 0 ≤ Fj j u := by
  unfold Fj lorK
  rw [abs_of_pos hu]
  have h1 : 1 + 5 / 2 * u ≤ Real.exp (5 / 2 * u) := by linarith [Real.add_one_le_exp (5 / 2 * u)]
  have h0 : 0 ≤ Real.exp (-(5 / 2) * u) := Real.exp_nonneg _
  have h2 : (1 + 5 / 2 * u) * Real.exp (-(5 / 2) * u) ≤ 1 := by
    have h3 : Real.exp (5 / 2 * u) * Real.exp (-(5 / 2) * u) = 1 := by
      rw [← Real.exp_add, show 5 / 2 * u + -(5 / 2) * u = 0 by ring, Real.exp_zero]
    calc (1 + 5 / 2 * u) * Real.exp (-(5 / 2) * u)
        ≤ Real.exp (5 / 2 * u) * Real.exp (-(5 / 2) * u) := mul_le_mul_of_nonneg_right h1 h0
      _ = 1 := h3
  exact mul_nonneg (by linarith) (Real.exp_nonneg _)

theorem integral_Fj (j : ℕ) :
    IntegrableOn (Fj j) (Set.Ioi 0) ∧ ∫ u in Set.Ioi (0 : ℝ), Fj j u = tj j := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  obtain ⟨i1, e1⟩ := integral_exp_neg (2 * (j : ℝ) + 3 / 2) (by positivity)
  obtain ⟨i2, e2⟩ := integral_exp_neg (2 * (j : ℝ) + 4) (by positivity)
  obtain ⟨i3, e3⟩ := integral_mul_exp_neg (2 * (j : ℝ) + 4) (by positivity)
  have j1 := Integrable.const_mul i1 2
  have j2 := Integrable.const_mul i2 2
  have j3 := Integrable.const_mul i3 5
  have hEq : Set.EqOn (Fj j) (fun u : ℝ => 2 * Real.exp (-((2 * (j : ℝ) + 3 / 2) * u))
      - 2 * Real.exp (-((2 * (j : ℝ) + 4) * u))
      - 5 * (u * Real.exp (-((2 * (j : ℝ) + 4) * u)))) (Set.Ioi 0) := fun u hu => Fj_eq j hu
  have hint : IntegrableOn (fun u : ℝ => 2 * Real.exp (-((2 * (j : ℝ) + 3 / 2) * u))
      - 2 * Real.exp (-((2 * (j : ℝ) + 4) * u))
      - 5 * (u * Real.exp (-((2 * (j : ℝ) + 4) * u)))) (Set.Ioi 0) := (j1.sub j2).sub j3
  have j12 : Integrable (fun u : ℝ => 2 * Real.exp (-((2 * (j : ℝ) + 3 / 2) * u))
      - 2 * Real.exp (-((2 * (j : ℝ) + 4) * u))) (volume.restrict (Set.Ioi 0)) := j1.sub j2
  refine ⟨hint.congr_fun hEq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_sub j12 j3,
    integral_sub j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, e1, e2, e3]
  unfold tj
  ring

/-- termwise integration of W₁(u) = Σ_j e^{−(2j+3/2)u} against 2 − 2k_b ≥ 0. -/
theorem hasSum_integral_Fj :
    HasSum tj (∫ u in Set.Ioi (0 : ℝ), (2 - 2 * lorK (5 / 2) u) * Wgam 1 u) := by
  have hFint : ∀ j, Integrable (Fj j) (volume.restrict (Set.Ioi 0)) := fun j => (integral_Fj j).1
  have hnorm : ∀ j, ∫ u in Set.Ioi (0 : ℝ), ‖Fj j u‖ = tj j := by
    intro j
    rw [← (integral_Fj j).2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    exact Real.norm_of_nonneg (Fj_nonneg j hu)
  have hsum : Summable (fun j => ∫ u in Set.Ioi (0 : ℝ), ‖Fj j u‖) := by
    simp_rw [hnorm]; exact hasSum_tj.summable
  have h := hasSum_integral_of_summable_integral_norm hFint hsum
  have h1 : (fun j => ∫ u in Set.Ioi (0 : ℝ), Fj j u) = tj := funext fun j => (integral_Fj j).2
  rw [h1] at h
  convert h using 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  show (2 - 2 * lorK (5 / 2) u) * Wgam 1 u = ∑' j, Fj j u
  have hu' : 0 < u := hu
  have hr : Real.exp (-2 * u) < 1 := by
    have := Real.exp_lt_exp.2 (show -2 * u < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hg := (hasSum_geometric_of_lt_one (Real.exp_nonneg (-2 * u)) hr).mul_left
    ((2 - 2 * lorK (5 / 2) u) * Real.exp (-((1 / 2 + ((1 : ℕ) : ℝ)) * u)))
  have hF : (fun j : ℕ => Fj j u) = fun j : ℕ => (2 - 2 * lorK (5 / 2) u)
      * Real.exp (-((1 / 2 + ((1 : ℕ) : ℝ)) * u)) * Real.exp (-2 * u) ^ j := by
    funext j
    unfold Fj
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    refine congrArg₂ _ rfl (congrArg Real.exp ?_)
    push_cast; ring
  rw [hF, hg.tsum_eq]
  unfold Wgam
  rw [div_eq_mul_inv]; ring

/-! ## prime side -/

/-- the test function k_b, b = 5/2. -/
def kB : ℝ → ℂ := fun u => ((lorK (5 / 2) u : ℝ) : ℂ)

theorem lorK_zero (b : ℝ) : lorK b 0 = 1 := by simp [lorK]
theorem lorK_neg (b u : ℝ) : lorK b (-u) = lorK b u := by unfold lorK; rw [abs_neg]

theorem log_le_mul_exp_neg_one {y : ℝ} (hy : 0 < y) : Real.log y ≤ y * Real.exp (-1) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < y * Real.exp (-1) by positivity)
  rw [Real.log_mul hy.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  linarith

theorem exp_neg_one_lt : Real.exp (-1) < 0.3679 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  exact lt_trans (by norm_num) Real.exp_one_gt_d9

theorem core_bound {x : ℝ} (hx : 1 ≤ x) :
    Real.log x / Real.sqrt x * (2 * lorK (5 / 2) (Real.log x)) ≤ 173 / 50 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt x := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log x := ⟨_, rfl⟩
  rw [← hs, ← hL]
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 hx0
  have hss : s ^ 2 = x := by rw [hs]; exact Real.sq_sqrt hx0.le
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg hx
  have hLs : L = 2 * Real.log s := by
    rw [hL, ← hss, Real.log_pow]; norm_num
  have hd := exp_neg_one_lt
  have hd0 : 0 < Real.exp (-1) := Real.exp_pos _
  have h1 : L ≤ x * Real.exp (-1) := by rw [hL]; exact log_le_mul_exp_neg_one hx0
  have h2 : L ≤ 2 * (s * Real.exp (-1)) := by
    rw [hLs]; linarith [log_le_mul_exp_neg_one hs0]
  have hexp : Real.exp (-(5 / 2) * L) = (s ^ 5)⁻¹ := by
    rw [hLs, show -(5 / 2 : ℝ) * (2 * Real.log s) = -(((5 : ℕ) : ℝ) * Real.log s) by push_cast; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log hs0]
  have hlor : lorK (5 / 2) L = (1 + 5 / 2 * L) * (s ^ 5)⁻¹ := by
    unfold lorK; rw [abs_of_nonneg hL0, hexp]
  rw [hlor]
  have hkey : 2 * L + 5 * L ^ 2 ≤ 173 / 50 * x := by
    have hL2 : L ^ 2 ≤ (2 * (s * Real.exp (-1))) ^ 2 := pow_le_pow_left₀ hL0 h2 2
    have e2 : (2 * (s * Real.exp (-1))) ^ 2 = 4 * (x * Real.exp (-1) ^ 2) := by rw [← hss]; ring
    rw [e2] at hL2
    have hd2 : Real.exp (-1) ^ 2 ≤ 0.3679 ^ 2 := pow_le_pow_left₀ hd0.le hd.le 2
    have a1 : x * Real.exp (-1) ≤ x * 0.3679 := mul_le_mul_of_nonneg_left hd.le hx0.le
    have a2 : x * Real.exp (-1) ^ 2 ≤ x * 0.3679 ^ 2 := mul_le_mul_of_nonneg_left hd2 hx0.le
    norm_num at a1 a2
    linarith
  have e : L / s * (2 * ((1 + 5 / 2 * L) * (s ^ 5)⁻¹)) = (2 * L + 5 * L ^ 2) / x ^ 3 := by
    rw [← hss]; field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right hkey (sq_nonneg x)
  nlinarith

/-- the majorant sequence in the index k (n = 2k+1). -/
def Gk (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then 173 / 450 else 173 / 200 * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))

def gn (n : ℕ) : ℝ := if n % 2 = 1 then Gk (n / 2) else 0

theorem hasSum_Gk : HasSum Gk (173 / 450 + 173 / 400) := by
  have h : HasSum (fun k : ℕ => Gk (k + 2)) (173 / 400) := by
    have h0 := (hasSum_tele 2 two_pos).mul_left (173 / 200)
    convert h0 using 1
    · funext k
      have h1 : k + 2 ≠ 0 := by omega
      have h2 : k + 2 ≠ 1 := by omega
      unfold Gk
      rw [if_neg h1, if_neg h2]
      push_cast; ring
    · norm_num
  have h' := (hasSum_nat_add_iff 2).1 h
  convert h' using 1
  norm_num [Finset.sum_range_succ, Gk]

theorem hasSum_gn : HasSum gn (173 / 450 + 173 / 400) := by
  have he : HasSum (fun k => gn (2 * k)) 0 := by
    have : (fun k => gn (2 * k)) = fun _ => (0 : ℝ) := by
      funext k
      unfold gn
      rw [if_neg (by omega)]
    rw [this]; exact hasSum_zero
  have ho : HasSum (fun k => gn (2 * k + 1)) (173 / 450 + 173 / 400) := by
    have : (fun k => gn (2 * k + 1)) = Gk := by
      funext k
      unfold gn
      rw [if_pos (by omega), show (2 * k + 1) / 2 = k by omega]
    rw [this]; exact hasSum_Gk
  simpa using he.even_add_odd ho

theorem inv_sq_le_Gk (k : ℕ) (hk : 1 ≤ k) : 173 / 50 / (((2 * k + 1 : ℕ) : ℝ)) ^ 2 ≤ Gk k := by
  unfold Gk
  rw [if_neg (by omega)]
  by_cases h1 : k = 1
  · rw [if_pos h1]; subst h1; norm_num
  · rw [if_neg h1]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have e : 173 / 200 * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))
        = 173 / 50 / (4 * (k : ℝ) * ((k : ℝ) + 1)) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [e]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    push_cast
    nlinarith

theorem term_bound (n : ℕ) :
    ‖((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (coeff chi4 n * kB (Real.log n) + (starRingEnd ℂ) (coeff chi4 n) * kB (-Real.log n))‖
      ≤ gn n := by
  have hc : coeff chi4 n = ((chiR n : ℝ) : ℂ) := coeff_chi4 n
  have hT : ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (coeff chi4 n * kB (Real.log n) + (starRingEnd ℂ) (coeff chi4 n) * kB (-Real.log n))
      = ((ArithmeticFunction.vonMangoldt n / Real.sqrt n
          * (2 * chiR n * lorK (5 / 2) (Real.log n)) : ℝ) : ℂ) := by
    rw [coeff_chi4_conj, hc]
    unfold kB
    rw [lorK_neg]; push_cast; ring
  rw [hT, Complex.norm_real, Real.norm_eq_abs]
  have hlor0 : 0 ≤ lorK (5 / 2) (Real.log n) := by unfold lorK; positivity
  have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt n :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hχ0 : chiR n = 0 := by rw [Basic.chiR_eq_if, if_pos h0]
    have hg : gn n = 0 := by unfold gn; rw [if_neg (by omega)]
    rw [hχ0, hg]; simp
  · have hg : gn n = Gk (n / 2) := by unfold gn; rw [if_pos h1]
    rw [hg]
    rcases Nat.eq_zero_or_pos (n / 2) with hk0 | hk
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [Gk, ArithmeticFunction.vonMangoldt_apply_one]
    · have hn : n = 2 * (n / 2) + 1 := by omega
      have hx : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hχ := abs_chiR_le_one n
      have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have hlog0 : 0 ≤ Real.log (n : ℝ) / Real.sqrt n :=
        div_nonneg (Real.log_nonneg hx) (Real.sqrt_nonneg _)
      rw [abs_mul, abs_of_nonneg hΛ0, abs_mul, abs_mul, abs_of_nonneg hlor0, abs_two]
      have hB : 2 * |chiR n| * lorK (5 / 2) (Real.log n) ≤ 2 * lorK (5 / 2) (Real.log n) := by
        nlinarith [mul_le_mul_of_nonneg_right hχ hlor0]
      have hB0 : 0 ≤ 2 * |chiR n| * lorK (5 / 2) (Real.log n) :=
        mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hlor0
      have hG := inv_sq_le_Gk (n / 2) hk
      rw [← hn] at hG
      calc ArithmeticFunction.vonMangoldt n / Real.sqrt n
            * (2 * |chiR n| * lorK (5 / 2) (Real.log n))
          ≤ Real.log (n : ℝ) / Real.sqrt n * (2 * lorK (5 / 2) (Real.log n)) :=
            mul_le_mul (div_le_div_of_nonneg_right hΛ (Real.sqrt_nonneg _)) hB hB0 hlog0
        _ ≤ 173 / 50 / ((n : ℝ)) ^ 2 := core_bound hx
        _ ≤ Gk (n / 2) := hG

theorem prime_side_bound :
    ‖∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (coeff chi4 n * kB (Real.log n) + (starRingEnd ℂ) (coeff chi4 n) * kB (-Real.log n))‖
      ≤ 173 / 450 + 173 / 400 :=
  tsum_of_norm_bounded hasSum_gn term_bound

/-! ## the right-hand side of the explicit formula -/

theorem log_four_div_pi_le : Real.log (((4 : ℕ) : ℝ) / Real.pi) ≤ 0.245 := by
  have hπ := Real.pi_gt_d4
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h1 : ((4 : ℕ) : ℝ) / Real.pi ≤ 1.274 := by
    rw [div_le_iff₀ Real.pi_pos]; push_cast; nlinarith
  have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.245 by norm_num)
  have h3 : (1.274 : ℝ) ≤ 1 + 0.245 + 0.245 ^ 2 / 2 := by norm_num
  linarith

theorem rhs_re_le (hΓ : StmtGammaGen) (hc2 : ContDiff ℝ 2 kB)
    (hdec : ∃ a C : ℝ, 1 / 2 < a ∧ ∀ u : ℝ, ‖kB u‖ ≤ C * Real.exp (-a * |u|) ∧
      ‖deriv kB u‖ ≤ C * Real.exp (-a * |u|) ∧ ‖deriv (deriv kB) u‖ ≤ C * Real.exp (-a * |u|)) :
    (literatureRHSchi 1 4 (coeff chi4) kB).re ≤ 19 / 25 := by
  have hΓ' := hΓ 1 4 (by norm_num) (by norm_num) kB hc2 hdec
  have hint : ∫ u in Set.Ioi (0 : ℝ), (2 * kB 0 - kB u - kB (-u)) * ((Wgam 1 u : ℝ) : ℂ)
      = ((∫ u in Set.Ioi (0 : ℝ), (2 - 2 * lorK (5 / 2) u) * Wgam 1 u : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show (2 * kB 0 - kB u - kB (-u)) * ((Wgam 1 u : ℝ) : ℂ)
      = (((2 - 2 * lorK (5 / 2) u) * Wgam 1 u : ℝ) : ℂ)
    unfold kB
    rw [lorK_neg, lorK_zero]; push_cast; ring
  have hk0 : kB 0 = 1 := by unfold kB; rw [lorK_zero]; simp
  rw [hint, hk0, one_mul] at hΓ'
  have h1 : ∀ z w : ℂ, ‖z‖ ≤ 173 / 450 + 173 / 400 → w.re ≤ 19 / 25 - (173 / 450 + 173 / 400) →
      (-z + w).re ≤ 19 / 25 := by
    intro z w hz hw
    rw [Complex.add_re]
    have hn : (-z).re ≤ ‖z‖ := by rw [← norm_neg z]; exact Complex.re_le_norm (-z)
    linarith
  unfold literatureRHSchi
  refine h1 _ _ prime_side_bound ?_
  rw [hΓ', Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  have hI := hasSum_integral_Fj.unique hasSum_tj
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  have hπ2 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ Real.pi_gt_d4 (by norm_num) (by norm_num)
  have hlog := log_four_div_pi_le
  rw [hI]
  norm_num at hπ2 hlog ⊢
  linarith

end LorentzSum

open LorentzSum

/-! ## the interface statements -/

/-- **(N4)**: under GRH(χ₄), Σ_ρ m_ρ (b²/(b²+γ²))² ≤ (19/20)/2 at b = 5/2. -/
theorem stmtLorentzSum (hprim : chi4.IsPrimitive) (hEF : StmtEFDecay hprim) (hΓ : StmtGammaGen)
    (hFT : StmtLorFT)
    (hc2 : ∀ b : ℝ, 0 < b → ContDiff ℝ 2 (fun u => ((lorK b u : ℝ) : ℂ)))
    (hdec : ∀ b : ℝ, 1 / 2 < b → ∃ a C : ℝ, 1 / 2 < a ∧ ∀ u : ℝ,
      ‖((lorK b u : ℝ) : ℂ)‖ ≤ C * Real.exp (-a * |u|) ∧
      ‖deriv (fun u => ((lorK b u : ℝ) : ℂ)) u‖ ≤ C * Real.exp (-a * |u|) ∧
      ‖deriv (deriv (fun u => ((lorK b u : ℝ) : ℂ))) u‖ ≤ C * Real.exp (-a * |u|)) :
    StmtLorentzSum hprim := by
  intro hGRH
  refine ⟨5 / 2, 19 / 20, by norm_num, by norm_num, fun F => ?_⟩
  have hc2' : ContDiff ℝ 2 kB := hc2 (5 / 2) (by norm_num)
  have hdec' : ∃ a C : ℝ, 1 / 2 < a ∧ ∀ u : ℝ, ‖kB u‖ ≤ C * Real.exp (-a * |u|) ∧
      ‖deriv kB u‖ ≤ C * Real.exp (-a * |u|) ∧ ‖deriv (deriv kB) u‖ ≤ C * Real.exp (-a * |u|) :=
    hdec (5 / 2) (by norm_num)
  obtain ⟨hsum, heq⟩ := hEF kB hc2' hdec'
  have hterm : ∀ ρ : (Z4 hprim).carrier, ((Z4 hprim).mult ρ : ℂ) * paperFT kB (gammaOf ρ)
      = ((((Z4 hprim).mult ρ : ℝ)
          * (4 * (5 / 2) ^ 3 / ((5 / 2) ^ 2 + ((ρ : ℂ).im) ^ 2) ^ 2) : ℝ) : ℂ) := by
    intro ρ
    have h := hFT (5 / 2) (by norm_num) (ρ : ℂ).im
    rw [gammaOf_eq_im hprim hGRH ρ.2]
    unfold kB
    rw [h]
    push_cast; ring
  simp_rw [hterm] at hsum heq
  have hsumR := Complex.summable_ofReal.1 hsum
  rw [← Complex.ofReal_tsum] at heq
  have hval := congrArg Complex.re heq
  rw [Complex.ofReal_re] at hval
  have hR := rhs_re_le hΓ hc2' hdec'
  have hle := sum_le_hasSum F (fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (by positivity))
    hsumR.hasSum
  have hrew : ∑ ρ ∈ F, ((Z4 hprim).mult ρ : ℝ) * ((5 / 2) ^ 2 / ((5 / 2) ^ 2 + ((ρ : ℂ).im) ^ 2)) ^ 2
      = 5 / 8 * ∑ ρ ∈ F, ((Z4 hprim).mult ρ : ℝ)
          * (4 * (5 / 2) ^ 3 / ((5 / 2) ^ 2 + ((ρ : ℂ).im) ^ 2) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hpos : (0 : ℝ) < (5 / 2) ^ 2 + ((ρ : ℂ).im) ^ 2 := by positivity
    first | (field_simp; ring) | field_simp
  rw [hrew]
  linarith

/-- **(N)**: the numeric input Σ_ρ m_ρ |Γ(ρ)| ≤ θ √π/2, θ < 1, under GRH(χ₄). -/
theorem stmtGammaZeroBound (hprim : chi4.IsPrimitive) (hL : StmtLorentzSum hprim)
    (hN : StmtGammaNorm) (hM : StmtMajorant) : StmtGammaZeroBound hprim := by
  intro hGRH
  obtain ⟨b, θ, hb, hθ, hF⟩ := hL hGRH
  refine ⟨θ, hθ, fun F => ?_⟩
  have hsqrt : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  have hterm : ∀ ρ : (Z4 hprim).carrier, ‖Complex.Gamma (ρ : ℂ)‖
      ≤ Real.sqrt Real.pi * (b ^ 2 / (b ^ 2 + ((ρ : ℂ).im) ^ 2)) ^ 2 := by
    intro ρ
    have hρ := eq_half_add_im hprim hGRH ρ.2
    have hρ' : (ρ : ℂ) = 1 / 2 + (((ρ : ℂ).im : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm]; exact hρ
    have hG : ‖Complex.Gamma (ρ : ℂ)‖
        = ‖Complex.Gamma (1 / 2 + (((ρ : ℂ).im : ℝ) : ℂ) * Complex.I)‖ := by
      rw [← hρ']
    have h2 := hN (ρ : ℂ).im
    have h3 := hM b (ρ : ℂ).im hb
    have hn : ‖Complex.Gamma (1 / 2 + (((ρ : ℂ).im : ℝ) : ℂ) * Complex.I)‖
        = Real.sqrt Real.pi * (1 / Real.sqrt (Real.cosh (Real.pi * (ρ : ℂ).im))) := by
      rw [← Real.sqrt_sq (norm_nonneg (Complex.Gamma (1 / 2 + (((ρ : ℂ).im : ℝ) : ℂ) * Complex.I))),
        h2, Real.sqrt_div Real.pi_pos.le]
      ring
    rw [hG, hn]
    exact mul_le_mul_of_nonneg_left h3 hsqrt
  calc ∑ ρ ∈ F, ((Z4 hprim).mult ρ : ℝ) * ‖Complex.Gamma (ρ : ℂ)‖
      ≤ ∑ ρ ∈ F, Real.sqrt Real.pi
          * (((Z4 hprim).mult ρ : ℝ) * (b ^ 2 / (b ^ 2 + ((ρ : ℂ).im) ^ 2)) ^ 2) := by
        refine Finset.sum_le_sum fun ρ _ => ?_
        calc ((Z4 hprim).mult ρ : ℝ) * ‖Complex.Gamma (ρ : ℂ)‖
            ≤ ((Z4 hprim).mult ρ : ℝ)
                * (Real.sqrt Real.pi * (b ^ 2 / (b ^ 2 + ((ρ : ℂ).im) ^ 2)) ^ 2) :=
              mul_le_mul_of_nonneg_left (hterm ρ) (Nat.cast_nonneg _)
          _ = Real.sqrt Real.pi
                * (((Z4 hprim).mult ρ : ℝ) * (b ^ 2 / (b ^ 2 + ((ρ : ℂ).im) ^ 2)) ^ 2) := by ring
    _ = Real.sqrt Real.pi
          * ∑ ρ ∈ F, ((Z4 hprim).mult ρ : ℝ) * (b ^ 2 / (b ^ 2 + ((ρ : ℂ).im) ^ 2)) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ Real.sqrt Real.pi * (θ / 2) := mul_le_mul_of_nonneg_left (hF F) hsqrt
    _ = θ * (Real.sqrt Real.pi / 2) := by ring

end ChebyshevBias.Cheb4

#print axioms ChebyshevBias.Cheb4.stmtLorentzSum
#print axioms ChebyshevBias.Cheb4.stmtGammaZeroBound
