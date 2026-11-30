/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Race4/Chi4.lean — facts about χ₄ for theorem (3) (outline §4.1, A1–A8, and S8).

Main exports (namespace ChebyshevBias.Race4):
  chi4_apply, chi4_natCast, chi4_zero/one/two/three, chi4_natCast_eq_if, coeff_chi4, coeff_chi4_conj,
  chi4_ne_one, chi4_isPrimitive, chi4_odd, parity_chi4, chi4_partial_sum, chi4_partial_sum_mem,
  LFunction_chi4_pos (L(σ,χ₄) > 0 for every real σ > 0, unconditional), stmtHalf : StmtHalf,
  LFunction_chi4_half_ne_zero, analyticOrderAt_chi4_half,
  mem_Z4, Z4_mult, im_ne_zero_of_mem, zero_gap (both unconditional),
  re_eq_half, onLine_Z4, gammaOf_eq_im, eq_half_add_im (under GRHchi4),
  stmtLocal : StmtLocal hprim, logLocalCount_Z4, stmtEF : StmtEF hprim,
  grhChi4_of_primitive : PrimitiveDirichletLZerosOnLine → GRHchi4.
No axiom is used in this file.
-/
import ChebyshevBias.Race4.Defs
import ChebyshevBias.Upstream

set_option linter.all false

open MeasureTheory Filter Topology Real
open Zeta23 Zeta23.ThmE

noncomputable section
namespace ChebyshevBias.Race4

/-! ## A1 — values of χ₄ -/

theorem chi4_apply (a : ZMod 4) : chi4 a = ((ZMod.χ₄ a : ℤ) : ℂ) := rfl

theorem chi4_natCast (n : ℕ) : chi4 (n : ZMod 4) = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := rfl

theorem chi4_zero : chi4 (0 : ZMod 4) = 0 := by
  have h : ZMod.χ₄ 0 = 0 := by decide
  rw [chi4_apply, h]; simp

theorem chi4_one : chi4 (1 : ZMod 4) = 1 := by
  have h : ZMod.χ₄ 1 = 1 := by decide
  rw [chi4_apply, h]; simp

theorem chi4_two : chi4 (2 : ZMod 4) = 0 := by
  have h : ZMod.χ₄ 2 = 0 := by decide
  rw [chi4_apply, h]; simp

theorem chi4_three : chi4 (3 : ZMod 4) = -1 := by
  have h : ZMod.χ₄ 3 = -1 := by decide
  rw [chi4_apply, h]; simp

theorem chi4_natCast_eq_if (n : ℕ) :
    chi4 (n : ZMod 4) = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  rw [chi4_natCast, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

/-- the coefficients of the explicit formula are the (real) values of ZMod.χ₄, as in PiChi. -/
theorem coeff_chi4 (n : ℕ) : coeff chi4 n = (((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) : ℂ) :=
  (Complex.ofReal_intCast _).symm

theorem coeff_chi4_conj (n : ℕ) : (starRingEnd ℂ) (coeff chi4 n) = coeff chi4 n := by
  rw [coeff_chi4, Complex.conj_ofReal]

/-! ## A2, A3 — χ₄ ≠ 1, primitive, odd, parity 1 -/

theorem chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have h3 := chi4_three
  rw [h, MulChar.one_apply (⟨⟨3, 3, by decide, by decide⟩, rfl⟩ : IsUnit (3 : ZMod 4))] at h3
  norm_num at h3

theorem chi4_isPrimitive : chi4.IsPrimitive := by
  have hdvd : chi4.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level chi4
  have h1 : chi4.conductor ≠ 1 := fun h =>
    chi4_ne_one ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := chi4)).2 h)
  have h2 : chi4.conductor ≠ 2 := by
    intro h
    have hfac := DirichletCharacter.factorsThrough_conductor chi4
    rw [h] at hfac
    obtain ⟨hd, χ₀, hχ⟩ := hfac
    obtain ⟨u, hu⟩ : ∃ u : (ZMod 4)ˣ, (u : ZMod 4) = 3 := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
    have h3 : chi4 (u : ZMod 4) = -1 := by rw [hu]; exact chi4_three
    rw [hχ, DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hd u] at h3
    have hc : (ZMod.cast (u : ZMod 4) : ZMod 2) = 1 := by rw [hu]; decide
    rw [hc, map_one] at h3
    norm_num at h3
  have key : ∀ c : ℕ, c ∣ 4 → c ≠ 1 → c ≠ 2 → c = 4 := by
    intro c hc hc1 hc2
    have hle : c ≤ 4 := Nat.le_of_dvd (by norm_num) hc
    interval_cases c <;> first | rfl | omega | simp_all | (revert hc; decide)
  exact key _ hdvd h1 h2

theorem chi4_odd : chi4.Odd := by
  unfold DirichletCharacter.Odd
  have : (-1 : ZMod 4) = 3 := by decide
  rw [this]; exact chi4_three

theorem parity_chi4 : parity chi4 = 1 := by
  have h : ¬ chi4.Even := by
    unfold DirichletCharacter.Even
    have : (-1 : ZMod 4) = 3 := by decide
    rw [this, chi4_three]; norm_num
  simp [parity, h]

/-! ## A4 — partial sums of χ₄ are 1, 1, 0, 0, 1, 1, 0, 0, … -/

theorem chi4_partial_sum (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, chi4 (k : ZMod 4) = if N % 4 = 1 ∨ N % 4 = 2 then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, chi4_natCast_eq_if]
    have h : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
    rcases h with h | h | h | h
    · have h1 : (N + 1) % 4 = 1 := by omega
      have h2 : (N + 1) % 2 = 1 := by omega
      simp [h, h1, h2]
    · have h1 : (N + 1) % 4 = 2 := by omega
      have h2 : (N + 1) % 2 = 0 := by omega
      simp [h, h1, h2]
    · have h1 : (N + 1) % 4 = 3 := by omega
      have h2 : (N + 1) % 2 = 1 := by omega
      simp [h, h1, h2]
    · have h1 : (N + 1) % 4 = 0 := by omega
      have h2 : (N + 1) % 2 = 0 := by omega
      simp [h, h1, h2]

theorem chi4_partial_sum_mem (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, chi4 (k : ZMod 4) = 0 ∨ ∑ k ∈ Finset.Icc 1 N, chi4 (k : ZMod 4) = 1 := by
  rw [chi4_partial_sum]; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

namespace Chi4

/-- the partial sum Σ_{k ≤ N} χ₄(k) as a real number. -/
def pa (N : ℕ) : ℝ := if N % 4 = 1 ∨ N % 4 = 2 then 1 else 0

lemma pa_nonneg (N : ℕ) : 0 ≤ pa N := by unfold pa; split_ifs <;> norm_num
lemma pa_le_one (N : ℕ) : pa N ≤ 1 := by unfold pa; split_ifs <;> norm_num
lemma pa_one : pa 1 = 1 := by unfold pa; rw [if_pos (Or.inl (by norm_num))]

lemma sum_eq (N : ℕ) : ∑ k ∈ Finset.Icc 1 N, chi4 (k : ZMod 4) = ((pa N : ℝ) : ℂ) := by
  rw [chi4_partial_sum]; unfold pa; split_ifs <;> simp

/-- the integrand of L(σ,χ₄) = σ ∫₁^∞ A(t) t^{-(σ+1)} dt. -/
def fint (σ : ℝ) (t : ℝ) : ℝ := pa ⌊t⌋₊ * t ^ (-(σ + 1))

lemma fint_nonneg_ae (σ : ℝ) : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] fint σ := by
  refine (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_)
  exact mul_nonneg (pa_nonneg _) (Real.rpow_nonneg (lt_trans one_pos ht).le _)

lemma fint_integrable (σ : ℝ) (hσ : 0 < σ) : IntegrableOn (fint σ) (Set.Ioi 1) := by
  have hbase : IntegrableOn (fun t : ℝ => t ^ (-(σ + 1))) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  refine Integrable.mono' hbase ?_ ?_
  · show AEStronglyMeasurable (fun t : ℝ => pa ⌊t⌋₊ * t ^ (-(σ + 1))) _
    exact (((measurable_from_nat (f := pa)).comp Nat.measurable_floor).mul
      (measurable_id.pow_const _)).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    have hp := Real.rpow_nonneg ht0.le (-(σ + 1))
    rw [Real.norm_eq_abs, fint, abs_of_nonneg (mul_nonneg (pa_nonneg _) hp)]
    calc pa ⌊t⌋₊ * t ^ (-(σ + 1)) ≤ 1 * t ^ (-(σ + 1)) :=
          mul_le_mul_of_nonneg_right (pa_le_one _) hp
      _ = t ^ (-(σ + 1)) := one_mul _

lemma fint_integral_pos (σ : ℝ) (hσ : 0 < σ) : 0 < ∫ t in Set.Ioi (1 : ℝ), fint σ t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (fint_nonneg_ae σ) (fint_integrable σ hσ)]
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Function.support (fint σ) ∩ Set.Ioi 1 := by
    intro t ht
    refine ⟨?_, ht.1⟩
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht.1
    have hfl : ⌊t⌋₊ = 1 := by
      rw [Nat.floor_eq_iff ht0.le, Nat.cast_one]
      exact ⟨ht.1.le, by linarith [ht.2]⟩
    rw [Function.mem_support, fint, hfl, pa_one, one_mul]
    exact (Real.rpow_pos_of_pos ht0 _).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]; norm_num

lemma LFunction_real (σ : ℝ) (hσ : 0 < σ) :
    DirichletCharacter.LFunction chi4 (σ : ℂ)
      = ((σ * ∫ t in Set.Ioi (1 : ℝ), fint σ t : ℝ) : ℂ) := by
  have hI : ((∫ t in Set.Ioi (1 : ℝ), fint σ t : ℝ) : ℂ)
      = ∫ t in Set.Ioi (1 : ℝ), ((fint σ t : ℝ) : ℂ) := integral_complex_ofReal.symm
  rw [LFunction_eq_mul_integral chi4_ne_one (by simpa using hσ : 0 < (σ : ℂ).re),
    Complex.ofReal_mul, hI]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht0 : (0 : ℝ) ≤ t := (lt_trans one_pos ht).le
  have e : ((-(σ + 1) : ℝ) : ℂ) = -((σ : ℂ) + 1) := by simp
  show (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, chi4 (k : ZMod 4)) * (t : ℂ) ^ (-((σ : ℂ) + 1))
    = ((pa ⌊t⌋₊ * t ^ (-(σ + 1)) : ℝ) : ℂ)
  rw [sum_eq, Complex.ofReal_mul, Complex.ofReal_cpow ht0, e]

end Chi4

/-! ## A5 — L(σ,χ₄) > 0 for real σ > 0; in particular L(1/2,χ₄) > 0 (no numerics) -/

/-- L(σ,χ₄) is real and positive for every real σ > 0 (unconditional): the partial sums of χ₄ are
≥ 0 and equal to 1 on [1,3). -/
theorem LFunction_chi4_pos (σ : ℝ) (hσ : 0 < σ) :
    0 < (DirichletCharacter.LFunction chi4 (σ : ℂ)).re ∧
      (DirichletCharacter.LFunction chi4 (σ : ℂ)).im = 0 := by
  rw [Chi4.LFunction_real σ hσ]
  exact ⟨by rw [Complex.ofReal_re]; exact mul_pos hσ (Chi4.fint_integral_pos σ hσ),
    Complex.ofReal_im _⟩

theorem LFunction_chi4_ne_zero_of_pos (σ : ℝ) (hσ : 0 < σ) :
    DirichletCharacter.LFunction chi4 (σ : ℂ) ≠ 0 := by
  intro h
  have := (LFunction_chi4_pos σ hσ).1
  rw [h] at this
  simp at this

theorem stmtHalf : StmtHalf := by
  unfold StmtHalf
  have h := LFunction_chi4_pos (1 / 2) (by norm_num)
  have e : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  rwa [e] at h

theorem LFunction_chi4_half_ne_zero : DirichletCharacter.LFunction chi4 (1 / 2) ≠ 0 := by
  intro h
  have := stmtHalf.1
  rw [h] at this
  simp at this

/-- m_{χ₄} = 0: no zero at the central point. -/
theorem analyticOrderAt_chi4_half :
    analyticOrderAt (DirichletCharacter.LFunction chi4) (1 / 2) = 0 :=
  (LFunction_analyticOnNhd chi4_ne_one _ (Set.mem_univ _)).analyticOrderAt_eq_zero.2
    LFunction_chi4_half_ne_zero

/-! ## A6, A7 — the zero configuration Z4 -/

theorem mem_Z4 (hprim : chi4.IsPrimitive) (ρ : ℂ) :
    ρ ∈ (Z4 hprim).carrier ↔
      DirichletCharacter.LFunction chi4 ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := Iff.rfl

theorem Z4_mult (hprim : chi4.IsPrimitive) (ρ : ℂ) :
    (Z4 hprim).mult ρ = (analyticOrderAt (DirichletCharacter.LFunction chi4) ρ).toNat := rfl

/-- unconditional: no nontrivial zero of L(s,χ₄) is real. -/
theorem im_ne_zero_of_mem (hprim : chi4.IsPrimitive) {ρ : ℂ} (hρ : ρ ∈ (Z4 hprim).carrier) :
    ρ.im ≠ 0 := by
  intro h0
  have hρ' := (mem_Z4 hprim ρ).1 hρ
  have hρeq : ((ρ.re : ℝ) : ℂ) = ρ := Complex.ext (by simp) (by simp [h0])
  have hne := LFunction_chi4_ne_zero_of_pos ρ.re hρ'.2.1
  rw [hρeq] at hne
  exact hne hρ'.1

/-- A7 (unconditional): the ordinates of the nontrivial zeros of L(s,χ₄) stay away from 0. -/
theorem zero_gap (hprim : chi4.IsPrimitive) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ ρ ∈ (Z4 hprim).carrier, g₀ ≤ |ρ.im| := by
  have hfin : ((Z4 hprim).carrier ∩ {ρ : ℂ | -2 < ρ.im ∧ ρ.im ≤ 1}).Finite :=
    (Z4 hprim).finite_window (-2) 1
  by_cases hne : ((Z4 hprim).carrier ∩ {ρ : ℂ | -2 < ρ.im ∧ ρ.im ≤ 1}).Nonempty
  · obtain ⟨ρ₀, hρ₀, hmin⟩ := Set.exists_min_image _ (fun ρ : ℂ => |ρ.im|) hfin hne
    refine ⟨min 1 |ρ₀.im|, lt_min one_pos (abs_pos.2 (im_ne_zero_of_mem hprim hρ₀.1)),
      fun ρ hρ => ?_⟩
    by_cases h1 : |ρ.im| ≤ 1
    · have h1' := abs_le.1 h1
      have hmem : ρ ∈ (Z4 hprim).carrier ∩ {ρ : ℂ | -2 < ρ.im ∧ ρ.im ≤ 1} :=
        Set.mem_inter hρ (show -2 < ρ.im ∧ ρ.im ≤ 1 from ⟨by linarith [h1'.1], h1'.2⟩)
      exact le_trans (min_le_right _ _) (hmin ρ hmem)
    · exact le_trans (min_le_left _ _) (le_of_lt (not_le.1 h1))
  · refine ⟨1, one_pos, fun ρ hρ => ?_⟩
    by_contra hlt
    have h1' := abs_le.1 (le_of_lt (not_le.1 hlt))
    exact hne ⟨ρ, Set.mem_inter hρ
      (show -2 < ρ.im ∧ ρ.im ≤ 1 from ⟨by linarith [h1'.1], h1'.2⟩)⟩

theorem re_eq_half (hprim : chi4.IsPrimitive) (h : GRHchi4) {ρ : ℂ}
    (hρ : ρ ∈ (Z4 hprim).carrier) : ρ.re = 1 / 2 := by
  have hρ' := (mem_Z4 hprim ρ).1 hρ
  exact h ρ hρ'.2.1 hρ'.2.2 hρ'.1

theorem onLine_Z4 (hprim : chi4.IsPrimitive) (h : GRHchi4) : OnLine (Z4 hprim) :=
  fun ρ hρ => re_eq_half hprim h hρ

/-- A6: under GRH for χ₄, γ_ρ is the (real) ordinate. -/
theorem gammaOf_eq_im (hprim : chi4.IsPrimitive) (h : GRHchi4) {ρ : ℂ}
    (hρ : ρ ∈ (Z4 hprim).carrier) : gammaOf ρ = (ρ.im : ℂ) := by
  apply Complex.ext
  · rw [Zeta23.WeilEF.gammaOf_re, Complex.ofReal_re]
  · rw [Zeta23.WeilEF.gammaOf_im, re_eq_half hprim h hρ, Complex.ofReal_im]; norm_num

theorem eq_half_add_im (hprim : chi4.IsPrimitive) (h : GRHchi4) {ρ : ℂ}
    (hρ : ρ ∈ (Z4 hprim).carrier) : ρ = 1 / 2 + Complex.I * (ρ.im : ℂ) := by
  apply Complex.ext
  · simp [re_eq_half hprim h hρ]
  · simp

/-! ## A8 — local count, explicit formula -/

theorem stmtLocal (hprim : chi4.IsPrimitive) : StmtLocal hprim := by
  unfold StmtLocal
  obtain ⟨A₀, hA, h⟩ := localCountChi (χ := chi4) (by norm_num) hprim
  refine ⟨A₀, hA, fun t => ?_⟩
  show ((LZeros (LSeam_of (by norm_num) hprim)).N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)
  rw [LZeros_N]
  exact h t

theorem logLocalCount_Z4 (hprim : chi4.IsPrimitive) : LogLocalCount (Z4 hprim) :=
  stmtLocal hprim

theorem stmtEF (hprim : chi4.IsPrimitive) : StmtEF hprim := by
  have h := EF_lit_chi_L (χ := chi4) (by norm_num) hprim
  rw [parity_chi4] at h
  exact h

/-! ## S8 — GRH for χ₄ from the upstream statement (as an implication; the axiom is not used here) -/

theorem grhChi4_of_primitive (h : PrimitiveDirichletLZerosOnLine) : GRHchi4 :=
  h 4 chi4 chi4_isPrimitive

end ChebyshevBias.Race4
