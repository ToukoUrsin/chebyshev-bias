/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RaceQ/CharFacts.lean — character facts for Hayani's Theorem 1.1 (general modulus): StmtGRHprim, StmtOrdNeTop,
StmtOrdZero, StmtOrdPrim, StmtOrdInv, StmtSqPrim, StmtZLonLine, StmtZLlocal, StmtZLcentral, StmtZgap, StmtPChiPrim,
StmtGRHmodUp. No hypotheses. Helpers in namespace ChebyshevBias.RaceQ.CharFacts.
-/
import Mathlib
import ChebyshevBias.RaceQ.Defs
import ChebyshevBias.Race4.Chi4
import ChebyshevBias.Arith.Characters

set_option linter.all false

open MeasureTheory Filter Topology Real

namespace ChebyshevBias.RaceQ
open ChebyshevBias.Race4 Zeta23 Zeta23.ThmE

namespace CharFacts

section prim
variable {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hf : 1 < f) (hprim : ψ.IsPrimitive)

/-- P1: the multiplicity of the central point in ZL is m_ψ, by rfl. -/
theorem ZL_mult_half : (ZL ψ hf hprim).mult (1 / 2) = mOrd ψ := rfl

/-- P2: the Weil explicit formula of Zeta23 for a general primitive ψ mod f > 1. -/
theorem efG : EF_lit_chi (parity ψ) f (coeff ψ) (ZL ψ hf hprim) := EF_lit_chi_L hf hprim

/-- P3: local zero count. -/
theorem zlLocal : LogLocalCount (ZL ψ hf hprim) := by
  obtain ⟨A₀, hA, h⟩ := localCountChi (χ := ψ) hf hprim
  refine ⟨A₀, hA, fun t => ?_⟩
  show ((LZeros (LSeam_of hf hprim)).N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)
  rw [LZeros_N]
  exact h t

/-- P4: carrier membership. -/
theorem mem_ZL (ρ : ℂ) : ρ ∈ (ZL ψ hf hprim).carrier ↔
    DirichletCharacter.LFunction ψ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := Iff.rfl

/-- P5: GRH ⇒ OnLine. -/
theorem zlOnLine (h : GRHchar ψ) : OnLine (ZL ψ hf hprim) := fun ρ hρ => h ρ hρ.2.1 hρ.2.2 hρ.1

end prim

/-- P9: upstream ⇒ GRH for a primitive character. -/
theorem grhchar_of_upstream (h : PrimitiveDirichletLZerosOnLine) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hp : χ.IsPrimitive) : GRHchar χ :=
  fun s h0 h1 hz => h N χ hp s h0 h1 hz

/-- P10: L(s,χ) = L(s,χ*) · Π_{p | N} (1 - χ*(p) p^{-s}) for s ≠ 1. -/
theorem LFunction_eq_prim {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) [NeZero χ.conductor]
    {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunction χ s = DirichletCharacter.LFunction χ.primitiveCharacter s
      * ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  have h := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := s) (Or.inr hs)
  rwa [χ.changeLevel_primitiveCharacter] at h

/-- P11: GRH for the primitive character ⇒ GRH for χ. -/
theorem grhchar_of_prim {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) [NeZero χ.conductor]
    (h : GRHchar χ.primitiveCharacter) : GRHchar χ := by
  intro s h0 h1 hz
  have hs : s ≠ 1 := by
    rintro rfl
    simp at h1
  rw [LFunction_eq_prim χ hs, mul_eq_zero] at hz
  rcases hz with hz | hz
  · exact h s h0 h1 hz
  · exfalso
    rw [Finset.prod_eq_zero_iff] at hz
    obtain ⟨p, hp, hp0⟩ := hz
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hlt : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := by
      calc ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖
          = ‖χ.primitiveCharacter p‖ * ‖(p : ℂ) ^ (-s)‖ := norm_mul _ _
        _ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ :=
            mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
        _ = (p : ℝ) ^ (-s.re) := by
            rw [one_mul, Complex.norm_natCast_cpow_of_pos hpp.pos]; simp
        _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
    have h1' : χ.primitiveCharacter p * (p : ℂ) ^ (-s) = 1 := by linear_combination -hp0
    rw [h1'] at hlt
    simp at hlt

end CharFacts
open CharFacts

/-- P12: **the paper's hypothesis follows from the upstream statement.** -/
theorem stmtGRHmodUp : StmtGRHmodUp := by
  intro h q _ χ _
  haveI := ChebyshevBias.Characters.neZero_conductor χ
  exact grhchar_of_prim χ (grhchar_of_upstream h _ (ChebyshevBias.Characters.primitiveCharacter_isPrimitive χ))

namespace CharFacts

/-- P15: Euler factors do not vanish in Re s > 0. -/
theorem euler_factor_ne_zero {M : ℕ} (ψ : DirichletCharacter ℂ M) {p : ℕ} (hpp : p.Prime) {s : ℂ}
    (h0 : 0 < s.re) : (1 - ψ p * (p : ℂ) ^ (-s)) ≠ 0 := by
  intro hp0
  have hlt : ‖ψ p * (p : ℂ) ^ (-s)‖ < 1 := by
    calc ‖ψ p * (p : ℂ) ^ (-s)‖ = ‖ψ p‖ * ‖(p : ℂ) ^ (-s)‖ := norm_mul _ _
      _ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
      _ = (p : ℝ) ^ (-s.re) := by
          rw [one_mul, Complex.norm_natCast_cpow_of_pos hpp.pos]; simp
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
  have h1' : ψ p * (p : ℂ) ^ (-s) = 1 := by linear_combination -hp0
  rw [h1'] at hlt
  simp at hlt

end CharFacts
open CharFacts

/-- P16: **m_χ = m_{χ*}** (StmtOrdPrim). -/
theorem stmtOrdPrim : StmtOrdPrim := by
  intro N _ χ _
  set E : ℂ → ℂ := fun s => ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))
    with hE
  have hne : (1 / 2 : ℂ) ≠ 1 := by norm_num
  have hev : DirichletCharacter.LFunction χ
      =ᶠ[𝓝 (1 / 2 : ℂ)] (DirichletCharacter.LFunction χ.primitiveCharacter * E) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with s hs
    simp only [Pi.mul_apply, hE]
    exact LFunction_eq_prim χ hs
  have hL : AnalyticAt ℂ (DirichletCharacter.LFunction χ.primitiveCharacter) (1 / 2) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_ne.mem_nhds hne] with s hs
    exact DirichletCharacter.differentiableAt_LFunction _ s (Or.inl hs)
  have hEa : AnalyticAt ℂ E (1 / 2) := by
    rw [hE]
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact analyticAt_const.sub (analyticAt_const.mul
      (analyticAt_const.cpow analyticAt_id.neg (Complex.natCast_mem_slitPlane.2 hp0)))
  have hE0 : E (1 / 2) ≠ 0 := by
    rw [hE]
    simp only
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact euler_factor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) (by norm_num)
  unfold mOrd analyticOrderNatAt
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hL hEa, hEa.analyticOrderAt_eq_zero.2 hE0,
    add_zero]

/-- P17: the non-real zeros of any zero configuration stay away from the real axis (StmtZgap). -/
theorem stmtZgap : StmtZgap := by
  intro Z
  have hfin : (Z.carrier ∩ {ρ : ℂ | -2 < ρ.im ∧ ρ.im ≤ 1}).Finite := Z.finite_window (-2) 1
  set S : Set ℂ := {ρ | ρ ∈ Z.carrier ∧ ρ.im ≠ 0 ∧ |ρ.im| ≤ 1} with hS
  have hSfin : S.Finite := hfin.subset (fun ρ hρ => by
    have h := abs_le.1 hρ.2.2
    exact ⟨hρ.1, by linarith [h.1], h.2⟩)
  by_cases hne : S.Nonempty
  · obtain ⟨ρ₀, hρ₀, hmin⟩ := Set.exists_min_image S (fun ρ : ℂ => |ρ.im|) hSfin hne
    refine ⟨min 1 |ρ₀.im|, lt_min one_pos (abs_pos.2 hρ₀.2.1), fun ρ hρ him => ?_⟩
    by_cases h1 : |ρ.im| ≤ 1
    · exact le_trans (min_le_right _ _) (hmin ρ ⟨hρ, him, h1⟩)
    · exact le_trans (min_le_left _ _) (le_of_lt (not_le.1 h1))
  · refine ⟨1, one_pos, fun ρ hρ him => ?_⟩
    by_contra hlt
    exact hne ⟨ρ, hρ, him, le_of_lt (not_le.1 hlt)⟩

/-- P18: the order at 1/2 is finite for χ ≠ 1 (StmtOrdNeTop). -/
theorem stmtOrdNeTop : StmtOrdNeTop := by
  intro N _ χ hχ
  have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ := LFunction_analyticOnNhd hχ
  have h1 : analyticOrderAt (DirichletCharacter.LFunction χ) 1 ≠ ⊤ := by
    rw [(han 1 (Set.mem_univ _)).analyticOrderAt_eq_zero.2
      (DirichletCharacter.LFunction_apply_one_ne_zero hχ)]
    simp
  exact han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ _)
    (Set.mem_univ _) h1

/-- P19: m_χ = 0 ⇔ L(1/2,χ) ≠ 0 (StmtOrdZero). -/
theorem stmtOrdZero : StmtOrdZero := by
  intro N _ χ hχ
  have han := (LFunction_analyticOnNhd hχ) (1 / 2) (Set.mem_univ _)
  unfold mOrd analyticOrderNatAt
  rw [ENat.toNat_eq_zero]
  constructor
  · rintro (h | h)
    · exact han.analyticOrderAt_eq_zero.1 h
    · exact absurd h (stmtOrdNeTop N χ hχ)
  · exact fun h => Or.inl (han.analyticOrderAt_eq_zero.2 h)

/-- P20: StmtZLonLine, StmtZLlocal. -/
theorem stmtZLonLine : StmtZLonLine := fun f _ ψ hf hprim h => zlOnLine ψ hf hprim h
theorem stmtZLlocal : StmtZLlocal := fun f _ ψ hf hprim => zlLocal ψ hf hprim

/-- P21: GRH(χ) ⇔ GRH(χ*) (StmtGRHprim). -/
theorem stmtGRHprim : StmtGRHprim := by
  intro N _ χ _
  refine ⟨fun h s h0 h1 hz => ?_, grhchar_of_prim χ⟩
  have hs : s ≠ 1 := by
    rintro rfl
    simp at h1
  refine h s h0 h1 ?_
  rw [LFunction_eq_prim χ hs, hz, zero_mul]

/-- P22: the central point of ZL (StmtZLcentral). -/
theorem stmtZLcentral : StmtZLcentral := by
  intro f _ ψ hf hprim
  refine ⟨rfl, ?_⟩
  have hψ : ψ ≠ 1 := ne_one_of_primitive hf hprim
  rw [mem_ZL, Ne, stmtOrdZero f ψ hψ, not_not]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, by norm_num, by norm_num⟩

/-- P23: **m_{χ̄} = m_χ** (StmtOrdInv), from Zeta23's Schwarz reflection LFunction_conj. -/
theorem stmtOrdInv : StmtOrdInv := by
  intro N _ χ
  by_cases hχ : χ = 1
  · subst hχ; simp
  have hχi : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.1 h)
  have hfa : AnalyticAt ℂ (DirichletCharacter.LFunction χ) (1 / 2) :=
    LFunction_analyticOnNhd hχ _ (Set.mem_univ _)
  have hha : AnalyticAt ℂ (DirichletCharacter.LFunction χ⁻¹) (1 / 2) :=
    LFunction_analyticOnNhd hχi _ (Set.mem_univ _)
  have hft := stmtOrdNeTop N χ hχ
  have hht := stmtOrdNeTop N χ⁻¹ hχi
  obtain ⟨g, hga, hg0, hgf⟩ := (hfa.analyticOrderNatAt_eq_iff hft
    (n := analyticOrderNatAt (DirichletCharacter.LFunction χ) (1 / 2))).1 rfl
  have hc : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := Complex.conj_eq_iff_im.2 (by norm_num)
  have h2 : Tendsto (starRingEnd ℂ) (𝓝 (1 / 2 : ℂ)) (𝓝 (1 / 2 : ℂ)) := by
    have := Complex.continuous_conj.tendsto (1 / 2 : ℂ)
    rwa [hc] at this
  show analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) (1 / 2)
    = analyticOrderNatAt (DirichletCharacter.LFunction χ) (1 / 2)
  rw [hha.analyticOrderNatAt_eq_iff hht]
  refine ⟨fun z => (starRingEnd ℂ) (g ((starRingEnd ℂ) z)), ?_, ?_, ?_⟩
  · rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have h1 : ∀ᶠ w in 𝓝 (1 / 2 : ℂ), DifferentiableAt ℂ g w :=
      hga.eventually_analyticAt.mono (fun w hw => hw.differentiableAt)
    filter_upwards [h2.eventually h1] with z hz
    have h3 := hz.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3
  · simp only [hc]
    exact (map_ne_zero _).2 hg0
  · filter_upwards [h2.eventually hgf] with z hz
    have e1 : DirichletCharacter.LFunction χ⁻¹ z
        = (starRingEnd ℂ) (DirichletCharacter.LFunction χ ((starRingEnd ℂ) z)) := by
      rw [LFunction_conj hχ z, Complex.conj_conj]
    rw [e1, hz]
    simp only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj, hc]

/-- P32: χ² principal ⇔ (χ*)² principal (StmtSqPrim). -/
theorem stmtSqPrim : StmtSqPrim := by
  intro N _ χ
  have h := χ.changeLevel_primitiveCharacter
  constructor
  · intro h2
    apply DirichletCharacter.changeLevel_injective χ.conductor_dvd_level
    rw [map_pow, h, h2, map_one]
  · intro h2
    rw [← h, ← map_pow, h2, map_one]

/-- imprimitive vs primitive prime sums differ by a constant once x ≥ N. -/
theorem stmtPChiPrim : StmtPChiPrim := by
  intro N _ χ
  set g : ℕ → ℂ := fun p => χ.primitiveCharacter (p : ZMod χ.conductor)
    * (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) with hg
  set h : ℕ → ℂ := fun p => χ (p : ZMod N) * (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) with hh
  refine ⟨∑ p ∈ N.primeFactors, g p, fun x hx => ?_⟩
  have e1 : pChi χ x = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, h p := rfl
  have e2 : pChi χ.primitiveCharacter x = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, g p := rfl
  rw [e1, e2, eq_sub_iff_add_eq]
  have hN : N ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hsub : N.primeFactors ⊆ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    have hp' := Nat.mem_primeFactors.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp'.1.one_le,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hp'.2.2) hp'.2.1).trans hN⟩, hp'.1⟩
  rw [← Finset.sum_sdiff hsub (f := g), ← Finset.sum_sdiff hsub (f := h)]
  have h0 : ∑ p ∈ N.primeFactors, h p = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Nat.mem_primeFactors.1 hp
    have hnu : ¬ IsUnit ((p : ℕ) : ZMod N) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun hc => hp'.1.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc (dvd_refl p) hp'.2.1)
    rw [hh]
    simp only
    rw [MulChar.map_nonunit χ hnu, zero_mul]
  rw [h0, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 := (Finset.mem_sdiff.1 hp)
  have hpp : p.Prime := (Finset.mem_filter.1 hp1.1).2
  have hnd : ¬ p ∣ N := fun hd => hp1.2 (Nat.mem_primeFactors.2 ⟨hpp, hd, NeZero.ne N⟩)
  rw [hh, hg]
  simp only
  rw [ChebyshevBias.Characters.primitiveCharacter_natCast_of_coprime χ
    ((Nat.Prime.coprime_iff_not_dvd hpp).2 hnd)]

end ChebyshevBias.RaceQ

#print axioms ChebyshevBias.RaceQ.stmtGRHmodUp
#print axioms ChebyshevBias.RaceQ.stmtOrdPrim
#print axioms ChebyshevBias.RaceQ.stmtZgap
#print axioms ChebyshevBias.RaceQ.stmtOrdNeTop
#print axioms ChebyshevBias.RaceQ.stmtOrdZero
#print axioms ChebyshevBias.RaceQ.stmtZLonLine
#print axioms ChebyshevBias.RaceQ.stmtZLlocal
#print axioms ChebyshevBias.RaceQ.stmtGRHprim
#print axioms ChebyshevBias.RaceQ.stmtZLcentral
#print axioms ChebyshevBias.RaceQ.stmtOrdInv
#print axioms ChebyshevBias.RaceQ.stmtSqPrim
#print axioms ChebyshevBias.RaceQ.stmtPChiPrim
