/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RaceQ/Ortho.lean — orthogonality and the constant M(q;a,b): StmtOrthoPi, StmtRsq, StmtMreal, StmtMsymm, StmtMzero,
StmtMcoef, StmtQge3. No hypotheses (StmtOrdInv is imported from CharFacts). Helpers in namespace
ChebyshevBias.RaceQ.Ortho.
-/
import Mathlib
import ChebyshevBias.RaceQ.Defs
import ChebyshevBias.RaceQ.CharFacts

set_option linter.all false

open MeasureTheory Filter Topology Real

namespace ChebyshevBias.RaceQ
open ChebyshevBias.Race4 Zeta23 Zeta23.ThmE

namespace Ortho

/-- P13: orthogonality of characters in the form needed for StmtOrthoPi. -/
theorem ortho {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (b : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ b = if a = b then (q.totient : ℂ) else 0 :=
  DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b

end Ortho
open Ortho

/-- P24: **π_{1/2}(x;q,a) by orthogonality** (StmtOrthoPi). -/
theorem stmtOrthoPi : StmtOrthoPi := by
  intro q _ a ha x
  have key : ∀ p : ℕ, ∑ χ : DirichletCharacter ℂ q,
      χ a⁻¹ * (χ (p : ZMod q) * (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      = if (p : ZMod q) = a then ((q.totient : ℝ) : ℂ) * (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
        else 0 := by
    intro p
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ortho ha (p : ZMod q)]
    by_cases h : (p : ZMod q) = a
    · rw [if_pos h.symm, if_pos h]; push_cast; ring
    · rw [if_neg (fun h' => h h'.symm), if_neg h, zero_mul]
  unfold pChi piHalf
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [key]
  rw [← Finset.sum_filter, Finset.filter_filter, Complex.ofReal_sum, Finset.mul_sum]

namespace Ortho

open Classical in
/-- P25: character sum over the unit group. -/
theorem sum_units_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ∑ u : (ZMod q)ˣ, ψ (u : ZMod q) = if ψ = 1 then (q.totient : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp only [MulChar.one_apply_coe, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [ZMod.card_units_eq_totient]
  · obtain ⟨b, hb⟩ := MulChar.ne_one_iff.mp h
    refine eq_zero_of_mul_eq_self_left hb ?_
    rw [Finset.mul_sum]
    simp_rw [← map_mul, ← Units.val_mul]
    exact (Group.mulLeft_bijective b).sum_comp (fun u : (ZMod q)ˣ => ψ (u : ZMod q))

end Ortho
open Ortho

open Classical in
/-- P26: **r(a) = Σ_{χ² = χ₀} χ(a)** (StmtRsq). -/
theorem stmtRsq : StmtRsq := by
  intro q _ a ha
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  have hu : ∀ u : (ZMod q)ˣ, IsUnit ((u : ZMod q) ^ 2) := fun u => u.isUnit.pow 2
  have h1 : ∑ u : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q, χ (((u : ZMod q) ^ 2)⁻¹) * χ a
      = (rSq q a : ℂ) * (q.totient : ℂ) := by
    simp_rw [fun u => ortho (hu u) a]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  have h2 : ∀ (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ),
      χ (((u : ZMod q) ^ 2)⁻¹) = (χ ^ 2) ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    intro χ u
    have e : ((u : ZMod q) ^ 2)⁻¹ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2 := by
      rw [← Units.val_pow_eq_pow_val, ZMod.inv_coe_unit, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [e, map_pow, MulChar.pow_apply_coe]
  have h3 : ∀ χ : DirichletCharacter ℂ q, ∑ u : (ZMod q)ˣ, χ (((u : ZMod q) ^ 2)⁻¹)
      = if χ ^ 2 = 1 then (q.totient : ℂ) else 0 := by
    intro χ
    simp_rw [h2 χ]
    rw [← sum_units_eq (χ ^ 2)]
    exact Equiv.sum_comp (Equiv.inv (ZMod q)ˣ) (fun u : (ZMod q)ˣ => (χ ^ 2) (u : ZMod q))
  rw [Finset.sum_comm] at h1
  simp_rw [← Finset.sum_mul, h3] at h1
  rw [Finset.sum_filter]
  apply mul_right_cancel₀ hφ
  rw [← h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun χ _ => ?_
  split_ifs <;> ring

open Classical in
/-- P27: **the coefficient identity** (StmtMcoef): what the character decomposition produces is M(q;a,b). -/
theorem stmtMcoef : StmtMcoef := by
  intro q _ a b ha hb
  obtain ⟨ua, rfl⟩ := ha
  obtain ⟨ub, rfl⟩ := hb
  have hinv : ∀ (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ),
      χ⁻¹ ((u : ZMod q))⁻¹ = χ (u : ZMod q) := by
    intro χ u
    rw [ZMod.inv_coe_unit, MulChar.inv_apply, Ring.inverse_unit, inv_inv]
  have hsq : ∀ χ : DirichletCharacter ℂ q, sqInd χ⁻¹ = sqInd χ := by
    intro χ
    unfold sqInd
    rw [inv_pow, inv_eq_one]
  have hre : ∑ χ : DirichletCharacter ℂ q,
        (χ (ua : ZMod q)⁻¹ - χ (ub : ZMod q)⁻¹) * ((mOrd χ : ℂ) + sqInd χ / 2)
      = ∑ χ : DirichletCharacter ℂ q,
        (χ (ua : ZMod q) - χ (ub : ZMod q)) * ((mOrd χ : ℂ) + sqInd χ / 2) := by
    rw [← Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q))]
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp only [Equiv.inv_apply, hinv, hsq, stmtOrdInv q χ]
  have hr := fun u : (ZMod q)ˣ => stmtRsq q (u : ZMod q) u.isUnit
  simp only [Finset.sum_filter] at hr
  have hm : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        (χ (ua : ZMod q) - χ (ub : ZMod q)) * (mOrd χ : ℂ)
      = ∑ χ : DirichletCharacter ℂ q, (χ (ua : ZMod q) - χ (ub : ZMod q)) * (mOrd χ : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun χ _ => ?_
    by_cases h : χ = 1
    · subst h; simp [MulChar.one_apply_coe]
    · simp [h]
  have hs : ∀ u : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * (sqInd χ / 2)
      = (rSq q (u : ZMod q) : ℂ) / 2 := by
    intro u
    rw [hr u, Finset.sum_div]
    refine Finset.sum_congr rfl fun χ _ => ?_
    unfold sqInd
    split_ifs <;> ring
  have hsplit : ∀ χ : DirichletCharacter ℂ q,
      (χ (ua : ZMod q) - χ (ub : ZMod q)) * ((mOrd χ : ℂ) + sqInd χ / 2)
      = (χ (ua : ZMod q) - χ (ub : ZMod q)) * (mOrd χ : ℂ)
        + (χ (ua : ZMod q) * (sqInd χ / 2) - χ (ub : ZMod q) * (sqInd χ / 2)) := fun χ => by ring
  unfold hayaniMC
  rw [hre, hm]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, hs]
  ring

open Classical in
/-- P28: M(q;b,a) = -M(q;a,b) (StmtMsymm). -/
theorem stmtMsymm : StmtMsymm := by
  intro q _ a b
  have h : hayaniMC q b a = -hayaniMC q a b := by
    unfold hayaniMC
    have e : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          (χ b - χ a) * (mOrd χ : ℂ)
        = -∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          (χ a - χ b) * (mOrd χ : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun χ _ => by ring
    rw [e]; ring
  unfold hayaniM
  rw [h, Complex.neg_re]

open Classical in
/-- P29: all m_χ = 0 ⇒ M = (r(a) - r(b))/(2φ(q)) (StmtMzero). -/
theorem stmtMzero : StmtMzero := by
  intro q _ a b h0
  have e : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
      (χ a - χ b) * (mOrd χ : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun χ hχ => ?_
    rw [h0 χ (Finset.mem_filter.1 hχ).2]; simp
  have e2 : hayaniMC q a b
      = ((((rSq q a : ℝ) - (rSq q b : ℝ)) / (2 * (q.totient : ℝ)) : ℝ) : ℂ) := by
    unfold hayaniMC
    rw [e]; push_cast; ring
  unfold hayaniM
  rw [e2, Complex.ofReal_re]

open Classical in
/-- P30: M(q;a,b) is real (StmtMreal). -/
theorem stmtMreal : StmtMreal := by
  intro q _ a b ha hb
  obtain ⟨ua, rfl⟩ := ha
  obtain ⟨ub, rfl⟩ := hb
  have hconj : ∀ (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ),
      (starRingEnd ℂ) (χ (u : ZMod q)) = χ⁻¹ (u : ZMod q) := by
    intro χ u
    rw [MulChar.inv_apply_eq_inv' χ (u : ZMod q), Complex.inv_eq_conj]
    exact χ.unit_norm_eq_one u
  have hS : (starRingEnd ℂ) (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => χ ≠ 1), (χ (ua : ZMod q) - χ (ub : ZMod q)) * (mOrd χ : ℂ))
      = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        (χ (ua : ZMod q) - χ (ub : ZMod q)) * (mOrd χ : ℂ) := by
    rw [map_sum, Finset.sum_filter, Finset.sum_filter,
      ← Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q))]
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp only [Equiv.inv_apply, inv_eq_one, ne_eq, stmtOrdInv q χ]
    split_ifs with h <;> simp [hconj]
  have h : (starRingEnd ℂ) (hayaniMC q (ua : ZMod q) (ub : ZMod q)) = hayaniMC q ua ub := by
    unfold hayaniMC
    simp only [map_mul, map_add, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_natCast]
    rw [hS]
  exact Complex.conj_eq_iff_im.1 h

/-- P31: distinct invertible classes force q ≥ 3 (StmtQge3). -/
theorem stmtQge3 : StmtQge3 := by
  intro q _ a b ha hb hab
  by_contra h
  have hq : q = 1 ∨ q = 2 := by
    have := NeZero.pos q
    omega
  rcases hq with rfl | rfl
  · exact hab (Subsingleton.elim _ _)
  · revert a b
    decide

end ChebyshevBias.RaceQ

#print axioms ChebyshevBias.RaceQ.stmtOrthoPi
#print axioms ChebyshevBias.RaceQ.stmtRsq
#print axioms ChebyshevBias.RaceQ.stmtMcoef
#print axioms ChebyshevBias.RaceQ.stmtMsymm
#print axioms ChebyshevBias.RaceQ.stmtMzero
#print axioms ChebyshevBias.RaceQ.stmtMreal
#print axioms ChebyshevBias.RaceQ.stmtQge3
