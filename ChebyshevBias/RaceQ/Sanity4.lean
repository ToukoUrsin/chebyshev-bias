/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RaceQ/Sanity4.lean — the general statements specialize to Race4 at q = 4: San4Char, San4GRH, San4R, San4M, San4M',
San4A, San4B, San4B', San4C, San4Z. No hypotheses. Helpers in namespace ChebyshevBias.RaceQ.Sanity4.
-/
import Mathlib
import ChebyshevBias.RaceQ.Defs
import ChebyshevBias.RaceQ.Ortho
import ChebyshevBias.Race4.Chi4

set_option linter.all false

open MeasureTheory Filter Topology Real

namespace ChebyshevBias.RaceQ
open ChebyshevBias.Race4 Zeta23 Zeta23.ThmE

namespace Sanity4

/-- P8: at q = 4 the generic objects are the Race4 ones, by rfl. -/
theorem szero4 (hprim : chi4.IsPrimitive) (y δ : ℝ) :
    Szero hprim y δ = SzeroG (ZL chi4 (by norm_num) hprim) y δ := rfl
theorem piSm4 (y δ : ℝ) : PiSm y δ = PiSmG chi4 y δ := rfl

/-- P14: q = 4. -/
theorem grh4 (h : GRHmod 4) : GRHchi4 := h chi4 chi4_ne_one
theorem mOrd_chi4 : mOrd chi4 = 0 := by
  unfold mOrd analyticOrderNatAt
  rw [analyticOrderAt_chi4_half]; rfl

theorem rsq41 : rSq 4 1 = 2 := by decide
theorem rsq43 : rSq 4 3 = 0 := by decide

end Sanity4
open Sanity4

theorem san4Char : San4Char := by
  intro χ hχ
  have hu : ∀ a : (ZMod 4)ˣ, a = 1 ∨ a = -1 := by decide
  have hsq : χ (((-1 : (ZMod 4)ˣ)) : ZMod 4) ^ 2 = 1 := by
    rw [← map_pow]; simp
  have hm : χ (((-1 : (ZMod 4)ˣ)) : ZMod 4) = -1 := by
    rcases eq_or_eq_neg_of_sq_eq_sq (χ (((-1 : (ZMod 4)ˣ)) : ZMod 4)) (1 : ℂ) (by rw [hsq, one_pow]) with h | h
    · exfalso
      apply hχ
      apply MulChar.ext
      intro a
      rcases hu a with rfl | rfl
      · simp
      · rw [h, MulChar.one_apply_coe]
    · exact h
  apply MulChar.ext
  intro a
  rcases hu a with rfl | rfl
  · simp
  · have h3 : (((-1 : (ZMod 4)ˣ)) : ZMod 4) = 3 := by decide
    rw [hm, h3]; simp [chi4]

/-- GRHmod 4 ⇔ GRHchi4 (San4GRH). -/
theorem san4GRH : San4GRH :=
  ⟨fun h => h chi4 chi4_ne_one, fun h χ hχ => by rw [san4Char χ hχ]; exact h⟩
theorem san4R : San4R := ⟨rsq41, rsq43⟩

namespace Sanity4

/-- P33: M(4;3,1) = -1/2 (San4M', San4M). -/
theorem hayaniM_431 : hayaniM 4 3 1 = -(1 / 2) := by
  have h := stmtMzero 4 3 1 (fun χ hχ => by rw [san4Char χ hχ]; exact mOrd_chi4)
  rw [h, rsq43, rsq41, show Nat.totient 4 = 2 from by decide]
  norm_num

end Sanity4
open Sanity4

theorem san4M' : San4M' := hayaniM_431
theorem san4M : San4M := by
  unfold San4M
  rw [hayaniM_431, mOrd_chi4]; norm_num

namespace Sanity4

theorem grhpair4 (h : GRHchi4) : GRHpair 4 3 1 := by
  intro χ hne
  have hχ : χ ≠ 1 := by
    rintro rfl
    exact hne (by rw [MulChar.one_apply (by decide), MulChar.one_apply (by decide)])
  rw [san4Char χ hχ]
  exact h

end Sanity4
open Sanity4

/-- P34: the general statements specialize to the Race4 statements. -/
theorem san4B : San4B := by
  intro hN hGRH
  obtain ⟨C, hC⟩ := hN 4 (by norm_num) 3 1 (by decide) (by decide) (by decide) (san4GRH.2 hGRH)
  refine ⟨C, fun ε hε => ?_⟩
  have h := hC ε hε
  unfold hayaniSetQ at h
  rw [hayaniM_431] at h
  exact h

theorem san4B' : San4B' := by
  intro hN hGRH
  obtain ⟨C, -, -, K, hK, hlog⟩ :=
    hN 4 (by norm_num) 3 1 (by decide) (by decide) (by decide) (san4GRH.2 hGRH)
  refine ⟨C, K, hK, ?_⟩
  unfold hayaniLogSetQ at hlog
  rw [hayaniM_431] at hlog
  exact hlog

theorem san4C : San4C := by
  intro hR hGRH
  exact hR 4 (by norm_num) 3 1 (by decide) (by decide) (san4GRH.2 hGRH)
    (fun χ hχ => by rw [san4Char χ hχ]; exact mOrd_chi4) (by rw [rsq43, rsq41]; norm_num)

theorem san4A : San4A := by
  intro hA hGRH
  obtain ⟨c, K, hc⟩ := hA 4 3 1 (by decide) (by decide) (grhpair4 hGRH)
  refine ⟨c, K, ?_⟩
  have e : errSetQ 4 3 1 c K = errSet c K := by
    unfold errSetQ errSet
    rw [hayaniM_431]
    ext x
    simp only [Set.mem_setOf_eq]
    rw [show piHalf x 4 3 - piHalf x 4 1 + -(1 / 2) * Real.log (Real.log x) - c
      = piHalf x 4 3 - piHalf x 4 1 - 1 / 2 * Real.log (Real.log x) - c from by ring]
  rw [← e]
  exact hc

theorem san4Z : San4Z := by
  intro hprim y δ
  refine ⟨rfl, rfl, ?_⟩
  unfold PiChi PiChiG
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : chi4 (n : ZMod 4) = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := by simp [chi4]
  rw [h]
  push_cast
  ring

end ChebyshevBias.RaceQ

#print axioms ChebyshevBias.RaceQ.san4Char
#print axioms ChebyshevBias.RaceQ.san4GRH
#print axioms ChebyshevBias.RaceQ.san4R
#print axioms ChebyshevBias.RaceQ.san4M
#print axioms ChebyshevBias.RaceQ.san4M'
#print axioms ChebyshevBias.RaceQ.san4A
#print axioms ChebyshevBias.RaceQ.san4B
#print axioms ChebyshevBias.RaceQ.san4B'
#print axioms ChebyshevBias.RaceQ.san4C
#print axioms ChebyshevBias.RaceQ.san4Z
