/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RaceQ/GallagherG.lean — Gallagher wrappers for an arbitrary zero configuration: StmtF1G, StmtF2G, StmtF3G, StmtF2Gc,
measurable_SzeroG. Hypotheses: the Race4 interface statements StmtCoef, StmtB3, StmtB4, StmtL2. Helpers in namespace
ChebyshevBias.RaceQ.GallagherG.
-/
import Mathlib
import ChebyshevBias.RaceQ.Defs
import ChebyshevBias.Race4.Gallagher
import ChebyshevBias.Race4.LogDensity

set_option linter.all false

open MeasureTheory Filter Topology Real

namespace ChebyshevBias.RaceQ
open ChebyshevBias.Race4 Zeta23 Zeta23.ThmE ChebyshevBias.Race4.Gallagher

namespace GallagherG

/-- P6: SzeroG is the sum handled by Gallagher.core_F1/F2/F3. -/
theorem SzeroG_eq (Z : ZeroConfig) (y δ : ℝ) :
    SzeroG Z y δ = ∑' ρ : Z.carrier, Gallagher.term Z (fun ρ => aCoef (ρ : ℂ).im δ) y ρ := rfl

end GallagherG
open GallagherG

/-- P7a: F1 for every zero configuration with logarithmic local count. -/
theorem f1G (hC : StmtCoef) (hB3 : StmtB3) (hB4 : StmtB4) (hL2 : StmtL2) : StmtF1G := by
  intro Z hloc
  obtain ⟨Cc, hCc⟩ := hC
  obtain ⟨A₀, hA₀, hlocal⟩ := hloc
  obtain ⟨C₃, h3⟩ := hB3 Z A₀ hA₀ hlocal
  obtain ⟨C₄, h4⟩ := hB4 Z A₀ hA₀ hlocal
  obtain ⟨C, hCF⟩ := core_F1 Z hL2 (abs_nonneg Cc) (abs_nonneg C₃) (abs_nonneg C₄)
    (abs_B3 h3) (abs_B4 h4)
  exact ⟨C, fun Y hY δ hδ hδ1 =>
    hCF (fun ρ => aCoef (ρ : ℂ).im δ) (fun ρ => coef_bound1 hCc _ δ hδ) Y hY⟩

/-- P7b: F2. -/
theorem f2G (hC : StmtCoef) (hB3 : StmtB3) (hB4 : StmtB4) (hL2 : StmtL2) : StmtF2G := by
  intro Z hloc
  obtain ⟨Cc, hCc⟩ := hC
  obtain ⟨A₀, hA₀, hlocal⟩ := hloc
  obtain ⟨C₃, h3⟩ := hB3 Z A₀ hA₀ hlocal
  obtain ⟨C₄, h4⟩ := hB4 Z A₀ hA₀ hlocal
  obtain ⟨C, hCF⟩ := core_F2 Z hL2 (abs_nonneg Cc) (abs_nonneg C₃) (abs_nonneg C₄)
    (abs_B3 h3) (abs_B4 h4)
  exact ⟨C, fun Y hY δ hδ hδ1 =>
    hCF (fun ρ => aCoef (ρ : ℂ).im δ) (fun ρ => coef_bound1 hCc _ δ hδ) (Y : ℝ)⟩

/-- P7c: F3. -/
theorem f3G (hC : StmtCoef) (hB3 : StmtB3) : StmtF3G := by
  intro Z hloc
  obtain ⟨Cc, hCc⟩ := hC
  obtain ⟨A₀, hA₀, hlocal⟩ := hloc
  obtain ⟨C₃, h3⟩ := hB3 Z A₀ hA₀ hlocal
  obtain ⟨C, hCF⟩ := core_F3 Z (abs_nonneg Cc) (abs_nonneg Cc) (abs_nonneg C₃) (abs_B3 h3)
  exact ⟨C, fun y δ hδ hδ2 => hCF (fun ρ => aCoef (ρ : ℂ).im δ) δ hδ hδ2
    (fun ρ => coef_bound1 hCc _ δ hδ) (fun ρ => coef_bound2 hCc _ δ hδ) y⟩

/-- the zero sum of any zero configuration is a measurable function of y. -/
theorem measurable_SzeroG (Z : ZeroConfig) (δ : ℝ) : Measurable (fun y : ℝ => SzeroG Z y δ) := by
  have e : (fun y : ℝ => SzeroG Z y δ)
      = fun y : ℝ => ∑' ρ : Z.carrier, Gallagher.term Z (fun ρ => aCoef (ρ : ℂ).im δ) y ρ := rfl
  rw [e]
  by_cases hs : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * ‖aCoef (ρ : ℂ).im δ‖)
  · exact measurable_of_tendsto_metrizable
      (f := fun n y => ∑ k ∈ Finset.range n, Gallagher.Tk Z (fun ρ => aCoef (ρ : ℂ).im δ) k y)
      (fun n => (continuous_finsetSum _ fun k _ =>
        Gallagher.continuous_Tk Z (fun ρ => aCoef (ρ : ℂ).im δ) k).measurable)
      (tendsto_pi_nhds.2 fun y =>
        (Gallagher.hasSum_Tk Z (fun ρ => aCoef (ρ : ℂ).im δ) y hs).tendsto_sum_nat)
  · have h0 : (fun y : ℝ => ∑' ρ : Z.carrier,
          Gallagher.term Z (fun ρ => aCoef (ρ : ℂ).im δ) y ρ) = fun _ => 0 :=
      funext fun y => Gallagher.tsum_eq_zero_of_not Z _ y hs
    rw [h0]
    exact measurable_const

/-- F2Gc from F2G + F3G (Chebyshev on the window; Race4.LogDensity.cheb is generic). -/
theorem f2Gc (hF2 : StmtF2G) (hF3 : StmtF3G) : StmtF2Gc := by
  intro Z hZ
  obtain ⟨C2, h2⟩ := hF2 Z hZ
  obtain ⟨C3, h3⟩ := hF3 Z hZ
  refine ⟨C2, fun Y hY δ hδ hδ1 => ?_⟩
  have hl : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  refine ⟨Set.Ico (Y : ℝ) (Y + 1) ∩ {y | Real.log Y < ‖SzeroG Z y δ‖},
    measurableSet_Ico.inter (measurableSet_lt measurable_const (measurable_SzeroG Z δ).norm),
    Set.inter_subset_left, ?_, ?_⟩
  · have h := Race4.LogDensity.cheb (f := fun y => ‖SzeroG Z y δ‖) (measurable_SzeroG Z δ).norm
      (fun y => norm_nonneg _) (M := C3 * (Real.log (1 / δ)) ^ 2) (fun y => h3 y δ hδ hδ1)
      (h2 Y hY δ hδ (by linarith)) hl
    have hfin : volume (Set.Ico (Y : ℝ) (Y + 1) ∩ {y | Real.log Y < ‖SzeroG Z y δ‖}) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_left)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal h
  · intro y hy hyB
    by_contra hlt
    exact hyB ⟨hy, not_le.1 hlt⟩

/-! ### aliases: one theorem named stmt<Name> per statement -/

theorem stmtF1G (hC : StmtCoef) (hB3 : StmtB3) (hB4 : StmtB4) (hL2 : StmtL2) : StmtF1G :=
  f1G hC hB3 hB4 hL2
theorem stmtF2G (hC : StmtCoef) (hB3 : StmtB3) (hB4 : StmtB4) (hL2 : StmtL2) : StmtF2G :=
  f2G hC hB3 hB4 hL2
theorem stmtF3G (hC : StmtCoef) (hB3 : StmtB3) : StmtF3G := f3G hC hB3
theorem stmtF2Gc (hF2 : StmtF2G) (hF3 : StmtF3G) : StmtF2Gc := f2Gc hF2 hF3
/-- StmtF2Gc directly from the Race4 interface statements. -/
theorem stmtF2Gc' (hC : StmtCoef) (hB3 : StmtB3) (hB4 : StmtB4) (hL2 : StmtL2) : StmtF2Gc :=
  f2Gc (f2G hC hB3 hB4 hL2) (f3G hC hB3)

end ChebyshevBias.RaceQ

#print axioms ChebyshevBias.RaceQ.f1G
#print axioms ChebyshevBias.RaceQ.f2G
#print axioms ChebyshevBias.RaceQ.f3G
#print axioms ChebyshevBias.RaceQ.f2Gc
#print axioms ChebyshevBias.RaceQ.measurable_SzeroG
#print axioms ChebyshevBias.RaceQ.stmtF1G
#print axioms ChebyshevBias.RaceQ.stmtF2G
#print axioms ChebyshevBias.RaceQ.stmtF3G
#print axioms ChebyshevBias.RaceQ.stmtF2Gc
#print axioms ChebyshevBias.RaceQ.stmtF2Gc'
