/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Assembly.lean — plugs the files together.
Everything here is still conditional on RH / GRH as explicit hypotheses and on the sandwich lemma
`Iface.B_sandwich`, passed as a hypothesis so that this file does not depend on which proof of it is used.
-/
import ChebyshevBias.Iface
import ChebyshevBias.Abstract.B2R
import ChebyshevBias.EF.Cutoffs
import ChebyshevBias.EF.FT
import ChebyshevBias.EF.GammaTermB
import ChebyshevBias.EF.ZeroSums
import ChebyshevBias.EF.SmoothZeta
import ChebyshevBias.EF.SmoothChi
import ChebyshevBias.EF.BlockL2A
import ChebyshevBias.EF.OutZeta
import ChebyshevBias.Wintner
import ChebyshevBias.Arith.Characters
import ChebyshevBias.Arith.OutMod
import ChebyshevBias.Arith.PrimePowers
import ChebyshevBias.Arith.Abel
import ChebyshevBias.Arith.Reduction
import ChebyshevBias.RubinsteinSarnak

set_option linter.all false

open MeasureTheory Filter Topology

namespace ChebyshevBias.Assembly

theorem gammaTerm_bound : Iface.B_gammaTerm_bound := b_gammaTerm_bound testK_smooth

theorem smoothEF_zeta' : Iface.B_smoothEF_zeta :=
  smoothEF_zeta testK_smooth paperFT_testK omega_bounds gammaTerm_bound

theorem smoothEF_chi' : Iface.B_smoothEF_chi :=
  smoothEF_chi testK_smooth paperFT_testK omega_bounds gammaTerm_bound

theorem out_zeta' (hs : Iface.B_sandwich) : Iface.B_out_zeta :=
  out_zeta hs smoothEF_zeta' smoothPsi_sandwich B_onLine_zeta B_localCount_zeta

theorem out_mod' (hs : Iface.B_sandwich) : Iface.B_out_mod :=
  out_mod hs smoothEF_zeta' smoothEF_chi' c_orthogonality c_imprimitive smoothPsi_sandwich
    B_onLine_zeta B_onLine_chi B_rh_of_grh B_localCount_zeta B_localCount_chi

theorem reduction' (hs : Iface.B_sandwich) : Iface.C_reduction :=
  reduction (out_mod' hs) (out_zeta' hs) c_theta_psi c_abel B_rh_of_grh

/-- Wintner, conditional form. -/
theorem wintner_of_RH' (hs : Iface.B_sandwich) (hRH : RiemannHypothesis) :
    ∃ μ : ProbabilityMeasure ℝ, HasLimitingDistribution wintnerFun μ :=
  wintner_of_RH (out_zeta' hs) hRH

/-- Wintner, logarithmic form, conditional form. -/
theorem wintner_log_of_RH' (hs : Iface.B_sandwich) (hRH : RiemannHypothesis) :
    ∃ μ : ProbabilityMeasure ℝ,
      HasLimitingLogDistribution (fun x : ℝ => (Chebyshev.psi x - x) / Real.sqrt x) μ :=
  wintner_log_of_RH (out_zeta' hs) hRH

/-- Rubinstein–Sarnak Theorem 1.1, conditional form. -/
theorem rs_of_GRH' (hs : Iface.B_sandwich) (hGRH : PrimitiveDirichletLZerosOnLine)
    (q : ℕ) [NeZero q] (r : ℕ) (a : Fin r → ZMod q) (ha : ∀ i, IsUnit (a i)) :
    ∃ μ : ProbabilityMeasure (Fin r → ℝ), HasLimitingLogDistribution (raceVector q a) μ :=
  rs_of_GRH (out_mod' hs) (out_zeta' hs) (reduction' hs) B_rh_of_grh
    a_b2_components a_b2R_sub a_b2R_add_const a_perturb a_log_iff hGRH q r a ha

end ChebyshevBias.Assembly
