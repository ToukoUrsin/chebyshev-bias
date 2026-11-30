/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RubinsteinSarnak.lean — assembly of the Rubinstein–Sarnak limiting logarithmic distribution
(Rubinstein–Sarnak 1994, Thm 1.1) from the interface statements.

Main results (namespace ChebyshevBias):
* rs_of_GRH              : Iface.RS_of_GRH from B_out_mod, B_out_zeta, C_reduction, B_rh_of_grh and the
                           abstract statements A_b2_components, A_b2R_sub, A_b2R_add_const, A_perturb,
                           A_log_iff (Theorem A itself is used as proved in Abstract/LimitB.lean).
* rubinstein_sarnak_nat  : the same in Rubinstein–Sarnak's own shape (natural numbers coprime to q).
-/
import ChebyshevBias.Iface
import ChebyshevBias.Abstract.LimitB

set_option linter.all false

open MeasureTheory Filter Topology

namespace ChebyshevBias
namespace RubinsteinSarnak

/-- `ψ(x; q, a)` is monotone in `x`. -/
lemma psiMod_mono (q : ℕ) (a : ZMod q) : Monotone (psiMod q a) := by
  intro x y hxy
  unfold psiMod
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy))
  · intro n _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

/-- `y ↦ e^{-y/2}(Φ(y) − e^y)` is measurable for monotone `Φ`. -/
lemma measurable_aux {Φ : ℝ → ℝ} (hΦ : Monotone Φ) :
    Measurable (fun y : ℝ => Real.exp (-y / 2) * (Φ y - Real.exp y)) := by
  have h1 : Measurable (fun y : ℝ => Real.exp (-y / 2)) :=
    Real.measurable_exp.comp (measurable_neg.div_const 2)
  exact h1.mul (hΦ.measurable.sub Real.measurable_exp)

/-- `y ↦ e^{-y/2}(Φ(y) − e^y)` is bounded on `[0, Y]` for monotone `Φ`. -/
lemma locBdd_aux {Φ : ℝ → ℝ} (hΦ : Monotone Φ) (Y : ℝ) :
    ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, |Real.exp (-y / 2) * (Φ y - Real.exp y)| ≤ C := by
  refine ⟨|Φ 0| + |Φ Y| + Real.exp Y, fun y hy => ?_⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-y / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hy.1])
  have h2 : |Φ y - Real.exp y| ≤ |Φ 0| + |Φ Y| + Real.exp Y := by
    have a1 := hΦ hy.1
    have a2 := hΦ hy.2
    have a3 := Real.exp_le_exp.2 hy.2
    have a4 := Real.exp_pos y
    rw [abs_le]
    constructor <;>
      linarith [abs_nonneg (Φ 0), neg_abs_le (Φ 0), le_abs_self (Φ Y), abs_nonneg (Φ Y)]
  calc Real.exp (-y / 2) * |Φ y - Real.exp y|
      ≤ 1 * (|Φ 0| + |Φ Y| + Real.exp Y) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = |Φ 0| + |Φ Y| + Real.exp Y := one_mul _

lemma psiModE_mono_aux (q : ℕ) (a : ZMod q) :
    Monotone (fun y : ℝ => (q.totient : ℝ) * psiMod q a (Real.exp y)) :=
  fun x y h => mul_le_mul_of_nonneg_left (psiMod_mono q a (Real.exp_le_exp.2 h)) (Nat.cast_nonneg _)

lemma psi_exp_mono : Monotone (fun y : ℝ => Chebyshev.psi (Real.exp y)) :=
  fun x y h => Chebyshev.psi_mono (Real.exp_le_exp.2 h)

/-- `psiModE q a` is measurable. -/
lemma measurable_psiModE (q : ℕ) (a : ZMod q) : Measurable (psiModE q a) :=
  measurable_aux (psiModE_mono_aux q a)

/-- `psiModE q a` is bounded on every `[0, Y]`. -/
lemma locBdd_psiModE (q : ℕ) (a : ZMod q) (Y : ℝ) :
    ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, |psiModE q a y| ≤ C :=
  locBdd_aux (psiModE_mono_aux q a) Y

/-- `wintnerFun` is measurable. -/
lemma measurable_wintnerFun : Measurable wintnerFun :=
  measurable_aux psi_exp_mono

/-- `wintnerFun` is bounded on every `[0, Y]`. -/
lemma locBdd_wintnerFun (Y : ℝ) :
    ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, |wintnerFun y| ≤ C :=
  locBdd_aux psi_exp_mono Y

/-- The Rubinstein–Sarnak vector is measurable (for any classes `a`). -/
lemma measurable_raceVector (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) : Measurable (raceVector q a) := by
  refine measurable_pi_iff.2 fun i => ?_
  have hm1 : Measurable (fun x : ℝ => (primeCountingMod x q (a i) : ℝ)) :=
    (measurable_from_nat (f := fun n : ℕ => (Nat.primeCountingMod n q (a i) : ℝ))).comp
      Nat.measurable_floor
  have hm2 : Measurable (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) :=
    (measurable_from_nat (f := fun n : ℕ => (Nat.primeCounting n : ℝ))).comp Nat.measurable_floor
  exact (Real.measurable_log.div Real.continuous_sqrt.measurable).mul ((hm1.const_mul _).sub hm2)

/-- The explicit-formula vector: `G(y)_i = psiModE q (a i) y − wintnerFun y − (sqrtCount q (a i) − 1)`. -/
noncomputable def gVec (q : ℕ) [NeZero q] {r : ℕ} (a : Fin r → ZMod q) (y : ℝ) : Fin r → ℝ :=
  fun i => psiModE q (a i) y - wintnerFun y - ((sqrtCount q (a i) : ℝ) - 1)

lemma measurable_gVec_apply (q : ℕ) [NeZero q] {r : ℕ} (a : Fin r → ZMod q) (i : Fin r) :
    Measurable (fun y => gVec q a y i) :=
  ((measurable_psiModE q (a i)).sub measurable_wintnerFun).sub measurable_const

lemma measurable_gVec (q : ℕ) [NeZero q] {r : ℕ} (a : Fin r → ZMod q) : Measurable (gVec q a) :=
  measurable_pi_iff.2 fun i => measurable_gVec_apply q a i

lemma locBdd_gVec_apply (q : ℕ) [NeZero q] {r : ℕ} (a : Fin r → ZMod q) (i : Fin r) (Y : ℝ) :
    ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, |gVec q a y i| ≤ C := by
  obtain ⟨C1, h1⟩ := locBdd_psiModE q (a i) Y
  obtain ⟨C2, h2⟩ := locBdd_wintnerFun Y
  refine ⟨C1 + C2 + |(sqrtCount q (a i) : ℝ) - 1|, fun y hy => ?_⟩
  have b1 := abs_le.1 (h1 y hy)
  have b2 := abs_le.1 (h2 y hy)
  have b3 := abs_le.1 (le_refl |(sqrtCount q (a i) : ℝ) - 1|)
  show |psiModE q (a i) y - wintnerFun y - ((sqrtCount q (a i) : ℝ) - 1)| ≤ _
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

lemma locBdd_gVec (q : ℕ) [NeZero q] {r : ℕ} (a : Fin r → ZMod q) (Y : ℝ) :
    ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖gVec q a y‖ ≤ C := by
  choose C hC using fun i => locBdd_gVec_apply q a i Y
  refine ⟨∑ i, |C i|, fun y hy => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  calc |gVec q a y i| ≤ C i := hC i y hy
    _ ≤ |C i| := le_abs_self _
    _ ≤ ∑ j, |C j| :=
      Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

end RubinsteinSarnak

open RubinsteinSarnak in
/-- **Rubinstein–Sarnak 1994, Theorem 1.1** (conditional form `Iface.RS_of_GRH`): under GRH for
primitive Dirichlet characters, for every modulus `q ≥ 1` and reduced classes `a₁, …, a_r` mod `q`
the vector `(log x/√x)·(φ(q)·π(x; q, a_i) − π(x))_i` has a limiting logarithmic distribution.
No linear-independence hypothesis. -/
theorem rs_of_GRH (hm : Iface.B_out_mod) (hz : Iface.B_out_zeta) (hred : Iface.C_reduction)
    (hrh : Iface.B_rh_of_grh) (h1 : Iface.A_b2_components) (h2 : Iface.A_b2R_sub)
    (h3 : Iface.A_b2R_add_const) (h4 : Iface.A_perturb) (h5 : Iface.A_log_iff) :
    Iface.RS_of_GRH := by
  unfold Iface.RS_of_GRH
  intro hGRH q _ r a ha
  have hW : B2ApproxR wintnerFun := (hz (hrh hGRH)).1
  -- components of G are B²-approximable
  have hcomp : ∀ i, B2ApproxR (fun y => gVec q a y i) := by
    intro i
    have hP : B2ApproxR (psiModE q (a i)) := (hm hGRH q (a i) (ha i)).1
    have hsub : B2ApproxR (fun y => psiModE q (a i) y - wintnerFun y) :=
      h2 (psiModE q (a i)) wintnerFun (measurable_psiModE q (a i)) measurable_wintnerFun
        (locBdd_psiModE q (a i)) locBdd_wintnerFun hP hW
    have hfun : (fun y => gVec q a y i)
        = (fun y => (psiModE q (a i) y - wintnerFun y) + (-((sqrtCount q (a i) : ℝ) - 1))) := by
      funext y
      simp only [gVec]
      ring
    rw [hfun]
    exact h3 _ _ hsub
  have hB2 : B2Approx (gVec q a) :=
    h1 r (gVec q a) (measurable_gVec_apply q a) (locBdd_gVec_apply q a) hcomp
  -- Theorem A
  obtain ⟨μ, hμ⟩ := hasLimitingDistribution_of_b2Approx (measurable_gVec q a) (locBdd_gVec q a) hB2
  refine ⟨μ, ?_⟩
  have hRm : Measurable (raceVector q a) := measurable_raceVector q a
  -- perturbation
  have htend : Tendsto (fun y => raceVector q a (Real.exp y) - gVec q a y) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    exact hred hGRH q (a i) (ha i)
  have hE : HasLimitingDistribution (fun y => raceVector q a (Real.exp y)) μ :=
    h4 r (gVec q a) (fun y => raceVector q a (Real.exp y)) μ (measurable_gVec q a)
      (hRm.comp Real.measurable_exp) hμ htend
  exact (h5 r (raceVector q a) μ hRm).2 hE

/-- **Rubinstein–Sarnak 1994, Theorem 1.1** in the paper's own shape: for `q ≥ 1` and natural numbers
`a₁, …, a_r` coprime to `q` (distinct or not), the vector
`(log x/√x)·(φ(q)·π(x; q, a_i) − π(x))_i` has a limiting logarithmic distribution, under GRH. -/
theorem rubinstein_sarnak_nat (hRS : Iface.RS_of_GRH) (hGRH : PrimitiveDirichletLZerosOnLine)
    (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (a : Fin r → ℕ) (ha : ∀ i, (a i).Coprime q) :
    ∃ μ : ProbabilityMeasure (Fin r → ℝ),
      HasLimitingLogDistribution (raceVector q (fun i => ((a i : ℕ) : ZMod q))) μ := by
  haveI : NeZero q := ⟨by omega⟩
  exact hRS hGRH q r (fun i => ((a i : ℕ) : ZMod q))
    (fun i => (ZMod.isUnit_iff_coprime (a i) q).2 (ha i))

end ChebyshevBias
