/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
EF/OutZeta.lean — output of part B for ζ (interface statement `Iface.B_out_zeta`).

The sandwich core `Iface.B_sandwich` is applied with `ι = Unit`, `Z = zetaZeroConfig`, `b = 1`,
`Φ y = ψ(e^y)`, `Φs δ y = Re (smoothPsi 1 δ y)`; the pointwise bound is transferred from `y` to
`x = e^y ≥ 2` (for `x ∈ [2, e)` by boundedness of `ψ` on `[2, 3]`).
-/
import ChebyshevBias.Iface

set_option linter.all false

open MeasureTheory Filter Topology

noncomputable section

namespace ChebyshevBias
namespace OutZeta

/-- Transfer of a pointwise bound for `ψ(e^y) − e^y` (`y ≥ 1`) to `ψ(x) − x` (`x ≥ 2`). -/
lemma psi_bound_of_exp {C : ℝ}
    (h : ∀ y : ℝ, 1 ≤ y →
      |Chebyshev.psi (Real.exp y) - Real.exp y| ≤ C * Real.exp (3 * y / 4)) :
    ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ (|C| + Chebyshev.psi 3 + 3) * x ^ ((3:ℝ) / 4) := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have hpsi3 : 0 ≤ Chebyshev.psi 3 := Chebyshev.psi_nonneg 3
  have hxp : 1 ≤ x ^ ((3:ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
  have hC : 0 ≤ |C| * x ^ ((3:ℝ) / 4) := mul_nonneg (abs_nonneg C) (by linarith)
  have h4 : (Chebyshev.psi 3 + 3) * 1 ≤ (Chebyshev.psi 3 + 3) * x ^ ((3:ℝ) / 4) :=
    mul_le_mul_of_nonneg_left hxp (by linarith)
  by_cases hxe : Real.exp 1 ≤ x
  · have hy : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]; exact hxe
    have h1 := h (Real.log x) hy
    rw [Real.exp_log hx0] at h1
    have e1 : Real.exp (3 * Real.log x / 4) = x ^ ((3:ℝ) / 4) := by
      rw [Real.rpow_def_of_pos hx0]; congr 1; ring
    rw [e1] at h1
    have h2 : C * x ^ ((3:ℝ) / 4) ≤ |C| * x ^ ((3:ℝ) / 4) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    linarith
  · have hxe := not_le.1 hxe
    have hx3 : x ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hm : Chebyshev.psi x ≤ Chebyshev.psi 3 := Chebyshev.psi_mono hx3
    have hn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have h1 : |Chebyshev.psi x - x| ≤ Chebyshev.psi 3 + 3 := by
      rw [abs_le]; constructor <;> linarith
    linarith

end OutZeta

/-- **Output of part B for ζ**: under RH, `wintnerFun` is B²-approximable, has bounded unit-block
mean squares, and `ψ(x) − x = O(x^{3/4})`. -/
theorem out_zeta (hs : Iface.B_sandwich) (hef : Iface.B_smoothEF_zeta)
    (hsw : Iface.B_smoothPsi_sandwich) (hon : Iface.B_onLine_zeta)
    (hlc : Iface.B_localCount_zeta) : Iface.B_out_zeta := by
  intro hRH
  have honl : OnLine Zeta23.zetaZeroConfig := hon hRH
  have hlc' : LogLocalCount Zeta23.zetaZeroConfig := hlc
  have hef' : SmoothEF (fun _ => 1) Zeta23.zetaZeroConfig 1 := hef
  obtain ⟨C, hC⟩ := hef'
  have hsand : ∀ y δ : ℝ, 2 ≤ y → 0 < δ → δ ≤ 1 →
      (smoothPsi (fun _ => 1) δ (y - δ)).re ≤ Chebyshev.psi (Real.exp y) ∧
      Chebyshev.psi (Real.exp y) ≤ (smoothPsi (fun _ => 1) δ y).re := by
    intro y δ hy hδ hδ1
    have ha := (hsw (fun _ => 1) (fun _ => zero_le_one) (y - δ) δ hδ).2
    have hb := (hsw (fun _ => 1) (fun _ => zero_le_one) y δ hδ).1
    simp only [mul_one, Complex.ofReal_one, sub_add_cancel] at ha hb
    exact ⟨ha, hb⟩
  obtain ⟨h1, h2, C', h3⟩ := hs Unit (fun _ => Zeta23.zetaZeroConfig) (fun _ => 1)
    (fun _ => honl) (fun _ => hlc')
    (fun y => Chebyshev.psi (Real.exp y)) (fun δ y => (smoothPsi (fun _ => 1) δ y).re)
    (fun a b hab => Chebyshev.psi_mono (Real.exp_le_exp.2 hab))
    hsand
    (by
      refine ⟨C, fun y δ hy hδ hδ1 => ?_⟩
      obtain ⟨hsum, hbd⟩ := hC y δ hy hδ hδ1
      refine ⟨fun _ => hsum, ?_⟩
      rw [one_mul] at hbd
      have hre := Complex.abs_re_le_norm
        (smoothPsi (fun _ => 1) δ y - ((Real.exp y : ℂ) * omega δ 1
          - ∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zetaZeroConfig.mult ρ : ℂ) *
              (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ))))
      rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul] at hre
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
      exact hre.trans hbd)
  exact ⟨h1, h2, _, OutZeta.psi_bound_of_exp h3⟩

end ChebyshevBias
