/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Arith/OutMod.lean — output of part B for a reduced residue class mod q (interface statement
Iface.B_out_mod), from the sandwich core applied to all Dirichlet characters mod q.
-/
import ChebyshevBias.Iface

set_option linter.all false

open MeasureTheory Filter Topology

noncomputable section

namespace ChebyshevBias.OutMod

lemma condNeZero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : NeZero χ.conductor :=
  ⟨DirichletCharacter.conductor_ne_zero (χ := χ)⟩

attribute [local instance] condNeZero

lemma one_lt_cond {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : ¬ χ.conductor = 1) :
    1 < χ.conductor :=
  lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr (DirichletCharacter.conductor_ne_zero (χ := χ)))
    (Ne.symm h)

/-- The zero configuration attached to a character mod q: the zeros of ζ for the trivial
character (conductor 1), the zeros of L(s, χ*) for the primitive character χ* inducing χ
otherwise. -/
def Zc {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Zeta23.ZeroConfig :=
  if h : χ.conductor = 1 then Zeta23.zetaZeroConfig
  else Zeta23.ThmE.LZeros (Zeta23.ThmE.LSeam_of (one_lt_cond χ h)
    (DirichletCharacter.primitiveCharacter_isPrimitive (χ := χ)))

/-- pole weight: 1 for the trivial character, 0 otherwise -/
def mc {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ := if χ.conductor = 1 then 1 else 0

lemma Zc_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : χ.conductor = 1) :
    Zc χ = Zeta23.zetaZeroConfig := by
  unfold Zc; exact dif_pos h

lemma Zc_neg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : ¬ χ.conductor = 1) :
    Zc χ = Zeta23.ThmE.LZeros (Zeta23.ThmE.LSeam_of (one_lt_cond χ h)
      (DirichletCharacter.primitiveCharacter_isPrimitive (χ := χ))) := by
  unfold Zc; exact dif_neg h

lemma char_mod_one (n : ℕ) (hn : n = 1) (ψ : DirichletCharacter ℂ n) (x : ZMod n) : ψ x = 1 := by
  subst hn
  have : x = 1 := Subsingleton.elim _ _
  rw [this, map_one]

lemma onLine_Zc (honz : Iface.B_onLine_zeta) (honc : Iface.B_onLine_chi) (hrh : Iface.B_rh_of_grh)
    (hGRH : PrimitiveDirichletLZerosOnLine) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    OnLine (Zc χ) := by
  by_cases h : χ.conductor = 1
  · rw [Zc_pos χ h]; exact honz (hrh hGRH)
  · rw [Zc_neg χ h]
    exact honc hGRH χ.conductor χ.primitiveCharacter (one_lt_cond χ h)
      (DirichletCharacter.primitiveCharacter_isPrimitive (χ := χ))

lemma localCount_Zc (hlz : Iface.B_localCount_zeta) (hlc : Iface.B_localCount_chi)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : LogLocalCount (Zc χ) := by
  by_cases h : χ.conductor = 1
  · rw [Zc_pos χ h]; exact hlz
  · rw [Zc_neg χ h]
    exact hlc χ.conductor χ.primitiveCharacter (one_lt_cond χ h)
      (DirichletCharacter.primitiveCharacter_isPrimitive (χ := χ))

lemma norm_shift {A B T : ℂ} {e1 e2 : ℝ} (h1 : ‖A - B‖ ≤ e1) (h2 : ‖B - T‖ ≤ e2) :
    ‖A - T‖ ≤ e1 + e2 := by
  calc ‖A - T‖ = ‖(A - B) + (B - T)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖A - B‖ + ‖B - T‖ := norm_add_le _ _
    _ ≤ e1 + e2 := add_le_add h1 h2

lemma two_y_le {y : ℝ} (hy : 1 ≤ y) : y + 1 ≤ 2 * (Real.exp (y / 2) / y + y) := by
  have : 0 ≤ Real.exp (y / 2) / y := by positivity
  linarith

/-- Smoothed explicit formula for every character mod q (primitive or not), with the zeros of
the inducing primitive character. -/
lemma smoothEF_char (hz : Iface.B_smoothEF_zeta) (hc : Iface.B_smoothEF_chi)
    (hi : Iface.C_imprimitive) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    SmoothEF (fun n : ℕ => χ (n : ZMod q)) (Zc χ) (mc χ) := by
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
  by_cases h : χ.conductor = 1
  · have hm : mc χ = 1 := if_pos h
    rw [Zc_pos χ h, hm]
    obtain ⟨C, hC⟩ := hz
    refine ⟨C + 2 * q, fun y δ hy hδ hδ1 => ?_⟩
    obtain ⟨hsum, hb⟩ := hC y δ hy hδ hδ1
    refine ⟨hsum, ?_⟩
    have himp := hi q χ δ y hδ hδ1 hy
    have hprim : (fun n : ℕ => χ.primitiveCharacter (n : ZMod χ.conductor)) = fun _ => (1:ℂ) :=
      funext fun n => char_mod_one _ h _ _
    rw [hprim] at himp
    have h2 := mul_le_mul_of_nonneg_left (two_y_le hy) hq0
    exact (norm_shift himp hb).trans (by linarith)
  · have hm : mc χ = 0 := if_neg h
    rw [Zc_neg χ h, hm]
    obtain ⟨C, hC⟩ := hc χ.conductor χ.primitiveCharacter (one_lt_cond χ h)
      (DirichletCharacter.primitiveCharacter_isPrimitive (χ := χ))
    refine ⟨C + 2 * q, fun y δ hy hδ hδ1 => ?_⟩
    obtain ⟨hsum, hb⟩ := hC y δ hy hδ hδ1
    refine ⟨hsum, ?_⟩
    have himp := hi q χ δ y hδ hδ1 hy
    have h2 := mul_le_mul_of_nonneg_left (two_y_le hy) hq0
    exact (norm_shift himp hb).trans (by linarith)

lemma mc_one {q : ℕ} [NeZero q] : mc (1 : DirichletCharacter ℂ q) = 1 :=
  if_pos ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := (1 : DirichletCharacter ℂ q))).mp rfl)

lemma mc_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : χ ≠ 1) : mc χ = 0 :=
  if_neg (fun hc => h ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mpr hc))

lemma sum_b_mc {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * mc χ = 1 := by
  rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
  · rw [mc_one, mul_one]
    obtain ⟨u, rfl⟩ := ha
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe _
  · intro χ _ hχ
    rw [mc_ne_one χ hχ, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Linear-algebra core: combine the per-character explicit formulas with orthogonality. -/
lemma combine {ι : Type} [Fintype ι] (b m P S : ι → ℂ) (C : ι → ℝ) (φ ey E : ℝ) (Pind W : ℂ)
    (hE : 0 ≤ E) (hb : ∀ j, ‖b j‖ ≤ 1) (hbm : ∑ j, b j * m j = 1)
    (horth : (φ : ℂ) * Pind = ∑ j, b j * P j)
    (hC : ∀ j, ‖P j - (m j * (ey : ℂ) * W - S j)‖ ≤ C j * E) :
    |φ * Pind.re - (ey * W.re - (∑ j, b j * S j).re)| ≤ (∑ j, |C j|) * E := by
  have h3 : ∑ j, b j * (m j * (ey : ℂ) * W) = (ey : ℂ) * W := by
    calc ∑ j, b j * (m j * (ey : ℂ) * W) = (∑ j, b j * m j) * ((ey : ℂ) * W) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = (ey : ℂ) * W := by rw [hbm, one_mul]
  have h1 : (φ : ℂ) * Pind - ((ey : ℂ) * W - ∑ j, b j * S j)
      = ∑ j, b j * (P j - (m j * (ey : ℂ) * W - S j)) := by
    rw [horth]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h3]
  have h2 : φ * Pind.re - (ey * W.re - (∑ j, b j * S j).re)
      = ((φ : ℂ) * Pind - ((ey : ℂ) * W - ∑ j, b j * S j)).re := by
    simp only [Complex.sub_re, Complex.re_ofReal_mul]
  rw [h2, h1]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  calc ‖b j‖ * ‖P j - (m j * (ey : ℂ) * W - S j)‖ ≤ 1 * (C j * E) :=
        mul_le_mul (hb j) (hC j) (norm_nonneg _) zero_le_one
    _ ≤ |C j| * E := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hE

lemma psiMod_nonneg (q : ℕ) (a : ZMod q) (x : ℝ) : 0 ≤ psiMod q a x := by
  unfold psiMod
  exact Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma psiMod_mono (q : ℕ) (a : ZMod q) : Monotone (psiMod q a) := by
  intro x y hxy
  unfold psiMod
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.filter_subset_filter
    exact Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)
  · intros; exact ArithmeticFunction.vonMangoldt_nonneg

lemma psiMod_eq (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiMod q a x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      ArithmeticFunction.vonMangoldt n * (if (n : ZMod q) = a then (1:ℝ) else 0) := by
  unfold psiMod
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

/-- Φ(y) = φ(q)·ψ(e^y; q, a) -/
def PhiM (q : ℕ) (a : ZMod q) (y : ℝ) : ℝ := (q.totient : ℝ) * psiMod q a (Real.exp y)

/-- the smoothed Φ -/
def PhiS (q : ℕ) (a : ZMod q) (δ y : ℝ) : ℝ :=
  (q.totient : ℝ) * (smoothPsi (fun n : ℕ => if (n : ZMod q) = a then (1:ℂ) else 0) δ y).re

lemma sandwich_ind (hsw : Iface.B_smoothPsi_sandwich) (q : ℕ) (a : ZMod q) (y δ : ℝ) (hδ : 0 < δ) :
    psiMod q a (Real.exp y)
      ≤ (smoothPsi (fun n : ℕ => if (n : ZMod q) = a then (1:ℂ) else 0) δ y).re ∧
    (smoothPsi (fun n : ℕ => if (n : ZMod q) = a then (1:ℂ) else 0) δ y).re
      ≤ psiMod q a (Real.exp (y + δ)) := by
  have h := hsw (fun n : ℕ => if (n : ZMod q) = a then (1:ℝ) else 0)
    (fun n => by split_ifs <;> norm_num) y δ hδ
  have e : smoothPsi (fun n : ℕ => if (n : ZMod q) = a then (1:ℂ) else 0) δ y
      = smoothPsi (fun n : ℕ => (((if (n : ZMod q) = a then (1:ℝ) else 0 : ℝ)) : ℂ)) δ y := by
    congr 1; funext n; split_ifs <;> simp
  rw [e, psiMod_eq, psiMod_eq]
  exact h

end ChebyshevBias.OutMod

namespace ChebyshevBias

open OutMod

attribute [local instance] OutMod.condNeZero

/-- Iface.B_out_mod from the sandwich core, the smoothed explicit formulas, orthogonality and the
imprimitive correction. -/
theorem out_mod (hs : Iface.B_sandwich) (hz : Iface.B_smoothEF_zeta) (hc : Iface.B_smoothEF_chi)
    (ho : Iface.C_orthogonality) (hi : Iface.C_imprimitive) (hsw : Iface.B_smoothPsi_sandwich)
    (honz : Iface.B_onLine_zeta) (honc : Iface.B_onLine_chi) (hrh : Iface.B_rh_of_grh)
    (hlz : Iface.B_localCount_zeta) (hlc : Iface.B_localCount_chi) : Iface.B_out_mod := by
  unfold Iface.B_out_mod
  intro hGRH q _ a ha
  have hφ : (0:ℝ) ≤ q.totient := Nat.cast_nonneg _
  have hmono : Monotone (PhiM q a) := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_left (psiMod_mono q a (Real.exp_le_exp.mpr hxy)) hφ
  have hsand : ∀ y δ : ℝ, 2 ≤ y → 0 < δ → δ ≤ 1 →
      PhiS q a δ (y - δ) ≤ PhiM q a y ∧ PhiM q a y ≤ PhiS q a δ y := by
    intro y δ _ hδ _
    have h1 := (sandwich_ind hsw q a (y - δ) δ hδ).2
    rw [sub_add_cancel] at h1
    have h2 := (sandwich_ind hsw q a y δ hδ).1
    exact ⟨mul_le_mul_of_nonneg_left h1 hφ, mul_le_mul_of_nonneg_left h2 hφ⟩
  have hef : ∃ C : ℝ, ∀ y δ : ℝ, 1 ≤ y → 0 < δ → δ ≤ 1 →
      (∀ χ : DirichletCharacter ℂ q, Summable (fun ρ : (Zc χ).carrier =>
        ((Zc χ).mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ)))) ∧
      |PhiS q a δ y - (Real.exp y * (omega δ 1).re - (∑ χ : DirichletCharacter ℂ q,
          χ a⁻¹ * ∑' ρ : (Zc χ).carrier,
            ((Zc χ).mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ))).re)|
        ≤ C * (Real.exp (y / 2) / y + y) := by
    have hEF : ∀ χ : DirichletCharacter ℂ q,
        SmoothEF (fun n : ℕ => χ (n : ZMod q)) (Zc χ) (mc χ) :=
      fun χ => smoothEF_char hz hc hi χ
    unfold SmoothEF at hEF
    choose C hC using hEF
    refine ⟨∑ χ, |C χ|, fun y δ hy hδ hδ1 => ⟨fun χ => (hC χ y δ hy hδ hδ1).1, ?_⟩⟩
    have hE : 0 ≤ Real.exp (y / 2) / y + y := by positivity
    unfold PhiS
    exact combine (fun χ : DirichletCharacter ℂ q => χ a⁻¹) mc _ _ C _ _ _ _ _ hE
      (fun χ => χ.norm_le_one _) (sum_b_mc ha) (ho q a ha δ y)
      (fun χ => (hC χ y δ hy hδ hδ1).2)
  obtain ⟨h1, h2, C, hC3⟩ := hs (DirichletCharacter ℂ q) (fun χ => Zc χ) (fun χ => χ a⁻¹)
    (fun χ => onLine_Zc honz honc hrh hGRH χ) (fun χ => localCount_Zc hlz hlc χ)
    (PhiM q a) (PhiS q a) hmono hsand hef
  have e : psiModE q a = fun y => Real.exp (-y / 2) * (PhiM q a y - Real.exp y) := rfl
  rw [e]
  refine ⟨h1, h2, ?_⟩
  have hψ3 : 0 ≤ psiMod q a 3 := psiMod_nonneg q a 3
  have hK : 0 ≤ (q.totient : ℝ) * psiMod q a 3 + 3 := by
    have := mul_nonneg hφ hψ3; linarith
  have hM : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨max C 0 + ((q.totient : ℝ) * psiMod q a 3 + 3), fun x hx => ?_⟩
  have hx0 : (0:ℝ) < x := by linarith
  have hpow : (1:ℝ) ≤ x ^ ((3:ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
  have hpow0 : (0:ℝ) ≤ x ^ ((3:ℝ) / 4) := zero_le_one.trans hpow
  by_cases hx3 : 3 ≤ x
  · have hy : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]
      have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    have hb := hC3 (Real.log x) hy
    unfold PhiM at hb
    rw [Real.exp_log hx0] at hb
    have hp : Real.exp (3 * Real.log x / 4) = x ^ ((3:ℝ) / 4) := by
      rw [Real.rpow_def_of_pos hx0]; congr 1; ring
    rw [hp] at hb
    have h4 : C * x ^ ((3:ℝ) / 4) ≤ max C 0 * x ^ ((3:ℝ) / 4) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0
    have h5 := mul_nonneg hK hpow0
    linarith
  · rw [not_le] at hx3
    have hψ : psiMod q a x ≤ psiMod q a 3 := psiMod_mono q a hx3.le
    have hψx : 0 ≤ psiMod q a x := psiMod_nonneg q a x
    have habs : |(q.totient : ℝ) * psiMod q a x - x| ≤ (q.totient : ℝ) * psiMod q a 3 + 3 := by
      rw [abs_le]; constructor
      · have := mul_nonneg hφ hψx; have := mul_nonneg hφ hψ3; linarith
      · have := mul_le_mul_of_nonneg_left hψ hφ; linarith
    have h4 := mul_nonneg hM hpow0
    have h5 := mul_le_mul_of_nonneg_left hpow hK
    linarith

end ChebyshevBias
