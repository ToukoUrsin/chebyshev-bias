/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Arith/Reduction.lean — C5 / C6 of the outline: the pointwise reduction of the race coordinate
(log x/√x)·(φ(q)·π(x;q,a) − π(x)) at x = e^y to
psiModE q a y − wintnerFun y − (sqrtCount q a − 1) + o(1).

Organisation: everything is done per reduced class (q, a) against the smooth main term
LiStar x = x/log x + ∫₂^x dt/log² t; the class (1, 0) is π(x) itself, and the statement
C_reduction is the difference of the per-class statement for (q, a) and for (1, 0).
-/
import ChebyshevBias.Iface

set_option linter.all false

open MeasureTheory Filter Topology

noncomputable section

namespace ChebyshevBias.Reduction

open ArithmeticFunction in
lemma psiMod_mono (q : ℕ) (a : ZMod q) : Monotone (psiMod q a) := by
  intro x y hxy
  unfold psiMod
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy))
  · intro n _ _; exact vonMangoldt_nonneg

lemma thetaMod_mono (q : ℕ) (a : ZMod q) : Monotone (thetaMod q a) := by
  intro x y hxy
  unfold thetaMod
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy))
  · intro n _ _; exact Real.log_natCast_nonneg n

lemma psiMod_nonneg (q : ℕ) (a : ZMod q) (x : ℝ) : 0 ≤ psiMod q a x := by
  unfold psiMod
  exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma thetaMod_eq (q : ℕ) (a : ZMod q) (x : ℝ) :
    thetaMod q a x = ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => (n : ZMod q) = a),
      if n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
  unfold thetaMod
  rw [← Finset.sum_filter, Finset.filter_filter]
  apply Finset.sum_congr
  · ext n; simp [and_comm]
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact (ArithmeticFunction.vonMangoldt_apply_prime hn.2.2).symm

lemma psiMod_sub_thetaMod_eq (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiMod q a x - thetaMod q a x
      = ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => (n : ZMod q) = a),
          if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
  rw [thetaMod_eq]; unfold psiMod
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : n.Prime <;> simp [h]

lemma psiMod_sub_thetaMod_nonneg (q : ℕ) (a : ZMod q) (x : ℝ) :
    0 ≤ psiMod q a x - thetaMod q a x := by
  rw [psiMod_sub_thetaMod_eq]
  apply Finset.sum_nonneg
  intro n _
  by_cases h : n.Prime <;> simp [h, ArithmeticFunction.vonMangoldt_nonneg]

lemma psiMod_sub_thetaMod_le (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiMod q a x - thetaMod q a x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  rw [psiMod_sub_thetaMod_eq, Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter (p := fun n : ℕ => ¬ n.Prime)]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro n _ _
  by_cases h : n.Prime <;> simp [h, ArithmeticFunction.vonMangoldt_nonneg]

/-- uniform ψ(x;q,a) − θ(x;q,a) ≤ C√x with C ≥ 0. -/
lemma exists_psiMod_sub_thetaMod_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (a : ZMod q) (x : ℝ),
      |psiMod q a x - thetaMod q a x| ≤ C * Real.sqrt x := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|C|, abs_nonneg _, fun q a x => ?_⟩
  rw [abs_of_nonneg (psiMod_sub_thetaMod_nonneg q a x)]
  calc psiMod q a x - thetaMod q a x ≤ Chebyshev.psi x - Chebyshev.theta x :=
        psiMod_sub_thetaMod_le q a x
    _ ≤ C * Real.sqrt x := hC x
    _ ≤ |C| * Real.sqrt x := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg x)

/-! ### q = 1 -/

lemma subsingleton_zmod_one : Subsingleton (ZMod 1) := inferInstanceAs (Subsingleton (Fin 1))

lemma psiMod_one (x : ℝ) : psiMod 1 0 x = Chebyshev.psi x := by
  haveI := subsingleton_zmod_one
  unfold psiMod Chebyshev.psi
  rw [Finset.filter_true_of_mem (fun n _ => Subsingleton.elim _ _)]

lemma psiModE_one (y : ℝ) : psiModE 1 0 y = wintnerFun y := by
  unfold psiModE wintnerFun
  rw [psiMod_one]; simp

lemma primeCountingMod_one (x : ℝ) :
    primeCountingMod x 1 0 = Nat.primeCounting ⌊x⌋₊ := by
  haveI := subsingleton_zmod_one
  unfold primeCountingMod Nat.primeCountingMod
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro n _
  exact ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩

lemma sqrtCount_one : sqrtCount 1 (0 : ZMod 1) = 1 := by
  haveI := subsingleton_zmod_one
  unfold sqrtCount
  rw [Finset.filter_true_of_mem (fun b _ => Subsingleton.elim _ _)]
  simp

/-! ### elementary limits -/

lemma tendsto_exp_neg_mul (c : ℝ) (hc : 0 < c) :
    Tendsto (fun y : ℝ => Real.exp (-(c * y))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)

lemma tendsto_mul_exp_neg_mul (c : ℝ) (hc : 0 < c) :
    Tendsto (fun y : ℝ => y * Real.exp (-(c * y))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hc)).const_mul c⁻¹
  simp only [mul_zero] at h
  refine h.congr (fun y => ?_)
  simp only [Function.comp, id, pow_one]
  field_simp

/-! ### (i) θ(z;q,b) = z/φ(q) + O(z^{3/4}) -/

lemma thetaMod_asymp (hm : Iface.B_out_mod) (hGRH : PrimitiveDirichletLZerosOnLine)
    (q : ℕ) [NeZero q] (b : ZMod q) (hb : IsUnit b) :
    ∃ C : ℝ, ∀ z : ℝ, 2 ≤ z → |(q.totient : ℝ) * thetaMod q b z - z| ≤ C * z ^ ((3:ℝ) / 4) := by
  obtain ⟨-, -, C1, hC1⟩ := hm hGRH q b hb
  obtain ⟨C0, hC0, hC0'⟩ := exists_psiMod_sub_thetaMod_le
  refine ⟨C1 + q.totient * C0, fun z hz => ?_⟩
  have h1 := hC1 z hz
  have h2 := hC0' q b z
  have hz1 : (1:ℝ) ≤ z := by linarith
  have hsq : Real.sqrt z ≤ z ^ ((3:ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
  have hφ : (0:ℝ) ≤ q.totient := Nat.cast_nonneg _
  have e : (q.totient : ℝ) * thetaMod q b z - z
      = ((q.totient : ℝ) * psiMod q b z - z) - q.totient * (psiMod q b z - thetaMod q b z) := by ring
  rw [e]
  calc |((q.totient : ℝ) * psiMod q b z - z) - q.totient * (psiMod q b z - thetaMod q b z)|
      ≤ |(q.totient : ℝ) * psiMod q b z - z| + |(q.totient:ℝ) * (psiMod q b z - thetaMod q b z)| :=
        abs_sub _ _
    _ ≤ C1 * z ^ ((3:ℝ) / 4) + q.totient * (C0 * z ^ ((3:ℝ) / 4)) := by
        rw [abs_mul, abs_of_nonneg hφ]
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left hsq hC0)
    _ = (C1 + q.totient * C0) * z ^ ((3:ℝ) / 4) := by ring

/-! ### (ii) the prime-square term -/

lemma two_le_exp {y : ℝ} (hy : 1 ≤ y) : (2:ℝ) ≤ Real.exp y := by
  have := Real.add_one_le_exp y; linarith

/-- e^{−y/2}·φ(q)·(ψ(e^y;q,a) − θ(e^y;q,a)) → sqrtCount q a. -/
lemma partA (hm : Iface.B_out_mod) (htp : Iface.C_theta_psi) (hGRH : PrimitiveDirichletLZerosOnLine)
    (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun y : ℝ => Real.exp (-y / 2) * ((q.totient : ℝ) *
        (psiMod q a (Real.exp y) - thetaMod q a (Real.exp y))) - (sqrtCount q a : ℝ))
      atTop (𝓝 0) := by
  -- T1
  have T1 : Tendsto (fun y : ℝ => Real.exp (-y / 2) * (psiMod q a (Real.exp y)
      - thetaMod q a (Real.exp y)
      - ∑ b : ZMod q with b ^ 2 = a, thetaMod q b (Real.sqrt (Real.exp y)))) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := htp q a
    have hlim : Tendsto (fun y : ℝ => C * (y * Real.exp (-((1/6 : ℝ) * y)))) atTop (𝓝 0) := by
      simpa using (tendsto_mul_exp_neg_mul (1/6) (by norm_num)).const_mul C
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    have h := hC (Real.exp y) (two_le_exp hy)
    rw [Real.log_exp, ← Real.exp_mul] at h
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-y / 2) * |psiMod q a (Real.exp y) - thetaMod q a (Real.exp y)
          - ∑ b : ZMod q with b ^ 2 = a, thetaMod q b (Real.sqrt (Real.exp y))|
        ≤ Real.exp (-y / 2) * (C * Real.exp (y * (1 / 3)) * y) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = C * (y * (Real.exp (-y / 2) * Real.exp (y * (1 / 3)))) := by ring
      _ = C * (y * Real.exp (-((1/6 : ℝ) * y))) := by
          rw [← Real.exp_add]; congr 3; ring
  -- T2
  have T2 : ∀ b : ZMod q, b ^ 2 = a → Tendsto (fun y : ℝ => Real.exp (-y / 2) *
      ((q.totient : ℝ) * thetaMod q b (Real.sqrt (Real.exp y)) - Real.sqrt (Real.exp y)))
      atTop (𝓝 0) := by
    intro b hb
    have hbu : IsUnit b := by
      have : IsUnit (b ^ 2) := hb ▸ ha
      exact (isUnit_pow_iff two_ne_zero).mp this
    obtain ⟨C, hC⟩ := thetaMod_asymp hm hGRH q b hbu
    have hlim : Tendsto (fun y : ℝ => C * Real.exp (-((1/8 : ℝ) * y))) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul (1/8) (by norm_num)).const_mul C
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (2:ℝ)] with y hy
    have hs : Real.sqrt (Real.exp y) = Real.exp (y / 2) := (Real.exp_half y).symm
    rw [hs]
    have h := hC (Real.exp (y / 2)) (two_le_exp (by linarith))
    rw [← Real.exp_mul] at h
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-y / 2) * |(q.totient : ℝ) * thetaMod q b (Real.exp (y / 2)) - Real.exp (y / 2)|
        ≤ Real.exp (-y / 2) * (C * Real.exp (y / 2 * (3 / 4))) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = C * (Real.exp (-y / 2) * Real.exp (y / 2 * (3 / 4))) := by ring
      _ = C * Real.exp (-((1/8 : ℝ) * y)) := by
          rw [← Real.exp_add]; congr 2; ring
  have T3 : Tendsto (fun y : ℝ => ∑ b : ZMod q with b ^ 2 = a, Real.exp (-y / 2) *
      ((q.totient : ℝ) * thetaMod q b (Real.sqrt (Real.exp y)) - Real.sqrt (Real.exp y)))
      atTop (𝓝 (∑ b : ZMod q with b ^ 2 = a, (0:ℝ))) :=
    tendsto_finsetSum _ (fun b hb => T2 b (by simpa using hb))
  have T := (T1.const_mul (q.totient : ℝ)).add T3
  simp only [Finset.sum_const_zero, mul_zero, add_zero] at T
  refine T.congr (fun y => ?_)
  have hs : Real.sqrt (Real.exp y) = Real.exp (y / 2) := (Real.exp_half y).symm
  have he : Real.exp (-y / 2) * Real.exp (y / 2) = 1 := by
    rw [← Real.exp_add]; simp [neg_div]
  have hcard : (sqrtCount q a : ℝ) = ∑ b : ZMod q with b ^ 2 = a, (1:ℝ) := by
    unfold sqrtCount; simp
  rw [hcard, hs]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, he]
  ring

/-! ### (iv) the block estimate -/

lemma exp_half_ge : (3:ℝ) / 2 ≤ Real.exp (1 / 2) := by
  have := Real.add_one_le_exp (1 / 2 : ℝ); linarith

lemma block_exp {g : ℝ → ℝ} {B : ℝ} (hg0 : ∀ u, 0 ≤ g u)
    (hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (hblock : ∀ n : ℝ, 0 ≤ n → ∫ u in n..(n + 1), g u ≤ B) (A : ℝ) (hA : 0 ≤ A) (N : ℕ) :
    ∫ u in A..(A + N), Real.exp (u / 2) * g u ≤ 3 * B * Real.exp ((A + N) / 2) := by
  have hB : 0 ≤ B := le_trans
    (intervalIntegral.integral_nonneg (by linarith) (fun u _ => hg0 u)) (hblock 0 le_rfl)
  have hcont : Continuous (fun u : ℝ => Real.exp (u / 2)) := by fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => Real.exp (u / 2) * g u) volume a b :=
    fun a b => (hgi a b).continuousOn_mul hcont.continuousOn
  induction N with
  | zero => simp; positivity
  | succ N ih =>
    have hn : 0 ≤ A + N := by positivity
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint A (A + N)) (hint (A + N) (A + N + 1))
    have hlast : ∫ u in (A + N)..(A + N + 1), Real.exp (u / 2) * g u
        ≤ Real.exp ((A + N + 1) / 2) * B := by
      calc ∫ u in (A + N)..(A + N + 1), Real.exp (u / 2) * g u
          ≤ ∫ u in (A + N)..(A + N + 1), Real.exp ((A + N + 1) / 2) * g u := by
            apply intervalIntegral.integral_mono_on (by linarith) (hint _ _)
              ((hgi _ _).const_mul _)
            intro u hu
            apply mul_le_mul_of_nonneg_right _ (hg0 u)
            apply Real.exp_le_exp.mpr; linarith [hu.2]
        _ = Real.exp ((A + N + 1) / 2) * ∫ u in (A + N)..(A + N + 1), g u := by
            rw [intervalIntegral.integral_const_mul]
        _ ≤ Real.exp ((A + N + 1) / 2) * B :=
            mul_le_mul_of_nonneg_left (hblock _ hn) (Real.exp_pos _).le
    have hE : Real.exp ((A + N + 1) / 2) = Real.exp ((A + N) / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hEpos : 0 < Real.exp ((A + N) / 2) := Real.exp_pos _
    push_cast
    rw [← add_assoc, ← hsplit, hE]
    rw [hE] at hlast
    nlinarith [mul_nonneg hB hEpos.le, exp_half_ge,
      mul_nonneg (mul_nonneg hB hEpos.le) (sub_nonneg.mpr exp_half_ge)]

lemma block_exp' {g : ℝ → ℝ} {B : ℝ} (hg0 : ∀ u, 0 ≤ g u)
    (hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (hblock : ∀ n : ℝ, 0 ≤ n → ∫ u in n..(n + 1), g u ≤ B) {A Y : ℝ} (hA : 0 ≤ A) (hAY : A ≤ Y) :
    ∫ u in A..Y, Real.exp (u / 2) * g u ≤ 3 * B * Real.exp ((Y + 1) / 2) := by
  have hB : 0 ≤ B := le_trans
    (intervalIntegral.integral_nonneg (by linarith) (fun u _ => hg0 u)) (hblock 0 le_rfl)
  have hcont : Continuous (fun u : ℝ => Real.exp (u / 2)) := by fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => Real.exp (u / 2) * g u) volume a b :=
    fun a b => (hgi a b).continuousOn_mul hcont.continuousOn
  set N : ℕ := ⌈Y - A⌉₊ with hN
  have h1 : Y ≤ A + N := by
    have := Nat.le_ceil (Y - A); linarith
  have h2 : A + N ≤ Y + 1 := by
    have := Nat.ceil_lt_add_one (sub_nonneg.mpr hAY); linarith
  calc ∫ u in A..Y, Real.exp (u / 2) * g u
      ≤ ∫ u in A..(A + N), Real.exp (u / 2) * g u :=
        intervalIntegral.integral_mono_interval le_rfl hAY h1
          (Eventually.of_forall (fun u => mul_nonneg (Real.exp_pos _).le (hg0 u))) (hint _ _)
    _ ≤ 3 * B * Real.exp ((A + N) / 2) := block_exp hg0 hgi hblock A hA N
    _ ≤ 3 * B * Real.exp ((Y + 1) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr; linarith

lemma continuousOn_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun u : ℝ => (u ^ 2)⁻¹) (Set.uIcc a b) := by
  have h : ContinuousOn (fun u : ℝ => u ^ 2) (Set.uIcc a b) := (continuous_pow 2).continuousOn
  refine h.inv₀ (fun u hu => ?_)
  rw [Set.uIcc_of_le hab] at hu
  have : 0 < u := lt_of_lt_of_le ha hu.1
  positivity

lemma log_two_pos' : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith

/-- (iv): the weighted tail integral is o(e^{y/2}/y), from block bounds only. -/
lemma tail_tendsto {G : ℝ → ℝ} {B : ℝ} (hG0 : ∀ u, 0 ≤ G u)
    (hGi : ∀ a b : ℝ, IntervalIntegrable G volume a b)
    (hblock : ∀ n : ℝ, 0 ≤ n → ∫ u in n..(n + 1), G u ≤ B) (J : ℝ → ℝ)
    (hJ : ∀ᶠ y in atTop, |J y| ≤ ∫ u in (Real.log 2)..y, Real.exp (u / 2) * G u / u ^ 2) :
    Tendsto (fun y : ℝ => y / Real.exp (y / 2) * J y) atTop (𝓝 0) := by
  have hB : 0 ≤ B := le_trans
    (intervalIntegral.integral_nonneg (by linarith) (fun u _ => hG0 u)) (hblock 0 le_rfl)
  have hcont : Continuous (fun u : ℝ => Real.exp (u / 2)) := by fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => Real.exp (u / 2) * G u) volume a b :=
    fun a b => (hGi a b).continuousOn_mul hcont.continuousOn
  set L : ℝ := Real.log 2 with hL
  have hLpos : 0 < L := log_two_pos'
  set c1 : ℝ := 3 * B * Real.exp (1 / 2) / L ^ 2 with hc1
  set c2 : ℝ := 12 * B * Real.exp (1 / 2) with hc2
  have hlim : Tendsto (fun y : ℝ => c1 * (y * Real.exp (-((1/4 : ℝ) * y))) + c2 * y⁻¹)
      atTop (𝓝 0) := by
    have := ((tendsto_mul_exp_neg_mul (1/4) (by norm_num)).const_mul c1).add
      (tendsto_inv_atTop_zero.const_mul c2)
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hJ, eventually_ge_atTop (2:ℝ)] with y hJy hy
  have hy0 : 0 < y := by linarith
  have hLy : L ≤ y / 2 := by have := log_two_le_one; linarith
  -- integrability of the weighted function on [L, y]
  have hcontw : ∀ a b : ℝ, 0 < a → a ≤ b → ContinuousOn (fun u : ℝ => (u ^ 2)⁻¹) (Set.uIcc a b) :=
    fun a b ha hab => continuousOn_inv_sq ha hab
  have hintw : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun u => Real.exp (u / 2) * G u / u ^ 2) volume a b := by
    intro a b ha hab
    have := (hint a b).mul_continuousOn (hcontw a b ha hab)
    simpa only [div_eq_mul_inv] using this
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hintw L (y / 2) hLpos hLy) (hintw (y / 2) y (by linarith) (by linarith))
  -- low part
  have hlow : ∫ u in L..(y / 2), Real.exp (u / 2) * G u / u ^ 2
      ≤ (L ^ 2)⁻¹ * (3 * B * Real.exp ((y / 2 + 1) / 2)) := by
    calc ∫ u in L..(y / 2), Real.exp (u / 2) * G u / u ^ 2
        ≤ ∫ u in L..(y / 2), (L ^ 2)⁻¹ * (Real.exp (u / 2) * G u) := by
          apply intervalIntegral.integral_mono_on hLy (hintw L (y / 2) hLpos hLy)
            ((hint _ _).const_mul _)
          intro u hu
          have hu0 : 0 < u := lt_of_lt_of_le hLpos hu.1
          have hnn : 0 ≤ Real.exp (u / 2) * G u := mul_nonneg (Real.exp_pos _).le (hG0 u)
          rw [div_eq_inv_mul]
          apply mul_le_mul_of_nonneg_right _ hnn
          apply inv_anti₀ (by positivity)
          exact pow_le_pow_left₀ hLpos.le hu.1 2
      _ = (L ^ 2)⁻¹ * ∫ u in L..(y / 2), Real.exp (u / 2) * G u := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ (L ^ 2)⁻¹ * (3 * B * Real.exp ((y / 2 + 1) / 2)) :=
          mul_le_mul_of_nonneg_left (block_exp' hG0 hGi hblock hLpos.le hLy) (by positivity)
  have hhigh : ∫ u in (y / 2)..y, Real.exp (u / 2) * G u / u ^ 2
      ≤ (4 / y ^ 2) * (3 * B * Real.exp ((y + 1) / 2)) := by
    calc ∫ u in (y / 2)..y, Real.exp (u / 2) * G u / u ^ 2
        ≤ ∫ u in (y / 2)..y, (4 / y ^ 2) * (Real.exp (u / 2) * G u) := by
          apply intervalIntegral.integral_mono_on (by linarith)
            (hintw (y / 2) y (by linarith) (by linarith)) ((hint _ _).const_mul _)
          intro u hu
          have hu0 : 0 < u := by linarith [hu.1]
          have hnn : 0 ≤ Real.exp (u / 2) * G u := mul_nonneg (Real.exp_pos _).le (hG0 u)
          rw [div_eq_inv_mul]
          apply mul_le_mul_of_nonneg_right _ hnn
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hu.1, sq_nonneg (u - y / 2)]
      _ = (4 / y ^ 2) * ∫ u in (y / 2)..y, Real.exp (u / 2) * G u := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ (4 / y ^ 2) * (3 * B * Real.exp ((y + 1) / 2)) :=
          mul_le_mul_of_nonneg_left
            (block_exp' hG0 hGi hblock (by linarith) (by linarith)) (by positivity)
  have hJy' : |J y| ≤ (L ^ 2)⁻¹ * (3 * B * Real.exp ((y / 2 + 1) / 2))
      + (4 / y ^ 2) * (3 * B * Real.exp ((y + 1) / 2)) := by
    rw [← hsplit] at hJy; linarith
  have hEpos : 0 < Real.exp (y / 2) := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hy0 hEpos)]
  have e1 : Real.exp ((y / 2 + 1) / 2)
      = Real.exp (y / 2) * Real.exp (-((1/4 : ℝ) * y)) * Real.exp (1 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((y + 1) / 2) = Real.exp (y / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc y / Real.exp (y / 2) * |J y|
      ≤ y / Real.exp (y / 2) * ((L ^ 2)⁻¹ * (3 * B * Real.exp ((y / 2 + 1) / 2))
          + (4 / y ^ 2) * (3 * B * Real.exp ((y + 1) / 2))) :=
        mul_le_mul_of_nonneg_left hJy' (div_pos hy0 hEpos).le
    _ = c1 * (y * Real.exp (-((1/4 : ℝ) * y))) + c2 * y⁻¹ := by
        rw [e1, e2, hc1, hc2]
        field_simp
        ring

/-! ### change of variables t = e^u (no regularity of the integrand needed) -/

lemma integral_exp_subst (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Real.exp a..Real.exp b, g t = ∫ u in a..b, Real.exp u * g (Real.exp u) := by
  rw [intervalIntegral.integral_of_le (Real.exp_le_exp.mpr hab), intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  have himg : Real.exp '' Set.Icc a b = Set.Icc (Real.exp a) (Real.exp b) := by
    ext t; constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2⟩
    · rintro ⟨h1, h2⟩
      have ht : 0 < t := lt_of_lt_of_le (Real.exp_pos a) h1
      exact ⟨Real.log t, ⟨(Real.le_log_iff_exp_le ht).mpr h1, (Real.log_le_iff_le_exp ht).mpr h2⟩,
        Real.exp_log ht⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) (Real.exp_injective.injOn)]
  simp

/-! ### integrability of psiModE and its square -/

lemma psiModE_intervalIntegrable (q : ℕ) (a : ZMod q) (A B : ℝ) :
    IntervalIntegrable (psiModE q a) volume A B := by
  have hm : Monotone (fun u : ℝ => psiMod q a (Real.exp u)) :=
    (psiMod_mono q a).comp Real.exp_monotone
  have h1 : IntervalIntegrable (fun u : ℝ => ((q.totient : ℝ) * Real.exp (-u / 2)) *
      psiMod q a (Real.exp u)) volume A B :=
    (hm.intervalIntegrable).continuousOn_mul (by fun_prop)
  have h2 : IntervalIntegrable (fun u : ℝ => Real.exp (-u / 2) * Real.exp u) volume A B :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h := h1.sub h2
  refine (intervalIntegrable_congr (fun u _ => ?_)).mp h
  simp only [psiModE]; ring

lemma psiModE_sq_intervalIntegrable (q : ℕ) (a : ZMod q) (A B : ℝ) :
    IntervalIntegrable (fun u => psiModE q a u ^ 2) volume A B := by
  have hm : Monotone (fun u : ℝ => psiMod q a (Real.exp u)) :=
    (psiMod_mono q a).comp Real.exp_monotone
  have hm2 : Monotone (fun u : ℝ => psiMod q a (Real.exp u) ^ 2) := fun u v huv =>
    pow_le_pow_left₀ (psiMod_nonneg q a _) (hm huv) 2
  have h1 : IntervalIntegrable (fun u : ℝ => ((q.totient : ℝ) * Real.exp (-u / 2)) ^ 2 *
      psiMod q a (Real.exp u) ^ 2) volume A B :=
    (hm2.intervalIntegrable).continuousOn_mul (by fun_prop)
  have h2 : IntervalIntegrable (fun u : ℝ => (2 * ((q.totient : ℝ) * Real.exp (-u / 2)) *
      (Real.exp (-u / 2) * Real.exp u)) * psiMod q a (Real.exp u)) volume A B :=
    (hm.intervalIntegrable).continuousOn_mul (by fun_prop)
  have h3 : IntervalIntegrable (fun u : ℝ => (Real.exp (-u / 2) * Real.exp u) ^ 2) volume A B :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h := (h1.sub h2).add h3
  refine (intervalIntegrable_congr (fun u _ => ?_)).mp h
  simp only [psiModE]; ring

/-! ### per-class reduction -/

/-- The smooth main term x/log x + ∫₂^x dt/log² t (= li x + const). -/
def LiStar (x : ℝ) : ℝ := x / Real.log x + ∫ t in (2:ℝ)..x, 1 / Real.log t ^ 2

/-- (iii) Abel summation against the main term, in the variable u = log t. -/
lemma abel_class (hab : Iface.C_abel) (q : ℕ) [NeZero q] (a : ZMod q) {y : ℝ} (hy : 1 ≤ y) :
    (q.totient : ℝ) * (primeCountingMod (Real.exp y) q a : ℝ) - LiStar (Real.exp y)
      = ((q.totient : ℝ) * thetaMod q a (Real.exp y) - Real.exp y) / y
        + ∫ u in (Real.log 2)..y,
            ((q.totient : ℝ) * thetaMod q a (Real.exp u) - Real.exp u) / u ^ 2 := by
  have hx : (2:ℝ) ≤ Real.exp y := two_le_exp hy
  have hA := hab q a (Real.exp y) hx
  rw [Real.log_exp] at hA
  have hlogc : ContinuousOn (fun t : ℝ => Real.log t) (Set.uIcc 2 (Real.exp y)) := by
    apply Real.continuousOn_log.mono
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    have := ht.1; linarith
  have hlog2c : ContinuousOn (fun t : ℝ => Real.log t ^ 2) (Set.uIcc 2 (Real.exp y)) :=
    hlogc.pow 2
  have hlogpos : ∀ t ∈ Set.uIcc 2 (Real.exp y), 0 < t ∧ 0 < Real.log t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht2 : (2:ℝ) ≤ t := ht.1
    exact ⟨by linarith, Real.log_pos (by linarith)⟩
  have hc : ContinuousOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.uIcc 2 (Real.exp y)) := by
    have hprod : ContinuousOn (fun t : ℝ => t * Real.log t ^ 2) (Set.uIcc 2 (Real.exp y)) :=
      continuousOn_id.mul hlog2c
    refine hprod.inv₀ (fun t ht => ?_)
    obtain ⟨h1, h2⟩ := hlogpos t ht
    exact (mul_pos h1 (pow_pos h2 2)).ne'
  have hc2 : ContinuousOn (fun t : ℝ => 1 / Real.log t ^ 2) (Set.uIcc 2 (Real.exp y)) := by
    refine continuousOn_const.div hlog2c (fun t ht => ?_)
    obtain ⟨h1, h2⟩ := hlogpos t ht
    exact (pow_pos h2 2).ne'
  have hI1 : IntervalIntegrable (fun t : ℝ => (q.totient : ℝ) *
      (thetaMod q a t / (t * Real.log t ^ 2))) volume 2 (Real.exp y) := by
    have := (((thetaMod_mono q a).intervalIntegrable (μ := volume) (a := 2)
      (b := Real.exp y)).mul_continuousOn hc).const_mul (q.totient : ℝ)
    simpa only [div_eq_mul_inv] using this
  have hI2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) volume 2 (Real.exp y) :=
    hc2.intervalIntegrable
  have key : ∫ t in (2:ℝ)..Real.exp y,
        ((q.totient : ℝ) * thetaMod q a t - t) / (t * Real.log t ^ 2)
      = (q.totient : ℝ) * (∫ t in (2:ℝ)..Real.exp y, thetaMod q a t / (t * Real.log t ^ 2))
        - ∫ t in (2:ℝ)..Real.exp y, 1 / Real.log t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hI1 hI2]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht2 : (2:ℝ) ≤ t := ht.1
    have ht0 : t ≠ 0 := by linarith
    have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    simp only
    field_simp
  have hLy : Real.log 2 ≤ y := le_trans log_two_le_one hy
  have hsub := integral_exp_subst
    (fun t => ((q.totient : ℝ) * thetaMod q a t - t) / (t * Real.log t ^ 2)) hLy
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at hsub
  have hsub2 : ∫ u in (Real.log 2)..y, Real.exp u *
        (((q.totient : ℝ) * thetaMod q a (Real.exp u) - Real.exp u) /
          (Real.exp u * Real.log (Real.exp u) ^ 2))
      = ∫ u in (Real.log 2)..y,
          ((q.totient : ℝ) * thetaMod q a (Real.exp u) - Real.exp u) / u ^ 2 := by
    apply intervalIntegral.integral_congr
    intro u _
    have := (Real.exp_pos u).ne'
    simp only [Real.log_exp]
    by_cases hu : u = 0
    · simp [hu]
    · field_simp
  rw [← hsub2, ← hsub, key, hA]
  unfold LiStar
  rw [Real.log_exp]
  ring

/-- Per-class form of the reduction: (y/e^{y/2})·(φ(q)·π(e^y;q,a) − LiStar(e^y))
= psiModE q a y − sqrtCount q a + o(1). -/
theorem class_reduction (hm : Iface.B_out_mod) (htp : Iface.C_theta_psi) (hab : Iface.C_abel)
    (hGRH : PrimitiveDirichletLZerosOnLine) (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun y : ℝ => y / Real.exp (y / 2) *
        ((q.totient : ℝ) * (primeCountingMod (Real.exp y) q a : ℝ) - LiStar (Real.exp y))
      - (psiModE q a y - (sqrtCount q a : ℝ))) atTop (𝓝 0) := by
  obtain ⟨-, ⟨B, hB⟩, -⟩ := hm hGRH q a ha
  obtain ⟨C0, hC0, hC0'⟩ := exists_psiMod_sub_thetaMod_le
  set K : ℝ := q.totient * C0 with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hC0
  set R : ℝ → ℝ := fun u => (q.totient : ℝ) * thetaMod q a (Real.exp u) - Real.exp u with hR
  set J : ℝ → ℝ := fun y => ∫ u in (Real.log 2)..y, R u / u ^ 2 with hJ
  set G : ℝ → ℝ := fun u => |psiModE q a u| + K with hG
  have hG0 : ∀ u, 0 ≤ G u := fun u => add_nonneg (abs_nonneg _) hK0
  have hGi : ∀ A B' : ℝ, IntervalIntegrable G volume A B' := fun A B' =>
    ((psiModE_intervalIntegrable q a A B').abs).add (intervalIntegrable_const)
  have hblock : ∀ n : ℝ, 0 ≤ n → ∫ u in n..(n + 1), G u ≤ 1 + B + K := by
    intro n hn
    have h1 : ∫ u in n..(n + 1), G u
        ≤ ∫ u in n..(n + 1), (psiModE q a u ^ 2 + (1 + K)) := by
      apply intervalIntegral.integral_mono_on (by linarith) (hGi _ _)
        ((psiModE_sq_intervalIntegrable q a _ _).add intervalIntegrable_const)
      intro u _
      have : |psiModE q a u| ≤ psiModE q a u ^ 2 + 1 := by
        nlinarith [sq_nonneg (|psiModE q a u| - 1), sq_abs (psiModE q a u), abs_nonneg (psiModE q a u)]
      simp only [hG]; linarith
    rw [intervalIntegral.integral_add (psiModE_sq_intervalIntegrable q a _ _)
      intervalIntegrable_const, intervalIntegral.integral_const] at h1
    have h2 := hB n hn
    simp at h1
    linarith
  -- pointwise bound on R
  have hRb : ∀ u : ℝ, |R u| ≤ Real.exp (u / 2) * G u := by
    intro u
    have he : Real.exp (u / 2) * Real.exp (-u / 2) = 1 := by
      rw [← Real.exp_add]; simp [neg_div]
    have e : R u = Real.exp (u / 2) * psiModE q a u
        - q.totient * (psiMod q a (Real.exp u) - thetaMod q a (Real.exp u)) := by
      simp only [hR, psiModE]
      rw [← mul_assoc, he]; ring
    have h2 := hC0' q a (Real.exp u)
    rw [← Real.exp_half] at h2
    rw [e]
    calc |Real.exp (u / 2) * psiModE q a u
          - q.totient * (psiMod q a (Real.exp u) - thetaMod q a (Real.exp u))|
        ≤ |Real.exp (u / 2) * psiModE q a u|
          + |(q.totient : ℝ) * (psiMod q a (Real.exp u) - thetaMod q a (Real.exp u))| := abs_sub _ _
      _ ≤ Real.exp (u / 2) * |psiModE q a u| + q.totient * (C0 * Real.exp (u / 2)) := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.totient)]
          gcongr
      _ = Real.exp (u / 2) * G u := by simp only [hG, hK]; ring
  have hJb : ∀ᶠ y in atTop, |J y| ≤ ∫ u in (Real.log 2)..y, Real.exp (u / 2) * G u / u ^ 2 := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    have hLy : Real.log 2 ≤ y := le_trans log_two_le_one hy
    have hcont : Continuous (fun u : ℝ => Real.exp (u / 2)) := by fun_prop
    have hcw : ContinuousOn (fun u : ℝ => (u ^ 2)⁻¹) (Set.uIcc (Real.log 2) y) :=
      continuousOn_inv_sq log_two_pos' hLy
    have hint : IntervalIntegrable (fun u => Real.exp (u / 2) * G u / u ^ 2) volume
        (Real.log 2) y := by
      have := ((hGi (Real.log 2) y).continuousOn_mul hcont.continuousOn).mul_continuousOn hcw
      simpa only [div_eq_mul_inv] using this
    have := intervalIntegral.norm_integral_le_of_norm_le hLy
      (f := fun u => R u / u ^ 2) (g := fun u => Real.exp (u / 2) * G u / u ^ 2)
      (Eventually.of_forall (fun u _ => by
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg u)]
        exact div_le_div_of_nonneg_right (hRb u) (sq_nonneg u))) hint
    simpa [hJ, Real.norm_eq_abs] using this
  have hT := tail_tendsto hG0 hGi hblock J hJb
  have hA := partA hm htp hGRH q a ha
  have hsum := hT.sub hA
  simp only [sub_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  rw [abel_class hab q a hy]
  have hy0 : y ≠ 0 := by linarith
  have hEne : Real.exp (y / 2) ≠ 0 := (Real.exp_pos _).ne'
  have he : Real.exp (-y / 2) = (Real.exp (y / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hee : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [hJ, hR, psiModE, he]
  rw [hee]
  field_simp
  ring

end ChebyshevBias.Reduction

namespace ChebyshevBias

open ChebyshevBias.Reduction in
/-- **C_reduction.** (The hypotheses hz, hrh are part of the agreed signature; the proof only
uses hm (also at q = 1), htp, hab.) -/
theorem reduction (hm : Iface.B_out_mod) (hz : Iface.B_out_zeta) (htp : Iface.C_theta_psi)
    (hab : Iface.C_abel) (hrh : Iface.B_rh_of_grh) : Iface.C_reduction := by
  unfold Iface.C_reduction
  intro hGRH q _ a ha
  have h1 := class_reduction hm htp hab hGRH q a ha
  haveI := subsingleton_zmod_one
  have h2 := class_reduction hm htp hab hGRH 1 (0 : ZMod 1) (isUnit_of_subsingleton _)
  have h := h1.sub h2
  simp only [sub_zero] at h
  refine h.congr (fun y => ?_)
  rw [psiModE_one, primeCountingMod_one, sqrtCount_one, Real.log_exp, ← Real.exp_half]
  simp only [Nat.totient_one, Nat.cast_one, one_mul]
  ring

end ChebyshevBias
