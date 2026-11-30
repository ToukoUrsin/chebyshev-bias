/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RaceQ/MertensChiA.lean — Mertens for a non-principal Dirichlet character (unconditional):
  Σ_{p ≤ x} ξ(p)/p = c + O(1/log x)                      (stmtMertensChiA : StmtMertensChi)
  Σ_{p ≤ x} χ(p)²/p = [χ² = χ₀] log log x + c + O(1/log x) (stmtMertensSqA : StmtG1 → StmtMertensSq)
Route (outline §4.3, M1–M7), elementary, from L(1,ξ) ≠ 0:
  M1 bounded partial sums of ξ (Zeta23 norm_sum_range_le), M2 Σ_{n<m} ξ(n)/n = L(1,ξ) + O(N/m)
  (discrete Abel summation for the rate; Mathlib's Abel limit theorem + Zeta23 LFunction_eq_mul_integral
  to identify the limit), M3 Dirichlet-convolution identity, M4 Σ ξ(n) log n / n = O(1),
  M5 Σ ξ(d)Λ(d)/d = O(1), M6 drop prime powers, M7 discrete Abel summation with 1/log.
-/
import Mathlib
import ChebyshevBias.RaceQ.Defs
import ChebyshevBias.Race4.Mertens2
import Zeta23.ThmE.LGrowth

set_option linter.all false

open MeasureTheory Filter Topology Finset

noncomputable section
namespace ChebyshevBias.RaceQ.MertensChiA

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ### discrete Abel summation -/

lemma abel_id (a : ℕ → ℂ) (f : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) :
    ∑ k ∈ Ico m n, a k * (f k : ℂ)
      = (∑ k ∈ range n, a k) * (f n : ℂ) - (∑ k ∈ range m, a k) * (f m : ℂ)
        + ∑ k ∈ Ico m n, (∑ j ∈ range (k + 1), a j) * ((f k : ℂ) - (f (k + 1) : ℂ)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, Finset.sum_Ico_succ_top hmn, ih, Finset.sum_range_succ]
    ring

lemma tele (f : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) :
    ∑ k ∈ Ico m n, (f k - f (k + 1)) = f m - f n := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih => rw [Finset.sum_Ico_succ_top hmn, ih]; ring

/-- bounded partial sums × nonnegative antitone weights: the block sums are ≤ 2 B f(m). -/
lemma abel_bound (a : ℕ → ℂ) (f : ℕ → ℝ) (B : ℝ) (m : ℕ)
    (hB : ∀ n, ‖∑ k ∈ range n, a k‖ ≤ B)
    (hf0 : ∀ k, m ≤ k → 0 ≤ f k)
    (hf : ∀ k, m ≤ k → f (k + 1) ≤ f k) (n : ℕ) (hmn : m ≤ n) :
    ‖∑ k ∈ Ico m n, a k * (f k : ℂ)‖ ≤ 2 * B * f m := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rw [abel_id a f m n hmn]
  have h1 : ‖(∑ k ∈ range n, a k) * (f n : ℂ)‖ ≤ B * f n := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf0 n hmn)]
    exact mul_le_mul_of_nonneg_right (hB n) (hf0 n hmn)
  have h2 : ‖(∑ k ∈ range m, a k) * (f m : ℂ)‖ ≤ B * f m := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf0 m le_rfl)]
    exact mul_le_mul_of_nonneg_right (hB m) (hf0 m le_rfl)
  have h3 : ‖∑ k ∈ Ico m n, (∑ j ∈ range (k + 1), a j) * ((f k : ℂ) - (f (k + 1) : ℂ))‖
      ≤ B * (f m - f n) := by
    rw [← tele f m n hmn, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk' : m ≤ k := (Finset.mem_Ico.1 hk).1
    have hd : 0 ≤ f k - f (k + 1) := sub_nonneg.2 (hf k hk')
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right (hB (k + 1)) hd
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)).trans (le_of_eq (by ring))

/-- the same with the initial segment bounded trivially. -/
lemma abel_bound_range (a : ℕ → ℂ) (f : ℕ → ℝ) (B : ℝ) (m : ℕ)
    (hB : ∀ n, ‖∑ k ∈ range n, a k‖ ≤ B)
    (hf0 : ∀ k, m ≤ k → 0 ≤ f k)
    (hf : ∀ k, m ≤ k → f (k + 1) ≤ f k) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ k, k < m → ‖a k * (f k : ℂ)‖ ≤ C) (n : ℕ) :
    ‖∑ k ∈ range n, a k * (f k : ℂ)‖ ≤ (m : ℝ) * C + 2 * B * f m := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hfm : 0 ≤ 2 * B * f m := mul_nonneg (mul_nonneg zero_le_two hB0) (hf0 m le_rfl)
  have hsmall : ∀ j, j ≤ m → ‖∑ k ∈ range j, a k * (f k : ℂ)‖ ≤ (m : ℝ) * C := by
    intro j hj
    calc ‖∑ k ∈ range j, a k * (f k : ℂ)‖ ≤ ∑ k ∈ range j, ‖a k * (f k : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ range j, C :=
          Finset.sum_le_sum fun k hk => hC k (lt_of_lt_of_le (Finset.mem_range.1 hk) hj)
      _ = (j : ℝ) * C := by simp
      _ ≤ (m : ℝ) * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hC0
  rcases le_total n m with h | h
  · linarith [hsmall n h]
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    exact (norm_add_le _ _).trans
      (add_le_add (hsmall m le_rfl) (abel_bound a f B m hB hf0 hf n h))

/-- a sequence with tails controlled by g → 0 converges, with the rate g. -/
lemma limit_of_tail (s : ℕ → ℂ) (g : ℕ → ℝ) (m0 : ℕ) (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ m n, m0 ≤ m → m ≤ n → ‖s n - s m‖ ≤ g m) :
    ∃ ℓ : ℂ, Tendsto s atTop (𝓝 ℓ) ∧ ∀ m, m0 ≤ m → ‖ℓ - s m‖ ≤ g m := by
  have hc : CauchySeq s := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨M, hM⟩ := ((hg.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop m0)).exists
    refine ⟨M, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact (h M n hM.2 hn).trans_lt hM.1
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨ℓ, hℓ, fun m hm => ?_⟩
  have ht : Tendsto (fun n => ‖s n - s m‖) atTop (𝓝 ‖ℓ - s m‖) := (hℓ.sub_const (s m)).norm
  exact le_of_tendsto ht (eventually_atTop.2 ⟨m, fun n hn => h m n hm hn⟩)

lemma sum_range_succ_eq_Ioc (g : ℕ → ℂ) (h0 : g 0 = 0) (K : ℕ) :
    ∑ k ∈ range (K + 1), g k = ∑ k ∈ Ioc 0 K, g k := by
  symm
  refine Finset.sum_subset (fun k hk => ?_) (fun k hk hk' => ?_)
  · simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢; omega
  · have : k = 0 := by simp only [Finset.mem_Ioc, Finset.mem_range] at hk hk'; omega
    rw [this, h0]

/-! ### M1, M2: partial sums of ξ(n)/n -/

section char
variable {N : ℕ} [NeZero N] (ξ : DirichletCharacter ℂ N)

/-- a k = ξ(k). -/
def av (k : ℕ) : ℂ := ξ (k : ZMod N)

lemma av_bound (hξ : ξ ≠ 1) (n : ℕ) : ‖∑ k ∈ range n, av ξ k‖ ≤ (N : ℝ) := by
  have := Zeta23.ThmE.norm_sum_range_le hξ n
  unfold av
  linarith

lemma norm_av_le (k : ℕ) : ‖av ξ k‖ ≤ 1 := ξ.norm_le_one _

/-- Σ_{k < n} ξ(k)/k. -/
def sA (n : ℕ) : ℂ := ∑ k ∈ range n, av ξ k * (((k : ℝ)⁻¹ : ℝ) : ℂ)

lemma sA_tail (hξ : ξ ≠ 1) (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ‖sA ξ n - sA ξ m‖ ≤ 2 * (N : ℝ) * (m : ℝ)⁻¹ := by
  have hanti : ∀ k : ℕ, m ≤ k → (((k + 1 : ℕ) : ℝ))⁻¹ ≤ (k : ℝ)⁻¹ := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    exact inv_anti₀ hk0 (by push_cast; linarith)
  unfold sA
  rw [← Finset.sum_Ico_eq_sub _ hmn]
  exact abel_bound (av ξ) (fun k => (k : ℝ)⁻¹) N m (av_bound ξ hξ)
    (fun k _ => inv_nonneg.2 (Nat.cast_nonneg k)) hanti n hmn

/-- ξ with the value at 0 removed (for Mathlib's Abel summation). -/
def cv (k : ℕ) : ℂ := if k = 0 then 0 else ξ (k : ZMod N)

lemma sum_cv (n : ℕ) : ∑ k ∈ Icc 0 n, cv ξ k = ∑ k ∈ Icc 1 n, ξ (k : ZMod N) := by
  have h : ∑ k ∈ Icc 1 n, ξ (k : ZMod N) = ∑ k ∈ Icc 1 n, cv ξ k :=
    Finset.sum_congr rfl fun k hk => by
      have : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
      simp [cv, this]
  rw [h]
  symm
  refine Finset.sum_subset (fun k hk => ?_) (fun k hk hk' => ?_)
  · simp only [Finset.mem_Icc] at hk ⊢; omega
  · have : k = 0 := by simp only [Finset.mem_Icc] at hk hk'; omega
    simp [cv, this]

/-- t ↦ 1/t as a complex-valued function. -/
def fI (t : ℝ) : ℂ := ((t⁻¹ : ℝ) : ℂ)

lemma tendsto_sA (hξ : ξ ≠ 1) :
    Tendsto (sA ξ) atTop (𝓝 (DirichletCharacter.LFunction ξ 1)) := by
  have hderiv : ∀ t : ℝ, t ≠ 0 → HasDerivAt fI ((-(t ^ 2)⁻¹ : ℝ) : ℂ) t := fun t ht =>
    (hasDerivAt_inv ht).ofReal_comp
  have hpos : ∀ t ∈ Set.Ici (1 : ℝ), t ≠ 0 := fun t ht => (lt_of_lt_of_le one_pos ht).ne'
  have hS : ∀ n : ℕ, ‖∑ k ∈ Icc 0 n, cv ξ k‖ ≤ (N : ℝ) := fun n => by
    rw [sum_cv]; exact Zeta23.ThmE.norm_sum_Icc_le hξ n
  have hlim : Tendsto (fun n : ℕ => fI n * ∑ k ∈ Icc 0 n, cv ξ k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => (N : ℝ) * (n : ℝ)⁻¹) (fun n => ?_) ?_
    · rw [norm_mul]
      have h1 : ‖fI (n : ℝ)‖ = (n : ℝ)⁻¹ := by
        unfold fI; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [h1]
      have := mul_le_mul_of_nonneg_left (hS n) (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)
      linarith
    · simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (N : ℝ)
  have hcont : ContinuousOn (deriv fI) (Set.Ici 1) := by
    have h1 : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ici 1) :=
      ContinuousOn.inv₀ (continuous_pow 2).continuousOn (fun t ht => pow_ne_zero 2 (hpos t ht))
    have h2 : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Ici 1) := h1.neg
    have hc : ContinuousOn (fun t : ℝ => ((-(t ^ 2)⁻¹ : ℝ) : ℂ)) (Set.Ici 1) :=
      Complex.continuous_ofReal.comp_continuousOn h2
    exact hc.congr fun t ht => (hderiv t (hpos t ht)).deriv
  have hdom : (fun t : ℝ => deriv fI t * ∑ k ∈ Icc 0 ⌊t⌋₊, cv ξ k)
      =O[atTop] fun t : ℝ => t ^ (-2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (N : ℝ) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h0 : (0 : ℝ) ≤ (t ^ 2)⁻¹ := by positivity
    rw [(hderiv t ht.ne').deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg h0, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Real.rpow_neg ht.le,
      Real.rpow_two]
    have := mul_le_mul_of_nonneg_left (hS ⌊t⌋₊) h0
    linarith
  have hgint : IntegrableAtFilter (fun t : ℝ => t ^ (-2 : ℝ)) atTop :=
    ⟨Set.Ioi 1, Ioi_mem_atTop 1, integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos⟩
  have hmain := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (cv ξ) (by simp [cv]) (f := fI)
    (fun t ht => (hderiv t (hpos t ht)).differentiableAt)
    (hcont.locallyIntegrableOn measurableSet_Ici) hlim hdom hgint
  have hL : DirichletCharacter.LFunction ξ 1
      = 0 - ∫ t in Set.Ioi (1 : ℝ), deriv fI t * ∑ k ∈ Icc 0 ⌊t⌋₊, cv ξ k := by
    rw [Zeta23.ThmE.LFunction_eq_mul_integral hξ (s := 1) (by simp), one_mul, zero_sub,
      ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    beta_reduce
    rw [(hderiv t ht0.ne').deriv, sum_cv, Complex.cpow_neg, one_add_one_eq_two,
      Complex.cpow_ofNat]
    push_cast
    ring
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  rw [hL]
  refine hmain.congr fun n => ?_
  unfold sA
  rw [show Finset.range (n + 1) = Finset.Icc 0 n by ext k; simp [Nat.lt_succ_iff]]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [cv]
  · have : cv ξ k = av ξ k := by simp [cv, av, hk.ne']
    rw [this]; unfold fI; ring

lemma sA_err (hξ : ξ ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    ‖DirichletCharacter.LFunction ξ 1 - sA ξ m‖ ≤ 2 * (N : ℝ) * (m : ℝ)⁻¹ := by
  have ht : Tendsto (fun n => ‖sA ξ n - sA ξ m‖) atTop
      (𝓝 ‖DirichletCharacter.LFunction ξ 1 - sA ξ m‖) :=
    ((tendsto_sA ξ hξ).sub_const (sA ξ m)).norm
  exact le_of_tendsto ht (eventually_atTop.2 ⟨m, fun n hn => sA_tail ξ hξ m n hm hn⟩)

/-! ### M3: the convolution identity -/

/-- d ↦ ξ(d)Λ(d)/d. -/
def Fa : ArithmeticFunction ℂ := ⟨fun n => av ξ n * ((Λ n : ℝ) : ℂ) / (n : ℂ), by simp⟩

/-- m ↦ ξ(m)/m. -/
def Ga : ArithmeticFunction ℂ := ⟨fun n => av ξ n / (n : ℂ), by simp⟩

lemma Fa_apply (n : ℕ) : Fa ξ n = av ξ n * ((Λ n : ℝ) : ℂ) / (n : ℂ) := rfl
lemma Ga_apply (n : ℕ) : Ga ξ n = av ξ n / (n : ℂ) := rfl

lemma conv_apply (n : ℕ) :
    (Fa ξ * Ga ξ) n = av ξ n * ((Real.log n : ℝ) : ℂ) / (n : ℂ) := by
  rw [ArithmeticFunction.mul_apply]
  have h : ∀ x ∈ n.divisorsAntidiagonal,
      Fa ξ x.1 * Ga ξ x.2 = av ξ n / (n : ℂ) * ((Λ x.1 : ℝ) : ℂ) := by
    intro x hx
    obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
    have h1 : (n : ℂ) = (x.1 : ℂ) * (x.2 : ℂ) := by rw [← hmul]; push_cast; ring
    have h2 : av ξ n = av ξ x.1 * av ξ x.2 := by
      unfold av; rw [← hmul, Nat.cast_mul, map_mul]
    rw [Fa_apply, Ga_apply, h1, h2]
    ring
  have h3 : ∑ x ∈ n.divisorsAntidiagonal, ((Λ x.1 : ℝ) : ℂ) = ((Real.log n : ℝ) : ℂ) :=
    (Nat.sum_divisorsAntidiagonal (f := fun d _ => ((Λ d : ℝ) : ℂ)) (n := n)).trans
      (by rw [← Complex.ofReal_sum, ArithmeticFunction.vonMangoldt_sum])
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, h3]
  ring

lemma m3 (M : ℕ) :
    ∑ n ∈ Ioc 0 M, av ξ n * ((Real.log n : ℝ) : ℂ) / (n : ℂ)
      = ∑ d ∈ Ioc 0 M, Fa ξ d * ∑ m ∈ Ioc 0 (M / d), Ga ξ m := by
  rw [← ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  exact Finset.sum_congr rfl fun n _ => (conv_apply ξ n).symm

/-! ### M4: Σ ξ(n) log n / n is bounded -/

/-- k ↦ log k / k. -/
def fl (k : ℕ) : ℝ := Real.log k / k

lemma m4 (hξ : ξ ≠ 1) (M : ℕ) :
    ‖∑ n ∈ Ioc 0 M, av ξ n * ((Real.log n : ℝ) : ℂ) / (n : ℂ)‖ ≤ 3 + 2 * (N : ℝ) := by
  have hfl0 : ∀ k : ℕ, 0 ≤ fl k := fun k =>
    div_nonneg (Real.log_natCast_nonneg k) (Nat.cast_nonneg k)
  have hfl1 : ∀ k : ℕ, fl k ≤ 1 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [fl]
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      unfold fl
      rw [div_le_one hk0]
      have := Real.log_le_sub_one_of_pos hk0
      linarith
  have hanti : ∀ k : ℕ, 3 ≤ k → fl (k + 1) ≤ fl k := by
    intro k hk
    have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have he := Real.exp_one_lt_d9
    have h4 : Real.exp 1 ≤ (k : ℝ) := by linarith
    have h5 : Real.exp 1 ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Real.log_div_self_antitoneOn h4 h5 (by push_cast; linarith)
  have hC : ∀ k : ℕ, k < 3 → ‖av ξ k * ((fl k : ℝ) : ℂ)‖ ≤ 1 := by
    intro k _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hfl0 k)]
    calc ‖av ξ k‖ * fl k ≤ 1 * 1 := mul_le_mul (norm_av_le ξ k) (hfl1 k) (hfl0 k) zero_le_one
      _ = 1 := one_mul 1
  have h := abel_bound_range (av ξ) fl N 3 (av_bound ξ hξ) (fun k _ => hfl0 k) hanti 1
    zero_le_one hC (M + 1)
  have e : ∑ n ∈ Ioc 0 M, av ξ n * ((Real.log n : ℝ) : ℂ) / (n : ℂ)
      = ∑ k ∈ range (M + 1), av ξ k * ((fl k : ℝ) : ℂ) :=
    (Finset.sum_congr rfl fun k _ => by unfold fl; push_cast; ring).trans
      (sum_range_succ_eq_Ioc (fun k => av ξ k * ((fl k : ℝ) : ℂ)) (by simp [fl]) M).symm
  rw [e]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h6 := mul_le_mul_of_nonneg_left (hfl1 3) (mul_nonneg zero_le_two hN)
  push_cast at h
  linarith

/-! ### M5: Σ ξ(d)Λ(d)/d is bounded -/

lemma sumG_err (hξ : ξ ≠ 1) (K : ℕ) :
    ‖DirichletCharacter.LFunction ξ 1 - ∑ m ∈ Ioc 0 K, Ga ξ m‖
      ≤ 2 * (N : ℝ) * (((K + 1 : ℕ) : ℝ))⁻¹ := by
  have e : ∑ m ∈ Ioc 0 K, Ga ξ m = sA ξ (K + 1) := by
    unfold sA
    exact (Finset.sum_congr rfl fun k _ => by rw [Ga_apply]; push_cast; ring).trans
      (sum_range_succ_eq_Ioc (fun k => av ξ k * (((k : ℝ)⁻¹ : ℝ) : ℂ)) (by simp) K).symm
  rw [e]
  exact sA_err ξ hξ (K + 1) (by omega)

lemma T_bound (hξ : ξ ≠ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, ‖∑ d ∈ Ioc 0 M, Fa ξ d‖ ≤ K := by
  have hL : DirichletCharacter.LFunction ξ 1 ≠ 0 :=
    DirichletCharacter.LFunction_apply_one_ne_zero hξ
  have hLn : 0 < ‖DirichletCharacter.LFunction ξ 1‖ := norm_pos_iff.2 hL
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNl : 0 ≤ 2 * (N : ℝ) * (Real.log 4 + 4) :=
    mul_nonneg (mul_nonneg zero_le_two hN) (by linarith)
  refine ⟨(3 + 2 * (N : ℝ) + 2 * (N : ℝ) * (Real.log 4 + 4))
    / ‖DirichletCharacter.LFunction ξ 1‖, div_nonneg (by linarith) hLn.le, fun M => ?_⟩
  rw [le_div_iff₀ hLn, ← norm_mul]
  have hid : (∑ d ∈ Ioc 0 M, Fa ξ d) * DirichletCharacter.LFunction ξ 1
      = ∑ n ∈ Ioc 0 M, av ξ n * ((Real.log n : ℝ) : ℂ) / (n : ℂ)
        + ∑ d ∈ Ioc 0 M, Fa ξ d
            * (DirichletCharacter.LFunction ξ 1 - ∑ m ∈ Ioc 0 (M / d), Ga ξ m) := by
    rw [m3, ← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hid]
  have hE : ‖∑ d ∈ Ioc 0 M, Fa ξ d
        * (DirichletCharacter.LFunction ξ 1 - ∑ m ∈ Ioc 0 (M / d), Ga ξ m)‖
      ≤ 2 * (N : ℝ) * (Real.log 4 + 4) := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · rw [Finset.Ioc_self, Finset.sum_empty, norm_zero]; exact hNl
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hM' : (M : ℝ) ≠ 0 := hMr.ne'
    have hterm : ∀ d ∈ Ioc 0 M, ‖Fa ξ d
          * (DirichletCharacter.LFunction ξ 1 - ∑ m ∈ Ioc 0 (M / d), Ga ξ m)‖
        ≤ 2 * (N : ℝ) / M * Λ d := by
      intro d hd
      obtain ⟨hd0, hdM⟩ := Finset.mem_Ioc.1 hd
      have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
      have hd' : (d : ℝ) ≠ 0 := hdr.ne'
      have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
      have h1 : ‖Fa ξ d‖ ≤ Λ d / d := by
        rw [Fa_apply, norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast,
          Real.norm_of_nonneg hΛ]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hΛ (norm_av_le ξ d)) hdr.le
      have hK : (0 : ℝ) < ((M / d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      have h2 : (((M / d + 1 : ℕ) : ℝ))⁻¹ ≤ d / M := by
        have h3 : (M : ℝ) < d * ((M / d + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_mul_div_succ M hd0
        rw [inv_eq_one_div, div_le_div_iff₀ hK hMr]
        linarith
      have h4 := sumG_err ξ hξ (M / d)
      calc ‖Fa ξ d * (DirichletCharacter.LFunction ξ 1 - ∑ m ∈ Ioc 0 (M / d), Ga ξ m)‖
          = ‖Fa ξ d‖ * ‖DirichletCharacter.LFunction ξ 1 - ∑ m ∈ Ioc 0 (M / d), Ga ξ m‖ :=
            norm_mul _ _
        _ ≤ (Λ d / d) * (2 * (N : ℝ) * (d / M)) := by
            refine mul_le_mul h1 (h4.trans ?_) (norm_nonneg _) (div_nonneg hΛ hdr.le)
            exact mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two hN)
        _ = 2 * (N : ℝ) / M * Λ d := by field_simp
    calc ‖∑ d ∈ Ioc 0 M, Fa ξ d
          * (DirichletCharacter.LFunction ξ 1 - ∑ m ∈ Ioc 0 (M / d), Ga ξ m)‖
        ≤ ∑ d ∈ Ioc 0 M, ‖Fa ξ d
          * (DirichletCharacter.LFunction ξ 1 - ∑ m ∈ Ioc 0 (M / d), Ga ξ m)‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Ioc 0 M, 2 * (N : ℝ) / M * Λ d := Finset.sum_le_sum hterm
      _ = 2 * (N : ℝ) / M * Chebyshev.psi M := by
          rw [← Finset.mul_sum, Chebyshev.psi, Nat.floor_natCast]
      _ ≤ 2 * (N : ℝ) / M * ((Real.log 4 + 4) * M) :=
          mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hMr.le)
            (div_nonneg (mul_nonneg zero_le_two hN) hMr.le)
      _ = 2 * (N : ℝ) * (Real.log 4 + 4) := by field_simp
  exact (norm_add_le _ _).trans (by linarith [m4 ξ hξ M])

/-! ### M6: drop the prime powers -/

/-- u k = ξ(k) log k / k on primes, 0 elsewhere. -/
def uv (k : ℕ) : ℂ := av ξ k * ((Mertens2.c k : ℝ) : ℂ)

lemma U_bound (hξ : ξ ≠ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖∑ k ∈ range n, uv ξ k‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := T_bound ξ hξ
  obtain ⟨D, hD0, hD⟩ := Mertens2.sum_d_bound
  have hIoc : ∀ M : ℕ, ‖∑ k ∈ Ioc 0 M, uv ξ k‖ ≤ K + D := by
    intro M
    have e : ∑ k ∈ Ioc 0 M, uv ξ k
        = ∑ k ∈ Ioc 0 M, Fa ξ k - ∑ k ∈ Ioc 0 M, av ξ k * ((Mertens2.d k : ℝ) : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Fa_apply]; unfold uv Mertens2.d; push_cast; ring
    have h2 : ‖∑ k ∈ Ioc 0 M, av ξ k * ((Mertens2.d k : ℝ) : ℂ)‖ ≤ D := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)).trans (hD M)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Mertens2.d_nonneg k)]
      exact mul_le_of_le_one_left (Mertens2.d_nonneg k) (norm_av_le ξ k)
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (hK M) h2)
  refine ⟨K + D, by linarith, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Finset.range_zero, Finset.sum_empty, norm_zero]; linarith
  · obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by omega⟩
    rw [sum_range_succ_eq_Ioc (uv ξ) (by simp [uv, Mertens2.c_zero]) M]
    exact hIoc M

/-! ### M7: Abel summation with 1/log -/

/-- Σ_{k < n} u k / log k = Σ_{p < n} ξ(p)/p. -/
def sP (n : ℕ) : ℂ := ∑ k ∈ range n, uv ξ k * (((Real.log k)⁻¹ : ℝ) : ℂ)

lemma sum_primes_eq (x : ℝ) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ξ (p : ZMod N) / (p : ℂ)) = sP ξ (⌊x⌋₊ + 1) := by
  unfold sP
  rw [Finset.sum_filter]
  have e1 : ∑ k ∈ Icc 1 ⌊x⌋₊, (if k.Prime then ξ (k : ZMod N) / (k : ℂ) else 0)
      = ∑ k ∈ range (⌊x⌋₊ + 1), (if k.Prime then ξ (k : ZMod N) / (k : ℂ) else 0) := by
    refine Finset.sum_subset (fun k hk => ?_) (fun k hk hk' => ?_)
    · simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · have : k = 0 := by simp only [Finset.mem_Icc, Finset.mem_range] at hk hk'; omega
      simp [this]
  rw [e1]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold uv av Mertens2.c
  split_ifs with hk
  · have hk1 : (1 : ℝ) < k := by exact_mod_cast hk.one_lt
    have hlc : ((Real.log k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_pos hk1).ne'
    have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne_zero
    rw [Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_natCast]
    field_simp
  · simp

end char

/-! ### the square of a character with χ² = 1 -/

open Classical in
/-- 1/k on the primes k that are not invertible mod N, 0 elsewhere. -/
def eBad (N : ℕ) (k : ℕ) : ℝ := if k.Prime ∧ ¬ IsUnit (k : ZMod N) then 1 / (k : ℝ) else 0

lemma eBad_nonneg (N k : ℕ) : 0 ≤ eBad N k := by
  unfold eBad; split_ifs
  · positivity
  · exact le_rfl

lemma eBad_zero_of_gt (N : ℕ) [NeZero N] (k : ℕ) (hk : N < k) : eBad N k = 0 := by
  unfold eBad
  rw [if_neg]
  rintro ⟨hp, hu⟩
  apply hu
  rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have := Nat.le_of_dvd (NeZero.pos N) hd
  omega

/-- Σ_{p ≤ n} 1/p. -/
def Pr (n : ℕ) : ℝ := ∑ p ∈ (Icc 1 n).filter Nat.Prime, 1 / (p : ℝ)

/-- Σ_{p ≤ n, p ∣ N} 1/p. -/
def Eb (N n : ℕ) : ℝ := ∑ p ∈ (Icc 1 n).filter Nat.Prime, eBad N p

lemma Eb_nonneg (N n : ℕ) : 0 ≤ Eb N n := Finset.sum_nonneg fun k _ => eBad_nonneg N k

lemma Eb_eq (N : ℕ) [NeZero N] (n : ℕ) (h : N ≤ n) : Eb N n = Eb N N := by
  unfold Eb
  symm
  refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl h))
    (fun k hk hk' => eBad_zero_of_gt N k ?_)
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk hk'
  by_contra hlt
  exact hk' ⟨⟨hk.1.1, by omega⟩, hk.2⟩

lemma Eb_le (N : ℕ) [NeZero N] (n : ℕ) : Eb N n ≤ Eb N N := by
  rcases le_total n N with h | h
  · unfold Eb
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl h))
      (fun k _ _ => eBad_nonneg N k)
  · exact (Eb_eq N n h).le

lemma term_sq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hsq : χ ^ 2 = 1) (p : ℕ)
    (hp : p.Prime) :
    χ (p : ZMod N) ^ 2 / (p : ℂ) = ((1 / (p : ℝ) - eBad N p : ℝ) : ℂ) := by
  by_cases hu : IsUnit (p : ZMod N)
  · have h1 : χ (p : ZMod N) ^ 2 = 1 := by
      rw [← MulChar.pow_apply' χ two_ne_zero, hsq, MulChar.one_apply hu]
    have h2 : eBad N p = 0 := by simp [eBad, hu]
    rw [h1, h2]; simp
  · have h1 : χ (p : ZMod N) = 0 := MulChar.map_nonunit χ hu
    have h2 : eBad N p = 1 / (p : ℝ) := by simp [eBad, hu, hp]
    rw [h1, h2]; simp

end ChebyshevBias.RaceQ.MertensChiA

namespace ChebyshevBias.RaceQ
open MertensChiA

/-- **Mertens for a non-principal character** (unconditional): Σ_{p ≤ x} ξ(p)/p = c + O(1/log x). -/
theorem stmtMertensChiA : StmtMertensChi := by
  intro N _ ξ hξ
  obtain ⟨K, hK0, hK⟩ := U_bound ξ hξ
  have hg0 : ∀ k : ℕ, 0 ≤ (Real.log k)⁻¹ := fun k => inv_nonneg.2 (Real.log_natCast_nonneg k)
  have hga : ∀ k : ℕ, 2 ≤ k → (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log k)⁻¹ := by
    intro k hk
    have h1 : (1 : ℝ) < k := by exact_mod_cast hk
    exact inv_anti₀ (Real.log_pos h1) (Real.log_le_log (by linarith) (by push_cast; linarith))
  have htail : ∀ m n, 2 ≤ m → m ≤ n → ‖sP ξ n - sP ξ m‖ ≤ 2 * K * (Real.log m)⁻¹ := by
    intro m n hm hmn
    unfold sP
    rw [← Finset.sum_Ico_eq_sub _ hmn]
    exact abel_bound (uv ξ) (fun k => (Real.log k)⁻¹) K m hK (fun k _ => hg0 k)
      (fun k hk => hga k (hm.trans hk)) n hmn
  have hlim0 : Tendsto (fun m : ℕ => 2 * K * (Real.log m)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (Real.log m)⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using h1.const_mul (2 * K)
  obtain ⟨c, -, hc⟩ := limit_of_tail (sP ξ) _ 2 hlim0 htail
  refine ⟨c, 2 * K, fun x hx => ?_⟩
  rw [sum_primes_eq]
  have hfl : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := hc (⌊x⌋₊ + 1) (by omega)
  rw [norm_sub_rev] at h
  refine h.trans ?_
  have hx1 : (1 : ℝ) < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hle : Real.log x ≤ Real.log ((⌊x⌋₊ + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by push_cast; exact (Nat.lt_floor_add_one x).le)
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hlx hle) (mul_nonneg zero_le_two hK0)

/-- Σ_{p ≤ x} χ(p)²/p = [χ² = χ₀] log log x + c + O(1/log x), from Mertens' second theorem (G1). -/
theorem stmtMertensSqA_of (hG1 : Race4.StmtG1) : StmtMertensSq := by
  intro N _ χ
  by_cases hsq : χ ^ 2 = 1
  · obtain ⟨M, C, hMC⟩ := hG1
    have hc0n : 0 ≤ Eb N N := Eb_nonneg N N
    have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    refine ⟨((M - Eb N N : ℝ) : ℂ), C + Eb N N * Real.log N, fun x hx => ?_⟩
    have hx1 : (1 : ℝ) < x := by linarith
    have hlx : 0 < Real.log x := Real.log_pos hx1
    have hsum : (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, χ (p : ZMod N) ^ 2 / (p : ℂ))
        = ((Pr ⌊x⌋₊ - Eb N ⌊x⌋₊ : ℝ) : ℂ) := by
      unfold Pr Eb
      rw [← Finset.sum_sub_distrib, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun p hp => term_sq χ hsq p (Finset.mem_filter.1 hp).2
    have hE : |Eb N ⌊x⌋₊ - Eb N N| ≤ Eb N N * Real.log N / Real.log x := by
      rcases le_or_gt (N : ℝ) x with h | h
      · rw [Eb_eq N ⌊x⌋₊ (Nat.le_floor h), sub_self, abs_zero]
        exact div_nonneg (mul_nonneg hc0n hlogN) hlx.le
      · have h1 : Real.log x ≤ Real.log N := Real.log_le_log (by linarith) h.le
        have h2 : Eb N N ≤ Eb N N * Real.log N / Real.log x := by
          rw [le_div_iff₀ hlx]; exact mul_le_mul_of_nonneg_left h1 hc0n
        have h3 := Eb_le N ⌊x⌋₊
        have h4 := Eb_nonneg N ⌊x⌋₊
        rw [abs_le]; constructor <;> linarith
    have hG : |Pr ⌊x⌋₊ - Real.log (Real.log x) - M| ≤ C / Real.log x := hMC x hx
    simp only [sqInd, if_pos hsq, one_mul]
    rw [hsum]
    have hrw : ((Pr ⌊x⌋₊ - Eb N ⌊x⌋₊ : ℝ) : ℂ) - ((Real.log (Real.log x) : ℝ) : ℂ)
          - ((M - Eb N N : ℝ) : ℂ)
        = (((Pr ⌊x⌋₊ - Real.log (Real.log x) - M) - (Eb N ⌊x⌋₊ - Eb N N) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hrw, Complex.norm_real, Real.norm_eq_abs]
    calc |(Pr ⌊x⌋₊ - Real.log (Real.log x) - M) - (Eb N ⌊x⌋₊ - Eb N N)|
        ≤ |Pr ⌊x⌋₊ - Real.log (Real.log x) - M| + |Eb N ⌊x⌋₊ - Eb N N| := abs_sub _ _
      _ ≤ C / Real.log x + Eb N N * Real.log N / Real.log x := add_le_add hG hE
      _ = (C + Eb N N * Real.log N) / Real.log x := by ring
  · obtain ⟨c, C, h⟩ := stmtMertensChiA N (χ ^ 2) hsq
    refine ⟨c, C, fun x hx => ?_⟩
    have h1 := h x hx
    have e : ∀ p : ℕ, (χ ^ 2) (p : ZMod N) = χ (p : ZMod N) ^ 2 :=
      fun p => MulChar.pow_apply' χ two_ne_zero _
    simp only [e] at h1
    simp only [sqInd, if_neg hsq, zero_mul, sub_zero]
    exact h1

/-- the same, unconditional (G1 = `ChebyshevBias.mertens_second`). -/
theorem stmtMertensSqA : StmtMertensSq := stmtMertensSqA_of mertens_second

end ChebyshevBias.RaceQ

