/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Race4/Sanity.lean — sanity lemmas for the frozen definitions of ChebyshevBias/Race4/Defs.lean
(outline §3, S1–S4, S7 and the small value checks). No hypotheses anywhere.
S5/S6/S8 live in Race4/Chi4.lean, S9 in Race4/Density.lean.
S10 (comment only): the *unweighted* race {x : π(x;4,3) > π(x;4,1)} has no natural density
(Kaczorowski); the weight p^{-1/2} in piHalf is essential.
-/
import ChebyshevBias.Race4.Defs

set_option linter.all false

open MeasureTheory Filter Topology Real

noncomputable section
namespace ChebyshevBias.Race4.Sanity

/-! ## residues mod 4 of natural numbers -/

theorem natCast_eq_one_iff (p : ℕ) : ((p : ZMod 4) = 1) ↔ p % 4 = 1 := by
  have h := ZMod.natCast_eq_natCast_iff' p 1 4
  simpa using h

theorem natCast_eq_three_iff (p : ℕ) : ((p : ZMod 4) = 3) ↔ p % 4 = 3 := by
  have h := ZMod.natCast_eq_natCast_iff' p 3 4
  simpa using h

theorem chi4_nat_even {n : ℕ} (h : n % 2 = 0) : ZMod.χ₄ (n : ZMod 4) = 0 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [h]

/-! ## S2: piHalf depends only on ⌊x⌋₊, is nonnegative, monotone, zero below 2 -/

theorem piHalf_floor (x : ℝ) (q : ℕ) (a : ZMod q) : piHalf x q a = piHalf (⌊x⌋₊ : ℝ) q a := by
  unfold piHalf; rw [Nat.floor_natCast]

theorem piHalf_nonneg (x : ℝ) (q : ℕ) (a : ZMod q) : 0 ≤ piHalf x q a := by
  unfold piHalf
  exact Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _

theorem piHalf_mono (q : ℕ) (a : ZMod q) : Monotone (fun x : ℝ => piHalf x q a) := by
  intro x y hxy
  show piHalf x q a ≤ piHalf y q a
  unfold piHalf
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hxy))
  · intro p _ _; exact Real.rpow_nonneg (Nat.cast_nonneg p) _

theorem piHalf_of_lt_two {x : ℝ} (hx : x < 2) (q : ℕ) (a : ZMod q) : piHalf x q a = 0 := by
  unfold piHalf
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  have h1 : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).2 (by exact_mod_cast hx)
  have h2 : 2 ≤ p := hp.2.1.two_le
  omega

/-- S2: the two classes together give the sum over the odd primes. -/
theorem piHalf_one_add_three (x : ℝ) :
    piHalf x 4 1 + piHalf x 4 3
      = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≠ 2), (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold piHalf
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rcases hp.eq_two_or_odd with h | h
    · have e1 : ¬ (Nat.Prime p ∧ (p : ZMod 4) = 1) := by rw [natCast_eq_one_iff]; omega
      have e3 : ¬ (Nat.Prime p ∧ (p : ZMod 4) = 3) := by rw [natCast_eq_three_iff]; omega
      have e2 : ¬ (Nat.Prime p ∧ p ≠ 2) := fun hh => hh.2 h
      rw [if_neg e1, if_neg e3, if_neg e2, add_zero]
    · have h2 : p ≠ 2 := by omega
      have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases h4 with h4 | h4 <;> simp [hp, natCast_eq_one_iff, natCast_eq_three_iff, h4, h2]
  · simp [hp]

/-- S4: the difference of the two classes is the χ₄-twisted sum over primes. -/
theorem piHalf_one_sub_three (x : ℝ) :
    piHalf x 4 1 - piHalf x 4 3
      = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold piHalf
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rcases hp.eq_two_or_odd with h | h
    · have h4 : p % 4 = 2 := by omega
      have hc : ZMod.χ₄ (p : ZMod 4) = 0 := chi4_nat_even (by omega)
      simp [hp, natCast_eq_one_iff, natCast_eq_three_iff, h4, hc]
    · have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases h4 with h4 | h4
      · simp [hp, natCast_eq_one_iff, natCast_eq_three_iff, h4, ZMod.χ₄_nat_one_mod_four h4]
      · simp [hp, natCast_eq_one_iff, natCast_eq_three_iff, h4, ZMod.χ₄_nat_three_mod_four h4]
  · simp [hp]

/-! ## S1: explicit values at x = 10 -/

theorem filter_ten_three :
    (Finset.Icc 1 10).filter (fun p : ℕ => p.Prime ∧ (p : ZMod 4) = 3) = {3, 7} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
    natCast_eq_three_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp, hz⟩
    interval_cases p <;> first | omega | (exact absurd hp (by norm_num))
  · rintro (rfl | rfl) <;> refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem filter_ten_one :
    (Finset.Icc 1 10).filter (fun p : ℕ => p.Prime ∧ (p : ZMod 4) = 1) = {5} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, natCast_eq_one_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp, hz⟩
    interval_cases p <;> first | omega | (exact absurd hp (by norm_num))
  · rintro rfl; refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem piHalf_ten_three : piHalf 10 4 3 = (3 : ℝ) ^ (-(1 / 2 : ℝ)) + (7 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold piHalf
  rw [show ⌊(10 : ℝ)⌋₊ = 10 from Nat.floor_ofNat 10, filter_ten_three,
    Finset.sum_pair (by norm_num)]
  simp only [Nat.cast_ofNat]

theorem piHalf_ten_one : piHalf 10 4 1 = (5 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold piHalf
  rw [show ⌊(10 : ℝ)⌋₊ = 10 from Nat.floor_ofNat 10, filter_ten_one, Finset.sum_singleton]
  simp only [Nat.cast_ofNat]

theorem ten_mem_biasSet : (10 : ℝ) ∈ biasSet := by
  refine ⟨by norm_num, ?_⟩
  rw [piHalf_ten_one, piHalf_ten_three]
  have h1 : (5 : ℝ) ^ (-(1 / 2 : ℝ)) < (3 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num)
  have h2 : (0 : ℝ) < (7 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-- below the first prime ≡ 3 (4) nobody leads: 2 ∉ biasSet (the set is not everything). -/
theorem two_not_mem_biasSet : (2 : ℝ) ∉ biasSet := by
  rintro ⟨_, h⟩
  have h3 : piHalf 2 4 3 = 0 := by
    unfold piHalf
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc, show ⌊(2 : ℝ)⌋₊ = 2 from Nat.floor_ofNat 2,
      natCast_eq_three_iff] at hp
    omega
  have := piHalf_nonneg 2 4 1
  linarith

/-- membership in biasSet only depends on ⌊x⌋₊ (bridge to the integer statement StmtCNat). -/
theorem mem_biasSet_iff_floor (x : ℝ) :
    x ∈ biasSet ↔ 2 ≤ x ∧ piHalf (⌊x⌋₊ : ℝ) 4 1 < piHalf (⌊x⌋₊ : ℝ) 4 3 := by
  unfold biasSet
  rw [Set.mem_setOf_eq, ← piHalf_floor, ← piHalf_floor]

/-! ## S3: measurability -/

theorem measurable_piHalf (q : ℕ) (a : ZMod q) : Measurable (fun x : ℝ => piHalf x q a) :=
  (measurable_from_nat (f := fun n : ℕ =>
    ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a),
      (p : ℝ) ^ (-(1 / 2 : ℝ)))).comp Nat.measurable_floor

theorem measurableSet_biasSet : MeasurableSet biasSet := by
  unfold biasSet
  exact (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_lt (measurable_piHalf 4 1) (measurable_piHalf 4 3))

theorem measurableSet_errSet (c K : ℝ) : MeasurableSet (errSet c K) := by
  unfold errSet
  have hll : Measurable (fun x : ℝ => Real.log (Real.log x)) :=
    Real.measurable_log.comp Real.measurable_log
  have hL : Measurable (fun x : ℝ => K * (Real.log (Real.log x)) ^ 2 / Real.log x) :=
    ((hll.pow_const 2).const_mul K).div Real.measurable_log
  have hR : Measurable (fun x : ℝ =>
      |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|) :=
    continuous_abs.measurable.comp
      ((((measurable_piHalf 4 3).sub (measurable_piHalf 4 1)).sub (hll.const_mul (1 / 2))).sub
        measurable_const)
  exact (measurableSet_le measurable_const measurable_id).inter (measurableSet_lt hL hR)

/-! ## errSet / biasSet -/

theorem errSet_subset_Ici (c K : ℝ) : errSet c K ⊆ Set.Ici 2 := fun x hx => hx.1

theorem biasSet_subset_Ici : biasSet ⊆ Set.Ici 2 := fun x hx => hx.1

/-- outside the exceptional set, as soon as the main term beats the error term, class 3 leads. -/
theorem mem_biasSet_of_not_mem_errSet {c K x : ℝ} (hx : 2 ≤ x) (hE : x ∉ errSet c K)
    (hpos : 0 < (1 / 2) * Real.log (Real.log x) + c
      - K * (Real.log (Real.log x)) ^ 2 / Real.log x) :
    x ∈ biasSet := by
  refine ⟨hx, ?_⟩
  have h : |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|
      ≤ K * (Real.log (Real.log x)) ^ 2 / Real.log x := by
    by_contra hcon
    exact hE ⟨hx, not_le.1 hcon⟩
  have h' := (abs_le.1 h).1
  linarith

theorem Ici_diff_errSet_subset_biasSet (c K : ℝ) :
    {x : ℝ | 2 ≤ x ∧ 0 < (1 / 2) * Real.log (Real.log x) + c
      - K * (Real.log (Real.log x)) ^ 2 / Real.log x} \ errSet c K ⊆ biasSet :=
  fun x hx => mem_biasSet_of_not_mem_errSet hx.1.1 hx.2 hx.1.2

/-! ## S7: Hayani's constant M(4;3,1) -/

/-- Hayani's r(a) = #{u ∈ (ℤ/4ℤ)ˣ : u² = a}. -/
def rSq (a : ZMod 4) : ℕ :=
  (Finset.univ.filter (fun u : (ZMod 4)ˣ => ((u : ZMod 4)) ^ 2 = a)).card

theorem rSq_one : rSq 1 = 2 := by decide
theorem rSq_three : rSq 3 = 0 := by decide

theorem totient_four : Nat.totient 4 = 2 := by decide
theorem chi4_three : ZMod.χ₄ 3 = -1 := by decide
theorem chi4_one : ZMod.χ₄ 1 = 1 := by decide

/-- Hayani's M(4;3,1) = (1/(2φ(4)))·(r(3) − r(1) + 2(χ₄(3) − χ₄(1))·m), m = ord_{s=1/2} L(s,χ₄)
(χ₄ is the only non-principal character mod 4). -/
def hayaniM (m : ℕ) : ℝ :=
  (1 / (2 * (Nat.totient 4 : ℝ)))
    * ((rSq 3 : ℝ) - (rSq 1 : ℝ) + 2 * (((ZMod.χ₄ 3 : ℤ) : ℝ) - ((ZMod.χ₄ 1 : ℤ) : ℝ)) * m)

theorem hayaniM_eq (m : ℕ) : hayaniM m = -(1 / 2) - m := by
  unfold hayaniM
  rw [rSq_one, rSq_three, totient_four, chi4_three, chi4_one]
  push_cast
  ring

/-- at m = 0 (L(1/2,χ₄) ≠ 0) the constant is −1/2: the coefficient hard-coded in StmtB, StmtB'. -/
theorem hayaniM_zero : hayaniM 0 = -(1 / 2 : ℝ) := by
  rw [hayaniM_eq]; simp

/-! ## PiChi -/

theorem PiChi_of_lt_three {x : ℝ} (hx : x < 3) : PiChi x = 0 := by
  unfold PiChi
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_Icc] at hn
  have h1 : ⌊x⌋₊ < 3 := (Nat.floor_lt' (by norm_num)).2 (by exact_mod_cast hx)
  have h2 : n = 2 := by omega
  subst h2
  rw [chi4_nat_even (n := 2) (by norm_num)]
  simp

theorem PiChi_two : PiChi 2 = 0 := PiChi_of_lt_three (by norm_num)

theorem PiChi_three : PiChi 3 = -(1 / Real.sqrt 3) := by
  unfold PiChi
  have hI : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [show ⌊(3 : ℝ)⌋₊ = 3 from Nat.floor_ofNat 3, hI, Finset.sum_pair (by norm_num),
    chi4_nat_even (n := 2) (by norm_num), ZMod.χ₄_nat_three_mod_four (n := 3) (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 3)]
  have hl : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  push_cast
  field_simp
  simp

/-! ## gW, kTest -/

theorem gW_of_le {u : ℝ} (hu : u ≤ 1 / 4) : gW u = 0 := by
  unfold gW cutLow
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]

theorem gW_of_ge {u : ℝ} (hu : 1 / 2 ≤ u) : gW u = 1 / u := by
  unfold gW cutLow
  rw [Real.smoothTransition.one_of_one_le (by linarith)]

theorem gW_zero : gW 0 = 0 := gW_of_le (by norm_num)
theorem gW_one : gW 1 = 1 := by rw [gW_of_ge (by norm_num)]; norm_num

theorem cutW_of_nonpos {v : ℝ} (hv : v ≤ 0) : cutW v = 1 := by
  unfold cutW; exact Real.smoothTransition.one_of_one_le (by linarith)

theorem cutW_of_one_le {v : ℝ} (hv : 1 ≤ v) : cutW v = 0 := by
  unfold cutW; exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem kTest_of_le_quarter (y δ : ℝ) {u : ℝ} (hu : u ≤ 1 / 4) : kTest y δ u = 0 := by
  unfold kTest; rw [gW_of_le hu, zero_mul, Complex.ofReal_zero]

/-- on [1/2, y] the test function is 1/u. -/
theorem kTest_of_le {y δ u : ℝ} (hδ : 0 < δ) (hu : 1 / 2 ≤ u) (huy : u ≤ y) :
    kTest y δ u = ((1 / u : ℝ) : ℂ) := by
  unfold kTest
  rw [gW_of_ge hu, cutW_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), mul_one]

/-- beyond y + δ the test function vanishes. -/
theorem kTest_of_ge {y δ u : ℝ} (hδ : 0 < δ) (hu : y + δ ≤ u) : kTest y δ u = 0 := by
  unfold kTest
  rw [cutW_of_one_le (by rw [le_div_iff₀ hδ]; linarith), mul_zero, Complex.ofReal_zero]

/-- at u = log n, 2 ≤ n ≤ e^y, the test function is 1/log n (the weight in PiChi). -/
theorem kTest_log {y δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 2 ≤ n) (hny : (n : ℝ) ≤ Real.exp y) :
    kTest y δ (Real.log n) = ((1 / Real.log n : ℝ) : ℂ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have h3 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  exact kTest_of_le hδ (by linarith) ((Real.log_le_iff_le_exp (by linarith)).2 hny)

/-- at u = log n, n ≥ e^{y+δ}, the test function vanishes. -/
theorem kTest_log_of_ge {y δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (hny : Real.exp (y + δ) ≤ (n : ℝ)) : kTest y δ (Real.log n) = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact kTest_of_ge hδ ((Real.le_log_iff_exp_le hn').2 hny)

/-! ## logMeasure -/

theorem logMeasure_Icc {X : ℝ} (hX : 2 ≤ X) :
    logMeasure (Set.Icc 2 X) = ENNReal.ofReal (Real.log X - Real.log 2) := by
  unfold logMeasure
  have hint : IntegrableOn (fun t : ℝ => 1 / t) (Set.Icc 2 X) :=
    (ContinuousOn.div continuousOn_const continuousOn_id (fun t ht => by
      have := ht.1
      show t ≠ 0
      linarith)).integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc 2 X)] fun t : ℝ => 1 / t :=
    (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun t ht => by
      have h0 : (0 : ℝ) ≤ t := by linarith [ht.1]
      show (0 : ℝ) ≤ 1 / t
      positivity)
  refine (ofReal_integral_eq_lintegral_ofReal hint hnn).symm.trans ?_
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hX,
    integral_one_div_of_pos (by norm_num) (by linarith), Real.log_div (by linarith) (by norm_num)]

theorem logMeasure_Icc_lt_top {X : ℝ} (hX : 2 ≤ X) : logMeasure (Set.Icc 2 X) < ⊤ := by
  rw [logMeasure_Icc hX]; exact ENNReal.ofReal_lt_top

theorem logMeasure_empty : logMeasure ∅ = 0 := by
  unfold logMeasure; simp

end ChebyshevBias.Race4.Sanity
