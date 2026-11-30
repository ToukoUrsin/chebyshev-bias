/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Arith/Characters.lean — character orthogonality and imprimitive characters for the smoothed
twisted Chebyshev sums smoothPsi (outline C0).  Proves Iface.C_orthogonality and
Iface.C_imprimitive (no hypotheses), plus conductor glue for the mod-q output file.
-/
import ChebyshevBias.Iface

set_option linter.all false

noncomputable section

namespace ChebyshevBias.Characters

local notation "Λ" => ArithmeticFunction.vonMangoldt

lemma cutW_nonneg (v : ℝ) : 0 ≤ cutW v := Real.smoothTransition.nonneg _

lemma cutW_le_one (v : ℝ) : cutW v ≤ 1 := Real.smoothTransition.le_one _

lemma cutW_eq_zero {v : ℝ} (h : 1 ≤ v) : cutW v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cutW_eq_one {v : ℝ} (h : v ≤ 0) : cutW v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- the weight vanishes for n > exp (y + δ) -/
lemma weight_eq_zero {δ y : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : ⌊Real.exp (y + δ)⌋₊ < n) :
    cutW ((Real.log n - y) / δ) = 0 := by
  apply cutW_eq_zero
  rw [le_div_iff₀ hδ]
  have h1 : Real.exp (y + δ) < n := Nat.lt_of_floor_lt hn
  have h2 : y + δ < Real.log n := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h1)).2 h1
  linarith

/-- **Finite-sum form of smoothPsi** (for δ > 0). -/
theorem smoothPsi_eq_sum (c : ℕ → ℂ) {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    smoothPsi c δ y = ∑ n ∈ Finset.range (⌊Real.exp (y + δ)⌋₊ + 1),
      (Λ n : ℂ) * c n * ((cutW ((Real.log n - y) / δ) : ℝ) : ℂ) := by
  unfold smoothPsi
  apply tsum_eq_sum
  intro n hn
  have hlt : ⌊Real.exp (y + δ)⌋₊ < n := by
    rw [Finset.mem_range] at hn; omega
  rw [weight_eq_zero hδ hlt]; simp

/-- For δ ≤ 0 the weight is eventually 1, the series diverges (Dirichlet's theorem) and the
tsum is the junk value 0. -/
theorem smoothPsi_eq_zero_of_nonpos {q : ℕ} [NeZero q] {b : ZMod q} (hb : IsUnit b) (c : ℕ → ℂ)
    (hc : ∀ p : ℕ, p.Prime → (p : ZMod q) = b → c p = 1) {δ : ℝ} (hδ : δ ≤ 0) (y : ℝ) :
    smoothPsi c δ y = 0 := by
  unfold smoothPsi
  apply tsum_eq_zero_of_not_summable
  intro hs
  have ht := hs.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht 1 one_pos
  obtain ⟨p, hpgt, hp, hpb⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod hb (max N ⌈Real.exp (max y 1)⌉₊)
  have hpN : N ≤ p := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hpgt)
  have hpe : Real.exp (max y 1) < p :=
    Nat.lt_of_ceil_lt (lt_of_le_of_lt (le_max_right _ _) hpgt)
  have hp0 : (0:ℝ) < p := lt_trans (Real.exp_pos _) hpe
  have hlog : max y 1 < Real.log p := (Real.lt_log_iff_exp_lt hp0).2 hpe
  have hy : y < Real.log p := lt_of_le_of_lt (le_max_left _ _) hlog
  have h1 : 1 < Real.log p := lt_of_le_of_lt (le_max_right _ _) hlog
  have hw : cutW ((Real.log p - y) / δ) = 1 :=
    cutW_eq_one (div_nonpos_of_nonneg_of_nonpos (by linarith) hδ)
  have h := hN p hpN
  simp only [dist_zero_right] at h
  rw [hw, hc p hp hpb, ArithmeticFunction.vonMangoldt_apply_prime hp] at h
  have hnorm : ‖((Real.log p : ℝ) : ℂ) * 1 * ((1 : ℝ) : ℂ)‖ = Real.log p := by
    rw [Complex.ofReal_one, mul_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [hnorm] at h
  linarith

/-- Σ_{n ≤ N, p ∣ n} Λ n ≤ log N for a prime p. -/
lemma sum_vonMangoldt_dvd_le (p N : ℕ) (hp : p.Prime) (hN : N ≠ 0) :
    ∑ n ∈ Finset.range (N + 1), (if p ∣ n then Λ n else 0) ≤ Real.log N := by
  have hmem : ∀ n ∈ Finset.range (N + 1), (if p ∣ n then Λ n else 0) ≠ 0 →
      n ∈ (p ^ Nat.log p N).divisors := by
    intro n hn hne
    have hpn : p ∣ n := by
      by_contra h
      simp [h] at hne
    rw [if_pos hpn] at hne
    obtain ⟨r, k, hr, hk, rfl⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hne
    have hr' : r.Prime := hr.nat_prime
    have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr').1 (hp.dvd_of_dvd_pow hpn)
    subst hpr
    have hle : p ^ k ≤ N := by
      rw [Finset.mem_range] at hn; omega
    have hk' : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hle
    exact Nat.mem_divisors.2 ⟨pow_dvd_pow p hk', pow_ne_zero _ hp.ne_zero⟩
  calc ∑ n ∈ Finset.range (N + 1), (if p ∣ n then Λ n else 0)
      = ∑ n ∈ (Finset.range (N + 1)).filter (fun n => n ∈ (p ^ Nat.log p N).divisors),
          (if p ∣ n then Λ n else 0) := (Finset.sum_filter_of_ne hmem).symm
    _ ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n => n ∈ (p ^ Nat.log p N).divisors), Λ n := by
        apply Finset.sum_le_sum
        intro n _
        split_ifs
        · exact le_rfl
        · exact ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ n ∈ (p ^ Nat.log p N).divisors, Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.1 hn).2)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((p ^ Nat.log p N : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log N :=
        Real.log_le_log (by exact_mod_cast pow_pos hp.pos _)
          (by exact_mod_cast Nat.pow_log_le_self p hN)

lemma card_primeFactors_le (q : ℕ) : q.primeFactors.card ≤ q := by
  have hsub : q.primeFactors ⊆ Finset.Ioc 0 q := by
    intro p hp
    have hp' := Nat.mem_primeFactors.1 hp
    exact Finset.mem_Ioc.2 ⟨hp'.1.pos, Nat.le_of_dvd (Nat.pos_of_ne_zero hp'.2.2) hp'.2.1⟩
  calc q.primeFactors.card ≤ (Finset.Ioc 0 q).card := Finset.card_le_card hsub
    _ = q := by simp

/-- Σ_{n ≤ N, gcd(n,q) > 1} Λ n ≤ q · log N. -/
lemma sum_vonMangoldt_not_coprime_le (q N : ℕ) (hq : q ≠ 0) (hN : N ≠ 0) :
    ∑ n ∈ Finset.range (N + 1), (if n.Coprime q then 0 else Λ n) ≤ q * Real.log N := by
  have hnn : ∀ (n p : ℕ), (0:ℝ) ≤ (if p ∣ n then Λ n else 0) := by
    intro n p
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  have hterm : ∀ n ∈ Finset.range (N + 1), (if n.Coprime q then 0 else Λ n)
      ≤ ∑ p ∈ q.primeFactors, (if p ∣ n then Λ n else 0) := by
    intro n _
    split_ifs with h
    · exact Finset.sum_nonneg (fun p _ => hnn n p)
    · obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.1 h
      have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpq, hq⟩
      calc Λ n = (fun p : ℕ => if p ∣ n then Λ n else 0) p := by simp [hpn]
        _ ≤ ∑ p ∈ q.primeFactors, (fun p : ℕ => if p ∣ n then Λ n else 0) p :=
            Finset.single_le_sum (fun p _ => hnn n p) hmem
  calc ∑ n ∈ Finset.range (N + 1), (if n.Coprime q then 0 else Λ n)
      ≤ ∑ n ∈ Finset.range (N + 1), ∑ p ∈ q.primeFactors, (if p ∣ n then Λ n else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ Finset.range (N + 1), (if p ∣ n then Λ n else 0) :=
        Finset.sum_comm
    _ ≤ ∑ p ∈ q.primeFactors, Real.log N :=
        Finset.sum_le_sum (fun p hp =>
          sum_vonMangoldt_dvd_le p N (Nat.prime_of_mem_primeFactors hp) hN)
    _ = q.primeFactors.card * Real.log N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ q * Real.log N := by
        apply mul_le_mul_of_nonneg_right _
          (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN))
        exact_mod_cast card_primeFactors_le q

/-! ## Conductor glue -/

/-- the conductor of a character of nonzero level is nonzero -/
theorem neZero_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

theorem primitiveCharacter_isPrimitive {q : ℕ} (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive

theorem conductor_eq_one_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.conductor = 1 ↔ χ = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).symm

theorem conductor_dvd {q : ℕ} (χ : DirichletCharacter ℂ q) : χ.conductor ∣ q :=
  χ.conductor_dvd_level

/-- 1 < χ.conductor for a nontrivial character of nonzero level -/
theorem one_lt_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : χ ≠ 1) :
    1 < χ.conductor := by
  have h0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have h1 : χ.conductor ≠ 1 := fun h' => h ((conductor_eq_one_iff χ).1 h')
  omega

/-- a character of level 1 is identically 1 -/
theorem apply_eq_one_of_level_one {m : ℕ} (hm : m = 1) (ψ : DirichletCharacter ℂ m)
    (x : ZMod m) : ψ x = 1 := by
  subst hm
  rw [DirichletCharacter.level_one ψ]
  exact MulChar.one_apply (isUnit_of_subsingleton x)

/-- the primitive character agrees with the character on integers coprime to the level -/
theorem primitiveCharacter_natCast_of_coprime {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ}
    (hc : n.Coprime q) : χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod q) := by
  have h := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ (a := (n : ℤ))
    (Nat.isCoprime_iff_coprime.2 hc)
  simpa using h

/-- conductor 1: the primitive character's smoothed sum is the untwisted one -/
theorem smoothPsi_primitiveCharacter_of_conductor_eq_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    (h : χ.conductor = 1) (δ y : ℝ) :
    smoothPsi (fun n => χ.primitiveCharacter (n : ZMod χ.conductor)) δ y
      = smoothPsi (fun _ => 1) δ y := by
  congr 1
  funext n
  exact apply_eq_one_of_level_one h _ _

end ChebyshevBias.Characters

namespace ChebyshevBias

open ChebyshevBias.Characters

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- **C0, orthogonality**: φ(q)·smoothPsi(1_{n ≡ a}) = Σ_χ χ(a⁻¹)·smoothPsi(χ). -/
theorem c_orthogonality : Iface.C_orthogonality := by
  unfold Iface.C_orthogonality
  intro q _ a ha δ y
  rcases le_or_gt δ 0 with hδ | hδ
  · have hL : smoothPsi (fun n : ℕ => if (n : ZMod q) = a then (1:ℂ) else 0) δ y = 0 :=
      smoothPsi_eq_zero_of_nonpos ha _ (fun p _ hpa => by simp [hpa]) hδ y
    have hR : ∀ χ : DirichletCharacter ℂ q, smoothPsi (fun n : ℕ => χ (n : ZMod q)) δ y = 0 :=
      fun χ => smoothPsi_eq_zero_of_nonpos (isUnit_one : IsUnit (1 : ZMod q)) _
        (fun p _ hp1 => by simp [hp1]) hδ y
    simp [hL, hR]
  · simp only [smoothPsi_eq_sum _ hδ y, Complex.ofReal_natCast]
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    have h := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha (n : ZMod q)
    have key : ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * ((Λ n : ℂ) * χ (n : ZMod q)
          * ((cutW ((Real.log n - y) / δ) : ℝ) : ℂ))
        = (Λ n : ℂ) * ((cutW ((Real.log n - y) / δ) : ℝ) : ℂ)
          * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (n : ZMod q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      ring
    rw [key, h]
    by_cases h1 : (n : ZMod q) = a
    · rw [if_pos h1, if_pos h1.symm]; ring
    · rw [if_neg h1, if_neg (fun h' => h1 h'.symm)]; ring

/-- **C0, imprimitive characters**: replacing χ by its primitive character changes smoothPsi
by at most q·(y+1). -/
theorem c_imprimitive : Iface.C_imprimitive := by
  unfold Iface.C_imprimitive
  intro q _ χ δ y hδ hδ1 hy
  have hq : q ≠ 0 := NeZero.ne q
  have hexp1 : (1:ℝ) ≤ Real.exp (y + δ) := Real.one_le_exp (by linarith)
  have hN : ⌊Real.exp (y + δ)⌋₊ ≠ 0 := by
    have h1 : 1 ≤ ⌊Real.exp (y + δ)⌋₊ := Nat.le_floor (by simpa using hexp1)
    omega
  have hlogN : Real.log (⌊Real.exp (y + δ)⌋₊ : ℕ) ≤ y + 1 := by
    have h1 : ((⌊Real.exp (y + δ)⌋₊ : ℕ) : ℝ) ≤ Real.exp (y + δ) :=
      Nat.floor_le (Real.exp_pos _).le
    have h2 : Real.log (⌊Real.exp (y + δ)⌋₊ : ℕ) ≤ Real.log (Real.exp (y + δ)) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hN) h1
    rw [Real.log_exp] at h2
    linarith
  have hterm : ∀ n : ℕ,
      ‖(Λ n : ℂ) * χ (n : ZMod q) * ((cutW ((Real.log n - y) / δ) : ℝ) : ℂ)
        - (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)
          * ((cutW ((Real.log n - y) / δ) : ℝ) : ℂ)‖
      ≤ (if n.Coprime q then 0 else Λ n) := by
    intro n
    have hW : ‖((cutW ((Real.log n - y) / δ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (cutW_nonneg _)]
      exact cutW_le_one _
    split_ifs with hc
    · rw [primitiveCharacter_natCast_of_coprime χ hc, sub_self, norm_zero]
    · have h0 : χ (n : ZMod q) = 0 :=
        MulChar.map_nonunit χ (fun h => hc ((ZMod.isUnit_iff_coprime n q).1 h))
      rw [h0, mul_zero, zero_mul, zero_sub, norm_neg, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have := mul_le_mul (mul_le_mul_of_nonneg_left
        (DirichletCharacter.norm_le_one χ.primitiveCharacter (n : ZMod χ.conductor))
        (ArithmeticFunction.vonMangoldt_nonneg (n := n))) hW (norm_nonneg _)
        (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg zero_le_one)
      linarith
  rw [smoothPsi_eq_sum _ hδ y, smoothPsi_eq_sum _ hδ y, ← Finset.sum_sub_distrib]
  calc ‖∑ n ∈ Finset.range (⌊Real.exp (y + δ)⌋₊ + 1),
        ((Λ n : ℂ) * χ (n : ZMod q) * ((cutW ((Real.log n - y) / δ) : ℝ) : ℂ)
        - (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)
          * ((cutW ((Real.log n - y) / δ) : ℝ) : ℂ))‖
      ≤ ∑ n ∈ Finset.range (⌊Real.exp (y + δ)⌋₊ + 1),
        ‖(Λ n : ℂ) * χ (n : ZMod q) * ((cutW ((Real.log n - y) / δ) : ℝ) : ℂ)
        - (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)
          * ((cutW ((Real.log n - y) / δ) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (⌊Real.exp (y + δ)⌋₊ + 1), (if n.Coprime q then 0 else Λ n) :=
        Finset.sum_le_sum (fun n _ => hterm n)
    _ ≤ q * Real.log (⌊Real.exp (y + δ)⌋₊ : ℕ) := sum_vonMangoldt_not_coprime_le q _ hq hN
    _ ≤ q * (y + 1) := mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg q)

/-- Orthogonality with every character replaced by its primitive character, with the error
#(characters mod q)·q·(y+1) (consequence of c_orthogonality and c_imprimitive). -/
theorem orthogonality_primitive (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (δ y : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hy : 1 ≤ y) :
    ‖((q.totient : ℝ) : ℂ) * smoothPsi (fun n => if (n : ZMod q) = a then 1 else 0) δ y
      - ∑ χ : DirichletCharacter ℂ q,
          χ a⁻¹ * smoothPsi (fun n => χ.primitiveCharacter (n : ZMod χ.conductor)) δ y‖
      ≤ (Fintype.card (DirichletCharacter ℂ q) : ℝ) * (q * (y + 1)) := by
  have h1 := c_orthogonality
  have h2 := c_imprimitive
  unfold Iface.C_orthogonality at h1
  unfold Iface.C_imprimitive at h2
  rw [h1 q a ha δ y, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
      ‖χ a⁻¹ * smoothPsi (fun n => χ (n : ZMod q)) δ y
        - χ a⁻¹ * smoothPsi (fun n => χ.primitiveCharacter (n : ZMod χ.conductor)) δ y‖
      ≤ (q : ℝ) * (y + 1) := by
    intro χ _
    rw [← mul_sub, norm_mul]
    have h3 := h2 q χ δ y hδ hδ1 hy
    have h4 : ‖χ a⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    calc ‖χ a⁻¹‖ * ‖smoothPsi (fun n => χ (n : ZMod q)) δ y
          - smoothPsi (fun n => χ.primitiveCharacter (n : ZMod χ.conductor)) δ y‖
        ≤ 1 * ((q : ℝ) * (y + 1)) := mul_le_mul h4 h3 (norm_nonneg _) zero_le_one
      _ = (q : ℝ) * (y + 1) := one_mul _
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end ChebyshevBias
