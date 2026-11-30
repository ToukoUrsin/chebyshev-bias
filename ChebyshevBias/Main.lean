/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Main.lean — the headline theorems.

Chebyshev's bias from GRH alone (no linear-independence hypothesis), on top of the two upstream
axioms of `ChebyshevBias/Upstream.lean`:

* `wintner`              — Wintner 1935: `e^{−y/2}(ψ(e^y) − e^y)` has a limiting distribution (RH).
* `wintner_log`          — the same in the variable `x = e^y`, logarithmic averages.
* `rubinstein_sarnak`    — Rubinstein–Sarnak 1994, Theorem 1.1 (GRH for Dirichlet L-functions).
* `rubinstein_sarnak_coprime` — the same with residues given as natural numbers coprime to `q`.
* `weighted_race_mod4` (+ `_nat`, `_asymptotic`, `_hayani`, `_sheth`) — Hayani / Sheth: the weighted
  prime race mod 4 (GRH for `L(s, χ₄)` only). Each has a twin `…_of_GRHchi4` with that single
  hypothesis explicit and no upstream axiom.
* `RaceQ.hayani_thm_1_1` (+ `_of_GRHmod`, `_of_GRHpair`, `RaceQ.weighted_race_bias`, `RaceQ.hayani_remark`)
  — Hayani's Theorem 1.1 and Remark for every modulus `q ≥ 3`, orders `m_χ` of `L(s,χ)` at `1/2` general.
* `Cheb4.chebyshev_assertion_iff_GRHchi4`, `Cheb4.chebyshev_assertion` — Chebyshev's assertion
  `lim Σ_{p>2} (−1)^{(p−1)/2} e^{−p/x} = −∞` is equivalent to GRH for `L(s, χ₄)` (no axiom), hence holds on
  the upstream axiom.
* `Cheb4.chebyshev_assertion_implies_GRHchi4` (+ `Cheb4.chebSum_oscillation`,
  `Cheb4.LFunction_chi4_ne_zero_of_chebSum_one_sided`, `Cheb4.GRHchi4_of_chebSum_eventually_sign`) — the
  converse of Chebyshev's assertion (Landau 1918), with no axiom.
-/
import ChebyshevBias.Assembly
import ChebyshevBias.EF.SandwichB
import ChebyshevBias.Race4.Assembly
import ChebyshevBias.Race4.Extras
import ChebyshevBias.Race4.LogDensity
import ChebyshevBias.RaceQ.Assembly
import ChebyshevBias.Cheb4.Converse
import ChebyshevBias.Cheb4.Forward

set_option linter.all false

open MeasureTheory Filter Topology

namespace ChebyshevBias

/-- the sandwich core, all hypotheses discharged (no axiom) -/
theorem sandwich_core : Iface.B_sandwich :=
  sandwich block_L2_A B_zero_sums omega_bounds a_b2R_iff a_block_cesaro

/-- **Wintner (1935).** Assume the Riemann Hypothesis. Then `y ↦ e^{−y/2}·(ψ(e^y) − e^y)` has a
limiting distribution: there is a Borel probability measure `μ` on `ℝ` with
`(1/Y)·∫₀^Y f(e^{−y/2}(ψ(e^y) − e^y)) dy → ∫ f dμ` for every bounded continuous `f`. -/
theorem wintner : ∃ μ : ProbabilityMeasure ℝ, HasLimitingDistribution wintnerFun μ :=
  Assembly.wintner_of_RH' sandwich_core riemannHypothesis

/-- **Wintner, logarithmic form.** Assume RH. Then `(ψ(x) − x)/√x` has a limiting logarithmic
distribution. -/
theorem wintner_log : ∃ μ : ProbabilityMeasure ℝ,
    HasLimitingLogDistribution (fun x : ℝ => (Chebyshev.psi x - x) / Real.sqrt x) μ :=
  Assembly.wintner_log_of_RH' sandwich_core riemannHypothesis

/-- **Rubinstein–Sarnak (1994), Theorem 1.1.** Assume GRH for Dirichlet L-functions. For every modulus
`q ≥ 1` and reduced residue classes `a₁, …, a_r` mod `q` (distinct or not), the vector
`(log x/√x)·(φ(q)·π(x; q, a_i) − π(x))_{i ≤ r}` has a limiting logarithmic distribution: there is a
Borel probability measure `μ` on `ℝ^r` with
`(1/log X)·∫₂^X f(E(x)) dx/x → ∫ f dμ` for every bounded continuous `f : ℝ^r → ℝ`. -/
theorem rubinstein_sarnak (q : ℕ) [NeZero q] (r : ℕ) (a : Fin r → ZMod q) (ha : ∀ i, IsUnit (a i)) :
    ∃ μ : ProbabilityMeasure (Fin r → ℝ), HasLimitingLogDistribution (raceVector q a) μ :=
  Assembly.rs_of_GRH' sandwich_core LFunction_eq_zero_re_of_isPrimitive q r a ha

/-- Rubinstein–Sarnak Theorem 1.1 with the residues given as natural numbers coprime to `q`. -/
theorem rubinstein_sarnak_coprime (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (a : Fin r → ℕ)
    (ha : ∀ i, (a i).Coprime q) :
    ∃ μ : ProbabilityMeasure (Fin r → ℝ),
      HasLimitingLogDistribution (raceVector q (fun i => ((a i : ℕ) : ZMod q))) μ :=
  rubinstein_sarnak_nat (fun hGRH q _ r a ha => Assembly.rs_of_GRH' sandwich_core hGRH q r a ha)
    LFunction_eq_zero_re_of_isPrimitive q hq r a ha

/-! ### Twins with the hypothesis explicit (no upstream axiom) -/

theorem wintner_assuming_RH (hRH : RiemannHypothesis) :
    ∃ μ : ProbabilityMeasure ℝ, HasLimitingDistribution wintnerFun μ :=
  Assembly.wintner_of_RH' sandwich_core hRH

theorem rubinstein_sarnak_assuming_GRH (hGRH : PrimitiveDirichletLZerosOnLine)
    (q : ℕ) [NeZero q] (r : ℕ) (a : Fin r → ZMod q) (ha : ∀ i, IsUnit (a i)) :
    ∃ μ : ProbabilityMeasure (Fin r → ℝ), HasLimitingLogDistribution (raceVector q a) μ :=
  Assembly.rs_of_GRH' sandwich_core hGRH q r a ha

/-! ### The same statements with every project definition unfolded (Mathlib objects only) -/

section Explicit
open scoped BoundedContinuousFunction

/-- π(⌊x⌋) is the number of primes p ≤ x (real x, including x < 0). -/
theorem primeCounting_floor_eq_ncard (x : ℝ) :
    Nat.primeCounting ⌊x⌋₊ = Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x} := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hlt, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).1 (Nat.lt_succ_iff.1 hlt)⟩
  · rintro ⟨hp, hle⟩
    exact ⟨Nat.lt_succ_iff.2 ((Nat.le_floor_iff' hp.ne_zero).2 hle), hp⟩

/-- π(x; q, a) is the number of primes p ≤ x with p ≡ a (mod q) (real x, including x < 0). -/
theorem primeCountingMod_eq_ncard (x : ℝ) (q : ℕ) (a : ZMod q) :
    primeCountingMod x q a
      = Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ (p : ZMod q) = a} := by
  unfold primeCountingMod Nat.primeCountingMod
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hlt, hp, ha⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).1 (Nat.lt_succ_iff.1 hlt), ha⟩
  · rintro ⟨hp, hle, ha⟩
    exact ⟨Nat.lt_succ_iff.2 ((Nat.le_floor_iff' hp.ne_zero).2 hle), hp, ha⟩

/-- The Rubinstein–Sarnak statement with every project definition unfolded (Mathlib objects only). -/
theorem rs_statement_unfolded (q r : ℕ) (a : Fin r → ZMod q) (μ : ProbabilityMeasure (Fin r → ℝ)) :
    HasLimitingLogDistribution (raceVector q a) μ ↔
    ∀ f : (Fin r → ℝ) →ᵇ ℝ, Tendsto (fun X : ℝ => (1 / Real.log X) * ∫ x in (2:ℝ)..X,
        f (fun i => Real.log x / Real.sqrt x *
          ((q.totient : ℝ) * (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ (p : ZMod q) = a i} : ℝ)
            - (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x} : ℝ))) / x) atTop
      (𝓝 (∫ v, f v ∂(μ : Measure (Fin r → ℝ)))) := by
  have key : ∀ x : ℝ, raceVector q a x = fun i => Real.log x / Real.sqrt x *
          ((q.totient : ℝ) * (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ (p : ZMod q) = a i} : ℝ)
            - (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x} : ℝ)) := by
    intro x
    funext i
    show Real.log x / Real.sqrt x * ((q.totient : ℝ) * (primeCountingMod x q (a i) : ℝ)
      - (Nat.primeCounting ⌊x⌋₊ : ℝ)) = _
    rw [primeCountingMod_eq_ncard, primeCounting_floor_eq_ncard]
  unfold HasLimitingLogDistribution
  simp only [key]

/-- Wintner's statement with every project definition unfolded. -/
theorem wintner_statement_unfolded (μ : ProbabilityMeasure ℝ) :
    HasLimitingDistribution wintnerFun μ ↔
    ∀ f : ℝ →ᵇ ℝ, Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0:ℝ)..Y,
        f (Real.exp (-y / 2) * (Chebyshev.psi (Real.exp y) - Real.exp y))) atTop
      (𝓝 (∫ v, f v ∂(μ : Measure ℝ))) := Iff.rfl

/-- Rubinstein–Sarnak Theorem 1.1, stated with Mathlib objects only (no project definition). -/
theorem rubinstein_sarnak_explicit (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (a : Fin r → ℕ)
    (ha : ∀ i, (a i).Coprime q) :
    ∃ μ : ProbabilityMeasure (Fin r → ℝ), ∀ f : (Fin r → ℝ) →ᵇ ℝ,
      Tendsto (fun X : ℝ => (1 / Real.log X) * ∫ x in (2:ℝ)..X,
        f (fun i => Real.log x / Real.sqrt x *
          ((q.totient : ℝ) * (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ a i [MOD q]} : ℝ)
            - (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x} : ℝ))) / x) atTop
      (𝓝 (∫ v, f v ∂(μ : Measure (Fin r → ℝ)))) := by
  obtain ⟨μ, hμ⟩ := rubinstein_sarnak_coprime q hq r a ha
  refine ⟨μ, ?_⟩
  have h := (rs_statement_unfolded q r (fun i => ((a i : ℕ) : ZMod q)) μ).1 hμ
  simpa only [ZMod.natCast_eq_natCast_iff] using h

/-- Wintner's theorem, stated with Mathlib objects only. -/
theorem wintner_explicit :
    ∃ μ : ProbabilityMeasure ℝ, ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0:ℝ)..Y,
        f (Real.exp (-y / 2) * (Chebyshev.psi (Real.exp y) - Real.exp y))) atTop
      (𝓝 (∫ v, f v ∂(μ : Measure ℝ))) := wintner


end Explicit

/-! ## (3) The weighted prime race mod 4 (Hayani, Sheth)

`Race4.piHalf x q a = Σ_{p ≤ x, p ≡ a (q)} p^{-1/2}`. `Race4.GRHchi4`: every zero of `L(s, χ₄)` with
`0 < Re s < 1` has `Re s = 1/2`. -/

namespace Race4

/-- **Weighted race mod 4, asymptotic form with rate** (implies Sheth's Corollary and Hayani's
Thm 1.1 at q = 4). Assume GRH for `L(s, χ₄)`. There are constants `c, K` such that
`π_{1/2}(x;4,3) − π_{1/2}(x;4,1) = ½·log log x + c + O((log log x)²/log x)` with `O`-constant `K`,
outside a measurable set of `x ≥ 2` of finite logarithmic measure `∫ dx/x`. -/
theorem weighted_race_mod4_asymptotic_of_GRHchi4 (h : GRHchi4) :
    ∃ c K : ℝ, FiniteLogMeasure {x : ℝ | 2 ≤ x ∧
      K * (Real.log (Real.log x)) ^ 2 / Real.log x
        < |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|} :=
  Assembly.A h

/-- **Sheth's Corollary** (o(1) form). -/
theorem weighted_race_mod4_sheth_of_GRHchi4 (h : GRHchi4) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → FiniteLogMeasure {x : ℝ | 2 ≤ x ∧
      ε < |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|} :=
  Assembly.sheth h

/-- **Hayani, Theorem 1.1 at q = 4, (a, b) = (3, 1)**, natural-density clause, with uniqueness of
the constant. (For `2 ≤ x < e` the base `log log x` is negative and the real power is Lean's convention;
this bounded set does not affect a natural density.) -/
theorem weighted_race_mod4_hayani_of_GRHchi4 (h : GRHchi4) :
    ∃! C : ℝ, ∀ ε : ℝ, 0 < ε →
      HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1 :=
  stmtB_existsUnique Assembly.B h

/-- **Hayani, Corollary 1.2.** Assume GRH for `L(s, χ₄)`. The set of `x ≥ 2` with
`π_{1/2}(x;4,3) > π_{1/2}(x;4,1)` has natural density 1:
`meas{x ∈ [2, X] : π_{1/2}(x;4,3) > π_{1/2}(x;4,1)}/X → 1`. -/
theorem weighted_race_mod4_of_GRHchi4 (h : GRHchi4) :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x 4 1 < piHalf x 4 3} 1 :=
  Assembly.C h

/-- Hayani's Corollary 1.2 over the integers: `#{n ≤ N : π_{1/2}(n;4,3) > π_{1/2}(n;4,1)}/N → 1`. -/
theorem weighted_race_mod4_nat_of_GRHchi4 (h : GRHchi4) :
    Tendsto (fun N : ℕ => (({n : ℕ | n ≤ N ∧ piHalf n 4 1 < piHalf n 4 3}.ncard : ℝ)) / N)
      atTop (𝓝 1) :=
  Assembly.CNat h

/-- **Hayani, Theorem 1.1 at q = 4, (a, b) = (3, 1), in full**: one constant `C` such that the first
set has natural density 1 for every `ε > 0` and, for some `K > 1`, the second set has logarithmic
density 1; and `C` is the only constant for which either clause can hold. -/
theorem weighted_race_mod4_hayani_full_of_GRHchi4 (h : GRHchi4) :
    ∃ C : ℝ,
      (∀ ε : ℝ, 0 < ε → HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1) ∧
      (∃ K : ℝ, 1 < K ∧ HasLogDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|
          ≤ K * Real.log (Real.log x) / Real.log x} 1) ∧
      (∀ C' ε : ℝ, HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C'|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1 → C' = C) ∧
      (∀ C' K' : ℝ, HasLogDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C'|
          ≤ K' * Real.log (Real.log x) / Real.log x} 1 → C' = C) :=
  hayani_thm_1_1_q4 h

/-- Class 1 leads or ties only on a set of natural density 0. -/
theorem weighted_race_mod4_losers_of_GRHchi4 (h : GRHchi4) :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x 4 3 ≤ piHalf x 4 1} 0 :=
  losers h

/-- **Sheth's Corollary**, literal form: one exceptional set `S` of finite logarithmic measure, and
`π_{1/2}(x;4,3) − π_{1/2}(x;4,1) − ½·log log x → c` as `x → ∞` outside `S`. -/
theorem weighted_race_mod4_sheth_set_of_GRHchi4 (h : GRHchi4) :
    ∃ (c : ℝ) (S : Set ℝ), FiniteLogMeasure S ∧
      Tendsto (fun x : ℝ => piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c)
        (atTop ⊓ 𝓟 Sᶜ) (𝓝 0) :=
  sheth_literal h

/-- GRH for `L(s, χ₄)`, from the upstream axiom. -/
theorem grhChi4 : GRHchi4 := grhChi4_of_primitive LFunction_eq_zero_re_of_isPrimitive

theorem weighted_race_mod4_asymptotic :
    ∃ c K : ℝ, FiniteLogMeasure {x : ℝ | 2 ≤ x ∧
      K * (Real.log (Real.log x)) ^ 2 / Real.log x
        < |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|} :=
  weighted_race_mod4_asymptotic_of_GRHchi4 grhChi4

theorem weighted_race_mod4_sheth :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → FiniteLogMeasure {x : ℝ | 2 ≤ x ∧
      ε < |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|} :=
  weighted_race_mod4_sheth_of_GRHchi4 grhChi4

theorem weighted_race_mod4_hayani :
    ∃! C : ℝ, ∀ ε : ℝ, 0 < ε →
      HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1 :=
  weighted_race_mod4_hayani_of_GRHchi4 grhChi4

/-- **The weighted race mod 4 is won by the class 3 on a set of natural density 1** (Hayani Cor 1.2). -/
theorem weighted_race_mod4 :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x 4 1 < piHalf x 4 3} 1 :=
  weighted_race_mod4_of_GRHchi4 grhChi4

theorem weighted_race_mod4_nat :
    Tendsto (fun N : ℕ => (({n : ℕ | n ≤ N ∧ piHalf n 4 1 < piHalf n 4 3}.ncard : ℝ)) / N)
      atTop (𝓝 1) :=
  weighted_race_mod4_nat_of_GRHchi4 grhChi4

theorem weighted_race_mod4_hayani_full :
    ∃ C : ℝ,
      (∀ ε : ℝ, 0 < ε → HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1) ∧
      (∃ K : ℝ, 1 < K ∧ HasLogDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C|
          ≤ K * Real.log (Real.log x) / Real.log x} 1) ∧
      (∀ C' ε : ℝ, HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C'|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1 → C' = C) ∧
      (∀ C' K' : ℝ, HasLogDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x 4 3 - piHalf x 4 1 + (-(1 / 2 : ℝ)) * Real.log (Real.log x) - C'|
          ≤ K' * Real.log (Real.log x) / Real.log x} 1 → C' = C) :=
  weighted_race_mod4_hayani_full_of_GRHchi4 grhChi4

theorem weighted_race_mod4_losers :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x 4 3 ≤ piHalf x 4 1} 0 :=
  weighted_race_mod4_losers_of_GRHchi4 grhChi4

theorem weighted_race_mod4_sheth_set :
    ∃ (c : ℝ) (S : Set ℝ), FiniteLogMeasure S ∧
      Tendsto (fun x : ℝ => piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c)
        (atTop ⊓ 𝓟 Sᶜ) (𝓝 0) :=
  weighted_race_mod4_sheth_set_of_GRHchi4 grhChi4

end Race4

/-! ## Hayani's Theorem 1.1 for a general modulus (arXiv:2512.23302v3)

`π_{1/2}(x;q,a) = Σ_{p ≤ x, p ≡ a (q)} p^{−1/2}` (`piHalf`), `m_χ = ord_{s=1/2} L(s,χ)` (`mOrd`),
`r(a) = #{x mod q invertible : x² = a}` (`rSq`),
`M(q;a,b) = (r(a) − r(b) + 2 Σ_{χ ≠ χ₀} (χ(a) − χ(b)) m_χ) / (2φ(q))` (`hayaniM`, see `hayaniM_formula`).
Natural density of `A ⊆ [2,∞)`: `lim meas(A ∩ [2,X])/X`; logarithmic density:
`lim (1/log X) ∫_{A ∩ [2,X]} dx/x`. -/
namespace RaceQ
open Race4

open Classical in
/-- The constant `M(q;a,b)` of Hayani's theorem, verbatim. -/
theorem hayaniM_formula (q : ℕ) [NeZero q] (a b : ZMod q) (ha : IsUnit a) (hb : IsUnit b) :
    ((hayaniM q a b : ℝ) : ℂ) = 1 / (2 * (q.totient : ℂ)) *
      ((rSq q a : ℂ) - (rSq q b : ℂ)
        + 2 * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            (χ a - χ b) * (mOrd χ : ℂ)) := by
  have h := Assembly.mReal q a b ha hb
  have h2 : ((hayaniM q a b : ℝ) : ℂ) = hayaniMC q a b := by
    apply Complex.ext
    · simp [hayaniM]
    · simp [h]
  rw [h2]; rfl

/-- If all `L(1/2,χ) ≠ 0` (`m_χ = 0`), then `M(q;a,b) = (r(a) − r(b)) / (2φ(q))`. -/
theorem hayaniM_of_mOrd_eq_zero (q : ℕ) [NeZero q] (a b : ZMod q)
    (hm : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → mOrd χ = 0) :
    hayaniM q a b = ((rSq q a : ℝ) - (rSq q b : ℝ)) / (2 * (q.totient : ℝ)) :=
  stmtMzero q a b hm

/-- `m_χ = 0 ⇔ L(1/2,χ) ≠ 0`. -/
theorem mOrd_eq_zero_iff (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    mOrd χ = 0 ↔ DirichletCharacter.LFunction χ (1 / 2) ≠ 0 :=
  stmtOrdZero N χ hχ

/-- **Hayani, Theorem 1.1** (general modulus), with the hypothesis explicit and no upstream axiom.
Let `q ≥ 3`, `a ≠ b` invertible mod `q`, and assume GRH for every non-principal Dirichlet character
mod `q` (`GRHmod q`). Then there is a constant `C`, unique, such that
`π_{1/2}(x;q,a) − π_{1/2}(x;q,b) = −M(q;a,b)·log log x + C + O((log log x)^{3+ε}/log x)`
on a set of `x` of natural density 1 for every `ε > 0`, and
`… + O(log log x/log x)` (with some `O`-constant `K`) on a set of logarithmic density 1. -/
theorem hayani_thm_1_1_of_GRHmod (q : ℕ) [NeZero q] (hq : 3 ≤ q) (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b) (hab : a ≠ b) (hGRH : GRHmod q) :
    ∃ C : ℝ,
      (∀ ε : ℝ, 0 < ε → HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1) ∧
      (∀ C' : ℝ, (∀ ε : ℝ, 0 < ε → HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C'|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1) → C' = C) ∧
      ∃ K : ℝ, 1 < K ∧ HasLogDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C|
          ≤ K * Real.log (Real.log x) / Real.log x} 1 :=
  Assembly.hayaniFull q hq a b ha hb hab hGRH

/-- The hypothesis of Hayani's theorem follows from the upstream GRH statement. -/
theorem grhMod (q : ℕ) [NeZero q] : GRHmod q :=
  Assembly.grhModUp LFunction_eq_zero_re_of_isPrimitive q

/-- **Hayani, Theorem 1.1** (general modulus) — on the upstream GRH axiom. -/
theorem hayani_thm_1_1 (q : ℕ) [NeZero q] (hq : 3 ≤ q) (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b) (hab : a ≠ b) :
    ∃ C : ℝ,
      (∀ ε : ℝ, 0 < ε → HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1) ∧
      (∀ C' : ℝ, (∀ ε : ℝ, 0 < ε → HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C'|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1) → C' = C) ∧
      ∃ K : ℝ, 1 < K ∧ HasLogDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C|
          ≤ K * Real.log (Real.log x) / Real.log x} 1 :=
  hayani_thm_1_1_of_GRHmod q hq a b ha hb hab (grhMod q)

/-- Stronger form (Hayani's Theorem 3.1 for `t = 1_a − 1_b`, existence part; the uniqueness clauses
are in `hayani_thm_1_1_full_of_GRHpair`): GRH is needed only for the characters with `χ(a) ≠ χ(b)`
(`GRHpair q a b`). -/
theorem hayani_thm_1_1_of_GRHpair (q : ℕ) [NeZero q] (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b) (hGRH : GRHpair q a b) :
    ∃ C : ℝ,
      (∀ ε : ℝ, 0 < ε → HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1) ∧
      ∃ K : ℝ, 1 < K ∧ HasLogDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C|
          ≤ K * Real.log (Real.log x) / Real.log x} 1 :=
  Assembly.hayaniPair q a b ha hb hGRH

/-- Asymptotic form with rate: outside a set of finite logarithmic measure the deviation from
`−M·log log x + c` is at most `K (log log x)²/log x`. (This rate and the finite-logarithmic-measure
form are this project's, not Hayani's; `c` is the constant `C` of the theorems above.) -/
theorem weighted_race_asymptotic_of_GRHpair (q : ℕ) [NeZero q] (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b) (hGRH : GRHpair q a b) :
    ∃ c K : ℝ, FiniteLogMeasure {x : ℝ | 2 ≤ x ∧
      K * (Real.log (Real.log x)) ^ 2 / Real.log x
        < |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - c|} :=
  Assembly.AQ q a b ha hb hGRH

/-- **Bias in the weighted race**: if `M(q;a,b) < 0` then `π_{1/2}(x;q,a) > π_{1/2}(x;q,b)` on a
set of natural density 1. -/
theorem weighted_race_bias_of_GRHpair (q : ℕ) [NeZero q] (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b) (hGRH : GRHpair q a b) (hM : hayaniM q a b < 0) :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x q b < piHalf x q a} 1 :=
  Assembly.biasQ q a b ha hb hGRH hM

/-- The same over the integers. -/
theorem weighted_race_bias_nat_of_GRHpair (q : ℕ) [NeZero q] (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b) (hGRH : GRHpair q a b) (hM : hayaniM q a b < 0) :
    Tendsto (fun N : ℕ => (({n : ℕ | n ≤ N ∧ piHalf n q b < piHalf n q a}.ncard : ℝ)) / N)
      atTop (𝓝 1) :=
  Assembly.biasQNat q a b ha hb hGRH hM

/-- **Hayani's Remark after Theorem 1.1**, hypothesis explicit: if `L(1/2,χ) ≠ 0` for every
non-principal `χ` mod `q` and `r(a) < r(b)` (e.g. `a` a non-square and `b` a square mod `q`), then
`π_{1/2}(x;q,a) > π_{1/2}(x;q,b)` on a set of natural density 1. -/
theorem hayani_remark_of_GRHmod (q : ℕ) [NeZero q] (hq : 3 ≤ q) (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b) (hGRH : GRHmod q)
    (hL : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → DirichletCharacter.LFunction χ (1 / 2) ≠ 0)
    (hr : rSq q a < rSq q b) :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x q b < piHalf x q a} 1 :=
  Assembly.remarkL q hq a b ha hb hGRH hL hr

/-- **Hayani's Remark** — on the upstream GRH axiom. -/
theorem hayani_remark (q : ℕ) [NeZero q] (hq : 3 ≤ q) (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b)
    (hL : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → DirichletCharacter.LFunction χ (1 / 2) ≠ 0)
    (hr : rSq q a < rSq q b) :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x q b < piHalf x q a} 1 :=
  hayani_remark_of_GRHmod q hq a b ha hb (grhMod q) hL hr

/-- **Bias in the weighted race** — on the upstream GRH axiom. -/
theorem weighted_race_bias (q : ℕ) [NeZero q] (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b) (hM : hayaniM q a b < 0) :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x q b < piHalf x q a} 1 :=
  weighted_race_bias_of_GRHpair q a b ha hb (MainQ.grhpair_of_grhmod ha hb (grhMod q)) hM


/-- **Hayani, Theorem 1.1 in full, with every uniqueness clause** (and under the weaker hypothesis of
his Theorem 3.1 for `t = 1_a − 1_b`): one constant `C` serves the natural-density clause for every
`ε > 0` and the logarithmic-density clause for some `K > 1`, and `C` is the only constant for which
either clause can hold, for any single `ε` (resp. any `K'`). -/
theorem hayani_thm_1_1_full_of_GRHpair (q : ℕ) [NeZero q] (a b : ZMod q) (ha : IsUnit a)
    (hb : IsUnit b) (hG : GRHpair q a b) :
    ∃ C : ℝ,
      (∀ ε : ℝ, 0 < ε → HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1) ∧
      (∃ K : ℝ, 1 < K ∧ HasLogDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C|
          ≤ K * Real.log (Real.log x) / Real.log x} 1) ∧
      (∀ C' ε : ℝ, HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C'|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1 → C' = C) ∧
      (∀ C' K' : ℝ, HasLogDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C'|
          ≤ K' * Real.log (Real.log x) / Real.log x} 1 → C' = C) :=
  hayaniQ_full Assembly.PChi stmtOrthoPi stmtMcoef q a b ha hb hG

/-- **Hayani, Theorem 1.1 in full, with every uniqueness clause** — on the upstream GRH axiom. -/
theorem hayani_thm_1_1_full (q : ℕ) [NeZero q] (a b : ZMod q) (ha : IsUnit a) (hb : IsUnit b) :
    ∃ C : ℝ,
      (∀ ε : ℝ, 0 < ε → HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1) ∧
      (∃ K : ℝ, 1 < K ∧ HasLogDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C|
          ≤ K * Real.log (Real.log x) / Real.log x} 1) ∧
      (∀ C' ε : ℝ, HasNatDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C'|
          ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x} 1 → C' = C) ∧
      (∀ C' K' : ℝ, HasLogDensity {x : ℝ | 2 ≤ x ∧
        |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C'|
          ≤ K' * Real.log (Real.log x) / Real.log x} 1 → C' = C) :=
  hayani_thm_1_1_full_of_GRHpair q a b ha hb (MainQ.grhpair_of_grhmod ha hb (grhMod q))

/-- The integer form of the bias statement — on the upstream GRH axiom. -/
theorem weighted_race_bias_nat (q : ℕ) [NeZero q] (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b) (hM : hayaniM q a b < 0) :
    Tendsto (fun N : ℕ => (({n : ℕ | n ≤ N ∧ piHalf n q b < piHalf n q a}.ncard : ℝ)) / N)
      atTop (𝓝 1) :=
  weighted_race_bias_nat_of_GRHpair q a b ha hb (MainQ.grhpair_of_grhmod ha hb (grhMod q)) hM

open Classical in
/-- Against the class 1 the central zeros can only help: `M(q;a,1) ≤ (r(a) − r(1)) / (2φ(q))`,
whatever the orders `m_χ` are (each `Re (χ(a) − 1) ≤ 0`). -/
theorem hayaniM_one_le (q : ℕ) [NeZero q] (a : ZMod q) :
    hayaniM q a 1 ≤ ((rSq q a : ℝ) - (rSq q 1 : ℝ)) / (2 * (q.totient : ℝ)) := by
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have key : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
      (χ a - χ 1) * (mOrd χ : ℂ)).re ≤ 0 := by
    rw [Complex.re_sum]
    refine Finset.sum_nonpos fun χ _ => ?_
    have h1 : (χ a).re ≤ 1 := (Complex.re_le_norm _).trans (DirichletCharacter.norm_le_one χ a)
    have e : ((χ a - χ 1) * (mOrd χ : ℂ)).re = ((χ a).re - 1) * (mOrd χ : ℝ) := by
      simp [Complex.mul_re]
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  have e : hayaniM q a 1 = 1 / (2 * (q.totient : ℝ)) * ((rSq q a : ℝ) - (rSq q 1 : ℝ)
      + 2 * (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
      (χ a - χ 1) * (mOrd χ : ℂ)).re) := by
    unfold hayaniM hayaniMC
    have c : (1 / (2 * (q.totient : ℂ))) = ((1 / (2 * (q.totient : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [c, Complex.re_ofReal_mul]
    simp [Complex.mul_re]
  rw [e]
  have h2 : ((rSq q a : ℝ) - (rSq q 1 : ℝ)) / (2 * (q.totient : ℝ))
      = 1 / (2 * (q.totient : ℝ)) * ((rSq q a : ℝ) - (rSq q 1 : ℝ)) := by ring
  have hc : (0:ℝ) < 1 / (2 * (q.totient : ℝ)) := by positivity
  rw [h2]
  exact mul_le_mul_of_nonneg_left (by linarith) hc.le

/-- **Every non-square class beats the class 1, with no hypothesis on `L(1/2,χ)`.** If `a` is
invertible mod `q` with `r(a) < r(1)` (i.e. `a` is not a square mod `q`) and GRH holds for the
characters with `χ(a) ≠ 1`, then `π_{1/2}(x;q,a) > π_{1/2}(x;q,1)` on a set of natural density 1. -/
theorem weighted_race_vs_one_of_GRHpair (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (hG : GRHpair q a 1) (hr : rSq q a < rSq q 1) :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x q 1 < piHalf x q a} 1 := by
  refine weighted_race_bias_of_GRHpair q a 1 ha isUnit_one hG ?_
  have h := hayaniM_one_le q a
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hr' : (rSq q a : ℝ) < rSq q 1 := by exact_mod_cast hr
  have : ((rSq q a : ℝ) - (rSq q 1 : ℝ)) / (2 * (q.totient : ℝ)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

/-- **Every non-square class beats the class 1** — on the upstream GRH axiom, nothing else assumed. -/
theorem weighted_race_vs_one (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (hr : rSq q a < rSq q 1) :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x q 1 < piHalf x q a} 1 :=
  weighted_race_vs_one_of_GRHpair q a ha (MainQ.grhpair_of_grhmod ha isUnit_one (grhMod q)) hr

/-- Sanity: at `q = 4`, `M(4;3,1) = −1/2` and `GRHmod 4 ⇔ GRH for L(s,χ₄)`, so the general theorems
(`hayani_thm_1_1_full` for the uniqueness clauses) contain the mod 4 theorems above. -/
theorem sanity_q4 : hayaniM 4 3 1 = -(1 / 2) ∧ (GRHmod 4 ↔ Race4.GRHchi4) :=
  ⟨san4M', san4GRH⟩

end RaceQ

/-! ## Chebyshev's assertion ⇔ GRH for `L(s, χ₄)` (Hardy–Littlewood 1917, Landau 1918)

`chebSum x = Σ_p χ₄(p) e^{−p/x} = Σ_{p>2} (−1)^{(p−1)/2} e^{−p/x}` (`chebSum_eq_literal`).
Everything in this section is free of upstream axioms, except `chebyshev_assertion` and
`chebyshev_assertion_explicit`, which apply the equivalence to the upstream GRH axiom. -/
namespace Cheb4
open Race4

/-- Chebyshev's sum in the literal form `Σ_{p>2} (−1)^{(p−1)/2} e^{−p/x}`. -/
theorem chebSum_eq_literal (x : ℝ) :
    chebSum x = ∑' p : Nat.Primes, if 2 < (p : ℕ) then
      (-1 : ℝ) ^ (((p : ℕ) - 1) / 2) * Real.exp (-((p : ℕ) : ℝ) / x) else 0 :=
  sanity_lit x

/-- The series converges for `x > 0` and `|chebSum x| ≤ x`. -/
theorem chebSum_summable_and_bound (x : ℝ) (hx : 0 < x) :
    Summable (fun p : Nat.Primes => chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)) ∧ |chebSum x| ≤ x :=
  ⟨sanity_summable x hx, sanity_bound x hx⟩

/-- Chebyshev's own normalisation `Σ_{p>2} (−1)^{(p−1)/2} e^{−pt}`, `t → 0+`, is the same assertion. -/
theorem chebyshev_assertion_zero_form :
    Tendsto (fun t : ℝ => chebSum (1 / t)) (𝓝[>] 0) atBot ↔ Tendsto chebSum atTop atBot :=
  sanity_zeroForm

/-- Chebyshev's own form of the sum: `chebSum (1/t) = Σ_p χ₄(p) e^{−pt}`. -/
theorem chebSum_one_div (t : ℝ) :
    chebSum (1 / t) = ∑' p : Nat.Primes, chiR (p : ℕ) * Real.exp (-(((p : ℕ) : ℝ) * t)) := by
  unfold chebSum
  refine tsum_congr fun p => ?_
  rw [one_div, div_inv_eq_mul, neg_mul]

/-- GRH for `L(s,χ₄)` (zeros in the open critical strip lie on the line) ⇔ no zero with `Re s > 1/2`. -/
theorem GRHchi4_iff_no_zero_right :
    GRHchi4 ↔ ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction chi4 s ≠ 0 :=
  sanity_GRH

/-- **Core (Landau's method).** A one-sided bound `chebSum x ≤ x^θ` (or `chebSum x ≥ −x^θ`) for all
large `x` forces `L(s,χ₄) ≠ 0` for `Re s > max(θ, 1/2)`. (The content is `θ < 1`: for `θ ≥ 1` the
hypothesis always holds, by `|chebSum x| ≤ x`, and the conclusion is classical. The same method for the
sharp cut-off sum `Σ_{n ≤ x} Λ(n)χ₄(n)/(√n log n)` is public in ChironTheCentaur/rh-lab-public; this is
the statement for Chebyshev's exponentially weighted sum.) -/
theorem LFunction_chi4_ne_zero_of_chebSum_one_sided (θ : ℝ)
    (h : (∀ᶠ x in atTop, chebSum x ≤ x ^ θ) ∨ (∀ᶠ x in atTop, -x ^ θ ≤ chebSum x))
    (s : ℂ) (hs : max θ (1 / 2) < s.re) : DirichletCharacter.LFunction chi4 s ≠ 0 :=
  Assembly.noZero θ h s hs

/-- **Landau-type oscillation theorem for Chebyshev's sum.** If `L(ρ,χ₄) = 0` with `Re ρ > 1/2`, then
for every `θ < Re ρ` the sum exceeds `x^θ` for arbitrarily large `x` and is below `−x^θ` for
arbitrarily large `x`: `chebSum x = Ω±(x^θ)`. -/
theorem chebSum_oscillation (ρ : ℂ) (hρ : DirichletCharacter.LFunction chi4 ρ = 0)
    (hre : 1 / 2 < ρ.re) (θ : ℝ) (hθ : θ < ρ.re) :
    (∃ᶠ x in atTop, x ^ θ < chebSum x) ∧ (∃ᶠ x in atTop, chebSum x < -x ^ θ) :=
  Assembly.oscillation ρ hρ hre θ hθ

/-- If Chebyshev's sum is eventually of one sign, then GRH holds for `L(s,χ₄)`. -/
theorem GRHchi4_of_chebSum_eventually_sign
    (h : (∀ᶠ x in atTop, chebSum x ≤ 0) ∨ (∀ᶠ x in atTop, 0 ≤ chebSum x)) : GRHchi4 :=
  Assembly.signConverse h

/-- **Converse of Chebyshev's assertion** (Landau 1918; the forward direction, Hardy–Littlewood 1917,
is `chebyshev_assertion_of_GRHchi4` below):
`lim_{x→∞} Σ_{p>2} (−1)^{(p−1)/2} e^{−p/x} = −∞` implies GRH for `L(s,χ₄)`. -/
theorem chebyshev_assertion_implies_GRHchi4 (h : Tendsto chebSum atTop atBot) : GRHchi4 :=
  Assembly.converse h

/-- The converse, stated with Mathlib objects only. -/
theorem chebyshev_assertion_implies_GRH_explicit
    (h : Tendsto (fun x : ℝ => ∑' p : Nat.Primes, if 2 < (p : ℕ) then
        (-1 : ℝ) ^ (((p : ℕ) - 1) / 2) * Real.exp (-((p : ℕ) : ℝ) / x) else 0) atTop atBot) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction
        (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) s = 0 → s.re = 1 / 2 := by
  have h' : Tendsto chebSum atTop atBot := by
    have e : chebSum = chebSumLit := funext sanity_lit
    rw [e]; exact h
  exact Assembly.converse h'

/-- **Chebyshev's assertion from GRH for `L(s,χ₄)`** (Hardy–Littlewood 1917), hypothesis explicit, no
upstream axiom: if every zero of `L(s,χ₄)` in the critical strip has real part `1/2`, then
`Σ_{p>2} (−1)^{(p−1)/2} e^{−p/x} → −∞` as `x → ∞`. -/
theorem chebyshev_assertion_of_GRHchi4 (h : GRHchi4) : Tendsto chebSum atTop atBot :=
  Assembly.forward h

/-- **Chebyshev's assertion ⇔ GRH for `L(s,χ₄)`** (Hardy–Littlewood 1917, Landau 1918). No axiom. -/
theorem chebyshev_assertion_iff_GRHchi4 : Tendsto chebSum atTop atBot ↔ GRHchi4 :=
  Assembly.iff

/-- The equivalence, stated with Mathlib objects only. -/
theorem chebyshev_assertion_iff_GRH_explicit :
    Tendsto (fun x : ℝ => ∑' p : Nat.Primes, if 2 < (p : ℕ) then
        (-1 : ℝ) ^ (((p : ℕ) - 1) / 2) * Real.exp (-((p : ℕ) : ℝ) / x) else 0) atTop atBot ↔
    ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction
        (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) s = 0 → s.re = 1 / 2 := by
  have e : chebSum = chebSumLit := funext sanity_lit
  have h := Assembly.iff
  unfold StmtIff ChebAssertion at h
  rw [e] at h
  exact h

/-- **Chebyshev's assertion** (1853) — on the upstream GRH axiom:
`lim_{x→∞} Σ_{p>2} (−1)^{(p−1)/2} e^{−p/x} = −∞`. -/
theorem chebyshev_assertion : Tendsto chebSum atTop atBot :=
  chebyshev_assertion_of_GRHchi4 Race4.grhChi4

/-- Chebyshev's assertion with Mathlib objects only — on the upstream GRH axiom. -/
theorem chebyshev_assertion_explicit :
    Tendsto (fun x : ℝ => ∑' p : Nat.Primes, if 2 < (p : ℕ) then
        (-1 : ℝ) ^ (((p : ℕ) - 1) / 2) * Real.exp (-((p : ℕ) : ℝ) / x) else 0) atTop atBot := by
  have e : chebSum = chebSumLit := funext sanity_lit
  have h := chebyshev_assertion
  rw [e] at h
  exact h

/-- Chebyshev's own form `t → 0+`: `Σ_p χ₄(p) e^{−pt} → −∞` — on the upstream GRH axiom. -/
theorem chebyshev_assertion_zero :
    Tendsto (fun t : ℝ => ∑' p : Nat.Primes, chiR (p : ℕ) * Real.exp (-(((p : ℕ) : ℝ) * t)))
      (𝓝[>] 0) atBot := by
  have h := chebyshev_assertion_zero_form.mpr chebyshev_assertion
  refine h.congr fun t => chebSum_one_div t

end Cheb4

end ChebyshevBias

#print axioms ChebyshevBias.sandwich_core
#print axioms ChebyshevBias.wintner
#print axioms ChebyshevBias.wintner_log
#print axioms ChebyshevBias.rubinstein_sarnak
#print axioms ChebyshevBias.rubinstein_sarnak_coprime
#print axioms ChebyshevBias.Race4.weighted_race_mod4_asymptotic_of_GRHchi4
#print axioms ChebyshevBias.Race4.weighted_race_mod4_sheth_of_GRHchi4
#print axioms ChebyshevBias.Race4.weighted_race_mod4_hayani_of_GRHchi4
#print axioms ChebyshevBias.Race4.weighted_race_mod4_of_GRHchi4
#print axioms ChebyshevBias.Race4.weighted_race_mod4_nat_of_GRHchi4
#print axioms ChebyshevBias.Race4.weighted_race_mod4_asymptotic
#print axioms ChebyshevBias.Race4.weighted_race_mod4_sheth
#print axioms ChebyshevBias.Race4.weighted_race_mod4_hayani
#print axioms ChebyshevBias.Race4.weighted_race_mod4
#print axioms ChebyshevBias.Race4.weighted_race_mod4_nat
#print axioms ChebyshevBias.Race4.weighted_race_mod4_losers
#print axioms ChebyshevBias.Race4.weighted_race_mod4_sheth_set
#print axioms ChebyshevBias.Race4.weighted_race_mod4_losers_of_GRHchi4
#print axioms ChebyshevBias.Race4.weighted_race_mod4_sheth_set_of_GRHchi4
#print axioms ChebyshevBias.Race4.weighted_race_mod4_hayani_full
#print axioms ChebyshevBias.Race4.weighted_race_mod4_hayani_full_of_GRHchi4
#print axioms ChebyshevBias.wintner_assuming_RH
#print axioms ChebyshevBias.rubinstein_sarnak_assuming_GRH
#print axioms ChebyshevBias.rubinstein_sarnak_explicit
#print axioms ChebyshevBias.wintner_explicit
#print axioms ChebyshevBias.RaceQ.hayaniM_formula
#print axioms ChebyshevBias.RaceQ.hayani_thm_1_1_of_GRHmod
#print axioms ChebyshevBias.RaceQ.hayani_thm_1_1_of_GRHpair
#print axioms ChebyshevBias.RaceQ.weighted_race_asymptotic_of_GRHpair
#print axioms ChebyshevBias.RaceQ.weighted_race_bias_of_GRHpair
#print axioms ChebyshevBias.RaceQ.weighted_race_bias_nat_of_GRHpair
#print axioms ChebyshevBias.RaceQ.hayani_remark_of_GRHmod
#print axioms ChebyshevBias.RaceQ.hayani_thm_1_1
#print axioms ChebyshevBias.RaceQ.hayani_remark
#print axioms ChebyshevBias.RaceQ.weighted_race_bias
#print axioms ChebyshevBias.RaceQ.sanity_q4
#print axioms ChebyshevBias.Cheb4.chebSum_eq_literal
#print axioms ChebyshevBias.Cheb4.chebyshev_assertion_zero_form
#print axioms ChebyshevBias.Cheb4.GRHchi4_iff_no_zero_right
#print axioms ChebyshevBias.Cheb4.LFunction_chi4_ne_zero_of_chebSum_one_sided
#print axioms ChebyshevBias.Cheb4.chebSum_oscillation
#print axioms ChebyshevBias.Cheb4.GRHchi4_of_chebSum_eventually_sign
#print axioms ChebyshevBias.Cheb4.chebyshev_assertion_implies_GRHchi4
#print axioms ChebyshevBias.Cheb4.chebyshev_assertion_implies_GRH_explicit
#print axioms ChebyshevBias.RaceQ.hayani_thm_1_1_full_of_GRHpair
#print axioms ChebyshevBias.RaceQ.hayani_thm_1_1_full
#print axioms ChebyshevBias.RaceQ.weighted_race_bias_nat
#print axioms ChebyshevBias.RaceQ.hayaniM_one_le
#print axioms ChebyshevBias.RaceQ.weighted_race_vs_one_of_GRHpair
#print axioms ChebyshevBias.RaceQ.weighted_race_vs_one
#print axioms ChebyshevBias.Cheb4.chebSum_summable_and_bound
#print axioms ChebyshevBias.Cheb4.chebSum_one_div
#print axioms ChebyshevBias.Cheb4.chebyshev_assertion_of_GRHchi4
#print axioms ChebyshevBias.Cheb4.chebyshev_assertion_iff_GRHchi4
#print axioms ChebyshevBias.Cheb4.chebyshev_assertion_iff_GRH_explicit
#print axioms ChebyshevBias.Cheb4.chebyshev_assertion
#print axioms ChebyshevBias.Cheb4.chebyshev_assertion_explicit
#print axioms ChebyshevBias.Cheb4.chebyshev_assertion_zero
