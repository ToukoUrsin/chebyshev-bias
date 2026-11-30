# chebyshev-bias

Chebyshev's bias from GRH alone, with no linear-independence hypothesis, proved in Lean 4 on the two
theorems of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (a Lean proof of the Riemann
Hypothesis and of GRH for Dirichlet L-functions). Those two theorems enter as axioms; grh-lean is not
rebuilt or re-checked here. Nothing else is an axiom and there is no `sorry`.

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Licence: Apache-2.0 (`LICENSE`, `NOTICE`).

## Provenance

The Lean code in this repository was written by AI agents (Anthropic's Claude) working under the direction of
Touko Ursin, and checked before release by a separate agent that had no part in writing it. The Lean kernel checks
every proof; no human mathematician has refereed the statements or this write-up. Corrections are welcome as
issues.

## What is new

First formal proofs, as far as public sources show (checked 2026-11-30, see "Prior and parallel work"):

1. **Rubinstein–Sarnak 1994, Theorem 1.1**: under GRH the prime-race vector has a limiting logarithmic
   distribution, for every modulus and any reduced residue classes.
2. **Wintner 1935**: under RH, e^(−y/2)(ψ(e^y) − e^y) has a limiting distribution.
3. **Hayani's theorem for every modulus** (arXiv:2512.23302, Theorem 1.1 and the Remark): the
   weighted prime race Σ p^(−1/2) between two classes mod q, with the constant M(q; a, b) and both
   error terms, the orders of vanishing of L(s, χ) at 1/2 kept general.
4. **The weighted race mod 4 with no open hypothesis**: the class 3 leads the class 1 on a set of
   natural density 1 (Hayani's Corollary 1.2, Sheth's Corollary A), using GRH for L(s, χ₄) only.
5. **Chebyshev's assertion, converse and equivalence**: lim Σ_{p>2} (−1)^((p−1)/2) e^(−p/x) = −∞ holds
   if and only if GRH holds for L(s, χ₄). The equivalence, the converse (Landau 1918) and an
   oscillation theorem for Chebyshev's sum are proved with no hypothesis and no axiom.

Not first: the forward direction of 5, GRH(χ₄) ⇒ Chebyshev's assertion, was formalized first by
[raghavs1729/Research-Math](https://github.com/raghavs1729/Research-Math) on 27 Nov 2026. It is
proved here again, by this project's own route, in order to state the equivalence.

Not claimed:

- This project does not prove GRH. Results 1–4, and Chebyshev's assertion itself, hold on the two
  theorems of lsernau/grh-lean; each also has a form with the hypothesis written out and no axiom.
- The open statement `rubinstein_sarnak_unconditional_chebyshev_bias` of
  google-deepmind/formal-conjectures (the set of n with π(n; 4, 3) > π(n; 4, 1) has a logarithmic
  density δ with 1/2 < δ < 1) is **not** proved here and stays open. Theorem 1 gives the limiting
  distribution of the race vector; that the density exists, and where it lies, is a further
  statement about that distribution (Rubinstein and Sarnak prove it under a linear-independence
  hypothesis that is not assumed here). The density-1 results 3 and 4 are about the weighted
  count Σ p^(−1/2), a different race.

## The theorems in plain maths

**Theorem 1 (Rubinstein–Sarnak 1994, Theorem 1.1).** Assume GRH for Dirichlet L-functions. Let q ≥ 1
and let a_1, …, a_r be reduced residue classes mod q. Then the vector

  E(x) = (log x/√x)·(φ(q)·π(x; q, a_1) − π(x), …, φ(q)·π(x; q, a_r) − π(x))

has a limiting logarithmic distribution: there is a Borel probability measure μ on ℝ^r with

  (1/log X)·∫_2^X f(E(x)) dx/x → ∫ f dμ  (X → ∞)

for every bounded continuous f : ℝ^r → ℝ. (The a_i need not be distinct; the paper takes them distinct.)

**Theorem 2 (Wintner 1935).** Assume the Riemann Hypothesis. Then e^(−y/2)·(ψ(e^y) − e^y) has a limiting
distribution: there is a Borel probability measure μ on ℝ with
(1/Y)·∫_0^Y f(e^(−y/2)(ψ(e^y) − e^y)) dy → ∫ f dμ for every bounded continuous f. Equivalently,
(ψ(x) − x)/√x has a limiting logarithmic distribution.

**Theorem 3 (Hayani 2025, Sheth 2024; weighted race mod 4).** Assume GRH for L(s, χ₄) only. Write
π_{1/2}(x; q, a) = Σ_{p ≤ x, p ≡ a (q)} p^(−1/2).

- (Hayani Cor 1.2) The set of x ≥ 2 with π_{1/2}(x; 4, 3) > π_{1/2}(x; 4, 1) has natural density 1,
  both as meas{x ∈ [2, X]}/X → 1 and as #{n ≤ N}/N → 1.
- (asymptotic with rate) There are constants c, K with
  π_{1/2}(x; 4, 3) − π_{1/2}(x; 4, 1) = ½·log log x + c + O((log log x)²/log x), the O-constant being K,
  for all x ≥ 2 outside a set of finite logarithmic measure ∫ dx/x.
- (Sheth, Corollary A = Corollary 4.3 of arXiv:2405.01512) there is a set S of finite logarithmic measure with
  π_{1/2}(x; 4, 3) − π_{1/2}(x; 4, 1) − ½·log log x → c as x → ∞ outside S.
- (Hayani Thm 1.1 at q = 4, (a, b) = (3, 1), both clauses) there is one constant C such that, for
  every ε > 0, the set where |π_{1/2}(x;4,3) − π_{1/2}(x;4,1) − ½ log log x − C| ≤ (log log x)^(3+ε)/log x
  has natural density 1, and, for some K > 1, the set where the same quantity is ≤ K·log log x/log x
  has logarithmic density 1. C is the only constant for which either clause can hold.

**Theorem 3′ (Hayani 2025, Theorem 1.1, every modulus).** Let q ≥ 3 and a ≠ b be reduced residue
classes mod q. Assume GRH for the non-principal Dirichlet characters mod q. Let m_χ be the order of
vanishing of L(s, χ) at s = 1/2, r(a) = #{x mod q invertible : x² = a}, and

  M(q; a, b) = (r(a) − r(b) + 2·Σ_{χ ≠ χ₀} (χ(a) − χ(b))·m_χ) / (2φ(q)).

Then there is a constant C, unique, such that for every ε > 0

  π_{1/2}(x; q, a) − π_{1/2}(x; q, b) = −M(q; a, b)·log log x + C + O((log log x)^(3+ε)/log x)

on a set of x of natural density 1, and with error O(log log x/log x) on a set of logarithmic
density 1. Consequences proved: if M(q; a, b) < 0 then π_{1/2}(x; q, a) > π_{1/2}(x; q, b) on a set
of natural density 1 (over the reals and over the integers); Hayani's Remark: if L(1/2, χ) ≠ 0 for
all χ ≠ χ₀ and r(a) < r(b) (for example a a non-square and b a square mod q), then a wins on a set of
natural density 1. GRH is needed only for the characters with χ(a) ≠ χ(b) (Hayani's Theorem 3.1 for
1_a − 1_b). The orders m_χ are kept general: nothing is assumed about L(1/2, χ).

The Lean theorem `RaceQ.hayani_thm_1_1_full` is stronger than the paper's statement in three ways: it holds
for every q ≥ 1, it also covers a = b, and its uniqueness clauses allow any real ε and any real K′.

A remark on the error term: in the Lean statements `Real.log (Real.log x) ^ (3 + ε)` is a real power of a
negative number for 2 ≤ x < e (Mathlib's convention for `Real.rpow`). Only a bounded set of x is
affected, so no density statement changes.

**Theorem 4 (Chebyshev's assertion; Hardy–Littlewood 1916, Landau 1918).** Write
f(x) = Σ_{p>2} (−1)^((p−1)/2) e^(−p/x) (the sum over odd primes; it converges for x > 0).

- (equivalence, no hypothesis) f(x) → −∞ as x → ∞ if and only if every zero of L(s, χ₄) in the
  critical strip 0 < Re s < 1 has real part 1/2.
- (Chebyshev's assertion) Hence, on the upstream GRH axiom, lim_{x→∞} f(x) = −∞; equivalently
  Σ_p χ₄(p) e^(−pt) → −∞ as t → 0+.
- (converse, strong forms, no hypothesis) If f is eventually of one sign, GRH for L(s, χ₄) follows.
  If f(x) ≤ x^θ for all large x, or f(x) ≥ −x^θ for all large x, then L(s, χ₄) ≠ 0 for
  Re s > max(θ, 1/2). If L(ρ, χ₄) = 0 with Re ρ > 1/2, then for every θ < Re ρ there are arbitrarily
  large x with f(x) > x^θ and arbitrarily large x with f(x) < −x^θ.

The direction GRH ⇒ assertion was formalized first by raghavs1729/Research-Math (27 Nov 2026), with GRH
for L(s, χ₄) as a hypothesis; the proof here shares no code with it (see "Prior and parallel work"). The
converse, the equivalence and the oscillation theorem for Chebyshev's sum are new in Lean as far as
public sources show. Inside this project the converse is not used for anything: with the upstream
axiom its conclusion is already known.

## Exact Lean statements

`ChebyshevBias/Main.lean`, over the definitions of `ChebyshevBias/Defs.lean` and
`ChebyshevBias/Race4/Defs.lean` (quoted below).

```lean
namespace ChebyshevBias

theorem wintner : ∃ μ : ProbabilityMeasure ℝ, HasLimitingDistribution wintnerFun μ

theorem wintner_log : ∃ μ : ProbabilityMeasure ℝ,
    HasLimitingLogDistribution (fun x : ℝ => (Chebyshev.psi x - x) / Real.sqrt x) μ

theorem rubinstein_sarnak (q : ℕ) [NeZero q] (r : ℕ) (a : Fin r → ZMod q) (ha : ∀ i, IsUnit (a i)) :
    ∃ μ : ProbabilityMeasure (Fin r → ℝ), HasLimitingLogDistribution (raceVector q a) μ

theorem rubinstein_sarnak_coprime (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (a : Fin r → ℕ)
    (ha : ∀ i, (a i).Coprime q) :
    ∃ μ : ProbabilityMeasure (Fin r → ℝ),
      HasLimitingLogDistribution (raceVector q (fun i => ((a i : ℕ) : ZMod q))) μ

-- the same two statements with every project definition unfolded (Mathlib objects only):
theorem rubinstein_sarnak_explicit (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (a : Fin r → ℕ)
    (ha : ∀ i, (a i).Coprime q) :
    ∃ μ : ProbabilityMeasure (Fin r → ℝ), ∀ f : (Fin r → ℝ) →ᵇ ℝ,
      Tendsto (fun X : ℝ => (1 / Real.log X) * ∫ x in (2:ℝ)..X,
        f (fun i => Real.log x / Real.sqrt x *
          ((q.totient : ℝ) * (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ a i [MOD q]} : ℝ)
            - (Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x} : ℝ))) / x) atTop
      (𝓝 (∫ v, f v ∂(μ : Measure (Fin r → ℝ))))

theorem wintner_explicit :
    ∃ μ : ProbabilityMeasure ℝ, ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0:ℝ)..Y,
        f (Real.exp (-y / 2) * (Chebyshev.psi (Real.exp y) - Real.exp y))) atTop
      (𝓝 (∫ v, f v ∂(μ : Measure ℝ)))

namespace Race4

theorem weighted_race_mod4 :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x 4 1 < piHalf x 4 3} 1

theorem weighted_race_mod4_nat :
    Tendsto (fun N : ℕ => (({n : ℕ | n ≤ N ∧ piHalf n 4 1 < piHalf n 4 3}.ncard : ℝ)) / N)
      atTop (𝓝 1)

theorem weighted_race_mod4_asymptotic :
    ∃ c K : ℝ, FiniteLogMeasure {x : ℝ | 2 ≤ x ∧
      K * (Real.log (Real.log x)) ^ 2 / Real.log x
        < |piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c|}

theorem weighted_race_mod4_sheth_set :
    ∃ (c : ℝ) (S : Set ℝ), FiniteLogMeasure S ∧
      Tendsto (fun x : ℝ => piHalf x 4 3 - piHalf x 4 1 - (1 / 2) * Real.log (Real.log x) - c)
        (atTop ⊓ 𝓟 Sᶜ) (𝓝 0)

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
          ≤ K' * Real.log (Real.log x) / Real.log x} 1 → C' = C)

theorem weighted_race_mod4_losers :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x 4 3 ≤ piHalf x 4 1} 0

end Race4

namespace RaceQ   -- Theorem 3′ (Hayani arXiv:2512.23302v3)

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
          ≤ K * Real.log (Real.log x) / Real.log x} 1

-- the same conclusion with the hypothesis explicit and no upstream axiom:
theorem hayani_thm_1_1_of_GRHmod (q : ℕ) [NeZero q] (hq : 3 ≤ q) (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b) (hab : a ≠ b) (hGRH : GRHmod q) : …

theorem hayaniM_formula (q : ℕ) [NeZero q] (a b : ZMod q) (ha : IsUnit a) (hb : IsUnit b) :
    ((hayaniM q a b : ℝ) : ℂ) = 1 / (2 * (q.totient : ℂ)) *
      ((rSq q a : ℂ) - (rSq q b : ℂ)
        + 2 * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            (χ a - χ b) * (mOrd χ : ℂ))

theorem weighted_race_bias (q : ℕ) [NeZero q] (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b) (hM : hayaniM q a b < 0) :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x q b < piHalf x q a} 1

theorem hayani_remark (q : ℕ) [NeZero q] (hq : 3 ≤ q) (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b)
    (hL : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → DirichletCharacter.LFunction χ (1 / 2) ≠ 0)
    (hr : rSq q a < rSq q b) :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x q b < piHalf x q a} 1

-- every non-square class beats the class 1; nothing assumed about L(1/2, χ):
theorem weighted_race_vs_one (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (hr : rSq q a < rSq q 1) :
    HasNatDensity {x : ℝ | 2 ≤ x ∧ piHalf x q 1 < piHalf x q a} 1

theorem sanity_q4 : hayaniM 4 3 1 = -(1 / 2) ∧ (GRHmod 4 ↔ Race4.GRHchi4)

end RaceQ

namespace Cheb4   -- Theorem 4

theorem chebSum_eq_literal (x : ℝ) :
    chebSum x = ∑' p : Nat.Primes, if 2 < (p : ℕ) then
      (-1 : ℝ) ^ (((p : ℕ) - 1) / 2) * Real.exp (-((p : ℕ) : ℝ) / x) else 0

-- the equivalence (no axiom):
theorem chebyshev_assertion_iff_GRHchi4 : Tendsto chebSum atTop atBot ↔ GRHchi4

theorem chebyshev_assertion_iff_GRH_explicit :   -- Mathlib objects only
    Tendsto (fun x : ℝ => ∑' p : Nat.Primes, if 2 < (p : ℕ) then
        (-1 : ℝ) ^ (((p : ℕ) - 1) / 2) * Real.exp (-((p : ℕ) : ℝ) / x) else 0) atTop atBot ↔
    ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction
        (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) s = 0 → s.re = 1 / 2

-- Chebyshev's assertion, on the upstream axiom:
theorem chebyshev_assertion : Tendsto chebSum atTop atBot

theorem chebyshev_assertion_explicit :
    Tendsto (fun x : ℝ => ∑' p : Nat.Primes, if 2 < (p : ℕ) then
        (-1 : ℝ) ^ (((p : ℕ) - 1) / 2) * Real.exp (-((p : ℕ) : ℝ) / x) else 0) atTop atBot

theorem chebyshev_assertion_zero :
    Tendsto (fun t : ℝ => ∑' p : Nat.Primes, chiR (p : ℕ) * Real.exp (-(((p : ℕ) : ℝ) * t)))
      (𝓝[>] 0) atBot

-- the two directions and the strong forms of the converse (no axiom):
theorem chebyshev_assertion_of_GRHchi4 (h : GRHchi4) : Tendsto chebSum atTop atBot

theorem chebyshev_assertion_implies_GRHchi4 (h : Tendsto chebSum atTop atBot) : GRHchi4

theorem GRHchi4_of_chebSum_eventually_sign
    (h : (∀ᶠ x in atTop, chebSum x ≤ 0) ∨ (∀ᶠ x in atTop, 0 ≤ chebSum x)) : GRHchi4

theorem LFunction_chi4_ne_zero_of_chebSum_one_sided (θ : ℝ)
    (h : (∀ᶠ x in atTop, chebSum x ≤ x ^ θ) ∨ (∀ᶠ x in atTop, -x ^ θ ≤ chebSum x))
    (s : ℂ) (hs : max θ (1 / 2) < s.re) : DirichletCharacter.LFunction chi4 s ≠ 0

theorem chebSum_oscillation (ρ : ℂ) (hρ : DirichletCharacter.LFunction chi4 ρ = 0)
    (hre : 1 / 2 < ρ.re) (θ : ℝ) (hθ : θ < ρ.re) :
    (∃ᶠ x in atTop, x ^ θ < chebSum x) ∧ (∃ᶠ x in atTop, chebSum x < -x ^ θ)

end Cheb4
end ChebyshevBias
```

Also in `Main.lean`: `wintner_assuming_RH (hRH : RiemannHypothesis)` and
`rubinstein_sarnak_assuming_GRH (hGRH : PrimitiveDirichletLZerosOnLine)` (hypothesis explicit, no upstream
axiom); `weighted_race_mod4_sheth` (the ∀ ε form) and `weighted_race_mod4_hayani`
(`∃!` form of the natural-density clause). Each `Race4` theorem has a twin `…_of_GRHchi4 (h : GRHchi4)` with GRH for L(s, χ₄) as its one explicit
hypothesis and no upstream axiom. `RaceQ` also has `hayani_thm_1_1_full` and
`hayani_thm_1_1_full_of_GRHpair` (the same theorem with every uniqueness clause: C is the only constant
for which the natural-density clause holds for any single ε, or the logarithmic-density clause for any K′),
`hayani_thm_1_1_of_GRHpair` (GRH only for the χ with χ(a) ≠ χ(b)), `hayaniM_one_le`,
`weighted_race_asymptotic_of_GRHpair` (error (log log x)²/log x outside a set of
finite logarithmic measure), `weighted_race_bias_nat_of_GRHpair` (integers), `hayaniM_of_mOrd_eq_zero`,
`mOrd_eq_zero_iff`. `Cheb4` also has `chebyshev_assertion_implies_GRH_explicit`,
`chebyshev_assertion_zero_form` (Chebyshev's e^(−pt), t → 0+, is the same assertion), `chebSum_one_div`,
`chebSum_summable_and_bound`, `GRHchi4_iff_no_zero_right`.

Definitions used (all inside `namespace ChebyshevBias`):

```lean
def HasLimitingDistribution (F : ℝ → E) (μ : ProbabilityMeasure E) : Prop :=
  ∀ f : E →ᵇ ℝ, Tendsto (fun Y : ℝ => (1 / Y) * ∫ y in (0 : ℝ)..Y, f (F y)) atTop
    (𝓝 (∫ x, f x ∂(μ : Measure E)))

def HasLimitingLogDistribution (F : ℝ → E) (μ : ProbabilityMeasure E) : Prop :=
  ∀ f : E →ᵇ ℝ, Tendsto (fun X : ℝ => (1 / Real.log X) * ∫ x in (2 : ℝ)..X, f (F x) / x) atTop
    (𝓝 (∫ x, f x ∂(μ : Measure E)))

-- body as in google-deepmind/formal-conjectures; the full name here is ChebyshevBias.Nat.primeCountingMod
def Nat.primeCountingMod (x q : ℕ) (a : ZMod q) : ℕ :=
  ((Finset.range (x + 1)).filter fun p : ℕ => p.Prime ∧ (p : ZMod q) = a).card

noncomputable def primeCountingMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℕ := Nat.primeCountingMod ⌊x⌋₊ q a

noncomputable def raceVector (q : ℕ) {r : ℕ} (a : Fin r → ZMod q) (x : ℝ) : Fin r → ℝ :=
  fun i => Real.log x / Real.sqrt x *
    ((q.totient : ℝ) * (primeCountingMod x q (a i) : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ))

noncomputable def wintnerFun (y : ℝ) : ℝ :=
  Real.exp (-y / 2) * (Chebyshev.psi (Real.exp y) - Real.exp y)

-- namespace Race4
def piHalf (x : ℝ) (q : ℕ) (a : ZMod q) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a), (p : ℝ) ^ (-(1 / 2 : ℝ))

def HasNatDensity (A : Set ℝ) (d : ℝ) : Prop :=
  Tendsto (fun X : ℝ => (volume (A ∩ Set.Icc 2 X)).toReal / X) atTop (𝓝 d)

def HasLogDensity (A : Set ℝ) (d : ℝ) : Prop :=
  Tendsto (fun X : ℝ => (∫⁻ t in A ∩ Set.Icc 2 X, ENNReal.ofReal (1 / t)).toReal / Real.log X) atTop (𝓝 d)

def logMeasure (S : Set ℝ) : ENNReal := ∫⁻ t in S, ENNReal.ofReal (1 / t)

def FiniteLogMeasure (S : Set ℝ) : Prop :=
  MeasurableSet S ∧ S ⊆ Set.Ici 2 ∧ logMeasure S < ⊤

def chi4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

def GRHchi4 : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction chi4 s = 0 → s.re = 1 / 2

-- namespace RaceQ
def GRHchar {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def GRHmod (q : ℕ) [NeZero q] : Prop := ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → GRHchar χ

def GRHpair (q : ℕ) [NeZero q] (a b : ZMod q) : Prop :=
  ∀ χ : DirichletCharacter ℂ q, χ a ≠ χ b → GRHchar χ

def mOrd {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℕ :=
  analyticOrderNatAt (DirichletCharacter.LFunction χ) (1 / 2)

def rSq (q : ℕ) [NeZero q] (a : ZMod q) : ℕ :=
  (Finset.univ.filter fun u : (ZMod q)ˣ => ((u : ZMod q)) ^ 2 = a).card

def hayaniMC (q : ℕ) [NeZero q] (a b : ZMod q) : ℂ :=
  1 / (2 * (q.totient : ℂ)) *
    ((rSq q a : ℂ) - (rSq q b : ℂ)
      + 2 * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          (χ a - χ b) * (mOrd χ : ℂ))

def hayaniM (q : ℕ) [NeZero q] (a b : ZMod q) : ℝ := (hayaniMC q a b).re

-- namespace Cheb4
def chiR (n : ℕ) : ℝ := ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ)

def chebSum (x : ℝ) : ℝ := ∑' p : Nat.Primes, chiR (p : ℕ) * Real.exp (-((p : ℕ) : ℝ) / x)
```

Sanity lemmas for the new definitions: `ChebyshevBias/Abstract/Api.lean` (a constant function has the
Dirac mass as limiting distribution, y ↦ y has none, uniqueness of the limiting distribution,
push-forward, measurability), `ChebyshevBias/Arith/Sanity.lean`, `ChebyshevBias/Race4/Sanity.lean`,
`ChebyshevBias/Race4/Density.lean`, `ChebyshevBias/RaceQ/Sanity4.lean` (the general theorem at q = 4 is the
mod 4 theorem; M(4; 3, 1) = −1/2), `ChebyshevBias/RaceQ/Ortho.lean` (M is real, M(q; b, a) = −M(q; a, b)),
`ChebyshevBias/Cheb4/Basic.lean` (the series converges, |f(x)| ≤ x, literal form, t → 0+ form).

## What is assumed

`ChebyshevBias/Upstream.lean` holds the only axioms:

```lean
namespace ChebyshevBias

def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

axiom riemannHypothesis : RiemannHypothesis
axiom LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine

end ChebyshevBias
```

The definition and the two statements are those of lsernau/grh-lean at commit `72fead1`
(`grh/src/Statements.lean`, and `grh/src/Main.lean` where the two are theorems), token for token. Only
the namespace differs: upstream declares them in the root namespace, here they are `ChebyshevBias.…`.
Every other name in them (`RiemannHypothesis`, `DirichletCharacter`, `IsPrimitive`, `LFunction`) is
Mathlib's.

**What upstream itself assumes.** grh-lean is a Lean proof based on Levent Alpöge's proof, with Claude.
Its README states that it uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, that it
has passed machine checks only, and that no mathematician has read it through. Its source at that
commit contains no `axiom` declaration, and `sorry` only in `Challenge.lean`, a statement-only file that
nothing imports. This project did not build grh-lean and did not run `#print axioms` there: the truth
of the two axioms is upstream's claim. If it failed, the theorems with the hypothesis written out
(`…_assuming_RH`, `…_assuming_GRH`, `…_of_GRHchi4`, `…_of_GRHmod`, `…_of_GRHpair`) and all of the
converse and equivalence part of Theorem 4 would still stand: they use no axiom.

**Version difference.** grh-lean proves the two statements with Lean 4.35.0 and Mathlib `56a00585`
(2026-10-13). This project states them with Lean 4.36.0 and Mathlib `fc4f59e5` (2026-11-16). Between
the two Mathlib revisions, the files that define `riemannZeta`, `RiemannHypothesis`,
`DirichletCharacter`, `IsPrimitive`, `LFunction` and the Hurwitz zeta functions differ by 42 inserted
and 14 deleted lines: proof changes and added lemmas and instances, no changed definition. Mathlib
dependencies further down (ℂ, `ZMod`, `MonoidHom`, …) were not compared line by line. So the axioms
are the grh-lean statements as read at Mathlib `fc4f59e5`.

**Other formalizations of GRH.** Nothing is taken from AxiomMath/erh-totally-real. That repository
declares three axioms for results from the literature (`averagedColmez`, `dkswDyadicUnits`,
`dasguptaKakde`, in its `external.lean`); they play no role here.

Which theorem uses which axiom (`A_RH` = `ChebyshevBias.riemannHypothesis`, `A_GRH` =
`ChebyshevBias.LFunction_eq_zero_re_of_isPrimitive`, "std" = `propext`, `Classical.choice`, `Quot.sound`):

| theorem | axioms |
|---|---|
| `wintner`, `wintner_log`, `wintner_explicit` | `A_RH`, std |
| `rubinstein_sarnak`, `rubinstein_sarnak_coprime`, `rubinstein_sarnak_explicit` | `A_GRH`, std |
| `Race4.weighted_race_mod4` and its companions | `A_GRH`, std |
| `RaceQ.hayani_thm_1_1`, `RaceQ.hayani_thm_1_1_full`, `RaceQ.weighted_race_bias`, `RaceQ.weighted_race_bias_nat`, `RaceQ.weighted_race_vs_one`, `RaceQ.hayani_remark` | `A_GRH`, std |
| `Cheb4.chebyshev_assertion`, `Cheb4.chebyshev_assertion_explicit`, `Cheb4.chebyshev_assertion_zero` | `A_GRH`, std |
| `wintner_assuming_RH`, `rubinstein_sarnak_assuming_GRH`, every `Race4.…_of_GRHchi4`, every `RaceQ.…_of_GRHmod` / `…_of_GRHpair`, `RaceQ.hayaniM_formula` | std |
| every other `Cheb4` theorem (the equivalence, both directions, the strong converse forms) | std |

The half-line is really used. The normalisations √x and e^(y/2) are exactly the size of the zero sum
Σ x^ρ/ρ when every Re ρ = 1/2; a zero with Re ρ > 1/2 makes the normalised functions unbounded in
mean, so quasi-GRH (Re s > 7/8) or a zero-free region does not give these theorems.

## Verification

Build, from a fresh copy of this repository (no `.lake` directory):

```
lake exe cache get && LEAN_NUM_THREADS=3 lake build
```

`lake exe cache get` downloads Mathlib's compiled files; `lake build` then compiles the 181 Lean files
of this repository (74 under `ChebyshevBias/`, 107 under `vendor/zeta23/`). `LEAN_NUM_THREADS=3` keeps
the build inside 8 GiB of memory; leave it out on a larger machine.

Result of this build on 2026-11-30 (Linux x86-64, 4 cores, 8 GiB; Lean 4.36.0, Lake 5.0.0):

```
Build completed successfully (18612 jobs).
```

No error and no `sorry`. The build took about 20 minutes. It prints warnings (deprecated names, and
Mathlib's notice about files without `module`); they do not affect the result.

`lake build` prints the axioms of 58 theorems while it compiles `ChebyshevBias/Main.lean` (the
`#print axioms` commands at the end of that file). The headline theorems, copied from the log of the
build above:

```
info: ChebyshevBias/Main.lean:673:0: 'ChebyshevBias.wintner' depends on axioms: [propext, ChebyshevBias.riemannHypothesis, Classical.choice, Quot.sound]
info: ChebyshevBias/Main.lean:674:0: 'ChebyshevBias.wintner_log' depends on axioms: [propext, ChebyshevBias.riemannHypothesis, Classical.choice, Quot.sound]
info: ChebyshevBias/Main.lean:675:0: 'ChebyshevBias.rubinstein_sarnak' depends on axioms: [propext,
 ChebyshevBias.LFunction_eq_zero_re_of_isPrimitive,
 Classical.choice,
 Quot.sound]
info: ChebyshevBias/Main.lean:676:0: 'ChebyshevBias.rubinstein_sarnak_coprime' depends on axioms: [propext,
 ChebyshevBias.LFunction_eq_zero_re_of_isPrimitive,
 Classical.choice,
 Quot.sound]
info: ChebyshevBias/Main.lean:685:0: 'ChebyshevBias.Race4.weighted_race_mod4' depends on axioms: [propext,
 ChebyshevBias.LFunction_eq_zero_re_of_isPrimitive,
 Classical.choice,
 Quot.sound]
info: ChebyshevBias/Main.lean:686:0: 'ChebyshevBias.Race4.weighted_race_mod4_nat' depends on axioms: [propext,
 ChebyshevBias.LFunction_eq_zero_re_of_isPrimitive,
 Classical.choice,
 Quot.sound]
info: ChebyshevBias/Main.lean:691:0: 'ChebyshevBias.Race4.weighted_race_mod4_hayani_full' depends on axioms: [propext,
 ChebyshevBias.LFunction_eq_zero_re_of_isPrimitive,
 Classical.choice,
 Quot.sound]
info: ChebyshevBias/Main.lean:704:0: 'ChebyshevBias.RaceQ.hayani_thm_1_1' depends on axioms: [propext,
 ChebyshevBias.LFunction_eq_zero_re_of_isPrimitive,
 Classical.choice,
 Quot.sound]
info: ChebyshevBias/Main.lean:717:0: 'ChebyshevBias.RaceQ.hayani_thm_1_1_full' depends on axioms: [propext,
 ChebyshevBias.LFunction_eq_zero_re_of_isPrimitive,
 Classical.choice,
 Quot.sound]
info: ChebyshevBias/Main.lean:706:0: 'ChebyshevBias.RaceQ.weighted_race_bias' depends on axioms: [propext,
 ChebyshevBias.LFunction_eq_zero_re_of_isPrimitive,
 Classical.choice,
 Quot.sound]
info: ChebyshevBias/Main.lean:705:0: 'ChebyshevBias.RaceQ.hayani_remark' depends on axioms: [propext,
 ChebyshevBias.LFunction_eq_zero_re_of_isPrimitive,
 Classical.choice,
 Quot.sound]
info: ChebyshevBias/Main.lean:727:0: 'ChebyshevBias.Cheb4.chebyshev_assertion' depends on axioms: [propext,
 ChebyshevBias.LFunction_eq_zero_re_of_isPrimitive,
 Classical.choice,
 Quot.sound]
info: ChebyshevBias/Main.lean:725:0: 'ChebyshevBias.Cheb4.chebyshev_assertion_iff_GRHchi4' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ChebyshevBias/Main.lean:714:0: 'ChebyshevBias.Cheb4.chebyshev_assertion_implies_GRHchi4' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ChebyshevBias/Main.lean:712:0: 'ChebyshevBias.Cheb4.chebSum_oscillation' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ChebyshevBias/Main.lean:724:0: 'ChebyshevBias.Cheb4.chebyshev_assertion_of_GRHchi4' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ChebyshevBias/Main.lean:693:0: 'ChebyshevBias.wintner_assuming_RH' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ChebyshevBias/Main.lean:694:0: 'ChebyshevBias.rubinstein_sarnak_assuming_GRH' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ChebyshevBias/Main.lean:680:0: 'ChebyshevBias.Race4.weighted_race_mod4_of_GRHchi4' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ChebyshevBias/Main.lean:699:0: 'ChebyshevBias.RaceQ.hayani_thm_1_1_of_GRHpair' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The other 38 lines of that list show the same: each theorem depends on `propext`, `Classical.choice`,
`Quot.sound`, and at most one of the two axioms of `Upstream.lean`, as in the table under "What is
assumed".

Further checks, run on the same build (the check scripts are not part of this repository):

- Every statement quoted under "Exact Lean statements" was compiled again as an `example` and closed
  by the theorem of that name.
- The compiled environment was searched for axioms. The only axioms declared outside Lean core are
  `ChebyshevBias.riemannHypothesis` and `ChebyshevBias.LFunction_eq_zero_re_of_isPrimitive`. No
  declaration of this repository refers to `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`.
- Every public name declared under `ChebyshevBias/` is in the namespace `ChebyshevBias`. Of the names
  declared by the vendored files, 625 are outside the namespace `Zeta23`.
- Kernel replay: all 6972 constants of the 181 compiled files were read from the `.olean` files and
  checked again by the Lean kernel on top of Mathlib, in one process. All were accepted. A false
  theorem inserted as a control was rejected.

Not checked here: the proof of the two axioms (see "What is assumed"). Mathlib was taken from its
cache, not compiled.

## How the proof goes

1. `Abstract/`: a measurable, locally bounded F : ℝ → ℝ^r that is approximable by trigonometric
   polynomials in the Besicovitch B² seminorm has a limiting distribution (Akbary–Ng–Shahabi Thm 2.9;
   proved here three times by different routes, `LimitB.lean` is the one used).
2. `EF/`: Weil's explicit formula (vendored Zeta23) applied to the test function
   cutLow(u)·e^(u/2)·W((u−y)/δ) gives a smoothed explicit formula for ψ(e^y, χ); the Γ-term is
   evaluated exactly; a block mean-square bound for zero sums (Gaussian majorant) and a monotone
   sandwich with δ shrinking along unit blocks remove the smoothing and give B²-approximability,
   under GRH.
3. `Arith/`: characters mod q, imprimitive → primitive, prime squares (the bias term), Abel summation
   from ψ to π.
4. `Race4/`: the same explicit formula for χ₄ with the test function cutLow(u)/u·W((u−y)/δ), a
   Gallagher-type second moment on unit windows, L(½, χ₄) > 0, Mertens' second theorem with rate,
   prime squares giving ½·log log x.
5. `RaceQ/`: the same for a primitive character of any conductor, now with a possible zero at s = 1/2
   of any order m (it contributes m·k̂(0) = m·log y), Mertens' theorem for a non-principal character
   Σ_{p ≤ x} χ(p)/p = c + O(1/log x) (proved here from L(1, χ) ≠ 0), prime squares through χ², then
   orthogonality of characters to pass to residue classes.
6. `Cheb4/`: Landau's lemma on Mellin transforms of functions of one sign (in Mathlib's
   `complexMGF`/`integrableExpSet` form), the Mellin identity ∫₀^∞ f(x) x^(−s−1) dx = Γ(s)·Σ_p χ₄(p)p^(−s),
   a holomorphic logarithm of L(s, χ₄) built from the Euler product, and L(σ, χ₄) > 0 on the real axis
   (the converse). Forward direction: the explicit formula extended to C² test functions with
   exponential decay, applied to e^(u/2)·exp(−e^u/y), gives |Σ Λ(n)χ₄(n)e^(−n/y)| ≤ √y·Σ_ρ|Γ(ρ)| + O(1);
   prime squares contribute (√π/2)·√y by the prime number theorem; the bound Σ_ρ|Γ(ρ)| < √π/2 is proved
   from GRH with no zero computations (|Γ(1/2+iγ)|² = π/cosh πγ, a Lorentzian-squared majorant, and
   the explicit formula for (1 + b|u|)e^(−b|u|) at b = 5/2); a positive kernel removes the weight log p.

Comments in the sources name steps by labels such as §4.4, D3, (F1), Q6. They are the labels of the
working outline the files were written from; the outline is not part of this repository, and the labels
only tie the files to each other.

## Sources

- M. Rubinstein, P. Sarnak, *Chebyshev's bias*, Experiment. Math. 3 (1994) 173–197, Theorem 1.1.
- A. Wintner, *On the asymptotic distribution of the remainder term of the prime-number theorem*,
  Amer. J. Math. 57 (1935) 534–538. The original was not read; the statement is the one quoted in
  Akbary–Ng–Shahabi, (1.1) and Definition 1.1.
- A. Akbary, N. Ng, M. Shahabi, *Limiting distributions of the classical error terms of prime number
  theory*, arXiv:1306.1657 (the B² route to limiting distributions).
- M. Hayani, arXiv:2512.23302v3, Theorem 1.1, the Remark after it, Corollary 1.2, Theorem 3.1 (v1 states
  the theorem differently).
- A. Sheth, arXiv:2405.01512, Corollary A (= Corollary 4.3).
- G. H. Hardy, J. E. Littlewood, *Contributions to the theory of the Riemann zeta-function and the theory
  of the distribution of primes*, Acta Math. 41 (1916, printed 1918) 119–196 (GRH ⇒ assertion); E. Landau, *Über einige
  ältere Vermutungen und Behauptungen in der Primzahltheorie*, Math. Z. 1 (1918) 1–24 (the converse).
  The two originals were not read; the statement was checked against Platt–Trudgian arXiv:1802.00089,
  Suzuki arXiv:2411.07436 and the annotated bibliography arXiv:2309.08729.

## Prior and parallel work

Public sources as of 2026-11-30 02:36 UTC: GitHub repositories and code search,
google-deepmind/formal-conjectures (files and pull requests), the Lean Zulip, arXiv, the web. A
private or unindexed repository cannot be ruled out.

| who | what | date (2026) | relation to this project |
|---|---|---|---|
| [raghavs1729/Research-Math](https://github.com/raghavs1729/Research-Math) | `grh_chebyshev_assertion`, `grh_chebyshev_bias (hGRH : GRHFor chi4) : Tendsto chebyshevSum atTop atBot`, smoothed races mod 4; GRH as a hypothesis; no converse | 27 Nov | **first** for the forward direction of Theorem 4 |
| [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) | a note in prose: Chebyshev's assertion follows from the Lean GRH by Hardy–Littlewood and Landau; no Lean | 20 Nov | the idea of Theorem 4, forward direction |
| [ChironTheCentaur/rh-lab-public](https://github.com/ChironTheCentaur/rh-lab-public) | `ChebyshevMod4Weighted.lean`: the mod 4 density-1 statement (over ℕ) reduced to a hypothesis `BoundedInDensity` that is not proved there (last public commit 28 Nov); `ChebyshevMod4Landau.lean`: Landau's method for L(s, χ₄) with the sharp cut-off sum | 26–28 Nov | Theorem 3: a reduction, not a proof. Nearest earlier work to the converse in Theorem 4 |
| ChironTheCentaur/rh-lab-littlewood-mod4, yotam1001/knapowski-turan-false, sugish/prime-race-23-83 | Littlewood sign changes mod 4, the Knapowski–Turán conjecture under GRH, a race between two quadratic forms | 28–29 Nov | different theorems (unweighted races) |
| google-deepmind/formal-conjectures, `FormalConjectures/Wikipedia/ChebyshevBias.lean` | statements without proof: Littlewood sign changes, Knapowski–Turán, the open `rubinstein_sarnak_unconditional_chebyshev_bias` | 23 Nov | none of this project's theorems is stated there, and none of those statements is proved here |

For each theorem:

- Theorems 1 and 2: no statement or proof found in Lean, Coq, Isabelle or HOL.
- Theorem 3: no proof found without an open hypothesis. This project also has the real-variable form,
  the form with a rate outside a set of finite logarithmic measure (the rate is this project's, not the
  papers'), and Hayani's Theorem 1.1 at q = 4 with both clauses and uniqueness of the constant.
- Theorem 3′: no Lean statement or proof found; the public work is about q = 4.
- Theorem 4, forward direction: not first (first row of the table).
- Theorem 4, converse, equivalence and oscillation theorem: no Lean statement or proof found. Since
  Landau's method for L(s, χ₄) is public for the sharp cut-off sum, the claim is "first for Chebyshev's
  exponentially weighted sum", not "first use of Landau's method for χ₄".

No code from raghavs1729/Research-Math or from ChironTheCentaur's own files is used here.

## Names and layout

- `ChebyshevBias/Main.lean`: the headline theorems. `ChebyshevBias/Upstream.lean`: the two axioms.
  `ChebyshevBias/Defs.lean`, `Race4/Defs.lean`, `RaceQ/Defs.lean`, `Cheb4/Defs.lean`: the definitions the
  statements use. `ChebyshevBias.lean`: root of the library.
- Every declaration of the project itself is in the namespace `ChebyshevBias`, including its copies of
  the upstream names: `ChebyshevBias.riemannHypothesis`,
  `ChebyshevBias.LFunction_eq_zero_re_of_isPrimitive`, `ChebyshevBias.PrimitiveDirichletLZerosOnLine`
  and `ChebyshevBias.Nat.primeCountingMod`. They do not clash with the same names in grh-lean or
  formal-conjectures.
- `vendor/zeta23` is a subset of Zeta23 (anthropics/formal-math, Apache-2.0), ported to this Lean and
  Mathlib; see `vendor/zeta23/README.md` and `NOTICE`. It supplies Weil's explicit formula and zero
  counting. It keeps upstream's names, many of them in the root namespace, so importing this library
  next to upstream Zeta23 or PrimeNumberTheoremAnd gives name clashes. The vendored names were not
  checked against grh-lean or formal-conjectures.
- `Abstract/LimitA.lean` and `Abstract/LimitC.lean` are second and third proofs of the theorem of
  `Abstract/LimitB.lean` under the same name. They are built, but cannot be imported together.

## Scope notes

- Theorems 1, 2, 3, 3′ and 4 are proved in full: no `sorry`, no named gap, no axiom beyond the two in
  `Upstream.lean`. (The strings `axiom qc`, `axiom hqc` in `vendor/zeta23` are inside a comment block.)
- Theorem 3 is the case q = 4, (a, b) = (3, 1) of Theorem 3′, kept as a separate statement.
- The rate (log log x)²/log x outside a set of finite logarithmic measure is this project's, not
  Hayani's or Sheth's.
- The forward direction of Theorem 4 is proved with the loss the method gives (f(x) ≤ C − c·x^(1/4)),
  not the true order √x/log x; the statement is the limit −∞.
- The upstream GRH proof is assumed, not re-checked (see "What is assumed").

## Licence

Apache License 2.0, see `LICENSE`. `NOTICE` lists the works this repository includes or derives from
(Zeta23, PrimeNumberTheoremAnd, Mathlib, Formal Conjectures, grh-lean) and what was changed.
