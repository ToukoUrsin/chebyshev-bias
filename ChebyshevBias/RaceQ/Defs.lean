/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RaceQ/Defs.lean — Hayani's Theorem 1.1 for a general modulus q (arXiv:2512.23302): frozen definitions AND
interface statements.
Everything here is a definition or a `def … : Prop` (a statement, NOT a proof).
-/
import Mathlib
import ChebyshevBias.Race4.Defs
import ChebyshevBias.Upstream

set_option linter.all false

open MeasureTheory Filter Topology Real

noncomputable section
namespace ChebyshevBias.RaceQ
open ChebyshevBias.Race4 Zeta23 Zeta23.ThmE

/-! ## 1. Definitions (Hayani §1) -/

/-- GRH for one Dirichlet L-function (zeros in the open critical strip lie on Re s = 1/2). -/
def GRHchar {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Hayani's hypothesis: "GRH for all non-principal Dirichlet characters modulo q"
(the characters mod q themselves, primitive or not). -/
def GRHmod (q : ℕ) [NeZero q] : Prop := ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → GRHchar χ

/-- the weaker hypothesis of Hayani's Thm 3.1 for t = 1_a - 1_b: GRH only for the χ with χ(a) ≠ χ(b). -/
def GRHpair (q : ℕ) [NeZero q] (a b : ZMod q) : Prop :=
  ∀ χ : DirichletCharacter ℂ q, χ a ≠ χ b → GRHchar χ

/-- m_χ = ord_{s=1/2} L(s,χ). -/
def mOrd {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℕ :=
  analyticOrderNatAt (DirichletCharacter.LFunction χ) (1 / 2)

/-- r(a) = #{x ∈ (ℤ/qℤ)^× : x² = a}. -/
def rSq (q : ℕ) [NeZero q] (a : ZMod q) : ℕ :=
  (Finset.univ.filter fun u : (ZMod q)ˣ => ((u : ZMod q)) ^ 2 = a).card

open Classical in
/-- M(q;a,b) verbatim: (1/(2φ(q))) (r(a) - r(b) + 2 Σ_{χ ≠ χ₀} (χ(a) - χ(b)) m_χ), as a complex number. -/
def hayaniMC (q : ℕ) [NeZero q] (a b : ZMod q) : ℂ :=
  1 / (2 * (q.totient : ℂ)) *
    ((rSq q a : ℂ) - (rSq q b : ℂ)
      + 2 * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          (χ a - χ b) * (mOrd χ : ℂ))

/-- M(q;a,b) as a real number (the imaginary part of hayaniMC vanishes: StmtMreal). -/
def hayaniM (q : ℕ) [NeZero q] (a b : ZMod q) : ℝ := (hayaniMC q a b).re

/-- P_{1/2}(q;a,b) = {x ≥ 2 : π_{1/2}(x;q,a) > π_{1/2}(x;q,b)}. -/
def raceSet (q : ℕ) (a b : ZMod q) : Set ℝ := {x : ℝ | 2 ≤ x ∧ piHalf x q b < piHalf x q a}

/-- exceptional set of the master statement. -/
def errSetQ (q : ℕ) [NeZero q] (a b : ZMod q) (c K : ℝ) : Set ℝ :=
  {x : ℝ | 2 ≤ x ∧
    K * (Real.log (Real.log x)) ^ 2 / Real.log x
      < |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - c|}

/-- the set of Thm 1.1, natural-density clause. -/
def hayaniSetQ (q : ℕ) [NeZero q] (a b : ZMod q) (C ε : ℝ) : Set ℝ :=
  {x : ℝ | 2 ≤ x ∧
    |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C|
      ≤ (Real.log (Real.log x)) ^ (3 + ε) / Real.log x}

/-- the set of Thm 1.1, logarithmic-density clause. -/
def hayaniLogSetQ (q : ℕ) [NeZero q] (a b : ZMod q) (C K : ℝ) : Set ℝ :=
  {x : ℝ | 2 ≤ x ∧
    |piHalf x q a - piHalf x q b + hayaniM q a b * Real.log (Real.log x) - C|
      ≤ K * Real.log (Real.log x) / Real.log x}

/-! ## 2. Main statements -/

/-- (A_Q) master statement: off a set of finite logarithmic measure the deviation is ≤ K (log log x)²/log x. -/
def StmtAQ : Prop := ∀ (q : ℕ) [NeZero q] (a b : ZMod q), IsUnit a → IsUnit b → GRHpair q a b →
  ∃ c K : ℝ, FiniteLogMeasure (errSetQ q a b c K)

/-- (A_Q') master statement with the logarithmic-density clause, same constant. -/
def StmtAQ' : Prop := ∀ (q : ℕ) [NeZero q] (a b : ZMod q), IsUnit a → IsUnit b → GRHpair q a b →
  ∃ c K : ℝ, 1 < K ∧ FiniteLogMeasure (errSetQ q a b c K) ∧ HasLogDensity (hayaniLogSetQ q a b c K) 1

/-- **Hayani Thm 1.1, natural-density clause.** -/
def StmtHayaniNat : Prop := ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ a b : ZMod q, IsUnit a → IsUnit b →
  a ≠ b → GRHmod q → ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → HasNatDensity (hayaniSetQ q a b C ε) 1

/-- uniqueness of the constant C (no hypothesis). -/
def StmtHayaniUnique : Prop := ∀ (q : ℕ) [NeZero q] (a b : ZMod q) (C C' ε ε' : ℝ),
  HasNatDensity (hayaniSetQ q a b C ε) 1 → HasNatDensity (hayaniSetQ q a b C' ε') 1 → C = C'

/-- **Hayani Thm 1.1 in full**: one constant C, unique, natural-density clause for every ε > 0 and
logarithmic-density clause for some K > 1. -/
def StmtHayaniFull : Prop := ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ a b : ZMod q, IsUnit a → IsUnit b →
  a ≠ b → GRHmod q →
  ∃ C : ℝ, (∀ ε : ℝ, 0 < ε → HasNatDensity (hayaniSetQ q a b C ε) 1)
    ∧ (∀ C' : ℝ, (∀ ε : ℝ, 0 < ε → HasNatDensity (hayaniSetQ q a b C' ε) 1) → C' = C)
    ∧ ∃ K : ℝ, 1 < K ∧ HasLogDensity (hayaniLogSetQ q a b C K) 1

/-- stronger form (Hayani Thm 3.1 for t = 1_a - 1_b): GRH only for the χ with χ(a) ≠ χ(b). -/
def StmtHayaniPair : Prop := ∀ (q : ℕ) [NeZero q] (a b : ZMod q), IsUnit a → IsUnit b →
  GRHpair q a b →
  ∃ C : ℝ, (∀ ε : ℝ, 0 < ε → HasNatDensity (hayaniSetQ q a b C ε) 1)
    ∧ ∃ K : ℝ, 1 < K ∧ HasLogDensity (hayaniLogSetQ q a b C K) 1

/-- bias: M(q;a,b) < 0 ⇒ π_{1/2}(x;q,a) > π_{1/2}(x;q,b) on a set of natural density 1. -/
def StmtBiasQ : Prop := ∀ (q : ℕ) [NeZero q] (a b : ZMod q), IsUnit a → IsUnit b →
  GRHpair q a b → hayaniM q a b < 0 → HasNatDensity (raceSet q a b) 1

/-- integer version of the bias statement. -/
def StmtBiasQNat : Prop := ∀ (q : ℕ) [NeZero q] (a b : ZMod q), IsUnit a → IsUnit b →
  GRHpair q a b → hayaniM q a b < 0 →
  Tendsto (fun N : ℕ => (({n : ℕ | n ≤ N ∧ piHalf n q b < piHalf n q a}.ncard : ℝ)) / N) atTop (𝓝 1)

/-- **Hayani's Remark after Thm 1.1**: all m_χ = 0 and r(a) < r(b) ⇒ P_{1/2}(q;a,b) has natural density 1. -/
def StmtRemark : Prop := ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ a b : ZMod q, IsUnit a → IsUnit b →
  GRHmod q → (∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → mOrd χ = 0) → rSq q a < rSq q b →
  HasNatDensity (raceSet q a b) 1

/-- the Remark with "m_χ = 0" spelled as L(1/2,χ) ≠ 0. -/
def StmtRemarkL : Prop := ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ a b : ZMod q, IsUnit a → IsUnit b →
  GRHmod q → (∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → DirichletCharacter.LFunction χ (1 / 2) ≠ 0) →
  rSq q a < rSq q b → HasNatDensity (raceSet q a b) 1

/-- the paper's hypothesis follows from the upstream statement (primitive characters only). -/
def StmtGRHmodUp : Prop := PrimitiveDirichletLZerosOnLine → ∀ (q : ℕ) [NeZero q], GRHmod q

/-! ## 3. Interface statements -/
section iface

/-- zero configuration of L(s,ψ), ψ primitive mod f > 1 (zeros in the open strip, with multiplicity). -/
def ZL {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hf : 1 < f) (hprim : ψ.IsPrimitive) :
    ZeroConfig := LZeros (LSeam_of hf hprim)

/-- Π(x,χ) = Σ_{2 ≤ n ≤ x} Λ(n) χ(n) / (√n log n). -/
def PiChiG {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
    ((ArithmeticFunction.vonMangoldt n / (Real.sqrt n * Real.log n) : ℝ) : ℂ) * χ (n : ZMod N)

/-- smoothed version of Π(e^y,χ). -/
def PiSmG {N : ℕ} (χ : DirichletCharacter ℂ N) (y δ : ℝ) : ℂ :=
  ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
    * (coeff χ n * kTest y δ (Real.log n))

/-- the oscillating zero sum S(y,δ) of a zero configuration (a central zero contributes 0: aCoef 0 δ = 0). -/
def SzeroG (Z : ZeroConfig) (y δ : ℝ) : ℂ :=
  ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * aCoef (ρ : ℂ).im δ
    * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * y)

/-- P(x,χ) = Σ_{p ≤ x} χ(p) p^{-1/2}. -/
def pChi {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
    χ (p : ZMod N) * (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

open Classical in
/-- the indicator of "χ² is principal" (= ⟨χ, r⟩ in Hayani's notation). -/
def sqInd {N : ℕ} (χ : DirichletCharacter ℂ N) : ℂ := if χ ^ 2 = 1 then 1 else 0

/-! ### Q1 CharFacts -/

/-- GRH for χ ⇔ GRH for the primitive character inducing χ (Euler factors at p | q do not vanish in Re s > 0). -/
def StmtGRHprim : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) [NeZero χ.conductor],
  GRHchar χ ↔ GRHchar χ.primitiveCharacter

def StmtOrdNeTop : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
  analyticOrderAt (DirichletCharacter.LFunction χ) (1 / 2) ≠ ⊤

def StmtOrdZero : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
  (mOrd χ = 0 ↔ DirichletCharacter.LFunction χ (1 / 2) ≠ 0)

/-- m_χ = m_{χ*}. -/
def StmtOrdPrim : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) [NeZero χ.conductor],
  mOrd χ = mOrd χ.primitiveCharacter

/-- m_{χ̄} = m_χ. -/
def StmtOrdInv : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), mOrd χ⁻¹ = mOrd χ

def StmtSqPrim : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
  χ ^ 2 = 1 ↔ χ.primitiveCharacter ^ 2 = 1

def StmtZLonLine : Prop := ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f) (hf : 1 < f)
  (hprim : ψ.IsPrimitive), GRHchar ψ → OnLine (ZL ψ hf hprim)

def StmtZLlocal : Prop := ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f) (hf : 1 < f)
  (hprim : ψ.IsPrimitive), LogLocalCount (ZL ψ hf hprim)

/-- the central point: multiplicity m_ψ, and it is in the carrier iff m_ψ ≠ 0. -/
def StmtZLcentral : Prop := ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f) (hf : 1 < f)
  (hprim : ψ.IsPrimitive), (ZL ψ hf hprim).mult (1 / 2) = mOrd ψ ∧
    ((1 / 2 : ℂ) ∈ (ZL ψ hf hprim).carrier ↔ mOrd ψ ≠ 0)

/-- the non-real zeros stay away from the real axis (finitely many zeros in a window). -/
def StmtZgap : Prop := ∀ Z : ZeroConfig, ∃ g₀ : ℝ, 0 < g₀ ∧
  ∀ ρ ∈ Z.carrier, ρ.im ≠ 0 → g₀ ≤ |ρ.im|

/-- imprimitive vs primitive on the prime sum: a constant once x ≥ N. -/
def StmtPChiPrim : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), ∃ c : ℂ,
  ∀ x : ℝ, (N : ℝ) ≤ x → pChi χ x = pChi χ.primitiveCharacter x - c

/-! ### Q2 Ortho -/

def StmtOrthoPi : Prop := ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ,
  ((q.totient : ℝ) : ℂ) * (piHalf x q a : ℂ) = ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * pChi χ x

open Classical in
/-- r(a) = Σ_{χ² = χ₀} χ(a). -/
def StmtRsq : Prop := ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
  (rSq q a : ℂ) = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ^ 2 = 1), χ a

def StmtMreal : Prop := ∀ (q : ℕ) [NeZero q] (a b : ZMod q), IsUnit a → IsUnit b →
  (hayaniMC q a b).im = 0

def StmtMsymm : Prop := ∀ (q : ℕ) [NeZero q] (a b : ZMod q), hayaniM q b a = -hayaniM q a b

def StmtMzero : Prop := ∀ (q : ℕ) [NeZero q] (a b : ZMod q),
  (∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → mOrd χ = 0) →
  hayaniM q a b = ((rSq q a : ℝ) - (rSq q b : ℝ)) / (2 * (q.totient : ℝ))

/-- the coefficient of log log x that the character decomposition produces is M(q;a,b). -/
def StmtMcoef : Prop := ∀ (q : ℕ) [NeZero q] (a b : ZMod q), IsUnit a → IsUnit b →
  1 / (q.totient : ℂ) * ∑ χ : DirichletCharacter ℂ q,
      (χ a⁻¹ - χ b⁻¹) * ((mOrd χ : ℂ) + sqInd χ / 2) = hayaniMC q a b

/-- distinct invertible classes force q ≥ 3. -/
def StmtQge3 : Prop := ∀ (q : ℕ) [NeZero q] (a b : ZMod q), IsUnit a → IsUnit b → a ≠ b → 3 ≤ q

/-! ### Q3 MertensChi -/

/-- Mertens for a non-principal character: Σ_{p ≤ x} ξ(p)/p = c + O(1/log x) (unconditional). -/
def StmtMertensChi : Prop := ∀ (N : ℕ) [NeZero N] (ξ : DirichletCharacter ℂ N), ξ ≠ 1 →
  ∃ (c : ℂ) (C : ℝ), ∀ x : ℝ, 2 ≤ x →
    ‖(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ξ (p : ZMod N) / (p : ℂ)) - c‖ ≤ C / Real.log x

/-- Σ_{p ≤ x} χ²(p)/p = [χ² = χ₀] log log x + c + O(1/log x), any character. -/
def StmtMertensSq : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
  ∃ (c : ℂ) (C : ℝ), ∀ x : ℝ, 2 ≤ x →
    ‖(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, χ (p : ZMod N) ^ 2 / (p : ℂ))
        - sqInd χ * (Real.log (Real.log x) : ℂ) - c‖ ≤ C / Real.log x

/-! ### Q4 PrimePowersG -/

/-- Π(x,χ) = P(x,χ) + ½[χ² = χ₀] log log x + c + O(1/log x), any character. -/
def StmtG2G : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
  ∃ (c : ℂ) (C : ℝ), ∀ x : ℝ, 3 ≤ x →
    ‖PiChiG χ x - pChi χ x - sqInd χ / 2 * (Real.log (Real.log x) : ℂ) - c‖ ≤ C / Real.log x

/-! ### Q5 TestZero -/

/-- the test function at frequency 0: k̂_{y,δ}(0) = log y + c_g + O(δ/y). -/
def StmtKhat0 : Prop := ∃ cg : ℝ, ∀ y δ : ℝ, 1 ≤ y → 0 < δ → δ ≤ 1 →
  ‖paperFT (kTest y δ) 0 - ((Real.log y + cg : ℝ) : ℂ)‖ ≤ δ / y

/-! ### Q6 EFChiG -/

/-- (E2_G) explicit formula for the smoothed sum, with the central zero:
Π_δ(y,ψ) = C₂ - m_ψ log y - S(y,δ)/y + O(1/y² + δ/y). -/
def StmtE2G : Prop := ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f) (hf : 1 < f)
  (hprim : ψ.IsPrimitive), GRHchar ψ → ∃ (C₂ : ℂ) (C : ℝ),
  ∀ y δ : ℝ, 1 ≤ y → 0 < δ → δ ≤ 1 →
    ‖PiSmG ψ y δ - C₂ + (mOrd ψ : ℂ) * (Real.log y : ℂ) + SzeroG (ZL ψ hf hprim) y δ / y‖
      ≤ C / y ^ 2 + C * δ / y

/-- (E3_G) unsmoothing, any character. -/
def StmtE3G : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (y δ : ℝ),
  1 ≤ y → 0 < δ → δ ≤ 1 →
  ‖PiSmG χ y δ - PiChiG χ (Real.exp y)‖ ≤ (2 * δ * Real.exp y + 1) * Real.exp (-y / 2)

/-! ### Q7 Gallagher wrappers (no GRH needed) -/

def StmtF1G : Prop := ∀ Z : ZeroConfig, LogLocalCount Z → ∃ C : ℝ, ∀ Y : ℕ, 2 ≤ Y →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ Set.Icc (Y : ℝ) (Y + 1) ∧
    volume B ≤ ENNReal.ofReal (C * (Real.log Y) ^ 3 / (Y : ℝ) ^ 2) ∧
    ∀ y ∈ Set.Icc (Y : ℝ) (Y + 1), y ∉ B → ‖SzeroG Z y δ‖ ≤ C * (Real.log Y) ^ 2

def StmtF2G : Prop := ∀ Z : ZeroConfig, LogLocalCount Z → ∃ C : ℝ, ∀ Y : ℕ, 2 ≤ Y →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∫ y in Set.Icc (Y : ℝ) (Y + 1), ‖SzeroG Z y δ‖ ^ 2 ≤ C

def StmtF3G : Prop := ∀ Z : ZeroConfig, LogLocalCount Z → ∃ C : ℝ, ∀ y δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
  ‖SzeroG Z y δ‖ ≤ C * (Real.log (1 / δ)) ^ 2

/-- Chebyshev form of F2 (window clause): on [Y, Y+1) the zero sum is ≤ log Y off a set of measure ≪ 1/log²Y. -/
def StmtF2Gc : Prop := ∀ Z : ZeroConfig, LogLocalCount Z → ∃ C : ℝ, ∀ Y : ℕ, 2 ≤ Y →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ Set.Ico (Y : ℝ) (Y + 1) ∧
    volume B ≤ ENNReal.ofReal (C / (Real.log Y) ^ 2) ∧
    ∀ y ∈ Set.Ico (Y : ℝ) (Y + 1), y ∉ B → ‖SzeroG Z y δ‖ ≤ Real.log Y

/-! ### Q8 PerChar -/

/-- Π(e^y,ψ) = c₂ - m_ψ log y + small: (i) off a set of finite measure, (ii) on each unit window [Y, Y+1) off a
set of measure ≪ 1/log²Y with the sharper error, (iii) pointwise O(log x). One constant c₂ for all three. -/
def StmtPiG : Prop := ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f), 1 < f → ψ.IsPrimitive →
  GRHchar ψ → ∃ (c₂ : ℂ) (K : ℝ),
    (∃ B : Set ℝ, MeasurableSet B ∧ volume B < ⊤ ∧ ∀ y : ℝ, 3 ≤ y → y ∉ B →
      ‖PiChiG ψ (Real.exp y) - c₂ + (mOrd ψ : ℂ) * (Real.log y : ℂ)‖ ≤ K * (Real.log y) ^ 2 / y)
    ∧ (∀ Y : ℕ, 3 ≤ Y → ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ Set.Ico (Y : ℝ) (Y + 1) ∧
      volume B ≤ ENNReal.ofReal (K / (Real.log Y) ^ 2) ∧
      ∀ y ∈ Set.Ico (Y : ℝ) (Y + 1), y ∉ B →
        ‖PiChiG ψ (Real.exp y) - c₂ + (mOrd ψ : ℂ) * (Real.log y : ℂ)‖ ≤ K * Real.log y / y)
    ∧ (∀ x : ℝ, 3 ≤ x →
      ‖PiChiG ψ x - c₂ + (mOrd ψ : ℂ) * (Real.log (Real.log x) : ℂ)‖ ≤ K * Real.log x)

/-- per-character prime sum, any non-principal χ mod q (primitive or not):
P(e^y,χ) = c - (m_χ + ½[χ² = χ₀]) log y + small, clauses (i), (ii) as in StmtPiG. -/
def StmtPChi : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → GRHchar χ →
  ∃ (c : ℂ) (K : ℝ),
    (∃ B : Set ℝ, MeasurableSet B ∧ volume B < ⊤ ∧ ∀ y : ℝ, 3 ≤ y → y ∉ B →
      ‖pChi χ (Real.exp y) - c + ((mOrd χ : ℂ) + sqInd χ / 2) * (Real.log y : ℂ)‖
        ≤ K * (Real.log y) ^ 2 / y)
    ∧ (∀ Y : ℕ, 3 ≤ Y → ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ Set.Ico (Y : ℝ) (Y + 1) ∧
      volume B ≤ ENNReal.ofReal (K / (Real.log Y) ^ 2) ∧
      ∀ y ∈ Set.Ico (Y : ℝ) (Y + 1), y ∉ B →
        ‖pChi χ (Real.exp y) - c + ((mOrd χ : ℂ) + sqInd χ / 2) * (Real.log y : ℂ)‖
          ≤ K * Real.log y / y)

end iface

/-! ## 4. Sanity statements at q = 4 (specialization to Race4) -/
section sanity4

def San4Char : Prop := ∀ χ : DirichletCharacter ℂ 4, χ ≠ 1 → χ = chi4
def San4GRH : Prop := GRHmod 4 ↔ GRHchi4
def San4R : Prop := rSq 4 1 = 2 ∧ rSq 4 3 = 0
def San4M : Prop := hayaniM 4 3 1 = -(1 / 2) - (mOrd chi4 : ℝ)
def San4M' : Prop := hayaniM 4 3 1 = -(1 / 2)
def San4A : Prop := StmtAQ → Race4.StmtA
def San4B : Prop := StmtHayaniNat → Race4.StmtB
def San4B' : Prop := StmtHayaniFull → Race4.StmtB'
def San4C : Prop := StmtRemark → Race4.StmtC
def San4Z : Prop := ∀ (hprim : chi4.IsPrimitive) (y δ : ℝ),
  Szero hprim y δ = SzeroG (ZL chi4 (by norm_num) hprim) y δ ∧ PiSm y δ = PiSmG chi4 y δ
    ∧ ((PiChi (Real.exp y) : ℝ) : ℂ) = PiChiG chi4 (Real.exp y)

end sanity4

end ChebyshevBias.RaceQ
