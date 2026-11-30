/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Arith/Defs.lean — arithmetic functions in residue classes.
-/
import ChebyshevBias.Defs

noncomputable section

namespace ChebyshevBias

/-- `ψ(x; q, a) = Σ_{n ≤ x, n ≡ a (q)} Λ(n)`. -/
def psiMod (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => (n : ZMod q) = a), ArithmeticFunction.vonMangoldt n

/-- `θ(x; q, a) = Σ_{p ≤ x, p ≡ a (q)} log p`. -/
def thetaMod (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a), Real.log p

/-- `e^{−y/2}·(φ(q)·ψ(e^y; q, a) − e^y)`. -/
def psiModE (q : ℕ) (a : ZMod q) (y : ℝ) : ℝ :=
  Real.exp (-y / 2) * ((q.totient : ℝ) * psiMod q a (Real.exp y) - Real.exp y)

/-- The number of square roots of `a` mod `q`. -/
def sqrtCount (q : ℕ) [NeZero q] (a : ZMod q) : ℕ :=
  (Finset.univ.filter fun b : ZMod q => b ^ 2 = a).card

end ChebyshevBias
