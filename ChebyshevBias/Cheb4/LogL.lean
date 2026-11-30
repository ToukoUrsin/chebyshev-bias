/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Cheb4/LogL.lean — `StmtLogL` (outline §4 (R)): the explicit remainder
  Rlog s = Σ_p (−log(1 − χ₄(p) p^{−s}) − χ₄(p) p^{−s})
is analytic on Re s > 1/2 and exp(primeDir s + Rlog s) = L(s, χ₄) for Re s > 1.
Unconditional; no axiom is used.

Main exports (namespace ChebyshevBias.Cheb4):
  Rlog, differentiableOn_Rlog, differentiableOn_primeDir, exp_primeDir_add_Rlog, stmtLogL : StmtLogL,
  LogL.sanity_chi4' (chi4 n = chiR n), LogL.summable_primeDir_term, LogL.summable_rterm,
  LogL.norm_zt_le, LogL.norm_rterm_le.
-/
import Mathlib
import ChebyshevBias.Cheb4.Defs
import ChebyshevBias.Race4.Chi4

set_option linter.all false

open Filter Topology

noncomputable section
namespace ChebyshevBias.Cheb4

open ChebyshevBias.Race4

namespace LogL

/-- χ₄ as a Dirichlet character agrees with `chiR` on naturals (this is `Sanity_chi4`,
re-proved locally in two lines to keep this file independent of Cheb4/Basic.lean). -/
theorem sanity_chi4' (n : ℕ) : chi4 (n : ZMod 4) = ((chiR n : ℝ) : ℂ) := by
  rw [Race4.chi4_natCast]
  exact (Complex.ofReal_intCast _).symm

theorem norm_chiR_le (n : ℕ) : ‖((chiR n : ℝ) : ℂ)‖ ≤ 1 := by
  rw [← sanity_chi4']
  exact DirichletCharacter.norm_le_one chi4 _

/-- the term χ₄(p) p^{−s} of `primeDir`. -/
def zt (p : Nat.Primes) (s : ℂ) : ℂ := ((chiR (p : ℕ) : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s)

/-- the term of `Rlog`. -/
def rterm (p : Nat.Primes) (s : ℂ) : ℂ := -Complex.log (1 - zt p s) - zt p s

theorem prime_cast_pos (p : Nat.Primes) : (0 : ℝ) < ((p : ℕ) : ℝ) := by
  exact_mod_cast p.prop.pos

theorem prime_two_le (p : Nat.Primes) : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by
  exact_mod_cast p.prop.two_le

theorem norm_zt_le (p : Nat.Primes) (s : ℂ) : ‖zt p s‖ ≤ ((p : ℕ) : ℝ) ^ (-s.re) := by
  unfold zt
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (prime_cast_pos p).le _) (norm_chiR_le _)

theorem rpow_neg_anti (p : Nat.Primes) {a b : ℝ} (h : a ≤ b) :
    ((p : ℕ) : ℝ) ^ (-b) ≤ ((p : ℕ) : ℝ) ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [prime_two_le p]) (by linarith)

theorem norm_zt_le' (p : Nat.Primes) {c : ℝ} {s : ℂ} (hs : c ≤ s.re) :
    ‖zt p s‖ ≤ ((p : ℕ) : ℝ) ^ (-c) :=
  (norm_zt_le p s).trans (rpow_neg_anti p hs)

theorem rpow_neg_half_le (p : Nat.Primes) : ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
  have hp0 := prime_cast_pos p
  have h1 : ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
      = ((p : ℕ) : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hp0]; norm_num
  have h2 : ((p : ℕ) : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by norm_num) (prime_two_le p)
  have h0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hp0.le _
  nlinarith

theorem norm_zt_le_three_quarters (p : Nat.Primes) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖zt p s‖ ≤ 3 / 4 :=
  (norm_zt_le' p hs).trans (rpow_neg_half_le p)

/-- the key bound: |−log(1 − z) − z| ≤ 2 p^{−2c} for Re s ≥ c ≥ 1/2. -/
theorem norm_rterm_le (p : Nat.Primes) {c : ℝ} (hc : 1 / 2 ≤ c) {s : ℂ} (hs : c ≤ s.re) :
    ‖rterm p s‖ ≤ 2 * ((p : ℕ) : ℝ) ^ (-(2 * c)) := by
  have hp0 := prime_cast_pos p
  have hx34 : ‖zt p s‖ ≤ 3 / 4 := norm_zt_le_three_quarters p (hc.trans hs)
  have hxy : ‖zt p s‖ ≤ ((p : ℕ) : ℝ) ^ (-c) := norm_zt_le' p hs
  have hx0 : 0 ≤ ‖zt p s‖ := norm_nonneg _
  have hlog := Complex.norm_log_one_add_sub_self_le (z := -zt p s)
    (by rw [norm_neg]; linarith)
  rw [norm_neg] at hlog
  have e : rterm p s = -(Complex.log (1 + -zt p s) - -zt p s) := by
    unfold rterm
    rw [← sub_eq_add_neg]; ring
  rw [e, norm_neg]
  have hinv : (1 - ‖zt p s‖)⁻¹ ≤ 4 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : (1 / 4 : ℝ) ≤ 1 - ‖zt p s‖)
    norm_num at this
    exact this
  have hsq : ((p : ℕ) : ℝ) ^ (-(2 * c)) = ((p : ℕ) : ℝ) ^ (-c) * ((p : ℕ) : ℝ) ^ (-c) := by
    rw [← Real.rpow_add hp0]; congr 1; ring
  have h1 : ‖zt p s‖ ^ 2 * (1 - ‖zt p s‖)⁻¹ / 2 ≤ ‖zt p s‖ ^ 2 * 4 / 2 := by
    have : ‖zt p s‖ ^ 2 * (1 - ‖zt p s‖)⁻¹ ≤ ‖zt p s‖ ^ 2 * 4 :=
      mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    linarith
  have h2 : ‖zt p s‖ ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-c) * ((p : ℕ) : ℝ) ^ (-c) := by
    rw [sq]; exact mul_le_mul hxy hxy hx0 (hx0.trans hxy)
  rw [hsq]
  linarith

theorem differentiableAt_zt (p : Nat.Primes) (s : ℂ) : DifferentiableAt ℂ (fun s : ℂ => zt p s) s := by
  unfold zt
  have h1 : DifferentiableAt ℂ (fun s : ℂ => -s) s := by fun_prop
  have hp : (((p : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  exact (h1.const_cpow (Or.inl hp)).const_mul _

theorem differentiableAt_rterm (p : Nat.Primes) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    DifferentiableAt ℂ (fun s : ℂ => rterm p s) s := by
  unfold rterm
  have hz := differentiableAt_zt p s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => 1 - zt p s) s := (differentiableAt_const _).sub hz
  have hmem : (1 - zt p s) ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_neg]
    linarith [norm_zt_le_three_quarters p hs]
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.log (1 - zt p s)) s := h1.clog hmem
  have h3 : DifferentiableAt ℂ (fun s : ℂ => -Complex.log (1 - zt p s)) s := h2.neg
  exact h3.sub hz

theorem summable_primeDir_term {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => zt p s) :=
  Summable.of_norm_bounded (Nat.Primes.summable_rpow.mpr (by linarith : -s.re < -1))
    (fun p => norm_zt_le p s)

theorem summable_rterm {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun p : Nat.Primes => rterm p s) :=
  Summable.of_norm_bounded
    ((Nat.Primes.summable_rpow.mpr (by linarith : -(2 * s.re) < -1)).mul_left 2)
    (fun p => norm_rterm_le p hs.le le_rfl)

theorem isOpen_halfplane (c : ℝ) : IsOpen {s : ℂ | c < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- analyticity on every closed-in half-plane Re s > c + ε gives analyticity on Re s > c. -/
theorem differentiableOn_of_halfplanes {f : ℂ → ℂ} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → DifferentiableOn ℂ f {s : ℂ | c + ε < s.re}) :
    DifferentiableOn ℂ f {s : ℂ | c < s.re} := by
  intro s hs
  have hs' : c < s.re := hs
  have hε : 0 < (s.re - c) / 2 := by linarith
  have hmem : s ∈ {z : ℂ | c + (s.re - c) / 2 < z.re} := by
    show c + (s.re - c) / 2 < s.re
    linarith
  exact ((h _ hε).differentiableAt ((isOpen_halfplane _).mem_nhds hmem)).differentiableWithinAt

end LogL

/-- **the witness of `StmtLogL`**: R(s) = Σ_p (−log(1 − χ₄(p) p^{−s}) − χ₄(p) p^{−s}). -/
def Rlog (s : ℂ) : ℂ := ∑' p : Nat.Primes, LogL.rterm p s

theorem Rlog_eq (s : ℂ) : Rlog s = ∑' p : Nat.Primes,
    (-Complex.log (1 - ((chiR (p : ℕ) : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s))
      - ((chiR (p : ℕ) : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s)) := rfl

theorem primeDir_eq (s : ℂ) : primeDir s = ∑' p : Nat.Primes, LogL.zt p s := rfl

/-- R is analytic on Re s > 1/2. -/
theorem differentiableOn_Rlog : DifferentiableOn ℂ Rlog {s : ℂ | 1 / 2 < s.re} := by
  apply LogL.differentiableOn_of_halfplanes
  intro ε hε
  have hsum : Summable (fun p : Nat.Primes => 2 * ((p : ℕ) : ℝ) ^ (-(2 * (1 / 2 + ε)))) :=
    (Nat.Primes.summable_rpow.mpr (by linarith)).mul_left 2
  show DifferentiableOn ℂ (fun s : ℂ => ∑' p : Nat.Primes, LogL.rterm p s) _
  refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun p s hs => ?_) (LogL.isOpen_halfplane _)
    (fun p s hs => ?_)
  · have hs' : 1 / 2 + ε < s.re := hs
    exact (LogL.differentiableAt_rterm p (by linarith)).differentiableWithinAt
  · have hs' : 1 / 2 + ε < s.re := hs
    exact LogL.norm_rterm_le p (by linarith) hs'.le

/-- the prime Dirichlet series P(s) = Σ_p χ₄(p) p^{−s} is analytic on Re s > 1. -/
theorem differentiableOn_primeDir : DifferentiableOn ℂ primeDir {s : ℂ | 1 < s.re} := by
  apply LogL.differentiableOn_of_halfplanes
  intro ε hε
  have hsum : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(1 + ε))) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  show DifferentiableOn ℂ (fun s : ℂ => ∑' p : Nat.Primes, LogL.zt p s) _
  refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun p s hs => ?_) (LogL.isOpen_halfplane _)
    (fun p s hs => ?_)
  · exact (LogL.differentiableAt_zt p s).differentiableWithinAt
  · have hs' : 1 + ε < s.re := hs
    exact LogL.norm_zt_le' p hs'.le

/-- exp(P(s) + R(s)) = L(s, χ₄) for Re s > 1 (Euler product). -/
theorem exp_primeDir_add_Rlog (s : ℂ) (hs : 1 < s.re) :
    Complex.exp (primeDir s + Rlog s) = DirichletCharacter.LFunction chi4 s := by
  have h1 := LogL.summable_primeDir_term hs
  have h2 := LogL.summable_rterm (s := s) (by linarith)
  have h3 : primeDir s + Rlog s
      = ∑' p : Nat.Primes, -Complex.log (1 - chi4 ((p : ℕ) : ZMod 4) * ((p : ℕ) : ℂ) ^ (-s)) := by
    rw [primeDir_eq, Rlog, ← h1.tsum_add h2]
    refine tsum_congr fun p => ?_
    rw [LogL.sanity_chi4']
    unfold LogL.rterm LogL.zt
    ring
  rw [h3, DirichletCharacter.LFunction_eq_LSeries chi4 hs]
  exact DirichletCharacter.LSeries_eulerProduct_exp_log chi4 hs

/-- **`StmtLogL`**: P + R is a logarithm of L(s,χ₄) on Re s > 1, with R analytic on Re s > 1/2. -/
theorem stmtLogL : StmtLogL :=
  ⟨Rlog, differentiableOn_Rlog, exp_primeDir_add_Rlog⟩

end ChebyshevBias.Cheb4

#print axioms ChebyshevBias.Cheb4.stmtLogL
#print axioms ChebyshevBias.Cheb4.differentiableOn_Rlog
#print axioms ChebyshevBias.Cheb4.differentiableOn_primeDir
#print axioms ChebyshevBias.Cheb4.exp_primeDir_add_Rlog
