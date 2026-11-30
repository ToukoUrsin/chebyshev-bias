/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Iface.lean — the fixed interface statements between files.
Every item is a `def X : Prop` (a statement, not a proof; no axiom, no sorry). The file that owns X proves
`theorem x : Iface.X`; a file that needs X before it is proved takes `(h : Iface.X)` as a hypothesis.
-/
import ChebyshevBias.Defs
import ChebyshevBias.DefsR
import ChebyshevBias.Upstream
import ChebyshevBias.Arith.Defs
import ChebyshevBias.EF.Defs

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

noncomputable section

namespace ChebyshevBias.Iface

/-! ## A. Limiting distributions -/

/-- THEOREM A (Akbary–Ng–Shahabi Thm 2.9): B²-approximable ⇒ limiting distribution. -/
def TheoremA : Prop :=
  ∀ (r : ℕ) (F : ℝ → (Fin r → ℝ)), Measurable F →
    (∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, ‖F y‖ ≤ C) → B2Approx F →
    ∃ μ : ProbabilityMeasure (Fin r → ℝ), HasLimitingDistribution F μ

/-- explicit scalar form of `B2ApproxR` -/
def A_b2R_iff : Prop := ∀ F : ℝ → ℝ, B2ApproxR F ↔
  ∀ ε > 0, ∃ (n : ℕ) (ω a b : Fin n → ℝ) (Y₀ : ℝ), ∀ Y ≥ Y₀,
    (1 / Y) * ∫ y in (0:ℝ)..Y,
      (F y - ∑ k, (a k * Real.cos (ω k * y) + b k * Real.sin (ω k * y))) ^ 2 ≤ ε

/-- components B²-approximable ⇒ vector B²-approximable -/
def A_b2_components : Prop :=
  ∀ (r : ℕ) (F : ℝ → (Fin r → ℝ)), (∀ i, Measurable fun y => F y i) →
    (∀ i (Y : ℝ), ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, |F y i| ≤ C) →
    (∀ i, B2ApproxR (fun y => F y i)) → B2Approx F

def A_b2R_sub : Prop :=
  ∀ F G : ℝ → ℝ, Measurable F → Measurable G →
    (∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, |F y| ≤ C) →
    (∀ Y : ℝ, ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) Y, |G y| ≤ C) →
    B2ApproxR F → B2ApproxR G → B2ApproxR (fun y => F y - G y)

def A_b2R_add_const : Prop :=
  ∀ (F : ℝ → ℝ) (c : ℝ), B2ApproxR F → B2ApproxR (fun y => F y + c)

/-- unit-block bound ⇒ Cesàro bound -/
def A_block_cesaro : Prop :=
  ∀ (u : ℝ → ℝ) (ε : ℝ) (n₀ : ℕ), 0 < ε → (∀ y, 0 ≤ u y) →
    (∀ A B : ℝ, IntervalIntegrable u volume A B) →
    (∀ n : ℕ, n₀ ≤ n → ∫ y in (n:ℝ)..(n + 1), u y ≤ ε) →
    ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, (1 / Y) * ∫ y in (0:ℝ)..Y, u y ≤ 2 * ε

/-- perturbation: `G − F → 0` keeps the limiting distribution -/
def A_perturb : Prop :=
  ∀ (r : ℕ) (F G : ℝ → (Fin r → ℝ)) (μ : ProbabilityMeasure (Fin r → ℝ)),
    Measurable F → Measurable G → HasLimitingDistribution F μ →
    Tendsto (fun y => G y - F y) atTop (𝓝 0) → HasLimitingDistribution G μ

/-- change of variables `x = e^y` -/
def A_log_iff : Prop :=
  ∀ (r : ℕ) (F : ℝ → (Fin r → ℝ)) (μ : ProbabilityMeasure (Fin r → ℝ)), Measurable F →
    (HasLimitingLogDistribution F μ ↔ HasLimitingDistribution (fun y => F (Real.exp y)) μ)

/-! ## B. Analytic input -/

def B_testK_smooth : Prop := ∀ y δ : ℝ, 0 < δ →
  ContDiff ℝ 2 (testK y δ) ∧ HasCompactSupport (testK y δ)

def B_paperFT_testK : Prop := ∀ y δ : ℝ, 1 ≤ y → 0 < δ → ∀ s : ℂ, s ≠ 0 →
  Zeta23.paperFT (testK y δ) (Zeta23.gammaOf s) = (Complex.exp (s * y) * omega δ s - kappa0 s) / s

def B_omega_bounds : Prop := ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 →
  ‖omega δ s‖ ≤ C ∧ ‖omega δ s - 1‖ ≤ C * δ * ‖s‖ ∧ ‖omega δ s‖ * (δ * ‖s‖) ≤ C ∧
  ‖Complex.exp (-(s * δ)) * omega δ s - 1‖ ≤ C * δ * ‖s‖ ∧ ‖kappa0 s‖ * (1 + ‖s‖) ≤ C

/-- sandwich of the sharp sum by the smoothed one, for non-negative coefficients -/
def B_smoothPsi_sandwich : Prop := ∀ (c : ℕ → ℝ), (∀ n, 0 ≤ c n) → ∀ y δ : ℝ, 0 < δ →
  ∑ n ∈ Finset.Ioc 0 ⌊Real.exp y⌋₊, ArithmeticFunction.vonMangoldt n * c n
      ≤ (smoothPsi (fun n => (c n : ℂ)) δ y).re ∧
  (smoothPsi (fun n => (c n : ℂ)) δ y).re
      ≤ ∑ n ∈ Finset.Ioc 0 ⌊Real.exp (y + δ)⌋₊, ArithmeticFunction.vonMangoldt n * c n

/-- HARD 3: uniform bound for the Gamma term -/
def B_gammaTerm_bound : Prop := ∀ κ q : ℕ, κ ≤ 1 → 1 ≤ q →
  ∃ C : ℝ, ∀ y δ : ℝ, 1 ≤ y → 0 < δ → δ ≤ 1 →
    ‖gammaTerm κ q (testK y δ)‖ ≤ C * (Real.exp (y / 2) / y + 1)

def B_smoothEF_zeta : Prop := SmoothEF (fun _ => 1) Zeta23.zetaZeroConfig 1

def B_smoothEF_chi : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive),
    SmoothEF (fun n => χ (n : ZMod q)) (Zeta23.ThmE.LZeros (Zeta23.ThmE.LSeam_of hq hprim)) 0

def B_onLine_zeta : Prop := RiemannHypothesis → OnLine Zeta23.zetaZeroConfig
def B_onLine_chi : Prop := PrimitiveDirichletLZerosOnLine →
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive),
    OnLine (Zeta23.ThmE.LZeros (Zeta23.ThmE.LSeam_of hq hprim))
def B_rh_of_grh : Prop := PrimitiveDirichletLZerosOnLine → RiemannHypothesis
def B_localCount_zeta : Prop := LogLocalCount Zeta23.zetaZeroConfig
def B_localCount_chi : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive),
    LogLocalCount (Zeta23.ThmE.LZeros (Zeta23.ThmE.LSeam_of hq hprim))

/-- HARD 1: block mean-square bound for zero sums (Gallagher-type, triangle kernel + Schur). -/
def B_block_L2 : Prop := ∀ Z : Zeta23.ZeroConfig, LogLocalCount Z →
  ∃ C : ℝ, ∀ a : Z.carrier → ℂ, Summable (fun ρ => ‖a ρ‖) →
    Summable (fun ρ : Z.carrier => ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3)) → ∀ n : ℝ,
      ∫ y in n..(n + 1), ‖∑' ρ : Z.carrier, a ρ * Complex.exp (Complex.I * ((ρ : ℂ).im : ℂ) * y)‖ ^ 2
        ≤ C * ∑' ρ : Z.carrier, ‖a ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 3)

def B_zero_sums : Prop := ∀ Z : Zeta23.ZeroConfig, LogLocalCount Z →
  Summable (fun ρ : Z.carrier =>
    (Z.mult ρ : ℝ) ^ 2 * Real.log (|(ρ : ℂ).im| + 3) / (1 + (ρ : ℂ).im ^ 2))

/-- HARD 2: the sandwich core. Pure analysis: monotone Φ, smoothed Φs with a smoothed explicit
formula over finitely many on-line zero configurations gives B²-a.p., block bound, pointwise bound. -/
def B_sandwich : Prop :=
  ∀ (ι : Type) [Fintype ι] (Z : ι → Zeta23.ZeroConfig) (b : ι → ℂ),
    (∀ j, OnLine (Z j)) → (∀ j, LogLocalCount (Z j)) →
    ∀ (Φ : ℝ → ℝ) (Φs : ℝ → ℝ → ℝ), Monotone Φ →
    (∀ y δ : ℝ, 2 ≤ y → 0 < δ → δ ≤ 1 → Φs δ (y - δ) ≤ Φ y ∧ Φ y ≤ Φs δ y) →
    (∃ C : ℝ, ∀ y δ : ℝ, 1 ≤ y → 0 < δ → δ ≤ 1 →
      (∀ j, Summable (fun ρ : (Z j).carrier =>
        ((Z j).mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ)))) ∧
      |Φs δ y - (Real.exp y * (omega δ 1).re - (∑ j, b j * ∑' ρ : (Z j).carrier,
          ((Z j).mult ρ : ℂ) * (Complex.exp ((ρ : ℂ) * y) * omega δ ρ / (ρ : ℂ))).re)|
        ≤ C * (Real.exp (y / 2) / y + y)) →
    B2ApproxR (fun y => Real.exp (-y / 2) * (Φ y - Real.exp y)) ∧
    (∃ B : ℝ, ∀ n : ℝ, 0 ≤ n →
      ∫ y in n..(n + 1), (Real.exp (-y / 2) * (Φ y - Real.exp y)) ^ 2 ≤ B) ∧
    (∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → |Φ y - Real.exp y| ≤ C * Real.exp (3 * y / 4))

/-- output of part B for zeta (enough for Wintner) -/
def B_out_zeta : Prop := RiemannHypothesis →
  B2ApproxR wintnerFun ∧ (∃ B : ℝ, ∀ n : ℝ, 0 ≤ n → ∫ y in n..(n + 1), (wintnerFun y) ^ 2 ≤ B) ∧
  (∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * x ^ ((3:ℝ) / 4))

/-- output of part B for a reduced class mod q -/
def B_out_mod : Prop := PrimitiveDirichletLZerosOnLine →
  ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
    B2ApproxR (psiModE q a) ∧
    (∃ B : ℝ, ∀ n : ℝ, 0 ≤ n → ∫ y in n..(n + 1), (psiModE q a y) ^ 2 ≤ B) ∧
    (∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |(q.totient : ℝ) * psiMod q a x - x| ≤ C * x ^ ((3:ℝ) / 4))

/-! ## C. From ψ to π -/

def C_orthogonality : Prop := ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ δ y : ℝ,
  ((q.totient : ℝ) : ℂ) * smoothPsi (fun n => if (n : ZMod q) = a then 1 else 0) δ y
    = ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * smoothPsi (fun n => χ (n : ZMod q)) δ y

def C_imprimitive : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ y : ℝ),
  0 < δ → δ ≤ 1 → 1 ≤ y →
  ‖smoothPsi (fun n => χ (n : ZMod q)) δ y
      - smoothPsi (fun n => χ.primitiveCharacter (n : ZMod χ.conductor)) δ y‖ ≤ q * (y + 1)

def C_theta_psi : Prop := ∀ (q : ℕ) [NeZero q] (a : ZMod q),
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |psiMod q a x - thetaMod q a x - ∑ b : ZMod q with b ^ 2 = a, thetaMod q b (Real.sqrt x)|
      ≤ C * x ^ ((1:ℝ) / 3) * Real.log x

def C_abel : Prop := ∀ (q : ℕ) [NeZero q] (a : ZMod q) (x : ℝ), 2 ≤ x →
  (primeCountingMod x q a : ℝ)
    = thetaMod q a x / Real.log x + ∫ t in (2:ℝ)..x, thetaMod q a t / (t * Real.log t ^ 2)

/-- pointwise reduction: race coordinate at `x = e^y` = ψ-differences − (sqrtCount − 1) + o(1) -/
def C_reduction : Prop := PrimitiveDirichletLZerosOnLine →
  ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
    Tendsto (fun y : ℝ =>
      Real.log (Real.exp y) / Real.sqrt (Real.exp y) *
          ((q.totient : ℝ) * (primeCountingMod (Real.exp y) q a : ℝ)
            - (Nat.primeCounting ⌊Real.exp y⌋₊ : ℝ))
        - (psiModE q a y - wintnerFun y - ((sqrtCount q a : ℝ) - 1))) atTop (𝓝 0)

/-! ## Headline statements, conditional form -/

def Wintner_of_RH : Prop :=
  RiemannHypothesis → ∃ μ : ProbabilityMeasure ℝ, HasLimitingDistribution wintnerFun μ

def RS_of_GRH : Prop := PrimitiveDirichletLZerosOnLine →
  ∀ (q : ℕ) [NeZero q] (r : ℕ) (a : Fin r → ZMod q), (∀ i, IsUnit (a i)) →
    ∃ μ : ProbabilityMeasure (Fin r → ℝ), HasLimitingLogDistribution (raceVector q a) μ

end ChebyshevBias.Iface
