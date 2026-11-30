/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Race4/Assembly.lean — plugs the Race4 files together.
Every `Stmt…` proved here has the form `GRHchi4 → …`: GRH for L(s,χ₄) is an explicit hypothesis.
-/
import ChebyshevBias.Race4.Chi4
import ChebyshevBias.Race4.EFChi4
import ChebyshevBias.EF.GammaTermB
import ChebyshevBias.Race4.Mertens2
import ChebyshevBias.Race4.PrimePowers
import ChebyshevBias.Race4.Density
import ChebyshevBias.Race4.Bias4
import ChebyshevBias.Race4.TestFourierA
import ChebyshevBias.Race4.ZeroSums
import ChebyshevBias.Race4.L2Window
import ChebyshevBias.Race4.Gallagher

set_option linter.all false

open MeasureTheory Filter Topology

namespace ChebyshevBias.Race4.Assembly

open ChebyshevBias ChebyshevBias.Race4

theorem E2 : StmtE2 chi4_isPrimitive :=
  e2 chi4_isPrimitive parity_chi4 stmtFourierA stmtCoefA stmtGamma (stmtLocal chi4_isPrimitive) stmtHalf

theorem G2 : StmtG2 := g2 mertens_second

theorem F1 : StmtF1 chi4_isPrimitive :=
  stmtF1 chi4_isPrimitive stmtCoefA (stmtLocal chi4_isPrimitive) B3 B4 stmtL2

theorem F2 : StmtF2 chi4_isPrimitive :=
  stmtF2 chi4_isPrimitive stmtCoefA (stmtLocal chi4_isPrimitive) B3 B4 stmtL2

theorem F3 : StmtF3 chi4_isPrimitive :=
  stmtF3 chi4_isPrimitive stmtCoefA (stmtLocal chi4_isPrimitive) B3

/-! ### the statements of Race4/Defs.lean, hypothesis-free (they contain `GRHchi4 →`) -/

theorem pi : StmtPi := stmtPi chi4_isPrimitive E2 e3 F1
theorem piPointwise : StmtPiPointwise := stmtPiPointwise chi4_isPrimitive E2 e3 F3
theorem A : StmtA := stmtA pi G2 stmtH1
theorem sheth : ShethCorollary := sheth_corollary A
theorem B : StmtB := stmtB A stmtH2 stmtH3
theorem C : StmtC := stmtC A stmtH2 stmtH3
theorem CNat : StmtCNat := stmtCNat C stmtH4

end ChebyshevBias.Race4.Assembly
