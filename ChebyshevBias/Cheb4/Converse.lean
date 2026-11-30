/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Cheb4/Converse.lean — assembly of the converse of Chebyshev's assertion.
Unconditional: nothing here uses an upstream axiom.
-/
import ChebyshevBias.Cheb4.Basic
import ChebyshevBias.Cheb4.Landau
import ChebyshevBias.Cheb4.Mellin
import ChebyshevBias.Cheb4.LogL
import ChebyshevBias.Cheb4.NoZeroA

set_option linter.all false

namespace ChebyshevBias.Cheb4.Assembly
open ChebyshevBias.Cheb4

theorem noZero : StmtNoZero :=
  stmtNoZero stmtLandau stmtMGF stmtMellin stmtLowEntire stmtLogL measurable_chebSum
theorem oscillation : StmtOscillation := oscillation_of_noZero noZero
theorem signConverse : StmtSignConverse := signConverse_of_oscillation sanity_GRH oscillation
theorem converse : StmtConverse := converse_of_signConverse signConverse

end ChebyshevBias.Cheb4.Assembly

#print axioms ChebyshevBias.Cheb4.Assembly.noZero
#print axioms ChebyshevBias.Cheb4.Assembly.converse
