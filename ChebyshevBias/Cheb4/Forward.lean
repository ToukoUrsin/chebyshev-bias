/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Cheb4/Forward.lean — assembly of the forward direction GRH(χ₄) ⇒ Chebyshev's assertion
(this project's own proof) and of the equivalence. Nothing here uses an upstream axiom.
-/
import ChebyshevBias.Cheb4.Converse
import ChebyshevBias.Cheb4.EFDecay
import ChebyshevBias.Cheb4.GammaGen
import ChebyshevBias.Cheb4.PsiExp
import ChebyshevBias.Cheb4.Squares
import ChebyshevBias.Cheb4.Kernel
import ChebyshevBias.Cheb4.Lorentz
import ChebyshevBias.Cheb4.LorentzSum

set_option linter.all false

namespace ChebyshevBias.Cheb4.Assembly
open ChebyshevBias.Cheb4 ChebyshevBias.Race4

theorem efDecay : StmtEFDecay chi4_isPrimitive := stmtEFDecay chi4_isPrimitive
theorem lorentzSum : StmtLorentzSum chi4_isPrimitive :=
  stmtLorentzSum chi4_isPrimitive efDecay stmtGammaGen stmtLorFT contDiff_lorK lorK_decay
/-- under GRH(χ₄): Σ_ρ m_ρ |Γ(ρ)| ≤ θ·√π/2 with θ < 1 (no zero computations). -/
theorem gammaZeroBound : StmtGammaZeroBound chi4_isPrimitive :=
  stmtGammaZeroBound chi4_isPrimitive lorentzSum stmtGammaNorm stmtMajorant
theorem psiExp : StmtPsiExp chi4_isPrimitive := stmtPsiExp chi4_isPrimitive efDecay stmtGammaGen
theorem chebT : StmtChebT chi4_isPrimitive :=
  stmtChebT chi4_isPrimitive psiExp stmtSquaresLog stmtHigherLog
theorem forward : StmtForward := forward_of_parts chi4_isPrimitive gammaZeroBound chebT stmtKernel
theorem iff : StmtIff := iff_of_parts converse forward
theorem uncond : StmtUncond := uncond_of_forward forward chi4_isPrimitive

end ChebyshevBias.Cheb4.Assembly

#print axioms ChebyshevBias.Cheb4.Assembly.forward
#print axioms ChebyshevBias.Cheb4.Assembly.iff
