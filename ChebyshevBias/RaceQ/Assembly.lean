/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
RaceQ/Assembly.lean — plugs the files of the RaceQ part together.
Every interface statement of RaceQ/Defs.lean is closed here: no hypotheses remain.
-/
import ChebyshevBias.Race4.Assembly
import ChebyshevBias.RaceQ.CharFacts
import ChebyshevBias.RaceQ.Ortho
import ChebyshevBias.RaceQ.GallagherG
import ChebyshevBias.RaceQ.Sanity4
import ChebyshevBias.RaceQ.TestZero
import ChebyshevBias.RaceQ.PrimePowersG
import ChebyshevBias.RaceQ.EFChiG
import ChebyshevBias.RaceQ.PerChar
import ChebyshevBias.RaceQ.MertensChiA
import ChebyshevBias.RaceQ.MainQ

set_option linter.all false

namespace ChebyshevBias.RaceQ.Assembly
open ChebyshevBias.Race4 ChebyshevBias.RaceQ

theorem E2G : StmtE2G := stmtE2G stmtFourierA stmtCoefA stmtGamma stmtKhat0 stmtZLcentral stmtZLlocal
theorem E3G : StmtE3G := stmtE3G
theorem F1G : StmtF1G := stmtF1G stmtCoefA B3 B4 stmtL2
theorem F3G : StmtF3G := stmtF3G stmtCoefA B3
theorem F2Gc : StmtF2Gc := stmtF2Gc' stmtCoefA B3 B4 stmtL2
theorem PiG : StmtPiG := stmtPiG E2G E3G F1G F2Gc F3G stmtZLlocal
theorem MertensChi : StmtMertensChi := stmtMertensChiA
theorem MertensSq : StmtMertensSq := stmtMertensSqA
theorem G2G : StmtG2G := stmtG2G MertensSq
theorem PChi : StmtPChi :=
  stmtPChi PiG G2G stmtGRHprim stmtOrdPrim stmtSqPrim stmtPChiPrim

theorem AQ : StmtAQ := stmtAQ PChi stmtOrthoPi stmtMcoef
theorem AQ' : StmtAQ' := stmtAQ' PChi stmtOrthoPi stmtMcoef
theorem hayaniPair : StmtHayaniPair := stmtHayaniPair PChi stmtOrthoPi stmtMcoef
theorem hayaniUnique : StmtHayaniUnique := stmtHayaniUnique
theorem hayaniNat : StmtHayaniNat := stmtHayaniNat PChi stmtOrthoPi stmtMcoef
theorem hayaniFull : StmtHayaniFull := stmtHayaniFull PChi stmtOrthoPi stmtMcoef
theorem biasQ : StmtBiasQ := stmtBiasQ PChi stmtOrthoPi stmtMcoef
theorem biasQNat : StmtBiasQNat := stmtBiasQNat PChi stmtOrthoPi stmtMcoef
theorem remark : StmtRemark := stmtRemark PChi stmtOrthoPi stmtMcoef stmtMzero
theorem remarkL : StmtRemarkL := stmtRemarkL PChi stmtOrthoPi stmtMcoef stmtMzero stmtOrdZero
theorem grhModUp : StmtGRHmodUp := stmtGRHmodUp
theorem mReal : StmtMreal := stmtMreal
theorem mSymm : StmtMsymm := stmtMsymm
theorem qge3 : StmtQge3 := stmtQge3

end ChebyshevBias.RaceQ.Assembly

#print axioms ChebyshevBias.RaceQ.Assembly.hayaniFull
#print axioms ChebyshevBias.RaceQ.Assembly.remarkL
#print axioms ChebyshevBias.RaceQ.Assembly.grhModUp
