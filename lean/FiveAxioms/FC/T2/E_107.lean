import FiveAxioms.A8.S2.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T2.EFrames
import FiveAxioms.FC.T2.E_D
import FiveAxioms.FC.T2.Frames
import FiveAxioms.FC.T2.NX_D
import FiveAxioms.FC.T2.RFrames
import FiveAxioms.FC.T2.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W2
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T2.E_107
open FiveAxioms.FC.Tab FiveAxioms.FC.T2

theorem ok428 : chkEAtoms 128 35 150 114 80 65 62 110 73 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3424).take 8) ((EP.drop 3424).take 8) = true := by
  decide +kernel
theorem ok429 : chkEAtoms 128 35 150 114 80 65 62 110 73 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3432).take 8) ((EP.drop 3432).take 8) = true := by
  decide +kernel
theorem ok430 : chkEAtoms 128 35 150 114 80 65 62 110 73 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3440).take 8) ((EP.drop 3440).take 8) = true := by
  decide +kernel
theorem ok431 : chkEAtoms 128 35 150 114 80 65 62 110 73 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3448).take 8) ((EP.drop 3448).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T2.E_107
