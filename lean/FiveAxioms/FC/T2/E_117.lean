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

namespace FiveAxioms.FC.T2.E_117
open FiveAxioms.FC.Tab FiveAxioms.FC.T2

theorem ok468 : chkEAtoms 128 35 150 114 80 65 62 110 73 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3744).take 8) ((EP.drop 3744).take 8) = true := by
  decide +kernel
theorem ok469 : chkEAtoms 128 35 150 114 80 65 62 110 73 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3752).take 8) ((EP.drop 3752).take 8) = true := by
  decide +kernel
theorem ok470 : chkEAtoms 128 35 150 114 80 65 62 110 73 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3760).take 8) ((EP.drop 3760).take 8) = true := by
  decide +kernel
theorem ok471 : chkEAtoms 128 35 150 114 80 65 62 110 73 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3768).take 8) ((EP.drop 3768).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T2.E_117
