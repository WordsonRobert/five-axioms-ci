import FiveAxioms.A8.S4.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T4.EFrames
import FiveAxioms.FC.T4.E_D
import FiveAxioms.FC.T4.Frames
import FiveAxioms.FC.T4.NX_D
import FiveAxioms.FC.T4.RFrames
import FiveAxioms.FC.T4.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W4
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T4.E_117
open FiveAxioms.FC.Tab FiveAxioms.FC.T4

theorem ok468 : chkEAtoms 128 36 151 111 80 65 62 110 69 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3744).take 8) ((EP.drop 3744).take 8) = true := by
  decide +kernel
theorem ok469 : chkEAtoms 128 36 151 111 80 65 62 110 69 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3752).take 8) ((EP.drop 3752).take 8) = true := by
  decide +kernel
theorem ok470 : chkEAtoms 128 36 151 111 80 65 62 110 69 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3760).take 8) ((EP.drop 3760).take 8) = true := by
  decide +kernel
theorem ok471 : chkEAtoms 128 36 151 111 80 65 62 110 69 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3768).take 8) ((EP.drop 3768).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T4.E_117
