import FiveAxioms.A8.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T0.EFrames
import FiveAxioms.FC.T0.E_D
import FiveAxioms.FC.T0.Frames
import FiveAxioms.FC.T0.NX_D
import FiveAxioms.FC.T0.RFrames
import FiveAxioms.FC.T0.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W0
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T0.E_120
open FiveAxioms.FC.Tab FiveAxioms.FC.T0

theorem ok480 : chkEAtoms 128 38 153 114 80 65 62 110 70 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3840).take 8) ((EP.drop 3840).take 8) = true := by
  decide +kernel
theorem ok481 : chkEAtoms 128 38 153 114 80 65 62 110 70 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3848).take 8) ((EP.drop 3848).take 8) = true := by
  decide +kernel
theorem ok482 : chkEAtoms 128 38 153 114 80 65 62 110 70 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3856).take 8) ((EP.drop 3856).take 8) = true := by
  decide +kernel
theorem ok483 : chkEAtoms 128 38 153 114 80 65 62 110 70 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3864).take 8) ((EP.drop 3864).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T0.E_120
