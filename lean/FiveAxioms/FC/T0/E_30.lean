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

namespace FiveAxioms.FC.T0.E_30
open FiveAxioms.FC.Tab FiveAxioms.FC.T0

theorem ok120 : chkEAtoms 128 38 153 114 80 65 62 110 70 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 960).take 8) ((EP.drop 960).take 8) = true := by
  decide +kernel
theorem ok121 : chkEAtoms 128 38 153 114 80 65 62 110 70 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 968).take 8) ((EP.drop 968).take 8) = true := by
  decide +kernel
theorem ok122 : chkEAtoms 128 38 153 114 80 65 62 110 70 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 976).take 8) ((EP.drop 976).take 8) = true := by
  decide +kernel
theorem ok123 : chkEAtoms 128 38 153 114 80 65 62 110 70 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 984).take 8) ((EP.drop 984).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T0.E_30
