import FiveAxioms.A8.S3.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T3.EFrames
import FiveAxioms.FC.T3.E_D
import FiveAxioms.FC.T3.Frames
import FiveAxioms.FC.T3.NX_D
import FiveAxioms.FC.T3.RFrames
import FiveAxioms.FC.T3.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W3
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T3.E_116
open FiveAxioms.FC.Tab FiveAxioms.FC.T3

theorem ok464 : chkEAtoms 128 35 148 113 80 65 62 110 72 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3712).take 8) ((EP.drop 3712).take 8) = true := by
  decide +kernel
theorem ok465 : chkEAtoms 128 35 148 113 80 65 62 110 72 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3720).take 8) ((EP.drop 3720).take 8) = true := by
  decide +kernel
theorem ok466 : chkEAtoms 128 35 148 113 80 65 62 110 72 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3728).take 8) ((EP.drop 3728).take 8) = true := by
  decide +kernel
theorem ok467 : chkEAtoms 128 35 148 113 80 65 62 110 72 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3736).take 8) ((EP.drop 3736).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T3.E_116
