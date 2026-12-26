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

namespace FiveAxioms.FC.T4.E_35
open FiveAxioms.FC.Tab FiveAxioms.FC.T4

theorem ok140 : chkEAtoms 128 36 151 111 80 65 62 110 69 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 1120).take 8) ((EP.drop 1120).take 8) = true := by
  decide +kernel
theorem ok141 : chkEAtoms 128 36 151 111 80 65 62 110 69 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 1128).take 8) ((EP.drop 1128).take 8) = true := by
  decide +kernel
theorem ok142 : chkEAtoms 128 36 151 111 80 65 62 110 69 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 1136).take 8) ((EP.drop 1136).take 8) = true := by
  decide +kernel
theorem ok143 : chkEAtoms 128 36 151 111 80 65 62 110 69 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 1144).take 8) ((EP.drop 1144).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T4.E_35
