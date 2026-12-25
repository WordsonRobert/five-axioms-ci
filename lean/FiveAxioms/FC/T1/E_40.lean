import FiveAxioms.A8.S1.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T1.EFrames
import FiveAxioms.FC.T1.E_D
import FiveAxioms.FC.T1.Frames
import FiveAxioms.FC.T1.NX_D
import FiveAxioms.FC.T1.RFrames
import FiveAxioms.FC.T1.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W1
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T1.E_40
open FiveAxioms.FC.Tab FiveAxioms.FC.T1

theorem ok160 : chkEAtoms 128 36 152 114 80 65 62 110 72 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 1280).take 8) ((EP.drop 1280).take 8) = true := by
  decide +kernel
theorem ok161 : chkEAtoms 128 36 152 114 80 65 62 110 72 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 1288).take 8) ((EP.drop 1288).take 8) = true := by
  decide +kernel
theorem ok162 : chkEAtoms 128 36 152 114 80 65 62 110 72 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 1296).take 8) ((EP.drop 1296).take 8) = true := by
  decide +kernel
theorem ok163 : chkEAtoms 128 36 152 114 80 65 62 110 72 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 1304).take 8) ((EP.drop 1304).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T1.E_40
