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

namespace FiveAxioms.FC.T1.E_95
open FiveAxioms.FC.Tab FiveAxioms.FC.T1

theorem ok380 : chkEAtoms 128 36 152 114 80 65 62 110 72 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3040).take 8) ((EP.drop 3040).take 8) = true := by
  decide +kernel
theorem ok381 : chkEAtoms 128 36 152 114 80 65 62 110 72 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3048).take 8) ((EP.drop 3048).take 8) = true := by
  decide +kernel
theorem ok382 : chkEAtoms 128 36 152 114 80 65 62 110 72 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3056).take 8) ((EP.drop 3056).take 8) = true := by
  decide +kernel
theorem ok383 : chkEAtoms 128 36 152 114 80 65 62 110 72 0 R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF E_WB E_OFF ((AR.drop 3064).take 8) ((EP.drop 3064).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T1.E_95
