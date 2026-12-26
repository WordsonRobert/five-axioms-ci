import FiveAxioms.A8.S4.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T4.Frames
import FiveAxioms.FC.T4.NX_D
import FiveAxioms.FC.T4.RFrames
import FiveAxioms.FC.T4.R_D
import FiveAxioms.FC.T4.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W4
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T4.R_21
open FiveAxioms.FC.Tab FiveAxioms.FC.T4

theorem ok84 : chkRAtoms 128 36 151 111 65 65 62 73 69 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1344).take 16) ((RP.drop 1344).take 16) = true := by
  decide +kernel
theorem ok85 : chkRAtoms 128 36 151 111 65 65 62 73 69 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1360).take 16) ((RP.drop 1360).take 16) = true := by
  decide +kernel
theorem ok86 : chkRAtoms 128 36 151 111 65 65 62 73 69 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1376).take 16) ((RP.drop 1376).take 16) = true := by
  decide +kernel
theorem ok87 : chkRAtoms 128 36 151 111 65 65 62 73 69 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1392).take 16) ((RP.drop 1392).take 16) = true := by
  decide +kernel
end FiveAxioms.FC.T4.R_21
