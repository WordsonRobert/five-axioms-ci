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

namespace FiveAxioms.FC.T4.R_50
open FiveAxioms.FC.Tab FiveAxioms.FC.T4

theorem ok200 : chkRAtoms 128 36 151 111 65 65 62 73 69 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3200).take 16) ((RP.drop 3200).take 16) = true := by
  decide +kernel
theorem ok201 : chkRAtoms 128 36 151 111 65 65 62 73 69 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3216).take 16) ((RP.drop 3216).take 16) = true := by
  decide +kernel
theorem ok202 : chkRAtoms 128 36 151 111 65 65 62 73 69 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3232).take 16) ((RP.drop 3232).take 16) = true := by
  decide +kernel
theorem ok203 : chkRAtoms 128 36 151 111 65 65 62 73 69 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3248).take 16) ((RP.drop 3248).take 16) = true := by
  decide +kernel
end FiveAxioms.FC.T4.R_50
