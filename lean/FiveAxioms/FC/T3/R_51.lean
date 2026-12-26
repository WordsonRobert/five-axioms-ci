import FiveAxioms.A8.S3.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T3.Frames
import FiveAxioms.FC.T3.NX_D
import FiveAxioms.FC.T3.RFrames
import FiveAxioms.FC.T3.R_D
import FiveAxioms.FC.T3.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W3
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T3.R_51
open FiveAxioms.FC.Tab FiveAxioms.FC.T3

theorem ok204 : chkRAtoms 128 35 148 113 64 65 62 74 72 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3264).take 16) ((RP.drop 3264).take 16) = true := by
  decide +kernel
theorem ok205 : chkRAtoms 128 35 148 113 64 65 62 74 72 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3280).take 16) ((RP.drop 3280).take 16) = true := by
  decide +kernel
theorem ok206 : chkRAtoms 128 35 148 113 64 65 62 74 72 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3296).take 16) ((RP.drop 3296).take 16) = true := by
  decide +kernel
theorem ok207 : chkRAtoms 128 35 148 113 64 65 62 74 72 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3312).take 16) ((RP.drop 3312).take 16) = true := by
  decide +kernel
end FiveAxioms.FC.T3.R_51
