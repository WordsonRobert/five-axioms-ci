import FiveAxioms.A8.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T0.Frames
import FiveAxioms.FC.T0.NX_D
import FiveAxioms.FC.T0.RFrames
import FiveAxioms.FC.T0.R_D
import FiveAxioms.FC.T0.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W0
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T0.R_51
open FiveAxioms.FC.Tab FiveAxioms.FC.T0

theorem ok204 : chkRAtoms 128 38 153 114 64 65 62 73 70 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3264).take 16) ((RP.drop 3264).take 16) = true := by
  decide +kernel
theorem ok205 : chkRAtoms 128 38 153 114 64 65 62 73 70 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3280).take 16) ((RP.drop 3280).take 16) = true := by
  decide +kernel
theorem ok206 : chkRAtoms 128 38 153 114 64 65 62 73 70 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3296).take 16) ((RP.drop 3296).take 16) = true := by
  decide +kernel
theorem ok207 : chkRAtoms 128 38 153 114 64 65 62 73 70 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3312).take 16) ((RP.drop 3312).take 16) = true := by
  decide +kernel
end FiveAxioms.FC.T0.R_51
