import FiveAxioms.A8.S2.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T2.Frames
import FiveAxioms.FC.T2.NX_D
import FiveAxioms.FC.T2.RFrames
import FiveAxioms.FC.T2.R_D
import FiveAxioms.FC.T2.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W2
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T2.R_57
open FiveAxioms.FC.Tab FiveAxioms.FC.T2

theorem ok228 : chkRAtoms 128 35 150 114 64 65 62 72 73 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3648).take 16) ((RP.drop 3648).take 16) = true := by
  decide +kernel
theorem ok229 : chkRAtoms 128 35 150 114 64 65 62 72 73 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3664).take 16) ((RP.drop 3664).take 16) = true := by
  decide +kernel
theorem ok230 : chkRAtoms 128 35 150 114 64 65 62 72 73 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3680).take 16) ((RP.drop 3680).take 16) = true := by
  decide +kernel
theorem ok231 : chkRAtoms 128 35 150 114 64 65 62 72 73 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 3696).take 16) ((RP.drop 3696).take 16) = true := by
  decide +kernel
end FiveAxioms.FC.T2.R_57
