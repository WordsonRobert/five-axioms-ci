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

namespace FiveAxioms.FC.T2.R_18
open FiveAxioms.FC.Tab FiveAxioms.FC.T2

theorem ok72 : chkRAtoms 128 35 150 114 64 65 62 72 73 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1152).take 16) ((RP.drop 1152).take 16) = true := by
  decide +kernel
theorem ok73 : chkRAtoms 128 35 150 114 64 65 62 72 73 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1168).take 16) ((RP.drop 1168).take 16) = true := by
  decide +kernel
theorem ok74 : chkRAtoms 128 35 150 114 64 65 62 72 73 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1184).take 16) ((RP.drop 1184).take 16) = true := by
  decide +kernel
theorem ok75 : chkRAtoms 128 35 150 114 64 65 62 72 73 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1200).take 16) ((RP.drop 1200).take 16) = true := by
  decide +kernel
end FiveAxioms.FC.T2.R_18
