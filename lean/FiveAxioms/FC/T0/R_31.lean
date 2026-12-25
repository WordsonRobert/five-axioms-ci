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

namespace FiveAxioms.FC.T0.R_31
open FiveAxioms.FC.Tab FiveAxioms.FC.T0

theorem ok124 : chkRAtoms 128 38 153 114 64 65 62 73 70 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1984).take 16) ((RP.drop 1984).take 16) = true := by
  decide +kernel
theorem ok125 : chkRAtoms 128 38 153 114 64 65 62 73 70 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 2000).take 16) ((RP.drop 2000).take 16) = true := by
  decide +kernel
theorem ok126 : chkRAtoms 128 38 153 114 64 65 62 73 70 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 2016).take 16) ((RP.drop 2016).take 16) = true := by
  decide +kernel
theorem ok127 : chkRAtoms 128 38 153 114 64 65 62 73 70 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 2032).take 16) ((RP.drop 2032).take 16) = true := by
  decide +kernel
end FiveAxioms.FC.T0.R_31
