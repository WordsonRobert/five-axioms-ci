import FiveAxioms.A8.S1.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T1.Frames
import FiveAxioms.FC.T1.NX_D
import FiveAxioms.FC.T1.RFrames
import FiveAxioms.FC.T1.R_D
import FiveAxioms.FC.T1.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W1
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T1.R_26
open FiveAxioms.FC.Tab FiveAxioms.FC.T1

theorem ok104 : chkRAtoms 128 36 152 114 65 65 62 74 72 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1664).take 16) ((RP.drop 1664).take 16) = true := by
  decide +kernel
theorem ok105 : chkRAtoms 128 36 152 114 65 65 62 74 72 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1680).take 16) ((RP.drop 1680).take 16) = true := by
  decide +kernel
theorem ok106 : chkRAtoms 128 36 152 114 65 65 62 74 72 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1696).take 16) ((RP.drop 1696).take 16) = true := by
  decide +kernel
theorem ok107 : chkRAtoms 128 36 152 114 65 65 62 74 72 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1712).take 16) ((RP.drop 1712).take 16) = true := by
  decide +kernel
end FiveAxioms.FC.T1.R_26
