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

namespace FiveAxioms.FC.T3.R_30
open FiveAxioms.FC.Tab FiveAxioms.FC.T3

theorem ok120 : chkRAtoms 128 35 148 113 64 65 62 74 72 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1920).take 16) ((RP.drop 1920).take 16) = true := by
  decide +kernel
theorem ok121 : chkRAtoms 128 35 148 113 64 65 62 74 72 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1936).take 16) ((RP.drop 1936).take 16) = true := by
  decide +kernel
theorem ok122 : chkRAtoms 128 35 148 113 64 65 62 74 72 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1952).take 16) ((RP.drop 1952).take 16) = true := by
  decide +kernel
theorem ok123 : chkRAtoms 128 35 148 113 64 65 62 74 72 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1968).take 16) ((RP.drop 1968).take 16) = true := by
  decide +kernel
end FiveAxioms.FC.T3.R_30
