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

namespace FiveAxioms.FC.T2.R_23
open FiveAxioms.FC.Tab FiveAxioms.FC.T2

theorem ok92 : chkRAtoms 128 35 150 114 64 65 62 72 73 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1472).take 16) ((RP.drop 1472).take 16) = true := by
  decide +kernel
theorem ok93 : chkRAtoms 128 35 150 114 64 65 62 72 73 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1488).take 16) ((RP.drop 1488).take 16) = true := by
  decide +kernel
theorem ok94 : chkRAtoms 128 35 150 114 64 65 62 72 73 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1504).take 16) ((RP.drop 1504).take 16) = true := by
  decide +kernel
theorem ok95 : chkRAtoms 128 35 150 114 64 65 62 72 73 0 R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF ((AR.drop 1520).take 16) ((RP.drop 1520).take 16) = true := by
  decide +kernel
end FiveAxioms.FC.T2.R_23
