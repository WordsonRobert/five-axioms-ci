import FiveAxioms.A8.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T0.Frames
import FiveAxioms.FC.T0.NX_D
import FiveAxioms.FC.T0.RFrames
import FiveAxioms.FC.T0.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W0
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T0.NX_5
open FiveAxioms.FC.Tab FiveAxioms.FC.T0

theorem ok20 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 160).take 8) ((NX.drop 160).take 8) = true := by
  decide +kernel
theorem ok21 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 168).take 8) ((NX.drop 168).take 8) = true := by
  decide +kernel
theorem ok22 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 176).take 8) ((NX.drop 176).take 8) = true := by
  decide +kernel
theorem ok23 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 184).take 8) ((NX.drop 184).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T0.NX_5
