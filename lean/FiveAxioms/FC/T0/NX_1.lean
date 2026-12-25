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

namespace FiveAxioms.FC.T0.NX_1
open FiveAxioms.FC.Tab FiveAxioms.FC.T0

theorem ok4 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 32).take 8) ((NX.drop 32).take 8) = true := by
  decide +kernel
theorem ok5 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 40).take 8) ((NX.drop 40).take 8) = true := by
  decide +kernel
theorem ok6 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 48).take 8) ((NX.drop 48).take 8) = true := by
  decide +kernel
theorem ok7 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 56).take 8) ((NX.drop 56).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T0.NX_1
