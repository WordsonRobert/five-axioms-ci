import FiveAxioms.A8.S1.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T1.Frames
import FiveAxioms.FC.T1.NX_D
import FiveAxioms.FC.T1.RFrames
import FiveAxioms.FC.T1.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W1
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T1.NX_3
open FiveAxioms.FC.Tab FiveAxioms.FC.T1

theorem ok12 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 96).take 8) ((NX.drop 96).take 8) = true := by
  decide +kernel
theorem ok13 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 104).take 8) ((NX.drop 104).take 8) = true := by
  decide +kernel
theorem ok14 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 112).take 8) ((NX.drop 112).take 8) = true := by
  decide +kernel
theorem ok15 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 120).take 8) ((NX.drop 120).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T1.NX_3
