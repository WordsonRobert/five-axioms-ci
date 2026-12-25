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

namespace FiveAxioms.FC.T1.NX_11
open FiveAxioms.FC.Tab FiveAxioms.FC.T1

theorem ok44 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 352).take 8) ((NX.drop 352).take 8) = true := by
  decide +kernel
theorem ok45 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 360).take 8) ((NX.drop 360).take 8) = true := by
  decide +kernel
theorem ok46 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 368).take 8) ((NX.drop 368).take 8) = true := by
  decide +kernel
theorem ok47 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 376).take 8) ((NX.drop 376).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T1.NX_11
