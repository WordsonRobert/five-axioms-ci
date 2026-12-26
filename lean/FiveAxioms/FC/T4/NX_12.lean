import FiveAxioms.A8.S4.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T4.Frames
import FiveAxioms.FC.T4.NX_D
import FiveAxioms.FC.T4.RFrames
import FiveAxioms.FC.T4.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W4
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T4.NX_12
open FiveAxioms.FC.Tab FiveAxioms.FC.T4

theorem ok48 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 384).take 8) ((NX.drop 384).take 8) = true := by
  decide +kernel
theorem ok49 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 392).take 8) ((NX.drop 392).take 8) = true := by
  decide +kernel
theorem ok50 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 400).take 8) ((NX.drop 400).take 8) = true := by
  decide +kernel
theorem ok51 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 408).take 8) ((NX.drop 408).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T4.NX_12
