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

namespace FiveAxioms.FC.T0.NX_6
open FiveAxioms.FC.Tab FiveAxioms.FC.T0

theorem ok24 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 192).take 8) ((NX.drop 192).take 8) = true := by
  decide +kernel
theorem ok25 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 200).take 8) ((NX.drop 200).take 8) = true := by
  decide +kernel
theorem ok26 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 208).take 8) ((NX.drop 208).take 8) = true := by
  decide +kernel
theorem ok27 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 216).take 8) ((NX.drop 216).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T0.NX_6
