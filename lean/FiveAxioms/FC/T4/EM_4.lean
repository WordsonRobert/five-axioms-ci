import FiveAxioms.A8.S4.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T4.EFrames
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

namespace FiveAxioms.FC.T4.EM_4
open FiveAxioms.FC.Tab FiveAxioms.FC.T4

theorem ok32 : chkMTc FiveAxioms.FC.W.S4_g2 FiveAxioms.FC.W.S4_Wq2 FiveAxioms.FC.W.S4_Wk2 FiveAxioms.FC.W.S4_Vp 124 253 80 MT 32 = true := by
  decide +kernel
theorem ok33 : chkMTc FiveAxioms.FC.W.S4_g2 FiveAxioms.FC.W.S4_Wq2 FiveAxioms.FC.W.S4_Wk2 FiveAxioms.FC.W.S4_Vp 124 253 80 MT 33 = true := by
  decide +kernel
theorem ok34 : chkMTc FiveAxioms.FC.W.S4_g2 FiveAxioms.FC.W.S4_Wq2 FiveAxioms.FC.W.S4_Wk2 FiveAxioms.FC.W.S4_Vp 124 253 80 MT 34 = true := by
  decide +kernel
theorem ok35 : chkMTc FiveAxioms.FC.W.S4_g2 FiveAxioms.FC.W.S4_Wq2 FiveAxioms.FC.W.S4_Wk2 FiveAxioms.FC.W.S4_Vp 124 253 80 MT 35 = true := by
  decide +kernel
theorem ok36 : chkMTc FiveAxioms.FC.W.S4_g2 FiveAxioms.FC.W.S4_Wq2 FiveAxioms.FC.W.S4_Wk2 FiveAxioms.FC.W.S4_Vp 124 253 80 MT 36 = true := by
  decide +kernel
theorem ok37 : chkMTc FiveAxioms.FC.W.S4_g2 FiveAxioms.FC.W.S4_Wq2 FiveAxioms.FC.W.S4_Wk2 FiveAxioms.FC.W.S4_Vp 124 253 80 MT 37 = true := by
  decide +kernel
theorem ok38 : chkMTc FiveAxioms.FC.W.S4_g2 FiveAxioms.FC.W.S4_Wq2 FiveAxioms.FC.W.S4_Wk2 FiveAxioms.FC.W.S4_Vp 124 253 80 MT 38 = true := by
  decide +kernel
theorem ok39 : chkMTc FiveAxioms.FC.W.S4_g2 FiveAxioms.FC.W.S4_Wq2 FiveAxioms.FC.W.S4_Wk2 FiveAxioms.FC.W.S4_Vp 124 253 80 MT 39 = true := by
  decide +kernel
end FiveAxioms.FC.T4.EM_4
