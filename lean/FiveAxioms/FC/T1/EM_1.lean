import FiveAxioms.A8.S1.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T1.EFrames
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

namespace FiveAxioms.FC.T1.EM_1
open FiveAxioms.FC.Tab FiveAxioms.FC.T1

theorem ok8 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 8 = true := by
  decide +kernel
theorem ok9 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 9 = true := by
  decide +kernel
theorem ok10 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 10 = true := by
  decide +kernel
theorem ok11 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 11 = true := by
  decide +kernel
theorem ok12 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 12 = true := by
  decide +kernel
theorem ok13 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 13 = true := by
  decide +kernel
theorem ok14 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 14 = true := by
  decide +kernel
theorem ok15 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 15 = true := by
  decide +kernel
end FiveAxioms.FC.T1.EM_1
