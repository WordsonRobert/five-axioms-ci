import FiveAxioms.A8.S3.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T3.EFrames
import FiveAxioms.FC.T3.E_D
import FiveAxioms.FC.T3.Frames
import FiveAxioms.FC.T3.NX_D
import FiveAxioms.FC.T3.RFrames
import FiveAxioms.FC.T3.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W3
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T3.ES_0
open FiveAxioms.FC.Tab FiveAxioms.FC.T3

theorem b0 : chkSb Sab Sb 0 = true := by
  decide +kernel
theorem b1 : chkSb Sab Sb 1 = true := by
  decide +kernel
theorem b2 : chkSb Sab Sb 2 = true := by
  decide +kernel
theorem b3 : chkSb Sab Sb 3 = true := by
  decide +kernel
theorem b4 : chkSb Sab Sb 4 = true := by
  decide +kernel
theorem b5 : chkSb Sab Sb 5 = true := by
  decide +kernel
theorem b6 : chkSb Sab Sb 6 = true := by
  decide +kernel
theorem b7 : chkSb Sab Sb 7 = true := by
  decide +kernel
theorem sa : chkSa Sb Sa = true := by
  decide +kernel
end FiveAxioms.FC.T3.ES_0
