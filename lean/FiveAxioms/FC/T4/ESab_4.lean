import FiveAxioms.A8.S4.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T4.EFrames
import FiveAxioms.FC.T4.E_D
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

namespace FiveAxioms.FC.T4.ESab_4
open FiveAxioms.FC.Tab FiveAxioms.FC.T4

theorem ab0 : chkSab E_WB E_OFF EP Sab 4 0 = true := by
  decide +kernel
theorem ab1 : chkSab E_WB E_OFF EP Sab 4 1 = true := by
  decide +kernel
theorem ab2 : chkSab E_WB E_OFF EP Sab 4 2 = true := by
  decide +kernel
theorem ab3 : chkSab E_WB E_OFF EP Sab 4 3 = true := by
  decide +kernel
theorem ab4 : chkSab E_WB E_OFF EP Sab 4 4 = true := by
  decide +kernel
theorem ab5 : chkSab E_WB E_OFF EP Sab 4 5 = true := by
  decide +kernel
theorem ab6 : chkSab E_WB E_OFF EP Sab 4 6 = true := by
  decide +kernel
theorem ab7 : chkSab E_WB E_OFF EP Sab 4 7 = true := by
  decide +kernel
end FiveAxioms.FC.T4.ESab_4
