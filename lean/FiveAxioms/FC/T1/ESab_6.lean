import FiveAxioms.A8.S1.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T1.EFrames
import FiveAxioms.FC.T1.E_D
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

namespace FiveAxioms.FC.T1.ESab_6
open FiveAxioms.FC.Tab FiveAxioms.FC.T1

theorem ab0 : chkSab E_WB E_OFF EP Sab 6 0 = true := by
  decide +kernel
theorem ab1 : chkSab E_WB E_OFF EP Sab 6 1 = true := by
  decide +kernel
theorem ab2 : chkSab E_WB E_OFF EP Sab 6 2 = true := by
  decide +kernel
theorem ab3 : chkSab E_WB E_OFF EP Sab 6 3 = true := by
  decide +kernel
theorem ab4 : chkSab E_WB E_OFF EP Sab 6 4 = true := by
  decide +kernel
theorem ab5 : chkSab E_WB E_OFF EP Sab 6 5 = true := by
  decide +kernel
theorem ab6 : chkSab E_WB E_OFF EP Sab 6 6 = true := by
  decide +kernel
theorem ab7 : chkSab E_WB E_OFF EP Sab 6 7 = true := by
  decide +kernel
end FiveAxioms.FC.T1.ESab_6
