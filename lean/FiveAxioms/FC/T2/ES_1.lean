import FiveAxioms.A8.S2.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T2.EFrames
import FiveAxioms.FC.T2.E_D
import FiveAxioms.FC.T2.Frames
import FiveAxioms.FC.T2.NX_D
import FiveAxioms.FC.T2.RFrames
import FiveAxioms.FC.T2.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W2
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T2.ES_1
open FiveAxioms.FC.Tab FiveAxioms.FC.T2

theorem i0 : chkSi E_WB E_OFF EP Si 0 = true := by
  decide +kernel
theorem i1 : chkSi E_WB E_OFF EP Si 1 = true := by
  decide +kernel
theorem i2 : chkSi E_WB E_OFF EP Si 2 = true := by
  decide +kernel
theorem i3 : chkSi E_WB E_OFF EP Si 3 = true := by
  decide +kernel
theorem i4 : chkSi E_WB E_OFF EP Si 4 = true := by
  decide +kernel
theorem i5 : chkSi E_WB E_OFF EP Si 5 = true := by
  decide +kernel
theorem i6 : chkSi E_WB E_OFF EP Si 6 = true := by
  decide +kernel
theorem i7 : chkSi E_WB E_OFF EP Si 7 = true := by
  decide +kernel
end FiveAxioms.FC.T2.ES_1
