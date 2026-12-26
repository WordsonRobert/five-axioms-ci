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

namespace FiveAxioms.FC.T2.ES_8
open FiveAxioms.FC.Tab FiveAxioms.FC.T2

theorem i56 : chkSi E_WB E_OFF EP Si 56 = true := by
  decide +kernel
theorem i57 : chkSi E_WB E_OFF EP Si 57 = true := by
  decide +kernel
theorem i58 : chkSi E_WB E_OFF EP Si 58 = true := by
  decide +kernel
theorem i59 : chkSi E_WB E_OFF EP Si 59 = true := by
  decide +kernel
theorem i60 : chkSi E_WB E_OFF EP Si 60 = true := by
  decide +kernel
theorem i61 : chkSi E_WB E_OFF EP Si 61 = true := by
  decide +kernel
theorem i62 : chkSi E_WB E_OFF EP Si 62 = true := by
  decide +kernel
end FiveAxioms.FC.T2.ES_8
