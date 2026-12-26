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

namespace FiveAxioms.FC.T2.ES_3
open FiveAxioms.FC.Tab FiveAxioms.FC.T2

theorem i16 : chkSi E_WB E_OFF EP Si 16 = true := by
  decide +kernel
theorem i17 : chkSi E_WB E_OFF EP Si 17 = true := by
  decide +kernel
theorem i18 : chkSi E_WB E_OFF EP Si 18 = true := by
  decide +kernel
theorem i19 : chkSi E_WB E_OFF EP Si 19 = true := by
  decide +kernel
theorem i20 : chkSi E_WB E_OFF EP Si 20 = true := by
  decide +kernel
theorem i21 : chkSi E_WB E_OFF EP Si 21 = true := by
  decide +kernel
theorem i22 : chkSi E_WB E_OFF EP Si 22 = true := by
  decide +kernel
theorem i23 : chkSi E_WB E_OFF EP Si 23 = true := by
  decide +kernel
end FiveAxioms.FC.T2.ES_3
