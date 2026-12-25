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

namespace FiveAxioms.FC.T1.ES_5
open FiveAxioms.FC.Tab FiveAxioms.FC.T1

theorem i32 : chkSi E_WB E_OFF EP Si 32 = true := by
  decide +kernel
theorem i33 : chkSi E_WB E_OFF EP Si 33 = true := by
  decide +kernel
theorem i34 : chkSi E_WB E_OFF EP Si 34 = true := by
  decide +kernel
theorem i35 : chkSi E_WB E_OFF EP Si 35 = true := by
  decide +kernel
theorem i36 : chkSi E_WB E_OFF EP Si 36 = true := by
  decide +kernel
theorem i37 : chkSi E_WB E_OFF EP Si 37 = true := by
  decide +kernel
theorem i38 : chkSi E_WB E_OFF EP Si 38 = true := by
  decide +kernel
theorem i39 : chkSi E_WB E_OFF EP Si 39 = true := by
  decide +kernel
end FiveAxioms.FC.T1.ES_5
