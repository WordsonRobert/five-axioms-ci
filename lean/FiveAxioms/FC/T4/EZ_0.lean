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

namespace FiveAxioms.FC.T4.EZ_0
open FiveAxioms.FC.Tab FiveAxioms.FC.T4

theorem ok0 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 0).take 32) ((E2P.drop 0).take 32) = true := by
  decide +kernel
theorem ok1 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 32).take 32) ((E2P.drop 32).take 32) = true := by
  decide +kernel
theorem ok2 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 64).take 32) ((E2P.drop 64).take 32) = true := by
  decide +kernel
theorem ok3 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 96).take 32) ((E2P.drop 96).take 32) = true := by
  decide +kernel
end FiveAxioms.FC.T4.EZ_0
