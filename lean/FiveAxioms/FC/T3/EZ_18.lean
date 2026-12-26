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

namespace FiveAxioms.FC.T3.EZ_18
open FiveAxioms.FC.Tab FiveAxioms.FC.T3

theorem ok72 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 2304).take 32) ((E2P.drop 2304).take 32) = true := by
  decide +kernel
theorem ok73 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 2336).take 32) ((E2P.drop 2336).take 32) = true := by
  decide +kernel
theorem ok74 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 2368).take 32) ((E2P.drop 2368).take 32) = true := by
  decide +kernel
theorem ok75 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 2400).take 32) ((E2P.drop 2400).take 32) = true := by
  decide +kernel
end FiveAxioms.FC.T3.EZ_18
