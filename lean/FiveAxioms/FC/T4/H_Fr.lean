import FiveAxioms.FC.T4.H_Fr_0
import FiveAxioms.FC.T4.H_Fr_1
import FiveAxioms.FC.T4.H_Fr_2
import FiveAxioms.FC.T4.H_Fr_3

/-! FC6 H_Fr, seed 4: every row passes (assembled from the chunks). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T4
open FiveAxioms.FC.Tab

theorem H_Fr_rows (n : ℕ) (hn : n < AT.length) :
    ∃ hp : n < HP_Fr.length, chkRow H_Fr_A H_Fr_B H_Fr_RADN FR (e0 AT[n].1 AT[n].2) (unpk H_Fr_WB H_Fr_OFF 8 HP_Fr[n]) = true :=
  chkAtoms_all _ _ _ _ _ _ _ _ _ _ 32 16 (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [H_Fr_0.ok0, H_Fr_0.ok1, H_Fr_0.ok2, H_Fr_0.ok3, H_Fr_1.ok4, H_Fr_1.ok5, H_Fr_1.ok6, H_Fr_1.ok7, H_Fr_2.ok8, H_Fr_2.ok9, H_Fr_2.ok10, H_Fr_2.ok11, H_Fr_3.ok12, H_Fr_3.ok13, H_Fr_3.ok14, H_Fr_3.ok15]) n hn
end FiveAxioms.FC.T4
