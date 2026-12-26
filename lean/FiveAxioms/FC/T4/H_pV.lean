import FiveAxioms.FC.T4.H_pV_0
import FiveAxioms.FC.T4.H_pV_1
import FiveAxioms.FC.T4.H_pV_2
import FiveAxioms.FC.T4.H_pV_3

/-! FC6 H_pV, seed 4: every row passes (assembled from the chunks). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T4
open FiveAxioms.FC.Tab

theorem H_pV_rows (n : ℕ) (hn : n < AT.length) :
    ∃ hp : n < HP_pV.length, chkRow H_pV_A H_pV_B H_pV_RADN PV (e0 AT[n].1 AT[n].2) (unpk H_pV_WB H_pV_OFF 16 HP_pV[n]) = true :=
  chkAtoms_all _ _ _ _ _ _ _ _ _ _ 32 16 (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [H_pV_0.ok0, H_pV_0.ok1, H_pV_0.ok2, H_pV_0.ok3, H_pV_1.ok4, H_pV_1.ok5, H_pV_1.ok6, H_pV_1.ok7, H_pV_2.ok8, H_pV_2.ok9, H_pV_2.ok10, H_pV_2.ok11, H_pV_3.ok12, H_pV_3.ok13, H_pV_3.ok14, H_pV_3.ok15]) n hn
end FiveAxioms.FC.T4
