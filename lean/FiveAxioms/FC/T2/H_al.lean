import FiveAxioms.FC.T2.H_al_0
import FiveAxioms.FC.T2.H_al_1
import FiveAxioms.FC.T2.H_al_2
import FiveAxioms.FC.T2.H_al_3

/-! FC6 H_al, seed 2: every row passes (assembled from the chunks). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T2
open FiveAxioms.FC.Tab

theorem H_al_rows (n : ℕ) (hn : n < AT.length) :
    ∃ hp : n < HP_al.length, chkRow H_al_A H_al_B H_al_RADN AL (e0 AT[n].1 AT[n].2) (unpk H_al_WB H_al_OFF 16 HP_al[n]) = true :=
  chkAtoms_all _ _ _ _ _ _ _ _ _ _ 32 16 (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [H_al_0.ok0, H_al_0.ok1, H_al_0.ok2, H_al_0.ok3, H_al_1.ok4, H_al_1.ok5, H_al_1.ok6, H_al_1.ok7, H_al_2.ok8, H_al_2.ok9, H_al_2.ok10, H_al_2.ok11, H_al_3.ok12, H_al_3.ok13, H_al_3.ok14, H_al_3.ok15]) n hn
end FiveAxioms.FC.T2
