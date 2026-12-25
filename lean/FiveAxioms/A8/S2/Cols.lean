import FiveAxioms.A8.S2.Data
open FiveAxioms FiveAxioms.A8
namespace FiveAxioms.A8.S2
set_option maxRecDepth 100000

theorem cols : D2.chkCols = true := by decide +kernel

end FiveAxioms.A8.S2
