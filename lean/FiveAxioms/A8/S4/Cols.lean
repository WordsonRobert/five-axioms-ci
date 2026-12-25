import FiveAxioms.A8.S4.Data
open FiveAxioms FiveAxioms.A8
namespace FiveAxioms.A8.S4
set_option maxRecDepth 100000

theorem cols : D4.chkCols = true := by decide +kernel

end FiveAxioms.A8.S4
