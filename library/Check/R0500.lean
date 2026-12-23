/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RibbonDiagram.Renormalized.Statements
import Canon.RibbonDiagram.Renormalized.Proofs

example : type_of% @RibbonDiagramB.isRenormalizedValue_unique := @RibbonDiagramB.isRenormalizedValue_unique_proved
#print axioms RibbonDiagramB.isRenormalizedValue_unique_proved
