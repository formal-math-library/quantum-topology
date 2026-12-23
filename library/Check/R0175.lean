/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.Realization.Statements
import Canon.Skein.Realization.Proofs

example : type_of% @Diagram.MarkedDiagram.ambientIsotopic_isRealization_iff := @Diagram.MarkedDiagram.ambientIsotopic_isRealization_iff_proved
#print axioms Diagram.MarkedDiagram.ambientIsotopic_isRealization_iff_proved
