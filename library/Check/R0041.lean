/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tait.Writhe.Statements
import Canon.Tait.Writhe.Proofs

example : type_of% @Tait.writhe_eq_of_isDiagramOf := @Tait.writhe_eq_of_isDiagramOf_proved
#print axioms Tait.writhe_eq_of_isDiagramOf_proved
