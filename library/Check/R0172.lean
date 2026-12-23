/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Diagram.PlaneMoves.Statements
import Canon.Diagram.PlaneMoves.Proofs

example : type_of% @Diagram.reidemeister_theorem := @Diagram.reidemeister_theorem_proved
#print axioms Diagram.reidemeister_theorem_proved
