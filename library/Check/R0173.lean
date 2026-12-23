/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Diagram.Blackboard.Statements
import Canon.Diagram.Blackboard.Proofs

example : type_of% @Diagram.PlaneDiagram.framed_reidemeister := @Diagram.PlaneDiagram.framed_reidemeister_proved
#print axioms Diagram.PlaneDiagram.framed_reidemeister_proved
