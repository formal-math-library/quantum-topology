/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.InstantonFloer.Natural.Statements
import Canon.InstantonFloer.Natural.Proofs

example : type_of% @SingularInstanton.reducedHomology_detects_unknot := @SingularInstanton.reducedHomology_detects_unknot_proved
#print axioms SingularInstanton.reducedHomology_detects_unknot_proved
