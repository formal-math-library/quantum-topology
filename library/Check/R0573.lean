/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.SO3.Statements
import Canon.WRT.SO3.Proofs

example : type_of% @WRT.isSO3Value_surgery_knot := @WRT.isSO3Value_surgery_knot_proved
#print axioms WRT.isSO3Value_surgery_knot_proved
