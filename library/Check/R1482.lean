/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Solvable.Statements
import Canon.Knot.Solvable.Proofs

example : type_of% @Knot.exists_solvable_filtration := @Knot.exists_solvable_filtration_proved
#print axioms Knot.exists_solvable_filtration_proved
