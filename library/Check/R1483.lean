/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Solvable.Statements
import Canon.Knot.Solvable.Proofs.HalfSolvable

example : type_of% @Knot.isSolvable_one_iff_isAlgebraicallySlice := @Knot.isSolvable_one_iff_isAlgebraicallySlice_proved
#print axioms Knot.isSolvable_one_iff_isAlgebraicallySlice_proved
