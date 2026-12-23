/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.CassonGordon.Statements
import Canon.Knot.CassonGordon.Proofs.AlgebraicallySlice

example : type_of% @Knot.exists_isAlgebraicallySlice_not_isSlice := @Knot.exists_isAlgebraicallySlice_not_isSlice_proved
#print axioms Knot.exists_isAlgebraicallySlice_not_isSlice_proved
