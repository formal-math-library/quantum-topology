/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Solvable.Statements
import Canon.Knot.Solvable.Proofs.RhoVanishing

example : type_of% @Knot.isRhoInvariant_eq_zero_of_isSolution := @Knot.isRhoInvariant_eq_zero_of_isSolution_proved
#print axioms Knot.isRhoInvariant_eq_zero_of_isSolution_proved
