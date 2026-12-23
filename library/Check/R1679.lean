/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.SmithConjecture.Statements
import Canon.Knot.SmithConjecture.Proofs.Periodic

example : type_of% @SmithConjecture.isUnknotted_of_forall_fixed := @SmithConjecture.isUnknotted_of_forall_fixed_proved
#print axioms SmithConjecture.isUnknotted_of_forall_fixed_proved
