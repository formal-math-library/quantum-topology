/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Menasco.Statements
import Canon.Knot.Menasco.Proofs.Atoroidal

example : type_of% @Knot.not_exists_isEssentialTorus_exterior_of_isAlternating := @Knot.not_exists_isEssentialTorus_exterior_of_isAlternating_proved
#print axioms Knot.not_exists_isEssentialTorus_exterior_of_isAlternating_proved
