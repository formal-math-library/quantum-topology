/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.CrowellMurasugi.Statements
import Canon.Knot.CrowellMurasugi.Proofs.Genus

example : type_of% @Knot.isConnected_and_two_mul_genus_eq_of_isAlternating := @Knot.isConnected_and_two_mul_genus_eq_of_isAlternating_proved
#print axioms Knot.isConnected_and_two_mul_genus_eq_of_isAlternating_proved
