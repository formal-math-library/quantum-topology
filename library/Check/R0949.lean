/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.CrowellMurasugi.Statements
import Canon.Knot.CrowellMurasugi.Proofs.AlternatingCoefficients

example : type_of% @Knot.coeff_mul_coeff_succ_neg_of_isAlternating := @Knot.coeff_mul_coeff_succ_neg_of_isAlternating_proved
#print axioms Knot.coeff_mul_coeff_succ_neg_of_isAlternating_proved
