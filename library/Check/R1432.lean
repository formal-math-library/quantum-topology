/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Menasco.Statements
import Canon.Knot.Menasco.Proofs.Hyperbolic

example : type_of% @Knot.isHyperbolic_of_isAlternating_of_not_isTwoStrandTorusLink := @Knot.isHyperbolic_of_isAlternating_of_not_isTwoStrandTorusLink_proved
#print axioms Knot.isHyperbolic_of_isAlternating_of_not_isTwoStrandTorusLink_proved
