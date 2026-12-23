/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.DehnSurgery.Statements
import Canon.Hyperbolic.DehnSurgery.Proofs

example : type_of% @Hyperbolic.exists_finite_exceptional_slopes := @Hyperbolic.exists_finite_exceptional_slopes_proved
#print axioms Hyperbolic.exists_finite_exceptional_slopes_proved
