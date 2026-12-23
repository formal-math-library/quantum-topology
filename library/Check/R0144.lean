/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.PinchedFilling.Statements
import Canon.Hyperbolic.PinchedFilling.Proofs

example : type_of% @Hyperbolic.exists_finite_slopes_pinched_filling := @Hyperbolic.exists_finite_slopes_pinched_filling_proved
#print axioms Hyperbolic.exists_finite_slopes_pinched_filling_proved
