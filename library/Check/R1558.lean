/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.WhiteheadDouble.Statements
import Canon.Knot.WhiteheadDouble.Proofs.NotEqual

example : type_of% @Knot.exists_whiteheadDouble_rasmussenInvariant_ne_two_mul_tau := @Knot.exists_whiteheadDouble_rasmussenInvariant_ne_two_mul_tau_proved
#print axioms Knot.exists_whiteheadDouble_rasmussenInvariant_ne_two_mul_tau_proved
