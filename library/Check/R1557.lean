/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.WhiteheadDouble.Statements
import Canon.Knot.WhiteheadDouble.Proofs

example : type_of% @Knot.rasmussenInvariant_whiteheadDouble_trefoil := @Knot.rasmussenInvariant_whiteheadDouble_trefoil_proved
#print axioms Knot.rasmussenInvariant_whiteheadDouble_trefoil_proved
