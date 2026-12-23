/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.PiccirilloKnot.Statements
import Canon.Knot.PiccirilloKnot.Proofs.NonzeroInvariant

example : type_of% @Knot.piccirilloKnot_rasmussenInvariant_ne_zero := @Knot.piccirilloKnot_rasmussenInvariant_ne_zero_proved
#print axioms Knot.piccirilloKnot_rasmussenInvariant_ne_zero_proved
