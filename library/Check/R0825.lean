/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.GordonLitherland.Statements
import Canon.Knot.GordonLitherland.Proofs.Signature

example : type_of% @Knot.signature_eq_gordonLitherlandForm_add_half_eulerNumber := @Knot.signature_eq_gordonLitherlandForm_add_half_eulerNumber_proved
#print axioms Knot.signature_eq_gordonLitherlandForm_add_half_eulerNumber_proved
