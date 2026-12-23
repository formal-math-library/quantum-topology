/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.GordonLitherland.Statements
import Canon.Knot.GordonLitherland.Proofs.EulerNumber

example : type_of% @Knot.eulerNumber_eq_neg_half_linkingNumber_doublePushOff := @Knot.eulerNumber_eq_neg_half_linkingNumber_doublePushOff_proved
#print axioms Knot.eulerNumber_eq_neg_half_linkingNumber_doublePushOff_proved
