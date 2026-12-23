/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Gauge.KirkKlassen.Statements
import Canon.Gauge.KirkKlassen.Proofs.Path

example : type_of% @Gauge.chernSimonsInvariant_sub_eq_neg_two_integral := @Gauge.chernSimonsInvariant_sub_eq_neg_two_integral_proved
#print axioms Gauge.chernSimonsInvariant_sub_eq_neg_two_integral_proved
