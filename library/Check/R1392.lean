/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Gauge.KirkKlassen.Statements
import Canon.Gauge.KirkKlassen.Proofs.Variation

example : type_of% @Gauge.chernSimons_sub_eq_integral_of_normalForm := @Gauge.chernSimons_sub_eq_integral_of_normalForm_proved
#print axioms Gauge.chernSimons_sub_eq_integral_of_normalForm_proved
