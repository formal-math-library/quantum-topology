/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Gauge.KirkKlassen.Statements
import Canon.Gauge.KirkKlassen.Proofs.DehnFilling

example : type_of% @Gauge.chernSimonsInvariant_eq_of_dehnFilling := @Gauge.chernSimonsInvariant_eq_of_dehnFilling_proved
#print axioms Gauge.chernSimonsInvariant_eq_of_dehnFilling_proved
