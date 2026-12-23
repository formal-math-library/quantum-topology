/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Aarhus.Statements
import Canon.Aarhus.Proofs.LMOComparison

example : type_of% @Aarhus.integral_eq_lmo := @Aarhus.integral_eq_lmo_proved
#print axioms Aarhus.integral_eq_lmo_proved
