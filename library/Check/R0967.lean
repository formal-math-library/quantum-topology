/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Aarhus.Statements
import Canon.Aarhus.Proofs.Universality

example : type_of% @Aarhus.integral_universal := @Aarhus.integral_universal_proved
#print axioms Aarhus.integral_universal_proved
