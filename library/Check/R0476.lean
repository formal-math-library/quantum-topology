/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FrobeniusSchur.Indicator.Statements
import Canon.FrobeniusSchur.Indicator.Proofs

example : type_of% @FrobeniusSchur.exponent_eq_orderOf_twists := @FrobeniusSchur.exponent_eq_orderOf_twists_proved
#print axioms FrobeniusSchur.exponent_eq_orderOf_twists_proved
