/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LMO.Universal.Statements
import Canon.LMO.Universal.Proofs

example : type_of% @LMO.omegaSeries_universal := @LMO.omegaSeries_universal_proved
#print axioms LMO.omegaSeries_universal_proved
