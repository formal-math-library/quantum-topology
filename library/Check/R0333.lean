/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TemperleyLieb.JonesWenzl.Statements
import Canon.TemperleyLieb.JonesWenzl.Proofs

example : type_of% @TemperleyLiebB.isInternalClasp_absorbing_unique := @TemperleyLiebB.isInternalClasp_absorbing_unique_proved
#print axioms TemperleyLiebB.isInternalClasp_absorbing_unique_proved
