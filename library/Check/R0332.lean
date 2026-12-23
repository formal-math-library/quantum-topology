/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TemperleyLieb.JonesWenzl.Statements
import Canon.TemperleyLieb.JonesWenzl.Proofs

example : type_of% @TemperleyLiebB.jonesWenzl_absorbing := @TemperleyLiebB.jonesWenzl_absorbing_proved
#print axioms TemperleyLiebB.jonesWenzl_absorbing_proved
