/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TemperleyLieb.JonesWenzl.Statements
import Canon.TemperleyLieb.JonesWenzl.Proofs

example : type_of% @TemperleyLiebB.existsUnique_isJonesWenzlIdempotent := @TemperleyLiebB.existsUnique_isJonesWenzlIdempotent_proved
#print axioms TemperleyLiebB.existsUnique_isJonesWenzlIdempotent_proved
