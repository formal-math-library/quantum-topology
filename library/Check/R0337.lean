/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TemperleyLieb.Negligible.Statements
import Canon.TemperleyLieb.Negligible.Proofs

example : type_of% @TemperleyLiebB.semisimple_quotient_by_negligible := @TemperleyLiebB.semisimple_quotient_by_negligible_proved
#print axioms TemperleyLiebB.semisimple_quotient_by_negligible_proved
