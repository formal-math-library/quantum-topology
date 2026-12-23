/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.BatsonSeed.Statements
import Canon.Khovanov.BatsonSeed.Proofs

example : type_of% @KhovanovB.batsonSeed_splittingNumber_bound := @KhovanovB.batsonSeed_splittingNumber_bound_proved
#print axioms KhovanovB.batsonSeed_splittingNumber_bound_proved
