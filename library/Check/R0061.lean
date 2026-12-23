/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Markov.Statements
import Canon.Braid.Markov.Proofs

example : type_of% @Braid.equivalent_closures_iff_markovEquiv := @Braid.equivalent_closures_iff_markovEquiv_proved
#print axioms Braid.equivalent_closures_iff_markovEquiv_proved
