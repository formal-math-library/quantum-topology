/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.DiscStringLink.Markov.Statements
import Canon.Knot.DiscStringLink.Markov.Proofs

example : type_of% @DiscStringLink.habeggerLin_markov := @DiscStringLink.habeggerLin_markov_proved
#print axioms DiscStringLink.habeggerLin_markov_proved
