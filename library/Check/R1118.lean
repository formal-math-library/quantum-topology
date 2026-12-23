/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.DiscStringLink.Splitting.Statements
import Canon.Knot.DiscStringLink.Splitting.Proofs

example : type_of% @DiscStringLink.habeggerLin_splitting := @DiscStringLink.habeggerLin_splitting_proved
#print axioms DiscStringLink.habeggerLin_splitting_proved
