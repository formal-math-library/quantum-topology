/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.InfinityCat.SiftedCocompletion.Statements
import Canon.InfinityCat.SiftedCocompletion.Proofs

example : type_of% @InfinityCat.siftedCocompletion_universal := @InfinityCat.siftedCocompletion_universal_proved
#print axioms InfinityCat.siftedCocompletion_universal_proved
