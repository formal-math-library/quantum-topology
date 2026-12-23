/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.Odd.ModTwo.Statements
import Canon.Khovanov.Odd.ModTwo.Proofs

example : type_of% @OddKhovanov.nonempty_homology_zmodTwo_linearEquiv := @OddKhovanov.nonempty_homology_zmodTwo_linearEquiv_proved
#print axioms OddKhovanov.nonempty_homology_zmodTwo_linearEquiv_proved
