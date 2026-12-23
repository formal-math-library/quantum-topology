/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.Odd.Rational.Statements
import Canon.Khovanov.Odd.Rational.Proofs

example : type_of% @OddKhovanov.exists_link_homology_rat_not_linearEquiv := @OddKhovanov.exists_link_homology_rat_not_linearEquiv_proved
#print axioms OddKhovanov.exists_link_homology_rat_not_linearEquiv_proved
