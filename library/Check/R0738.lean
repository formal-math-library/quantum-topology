/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.RankTwoComplex.Statements
import Canon.Khovanov.RankTwoComplex.Proofs

example : type_of% @KhovanovB.nonempty_homotopyEquiv_rankTwoGradedComplex := @KhovanovB.nonempty_homotopyEquiv_rankTwoGradedComplex_proved
#print axioms KhovanovB.nonempty_homotopyEquiv_rankTwoGradedComplex_proved
