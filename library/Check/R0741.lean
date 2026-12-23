/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.RankTwoBaseChange.Statements
import Canon.Khovanov.RankTwoBaseChange.Proofs

example : type_of% @KhovanovB.nonempty_extendScalars_rankTwoComplex_iso := @KhovanovB.nonempty_extendScalars_rankTwoComplex_iso_proved
#print axioms KhovanovB.nonempty_extendScalars_rankTwoComplex_iso_proved
