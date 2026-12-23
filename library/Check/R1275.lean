/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.KnightMove.Statements
import Canon.Khovanov.KnightMove.Proofs.Decomposition

example : type_of% @KhovanovB.exists_knot_not_isKnightMoveDecomposable := @KhovanovB.exists_knot_not_isKnightMoveDecomposable_proved
#print axioms KhovanovB.exists_knot_not_isKnightMoveDecomposable_proved
