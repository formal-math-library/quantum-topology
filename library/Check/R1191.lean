/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ThreeDIndex.Moves.Statements
import Canon.ThreeDIndex.Moves.Proofs.TwoThree

example : type_of% @TuraevViro.GluedTetrahedra.isIndexSum_twoThreeMove := @TuraevViro.GluedTetrahedra.isIndexSum_twoThreeMove_proved
#print axioms TuraevViro.GluedTetrahedra.isIndexSum_twoThreeMove_proved
