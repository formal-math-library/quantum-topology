/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Coxeter.ArtinOrbitSpace.Statements
import Canon.Coxeter.ArtinOrbitSpace.Proofs.FCType

example : type_of% @CoxeterMatrix.isEilenbergMacLane_orbitSpace_of_isOfFCType := @CoxeterMatrix.isEilenbergMacLane_orbitSpace_of_isOfFCType_proved
#print axioms CoxeterMatrix.isEilenbergMacLane_orbitSpace_of_isOfFCType_proved
