/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Coxeter.ArtinOrbitSpace.Statements
import Canon.Coxeter.ArtinOrbitSpace.Proofs.Affine

example : type_of% @CoxeterMatrix.isEilenbergMacLane_orbitSpace_of_isIrreducibleAffine := @CoxeterMatrix.isEilenbergMacLane_orbitSpace_of_isIrreducibleAffine_proved
#print axioms CoxeterMatrix.isEilenbergMacLane_orbitSpace_of_isIrreducibleAffine_proved
