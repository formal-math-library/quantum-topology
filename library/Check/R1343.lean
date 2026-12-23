/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Coxeter.ArtinOrbitSpace.Statements
import Canon.Coxeter.ArtinOrbitSpace.Proofs

example : type_of% @CoxeterMatrix.isEilenbergMacLane_orbitSpace_of_finite := @CoxeterMatrix.isEilenbergMacLane_orbitSpace_of_finite_proved
#print axioms CoxeterMatrix.isEilenbergMacLane_orbitSpace_of_finite_proved
