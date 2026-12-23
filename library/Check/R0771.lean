/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.FoamEvaluation.Homology.Statements
import Canon.LinkPoly.FoamEvaluation.Homology.Proofs.EulerCharacteristic

example : type_of% @GlFoam.gradedEulerChar_eq_colouredMOYInvariant := @GlFoam.gradedEulerChar_eq_colouredMOYInvariant_proved
#print axioms GlFoam.gradedEulerChar_eq_colouredMOYInvariant_proved
