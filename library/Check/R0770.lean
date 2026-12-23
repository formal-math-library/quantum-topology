/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.FoamEvaluation.Homology.Statements
import Canon.LinkPoly.FoamEvaluation.Homology.Proofs.Invariance

example : type_of% @GlFoam.homotopyEquivalent_of_reidemeisterMove := @GlFoam.homotopyEquivalent_of_reidemeisterMove_proved
#print axioms GlFoam.homotopyEquivalent_of_reidemeisterMove_proved
