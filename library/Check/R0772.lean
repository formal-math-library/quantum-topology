/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.FoamEvaluation.Homology.Statements
import Canon.LinkPoly.FoamEvaluation.Homology.Proofs.Comparison

example : type_of% @GlFoam.specialHomology_equiv_linkHomology := @GlFoam.specialHomology_equiv_linkHomology_proved
#print axioms GlFoam.specialHomology_equiv_linkHomology_proved
