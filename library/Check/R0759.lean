/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.PlanarAlgebra.AnnularTL.Statements
import Canon.PlanarAlgebra.AnnularTL.Proofs.RootOfUnity

example : type_of% @AnnularTL.irreducible_classification_root_of_unity := @AnnularTL.irreducible_classification_root_of_unity_proved
#print axioms AnnularTL.irreducible_classification_root_of_unity_proved
