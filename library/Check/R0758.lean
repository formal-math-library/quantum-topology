/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.PlanarAlgebra.AnnularTL.Statements
import Canon.PlanarAlgebra.AnnularTL.Proofs.TwoLt

example : type_of% @AnnularTL.irreducible_classification_of_two_lt := @AnnularTL.irreducible_classification_of_two_lt_proved
#print axioms AnnularTL.irreducible_classification_of_two_lt_proved
