/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.WittTheorems.Statements
import Canon.TensorCat.WittTheorems.Proofs

example : type_of% @TensorCat.dimensionSignature_wittInvariant_and_monoidHom := @TensorCat.dimensionSignature_wittInvariant_and_monoidHom_proved
#print axioms TensorCat.dimensionSignature_wittInvariant_and_monoidHom_proved
