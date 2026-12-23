/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ModularExtension.MinimalClasses.Statements
import Canon.ModularExtension.MinimalClasses.Proofs

example : type_of% @TensorCat.exists_minimal_nondegenerate_extension_of_isSlightlyDegenerate := @TensorCat.exists_minimal_nondegenerate_extension_of_isSlightlyDegenerate_proved
#print axioms TensorCat.exists_minimal_nondegenerate_extension_of_isSlightlyDegenerate_proved
