/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ModularExtension.MinimalClasses.Statements
import Canon.ModularExtension.MinimalClasses.Proofs

example : type_of% @TensorCat.minimalMext_isTorsor_of_isSlightlyDegenerate := @TensorCat.minimalMext_isTorsor_of_isSlightlyDegenerate_proved
#print axioms TensorCat.minimalMext_isTorsor_of_isSlightlyDegenerate_proved
