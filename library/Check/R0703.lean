/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.GroupTheoretical.Statements
import Canon.TensorCat.GroupTheoretical.Proofs.TwistedModuleIndecomposable

example : type_of% @TensorCat.isIndecomposable_twistedModuleCat := @TensorCat.isIndecomposable_twistedModuleCat_proved
#print axioms TensorCat.isIndecomposable_twistedModuleCat_proved
