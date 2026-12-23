/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.FRS.Statements
import Canon.TensorCat.FRS.Proofs.Torus

example : type_of% @TensorCat.torusPartitionFunction_isModularInvariant := @TensorCat.torusPartitionFunction_isModularInvariant_proved
#print axioms TensorCat.torusPartitionFunction_isModularInvariant_proved
