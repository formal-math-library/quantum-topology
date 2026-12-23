/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.Yangian.MeromorphicTensor.Statements
import Canon.QuantumGroup.Yangian.MeromorphicTensor.Proofs

example : type_of% @QuantumGroup.Yangian.exists_tensorStructures_rMatrix := @QuantumGroup.Yangian.exists_tensorStructures_rMatrix_proved
#print axioms QuantumGroup.Yangian.exists_tensorStructures_rMatrix_proved
