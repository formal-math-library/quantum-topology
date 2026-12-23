/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.BaxterRelations.Statements
import Canon.QuantumGroup.BaxterRelations.Proofs

example : type_of% @QuantumGroup.QuantumAffine.baxterRelations := @QuantumGroup.QuantumAffine.baxterRelations_proved
#print axioms QuantumGroup.QuantumAffine.baxterRelations_proved
