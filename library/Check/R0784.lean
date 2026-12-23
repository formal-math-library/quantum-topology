/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.FreeOrthogonal.Statements
import Canon.QuantumGroup.FreeOrthogonal.Proofs.Classification

example : type_of% @CompactMatrixQuantumGroup.freeOrthogonal_monoidal_classification := @CompactMatrixQuantumGroup.freeOrthogonal_monoidal_classification_proved
#print axioms CompactMatrixQuantumGroup.freeOrthogonal_monoidal_classification_proved
