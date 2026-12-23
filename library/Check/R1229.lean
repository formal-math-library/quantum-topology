/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.UniversalKMatrix.Statements
import Canon.QuantumGroup.UniversalKMatrix.Proofs

example : type_of% @QuantumGroup.OIntRep.exists_universalKMatrix := @QuantumGroup.OIntRep.exists_universalKMatrix_proved
#print axioms QuantumGroup.OIntRep.exists_universalKMatrix_proved
