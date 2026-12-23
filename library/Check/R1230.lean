/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.UniversalKMatrix.Statements
import Canon.QuantumGroup.UniversalKMatrix.Proofs

example : type_of% @QuantumGroup.OIntRep.universalKMatrix_reflection_equation := @QuantumGroup.OIntRep.universalKMatrix_reflection_equation_proved
#print axioms QuantumGroup.OIntRep.universalKMatrix_reflection_equation_proved
