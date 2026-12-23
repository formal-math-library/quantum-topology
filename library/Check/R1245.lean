/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.QuantumAffineDrinfeldTuple.Statements
import Canon.QuantumGroup.QuantumAffineDrinfeldTuple.Proofs.HighestLWeight

example : type_of% @QuantumGroup.QuantumAffine.simple_typeOne_isHighestLWeight := @QuantumGroup.QuantumAffine.simple_typeOne_isHighestLWeight_proved
#print axioms QuantumGroup.QuantumAffine.simple_typeOne_isHighestLWeight_proved
