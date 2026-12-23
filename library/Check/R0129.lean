/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.Reducibility.Statements
import Canon.QuantumGroup.Reducibility.Proofs

example : type_of% @QuantumGroup.isSemisimpleModule_of_finiteDimensional := @QuantumGroup.isSemisimpleModule_of_finiteDimensional_proved
#print axioms QuantumGroup.isSemisimpleModule_of_finiteDimensional_proved
