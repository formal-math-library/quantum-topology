/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.SimpleModule.Statements
import Canon.QuantumGroup.SimpleModule.Proofs

example : type_of% @QuantumGroup.simpleModule_classification := @QuantumGroup.simpleModule_classification_proved
#print axioms QuantumGroup.simpleModule_classification_proved
