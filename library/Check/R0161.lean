/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTrace.Trace.Statements
import Canon.QuantumTrace.Trace.Proofs

example : type_of% @Skein.existsUnique_isQuantumTrace := @Skein.existsUnique_isQuantumTrace_proved
#print axioms Skein.existsUnique_isQuantumTrace_proved
