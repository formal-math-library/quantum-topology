/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTrace.Trace.Statements
import Canon.QuantumTrace.Trace.Proofs.Injectivity

example : type_of% @Skein.exists_isQuantumTrace_injective := @Skein.exists_isQuantumTrace_injective_proved
#print axioms Skein.exists_isQuantumTrace_injective_proved
