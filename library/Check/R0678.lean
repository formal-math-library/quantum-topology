/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTrace.SLn.Trace.Statements
import Canon.QuantumTrace.SLn.Trace.Proofs

example : type_of% @Skein.exists_slnQuantumTrace := @Skein.exists_slnQuantumTrace_proved
#print axioms Skein.exists_slnQuantumTrace_proved
