/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTrace.CuttingTrace.Statements
import Canon.QuantumTrace.CuttingTrace.Proofs

example : type_of% @Skein.cuttingTrace_eq_quantumTrace := @Skein.cuttingTrace_eq_quantumTrace_proved
#print axioms Skein.cuttingTrace_eq_quantumTrace_proved
