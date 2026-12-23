/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTrace.Trace.Statements
import Canon.QuantumTrace.Trace.Proofs.ClassicalLimit

example : type_of% @Skein.exists_isQuantumTrace_shearEval_eq_trace := @Skein.exists_isQuantumTrace_shearEval_eq_trace_proved
#print axioms Skein.exists_isQuantumTrace_shearEval_eq_trace_proved
