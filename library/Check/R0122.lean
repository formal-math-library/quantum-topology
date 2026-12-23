/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTrace.ReducedTrace.Statements
import Canon.QuantumTrace.ReducedTrace.Proofs

example : type_of% @Skein.quantumTrace_ker_eq_badArcIdeal := @Skein.quantumTrace_ker_eq_badArcIdeal_proved
#print axioms Skein.quantumTrace_ker_eq_badArcIdeal_proved
