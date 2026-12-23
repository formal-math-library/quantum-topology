/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTrace.SLn.Monodromy.Statements
import Canon.QuantumTrace.SLn.Monodromy.Proofs

example : type_of% @Skein.slnQuantumTrace_classicalLimit := @Skein.slnQuantumTrace_classicalLimit_proved
#print axioms Skein.slnQuantumTrace_classicalLimit_proved
