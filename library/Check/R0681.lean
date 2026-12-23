/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTrace.SLn.Monodromy.Statements
import Canon.QuantumTrace.SLn.Monodromy.Proofs.SLThree

example : type_of% @Skein.exists_slThreeQuantumTrace := @Skein.exists_slThreeQuantumTrace_proved
#print axioms Skein.exists_slThreeQuantumTrace_proved
