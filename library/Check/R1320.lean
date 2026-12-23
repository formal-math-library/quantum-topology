/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.NLTS.Statements
import Canon.Quantum.NLTS.Proofs.Depth

example : type_of% @Quantum.nlts_conjecture := @Quantum.nlts_conjecture_proved
#print axioms Quantum.nlts_conjecture_proved
