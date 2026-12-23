/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.HallConductance.Statements
import Canon.Quantum.HallConductance.Proofs

example : type_of% @Quantum.hallConductance_quantised := @Quantum.hallConductance_quantised_proved
#print axioms Quantum.hallConductance_quantised_proved
