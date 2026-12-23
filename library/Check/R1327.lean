/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.HallConductance.Statements
import Canon.Quantum.HallConductance.Proofs

example : type_of% @Quantum.hallConductance_deviation_le := @Quantum.hallConductance_deviation_le_proved
#print axioms Quantum.hallConductance_deviation_le_proved
