/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.Lattice.KuboHall.Statements
import Canon.Quantum.Lattice.KuboHall.Proofs

example : type_of% @Quantum.Lattice.hallConductance_eq_zero_of_commutingProjections := @Quantum.Lattice.hallConductance_eq_zero_of_commutingProjections_proved
#print axioms Quantum.Lattice.hallConductance_eq_zero_of_commutingProjections_proved
