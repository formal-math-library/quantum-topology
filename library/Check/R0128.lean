/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.Hopf.Statements
import Canon.QuantumGroup.Hopf.Proofs

example : type_of% @QuantumGroup.Uq.existsUnique_hopfAlgebra := @QuantumGroup.Uq.existsUnique_hopfAlgebra_proved
#print axioms QuantumGroup.Uq.existsUnique_hopfAlgebra_proved
