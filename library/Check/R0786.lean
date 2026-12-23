/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.ClusterRealisation.RMatrix.Statements
import Canon.QuantumGroup.ClusterRealisation.RMatrix.Proofs

example : type_of% @QuantumGroup.ClusterRealisation.rMatrix_eq_halfTwist := @QuantumGroup.ClusterRealisation.rMatrix_eq_halfTwist_proved
#print axioms QuantumGroup.ClusterRealisation.rMatrix_eq_halfTwist_proved
