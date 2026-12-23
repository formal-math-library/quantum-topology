/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.ClusterRealisation.Statements
import Canon.QuantumGroup.ClusterRealisation.Proofs

example : type_of% @QuantumGroup.ClusterRealisation.clusterEmbedding := @QuantumGroup.ClusterRealisation.clusterEmbedding_proved
#print axioms QuantumGroup.ClusterRealisation.clusterEmbedding_proved
