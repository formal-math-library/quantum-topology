/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.Muller.Cluster.Statements
import Canon.Skein.Muller.Cluster.Proofs.BoundaryEdges

example : type_of% @Skein.MullerSkein.clusterAlgebra_le_localizedAlgebra_le_upperClusterAlgebra := @Skein.MullerSkein.clusterAlgebra_le_localizedAlgebra_le_upperClusterAlgebra_proved
#print axioms Skein.MullerSkein.clusterAlgebra_le_localizedAlgebra_le_upperClusterAlgebra_proved
