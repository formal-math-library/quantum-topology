/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Cluster.SurfaceType.Statements
import Canon.Cluster.SurfaceType.Proofs

example : type_of% @Cluster.clusterAlgebra_eq_upperClusterAlgebra_of_surfaceType := @Cluster.clusterAlgebra_eq_upperClusterAlgebra_of_surfaceType_proved
#print axioms Cluster.clusterAlgebra_eq_upperClusterAlgebra_of_surfaceType_proved
