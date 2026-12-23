/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Cluster.ThetaBases.Statements
import Canon.Cluster.ThetaBases.Proofs.ClusterMonomial

example : type_of% @Cluster.clusterMonomial_eq_thetaFunction := @Cluster.clusterMonomial_eq_thetaFunction_proved
#print axioms Cluster.clusterMonomial_eq_thetaFunction_proved
