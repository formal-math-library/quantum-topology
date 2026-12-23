/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Cluster.SemifieldSeed.Statements
import Canon.Cluster.SemifieldSeed.Proofs.Laurent

example : type_of% @Cluster.clusterVariables_subset_laurentRing := @Cluster.clusterVariables_subset_laurentRing_proved
#print axioms Cluster.clusterVariables_subset_laurentRing_proved
