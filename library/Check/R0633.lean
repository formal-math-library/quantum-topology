/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Cluster.SemifieldSeed.Statements
import Canon.Cluster.SemifieldSeed.Proofs.FiniteType

example : type_of% @Cluster.finite_clusterVariables_iff_exists_isFiniteTypeCartan := @Cluster.finite_clusterVariables_iff_exists_isFiniteTypeCartan_proved
#print axioms Cluster.finite_clusterVariables_iff_exists_isFiniteTypeCartan_proved
