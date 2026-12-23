/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Cluster.MutationFinite.Statements
import Canon.Cluster.MutationFinite.Proofs.Surface

example : type_of% @Cluster.isMutationFinite_signedAdjacency := @Cluster.isMutationFinite_signedAdjacency_proved
#print axioms Cluster.isMutationFinite_signedAdjacency_proved
