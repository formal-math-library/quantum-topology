/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Cluster.LogCanonical.Statements
import Canon.Cluster.LogCanonical.Proofs

example : type_of% @Cluster.isClusterCompatible_iff_exists_diagonal := @Cluster.isClusterCompatible_iff_exists_diagonal_proved
#print axioms Cluster.isClusterCompatible_iff_exists_diagonal_proved
