/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Cluster.LogCanonical.Statements
import Canon.Cluster.LogCanonical.Proofs

example : type_of% @Cluster.exists_ne_zero_isClusterCompatible := @Cluster.exists_ne_zero_isClusterCompatible_proved
#print axioms Cluster.exists_ne_zero_isClusterCompatible_proved
