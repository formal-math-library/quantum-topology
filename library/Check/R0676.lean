/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Cluster.MutationFinite.Statements
import Canon.Cluster.MutationFinite.Proofs.Exceptional

example : type_of% @Cluster.IsExceptionalQuiver.isMutationFinite := @Cluster.IsExceptionalQuiver.isMutationFinite_proved
#print axioms Cluster.IsExceptionalQuiver.isMutationFinite_proved
