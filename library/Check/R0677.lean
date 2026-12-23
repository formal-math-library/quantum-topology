/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Cluster.MutationFinite.Statements
import Canon.Cluster.MutationFinite.Proofs.Classification

example : type_of% @Cluster.isSurfaceMatrix_or_exists_isExceptionalQuiver := @Cluster.isSurfaceMatrix_or_exists_isExceptionalQuiver_proved
#print axioms Cluster.isSurfaceMatrix_or_exists_isExceptionalQuiver_proved
