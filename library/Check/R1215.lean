/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Cluster.ThetaBases.Statements
import Canon.Cluster.ThetaBases.Proofs.MiddleAlgebra

example : type_of% @Cluster.thetaBasis_structureConstants_nonneg := @Cluster.thetaBasis_structureConstants_nonneg_proved
#print axioms Cluster.thetaBasis_structureConstants_nonneg_proved
