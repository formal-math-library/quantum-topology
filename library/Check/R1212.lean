/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Cluster.ThetaBases.Statements
import Canon.Cluster.ThetaBases.Proofs.ThetaPositivity

example : type_of% @Cluster.thetaFunction_positivity := @Cluster.thetaFunction_positivity_proved
#print axioms Cluster.thetaFunction_positivity_proved
