/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Cluster.Positivity.Statements
import Canon.Cluster.Positivity.Proofs

example : type_of% @Cluster.clusterVariable_eq_sum_monomial_nat := @Cluster.clusterVariable_eq_sum_monomial_nat_proved
#print axioms Cluster.clusterVariable_eq_sum_monomial_nat_proved
