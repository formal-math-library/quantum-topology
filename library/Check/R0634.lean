/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Cluster.SemifieldSeed.Statements
import Canon.Cluster.SemifieldSeed.Proofs.FiniteType

example : type_of% @Cluster.cartanKillingType_wellDefined_and_surjective := @Cluster.cartanKillingType_wellDefined_and_surjective_proved
#print axioms Cluster.cartanKillingType_wellDefined_and_surjective_proved
