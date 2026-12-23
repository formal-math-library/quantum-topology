/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FiniteGauge.PartitionFunction.Statements
import Canon.FiniteGauge.PartitionFunction.Proofs

example : type_of% @FiniteGauge.partitionFunction_eq_card_monoidHom_div_card := @FiniteGauge.partitionFunction_eq_card_monoidHom_div_card_proved
#print axioms FiniteGauge.partitionFunction_eq_card_monoidHom_div_card_proved
