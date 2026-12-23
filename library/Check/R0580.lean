/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FiniteGauge.StateSum.Statements
import Canon.FiniteGauge.StateSum.Proofs

example : type_of% @FiniteGauge.dijkgraafWitten_eq_twistedPartitionFunction := @FiniteGauge.dijkgraafWitten_eq_twistedPartitionFunction_proved
#print axioms FiniteGauge.dijkgraafWitten_eq_twistedPartitionFunction_proved
