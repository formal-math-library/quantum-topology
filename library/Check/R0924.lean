/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.SemisimpleFrobenius.Statements
import Canon.QuantumGroup.SemisimpleFrobenius.Proofs.Dimension

example : type_of% @QuantumGroup.CartanDatum.finrank_reducedSmallQuantumGroup := @QuantumGroup.CartanDatum.finrank_reducedSmallQuantumGroup_proved
#print axioms QuantumGroup.CartanDatum.finrank_reducedSmallQuantumGroup_proved
