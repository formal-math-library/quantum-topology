/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumRep.AMU.Statements
import Canon.QuantumRep.AMU.Proofs.InfiniteFamily

example : type_of% @QuantumRep.exists_infinite_pseudoAnosov_infinite_order := @QuantumRep.exists_infinite_pseudoAnosov_infinite_order_proved
#print axioms QuantumRep.exists_infinite_pseudoAnosov_infinite_order_proved
