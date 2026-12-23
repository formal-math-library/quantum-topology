/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumRep.InfiniteImage.Statements
import Canon.QuantumRep.InfiniteImage.Proofs

example : type_of% @QuantumRep.infinite_range_rep_of_five_le := @QuantumRep.infinite_range_rep_of_five_le_proved
#print axioms QuantumRep.infinite_range_rep_of_five_le_proved
