/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumRep.AsymptoticFaithfulness.Statements
import Canon.QuantumRep.AsymptoticFaithfulness.Proofs

example : type_of% @QuantumRep.asymptotic_faithfulness := @QuantumRep.asymptotic_faithfulness_proved
#print axioms QuantumRep.asymptotic_faithfulness_proved
