/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.BorderedKnot.Statements
import Canon.BorderedKnot.Proofs

example : type_of% @BorderedKnot.kauffmanStateComplex_assembled := @BorderedKnot.kauffmanStateComplex_assembled_proved
#print axioms BorderedKnot.kauffmanStateComplex_assembled_proved
