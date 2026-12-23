/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.AlgebraicConcordanceGroup.Statements
import Canon.Knot.AlgebraicConcordanceGroup.Proofs

example : type_of% @Knot.nonempty_algebraicConcordanceGroup_addEquiv := @Knot.nonempty_algebraicConcordanceGroup_addEquiv_proved
#print axioms Knot.nonempty_algebraicConcordanceGroup_addEquiv_proved
