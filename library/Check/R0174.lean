/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tangle.Diagram.Statements
import Canon.Tangle.Diagram.Proofs

example : type_of% @TangleB.isotopic_iff_chain_of_moves := @TangleB.isotopic_iff_chain_of_moves_proved
#print axioms TangleB.isotopic_iff_chain_of_moves_proved
