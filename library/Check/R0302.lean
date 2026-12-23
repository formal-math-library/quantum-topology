/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tangle.Higher.Monoidal.Statements
import Canon.Tangle.Higher.Monoidal.Proofs

example : type_of% @HigherTangle.isWeakEquivalence_evalAt_point := @HigherTangle.isWeakEquivalence_evalAt_point_proved
#print axioms HigherTangle.isWeakEquivalence_evalAt_point_proved
