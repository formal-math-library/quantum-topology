/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tangle.Higher.Evaluation.Statements
import Canon.Tangle.Higher.Evaluation.Proofs

example : type_of% @HigherTangle.exists_isKMonoidal_and_isWeakEquivalence_evalAt_point := @HigherTangle.exists_isKMonoidal_and_isWeakEquivalence_evalAt_point_proved
#print axioms HigherTangle.exists_isKMonoidal_and_isWeakEquivalence_evalAt_point_proved
