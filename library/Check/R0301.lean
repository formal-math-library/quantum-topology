/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tangle.Higher.Completion.Statements
import Canon.Tangle.Higher.Completion.Proofs

example : type_of% @HigherTangle.isWeakEquivalence_evOrigin := @HigherTangle.isWeakEquivalence_evOrigin_proved
#print axioms HigherTangle.isWeakEquivalence_evOrigin_proved
