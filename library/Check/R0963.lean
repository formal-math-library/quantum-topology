/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.CentreFunctor.Closed.Statements
import Canon.TensorCat.CentreFunctor.Closed.Proofs

example : type_of% @TensorCat.oppositeEndBimodule_isClosed_and_isEquivalent := @TensorCat.oppositeEndBimodule_isClosed_and_isEquivalent_proved
#print axioms TensorCat.oppositeEndBimodule_isClosed_and_isEquivalent_proved
