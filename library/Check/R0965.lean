/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.CentreFunctor.FullyFaithful.Statements
import Canon.TensorCat.CentreFunctor.FullyFaithful.Proofs

example : type_of% @TensorCat.endBimodule_classes_bijective := @TensorCat.endBimodule_classes_bijective_proved
#print axioms TensorCat.endBimodule_classes_bijective_proved
