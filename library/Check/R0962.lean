/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.CentreFunctor.Nondegenerate.Statements
import Canon.TensorCat.CentreFunctor.Nondegenerate.Proofs

example : type_of% @TensorCat.drinfeldCenter_isFusion_and_hasTrivialMugerCenter := @TensorCat.drinfeldCenter_isFusion_and_hasTrivialMugerCenter_proved
#print axioms TensorCat.drinfeldCenter_isFusion_and_hasTrivialMugerCenter_proved
