/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.TC.Dualizable.Statements
import Canon.TensorCat.TC.Dualizable.Proofs

example : type_of% @TensorCat.FinTensorCat.nonempty_fullDualizability_of_isSeparable := @TensorCat.FinTensorCat.nonempty_fullDualizability_of_isSeparable_proved
#print axioms TensorCat.FinTensorCat.nonempty_fullDualizability_of_isSeparable_proved
