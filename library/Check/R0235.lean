/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.TC.Dualizable.Statements
import Canon.TensorCat.TC.Dualizable.Proofs.TwoDualizable

example : type_of% @TensorCat.FinTensorCat.isEmpty_fullDualizability_and_nonempty_twoDualizability := @TensorCat.FinTensorCat.isEmpty_fullDualizability_and_nonempty_twoDualizability_proved
#print axioms TensorCat.FinTensorCat.isEmpty_fullDualizability_and_nonempty_twoDualizability_proved
