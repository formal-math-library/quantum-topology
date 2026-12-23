/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.TC.Dualizable.Statements
import Canon.TensorCat.TC.Dualizable.Proofs.Multifusion

example : type_of% @TensorCat.FinTensorCat.nonempty_fullDualizability_iff_isMultifusion := @TensorCat.FinTensorCat.nonempty_fullDualizability_iff_isMultifusion_proved
#print axioms TensorCat.FinTensorCat.nonempty_fullDualizability_iff_isMultifusion_proved
