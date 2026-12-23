/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.TC.Presentation.Statements
import Canon.TensorCat.TC.Presentation.Proofs

example : type_of% @TensorCat.exists_tcPresentation := @TensorCat.exists_tcPresentation_proved
#print axioms TensorCat.exists_tcPresentation_proved
