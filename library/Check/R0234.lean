/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.TC.Presentation.Statements
import Canon.TensorCat.TC.Presentation.Proofs.FramedFieldTheory

example : type_of% @TensorCat.exists_framed_fieldTheory := @TensorCat.exists_framed_fieldTheory_proved
#print axioms TensorCat.exists_framed_fieldTheory_proved
