/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.GradedExtension.Statements
import Canon.TensorCat.GradedExtension.Proofs

example : type_of% @TensorCat.exists_realisation_iff_pentagonDefect := @TensorCat.exists_realisation_iff_pentagonDefect_proved
#print axioms TensorCat.exists_realisation_iff_pentagonDefect_proved
