/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Picard.Statements
import Canon.TensorCat.Picard.Proofs

example : type_of% @TensorCat.picard_equivalent_braidedAutGroupoid := @TensorCat.picard_equivalent_braidedAutGroupoid_proved
#print axioms TensorCat.picard_equivalent_braidedAutGroupoid_proved
