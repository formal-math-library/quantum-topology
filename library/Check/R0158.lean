/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.BurnsideBraided.Statements
import Canon.TensorCat.BurnsideBraided.Proofs

example : type_of% @TensorCat.exists_isInvertible_not_iso_unit_of_isNondegenerate := @TensorCat.exists_isInvertible_not_iso_unit_of_isNondegenerate_proved
#print axioms TensorCat.exists_isInvertible_not_iso_unit_of_isNondegenerate_proved
