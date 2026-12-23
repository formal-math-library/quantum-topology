/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ModularExtension.Statements
import Canon.ModularExtension.Proofs

example : type_of% @TensorCat.card_mext_eq_sixteen_of_nonempty := @TensorCat.card_mext_eq_sixteen_of_nonempty_proved
#print axioms TensorCat.card_mext_eq_sixteen_of_nonempty_proved
