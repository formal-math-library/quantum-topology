/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ModularExtension.Statements
import Canon.ModularExtension.Proofs.SixteenFoldWay

example : type_of% @TensorCat.card_mext_eq_sixteen := @TensorCat.card_mext_eq_sixteen_proved
#print axioms TensorCat.card_mext_eq_sixteen_proved
