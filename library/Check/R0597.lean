/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.UniversalGrading.Statements
import Canon.TensorCat.UniversalGrading.Proofs.CharacterGroup

example : type_of% @TensorCat.universalGradingGroup_mulEquiv_characters_invertible := @TensorCat.universalGradingGroup_mulEquiv_characters_invertible_proved
#print axioms TensorCat.universalGradingGroup_mulEquiv_characters_invertible_proved
