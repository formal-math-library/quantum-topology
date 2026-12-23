/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.MasbaumReid.Statements
import Canon.Surface.MasbaumReid.Proofs.Surjective

example : type_of% @Surface.exists_infinite_surjective_projectiveSpecialLinearGroup := @Surface.exists_infinite_surjective_projectiveSpecialLinearGroup_proved
#print axioms Surface.exists_infinite_surjective_projectiveSpecialLinearGroup_proved
