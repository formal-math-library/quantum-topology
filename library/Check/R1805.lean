/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ClassicalLanglands.SquareRootDet.Statements
import Canon.ClassicalLanglands.SquareRootDet.Proofs

example : type_of% @ClassicalLanglands.squareRoot_determinant_bun := @ClassicalLanglands.squareRoot_determinant_bun_proved
#print axioms ClassicalLanglands.squareRoot_determinant_bun_proved
