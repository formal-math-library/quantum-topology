/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.AndersonMooreVafa.Statements
import Canon.TensorCat.AndersonMooreVafa.Proofs

example : type_of% @TensorCat.anderson_moore_vafa := @TensorCat.anderson_moore_vafa_proved
#print axioms TensorCat.anderson_moore_vafa_proved
