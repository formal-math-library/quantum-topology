/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Algebra.Lie.Bialgebra.Quantization.Statements
import Canon.Algebra.Lie.Bialgebra.Quantization.Proofs

example : type_of% @LieBialgebra.exists_isQuantization := @LieBialgebra.exists_isQuantization_proved
#print axioms LieBialgebra.exists_isQuantization_proved
