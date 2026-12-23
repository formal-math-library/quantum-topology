/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.KauffmanQuantization.Statements
import Canon.Skein.KauffmanQuantization.Proofs

example : type_of% @Skein.kauffmanSkeinAlgebra_quantization := @Skein.kauffmanSkeinAlgebra_quantization_proved
#print axioms Skein.kauffmanSkeinAlgebra_quantization_proved
