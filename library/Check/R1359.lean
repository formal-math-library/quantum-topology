/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FockRosly.Quantization.Statements
import Canon.FockRosly.Quantization.Proofs

example : type_of% @graphAlgebra_quantizes_fockRosly := @graphAlgebra_quantizes_fockRosly_proved
#print axioms graphAlgebra_quantizes_fockRosly_proved
