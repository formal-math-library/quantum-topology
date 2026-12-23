/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.TorusThreaded.Statements
import Canon.Skein.TorusThreaded.Proofs

example : type_of% @Skein.torusThreaded_mul_torusThreaded := @Skein.torusThreaded_mul_torusThreaded_proved
#print axioms Skein.torusThreaded_mul_torusThreaded_proved
