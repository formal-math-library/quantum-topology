/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.Splitting.Statements
import Canon.Skein.Splitting.Proofs

example : type_of% @Skein.triangular_decomposition := @Skein.triangular_decomposition_proved
#print axioms Skein.triangular_decomposition_proved
