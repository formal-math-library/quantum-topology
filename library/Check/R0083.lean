/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.UnicityB.Statements
import Canon.Skein.UnicityB.Proofs

example : type_of% @Skein.SkeinAlgebra.finiteType_complex := @Skein.SkeinAlgebra.finiteType_complex_proved
#print axioms Skein.SkeinAlgebra.finiteType_complex_proved
