/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.Structure.Statements
import Canon.Skein.Structure.Proofs

example : type_of% @Skein.SkeinAlgebra.finiteType := @Skein.SkeinAlgebra.finiteType_proved
#print axioms Skein.SkeinAlgebra.finiteType_proved
