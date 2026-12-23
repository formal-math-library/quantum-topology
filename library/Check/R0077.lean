/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.UnicityB.Statements
import Canon.Skein.UnicityB.Proofs.Unicity

example : type_of% @Skein.SkeinAlgebra.unicity := @Skein.SkeinAlgebra.unicity_proved
#print axioms Skein.SkeinAlgebra.unicity_proved
