/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.UnicityB.Statements
import Canon.Skein.UnicityB.Proofs.AlmostAzumaya

example : type_of% @Skein.SkeinAlgebra.unicity_of_isAffineAlmostAzumaya := @Skein.SkeinAlgebra.unicity_of_isAffineAlmostAzumaya_proved
#print axioms Skein.SkeinAlgebra.unicity_of_isAffineAlmostAzumaya_proved
