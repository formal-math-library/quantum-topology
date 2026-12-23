/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.TorusCapping.Statements
import Canon.Skein.TorusCapping.Proofs

example : type_of% @Skein.skeinAlgebra_torus_quotient_puncturedTorus := @Skein.skeinAlgebra_torus_quotient_puncturedTorus_proved
#print axioms Skein.skeinAlgebra_torus_quotient_puncturedTorus_proved
