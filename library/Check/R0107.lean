/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.TorusCenter.Statements
import Canon.Skein.TorusCenter.Proofs

example : type_of% @Skein.center_skeinAlgebra_torus_puncturedTorus := @Skein.center_skeinAlgebra_torus_puncturedTorus_proved
#print axioms Skein.center_skeinAlgebra_torus_puncturedTorus_proved
