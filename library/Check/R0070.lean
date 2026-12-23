/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.Structure.Statements
import Canon.Skein.Structure.Proofs.Centre

example : type_of% @Skein.SkeinAlgebra.center_eq_adjoin := @Skein.SkeinAlgebra.center_eq_adjoin_proved
#print axioms Skein.SkeinAlgebra.center_eq_adjoin_proved
