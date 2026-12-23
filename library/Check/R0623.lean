/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.ChebyshevFrobenius.Statements
import Canon.Skein.ChebyshevFrobenius.Proofs.Surface

example : type_of% @Skein.SkeinAlgebra.chebyshevFrobenius_eq_bonahonWong := @Skein.SkeinAlgebra.chebyshevFrobenius_eq_bonahonWong_proved
#print axioms Skein.SkeinAlgebra.chebyshevFrobenius_eq_bonahonWong_proved
