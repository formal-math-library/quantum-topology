/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.ChebyshevFrobenius.Statements
import Canon.Skein.ChebyshevFrobenius.Proofs.Transparency

example : type_of% @Skein.threadUnion_chebyshev_signTransparent := @Skein.threadUnion_chebyshev_signTransparent_proved
#print axioms Skein.threadUnion_chebyshev_signTransparent_proved
