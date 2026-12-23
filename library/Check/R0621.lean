/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.ChebyshevFrobenius.Statements
import Canon.Skein.ChebyshevFrobenius.Proofs.WellDefined

example : type_of% @Skein.SkeinModule.existsUnique_isChebyshevFrobenius := @Skein.SkeinModule.existsUnique_isChebyshevFrobenius_proved
#print axioms Skein.SkeinModule.existsUnique_isChebyshevFrobenius_proved
