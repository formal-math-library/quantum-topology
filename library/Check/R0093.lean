/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.CharacterRing.Statements
import Canon.Skein.CharacterRing.Proofs.Reduced

example : type_of% @Skein.isReduced_charRing_fundamentalGroup_surface := @Skein.isReduced_charRing_fundamentalGroup_surface_proved
#print axioms Skein.isReduced_charRing_fundamentalGroup_surface_proved
