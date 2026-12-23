/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kirby.Statements
import Canon.Kirby.Proofs.FennRourke

example : type_of% @Kirby.exists_homeomorphPreserves_iff_fennRourkeEquivalent := @Kirby.exists_homeomorphPreserves_iff_fennRourkeEquivalent_proved
#print axioms Kirby.exists_homeomorphPreserves_iff_fennRourkeEquivalent_proved
