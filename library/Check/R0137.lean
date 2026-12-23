/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kirby.Statements
import Canon.Kirby.Proofs.Kirby

example : type_of% @Kirby.exists_homeomorphPreserves_iff_equivalent := @Kirby.exists_homeomorphPreserves_iff_equivalent_proved
#print axioms Kirby.exists_homeomorphPreserves_iff_equivalent_proved
