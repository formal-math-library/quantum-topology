/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.Spectrum.Statements
import Canon.Khovanov.Spectrum.Proofs.TorusKnot

example : type_of% @KhovanovB.exists_sq_two_ne_zero_torusKnot_three_four := @KhovanovB.exists_sq_two_ne_zero_torusKnot_three_four_proved
#print axioms KhovanovB.exists_sq_two_ne_zero_torusKnot_three_four_proved
