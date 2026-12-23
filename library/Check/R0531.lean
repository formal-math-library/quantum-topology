/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.KirbyMelvin.Statements
import Canon.WRT.KirbyMelvin.Proofs.SpinSum

example : type_of% @WRT.isKirbyMelvinValue_four_iff_eq_sum_rokhlin := @WRT.isKirbyMelvinValue_four_iff_eq_sum_rokhlin_proved
#print axioms WRT.isKirbyMelvinValue_four_iff_eq_sum_rokhlin_proved
