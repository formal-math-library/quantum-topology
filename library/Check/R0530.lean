/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.LinkingForm.Statements
import Canon.WRT.LinkingForm.Proofs

example : type_of% @WRT.isKirbyMelvinValue_three := @WRT.isKirbyMelvinValue_three_proved
#print axioms WRT.isKirbyMelvinValue_three_proved
