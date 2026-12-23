/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Diagram.TuraevGenus.Statements
import Canon.Diagram.TuraevGenus.Proofs.GenusZero

example : type_of% @Diagram.PD.turaevGenus_eq_zero_iff := @Diagram.PD.turaevGenus_eq_zero_iff_proved
#print axioms Diagram.PD.turaevGenus_eq_zero_iff_proved
