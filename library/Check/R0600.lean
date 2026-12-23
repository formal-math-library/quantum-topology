/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Diagram.TuraevGenus.Statements
import Canon.Diagram.TuraevGenus.Proofs.BollobasRiordan

example : type_of% @Diagram.PD.unitCircleBracket_eq_bollobasRiordan := @Diagram.PD.unitCircleBracket_eq_bollobasRiordan_proved
#print axioms Diagram.PD.unitCircleBracket_eq_bollobasRiordan_proved
