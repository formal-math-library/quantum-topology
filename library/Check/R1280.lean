/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Gauge.NahmPole.Statements
import Canon.Gauge.NahmPole.Proofs.Elliptic

example : type_of% @KapustinWitten.nahm_pole_elliptic := @KapustinWitten.nahm_pole_elliptic_proved
#print axioms KapustinWitten.nahm_pole_elliptic_proved
