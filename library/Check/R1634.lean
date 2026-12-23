/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotFloer.Tau.Statements
import Canon.KnotFloer.Tau.Proofs.FourBallGenus

example : type_of% @KnotFloer.abs_tau_le_fourBallGenus := @KnotFloer.abs_tau_le_fourBallGenus_proved
#print axioms KnotFloer.abs_tau_le_fourBallGenus_proved
