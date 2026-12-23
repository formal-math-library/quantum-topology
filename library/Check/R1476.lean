/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FockGoncharov.DonaldsonThomas.Statements
import Canon.FockGoncharov.DonaldsonThomas.Proofs.ThetaBasis

example : type_of% @FockGoncharov.thetaBasis_regularFunctions := @FockGoncharov.thetaBasis_regularFunctions_proved
#print axioms FockGoncharov.thetaBasis_regularFunctions_proved
