/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Arnold.Statements
import Canon.Braid.Arnold.Proofs.Comparison

example : type_of% @Braid.configurationSpace_isEilenbergMacLane := @Braid.configurationSpace_isEilenbergMacLane_proved
#print axioms Braid.configurationSpace_isEilenbergMacLane_proved
