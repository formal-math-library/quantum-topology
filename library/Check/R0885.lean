/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Artin.Statements
import Canon.Braid.Artin.Proofs

example : type_of% @Braid.unorderedConfigurationSpace_isEilenbergMacLane := @Braid.unorderedConfigurationSpace_isEilenbergMacLane_proved
#print axioms Braid.unorderedConfigurationSpace_isEilenbergMacLane_proved
