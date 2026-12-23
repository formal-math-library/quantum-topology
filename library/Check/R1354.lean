/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.StateIntegral.Asymptotics.Statements
import Canon.StateIntegral.Asymptotics.Proofs

example : type_of% @StateIntegral.figureEight_volume_asymptotics := @StateIntegral.figureEight_volume_asymptotics_proved
#print axioms StateIntegral.figureEight_volume_asymptotics_proved
