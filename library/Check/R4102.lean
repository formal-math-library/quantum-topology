/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FurtherTheorems.TorsionDistance.Statements
import Canon.FurtherTheorems.TorsionDistance.Proofs

example : type_of% @FurtherTheorems.TorsionDistance.torsionDistance_le_ribbonDistance := @FurtherTheorems.TorsionDistance.torsionDistance_le_ribbonDistance_proved
#print axioms FurtherTheorems.TorsionDistance.torsionDistance_le_ribbonDistance_proved
