/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotFloer.TorsionCobordism.Statements
import Canon.KnotFloer.TorsionCobordism.Proofs.RibbonDistance

example : type_of% @KnotFloer.torsionDistance_le_ribbonDistance := @KnotFloer.torsionDistance_le_ribbonDistance_proved
#print axioms KnotFloer.torsionDistance_le_ribbonDistance_proved
