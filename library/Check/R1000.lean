/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.CurveGraph.Statements
import Canon.Surface.CurveGraph.Proofs.SlimHyperbolic

example : type_of% @Surface.curveGraph_isSlimHyperbolic := @Surface.curveGraph_isSlimHyperbolic_proved
#print axioms Surface.curveGraph_isSlimHyperbolic_proved
