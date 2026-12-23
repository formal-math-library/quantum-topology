/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.CurveGraph.Statements
import Canon.Surface.CurveGraph.Proofs.UniformlyHyperbolic

example : type_of% @Surface.curveGraph_uniformly_hyperbolic := @Surface.curveGraph_uniformly_hyperbolic_proved
#print axioms Surface.curveGraph_uniformly_hyperbolic_proved
