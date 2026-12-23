/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Geometry.SkeinCount.Scheme.Statements
import Canon.Geometry.SkeinCount.Scheme.Proofs

example : type_of% @SkeinsOnBranes.skeinCount_knotLagrangian_invariant := @SkeinsOnBranes.skeinCount_knotLagrangian_invariant_proved
#print axioms SkeinsOnBranes.skeinCount_knotLagrangian_invariant_proved
