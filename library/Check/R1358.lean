/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Topology.PiecewiseLinear.Shadow.StateSum.Statements
import Canon.Topology.PiecewiseLinear.Shadow.StateSum.Proofs

example : type_of% @Geometry.SimplicialComplex.isInvariant_shadowStateSum := @Geometry.SimplicialComplex.isInvariant_shadowStateSum_proved
#print axioms Geometry.SimplicialComplex.isInvariant_shadowStateSum_proved
