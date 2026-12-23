/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.PlanarAlgebra.GraphPlanarAlgebra.Statements
import Canon.PlanarAlgebra.GraphPlanarAlgebra.Proofs.PrincipalGraph

example : type_of% @ShadedPlanar.principalGraph_of_finiteDepth := @ShadedPlanar.principalGraph_of_finiteDepth_proved
#print axioms ShadedPlanar.principalGraph_of_finiteDepth_proved
