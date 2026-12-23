/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.PlanarAlgebra.GraphPlanarAlgebra.Statements
import Canon.PlanarAlgebra.GraphPlanarAlgebra.Proofs.StateSum

example : type_of% @BipartiteMultigraph.planarAlgebra_isPlanarStarAlgebra := @BipartiteMultigraph.planarAlgebra_isPlanarStarAlgebra_proved
#print axioms BipartiteMultigraph.planarAlgebra_isPlanarStarAlgebra_proved
