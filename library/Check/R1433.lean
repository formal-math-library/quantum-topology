/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Topology.ThreeManifold.Moise.Statements
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.ExistsTriangulation

example : type_of% @Manifold3.exists_triangulation := @Manifold3.exists_triangulation_proved
#print axioms Manifold3.exists_triangulation_proved
