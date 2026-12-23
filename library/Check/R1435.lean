/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Topology.ThreeManifold.Moise.Statements
import Canon.Topology.ThreeManifold.Moise.Proofs

example : type_of% @Manifold3.smoothability := @Manifold3.smoothability_proved
#print axioms Manifold3.smoothability_proved
