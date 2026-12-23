/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Topology.ThreeManifold.SmoothUniqueness.Statements
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs.Isotopy

example : type_of% @Manifold3.munkresWhitehead_exists_isotopic_diffeomorph := @Manifold3.munkresWhitehead_exists_isotopic_diffeomorph_proved
#print axioms Manifold3.munkresWhitehead_exists_isotopic_diffeomorph_proved
