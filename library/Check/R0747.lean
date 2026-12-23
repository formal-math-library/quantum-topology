/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.ThurstonSeminorm.Statements
import Canon.Manifold3.ThurstonSeminorm.Proofs.Seminorm

example : type_of% @Manifold3.thurstonNormBall_rational_polyhedron := @Manifold3.thurstonNormBall_rational_polyhedron_proved
#print axioms Manifold3.thurstonNormBall_rational_polyhedron_proved
