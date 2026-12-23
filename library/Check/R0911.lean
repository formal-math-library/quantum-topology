/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.KneserHaken.Statements
import Canon.Manifold3.KneserHaken.Proofs

example : type_of% @Manifold3.exists_bound_disjoint_spheres := @Manifold3.exists_bound_disjoint_spheres_proved
#print axioms Manifold3.exists_bound_disjoint_spheres_proved
