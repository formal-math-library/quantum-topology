/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.Hierarchy.Statements
import Canon.Manifold3.Hierarchy.Proofs

example : type_of% @Manifold3.exists_algorithm_hierarchy := @Manifold3.exists_algorithm_hierarchy_proved
#print axioms Manifold3.exists_algorithm_hierarchy_proved
