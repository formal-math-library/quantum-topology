/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.SphereTheorem.Statements
import Canon.Manifold3.SphereTheorem.Proofs

example : type_of% @Manifold3.sphere_theorem := @Manifold3.sphere_theorem_proved
#print axioms Manifold3.sphere_theorem_proved
