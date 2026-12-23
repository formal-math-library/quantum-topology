/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.TorusDecomposition.Statements
import Canon.Manifold3.TorusDecomposition.Proofs

example : type_of% @Manifold3.exists_isTorusDecomposition := @Manifold3.exists_isTorusDecomposition_proved
#print axioms Manifold3.exists_isTorusDecomposition_proved
