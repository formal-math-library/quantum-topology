/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.TorusDecomposition.Statements
import Canon.Manifold3.TorusDecomposition.Proofs.Minimal

example : type_of% @Manifold3.exists_isTorusDecomposition_minimal := @Manifold3.exists_isTorusDecomposition_minimal_proved
#print axioms Manifold3.exists_isTorusDecomposition_minimal_proved
