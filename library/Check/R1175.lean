/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.TorusBundle.Statements
import Canon.Manifold3.TorusBundle.Proofs.InfinitePairs

example : type_of% @Manifold3.exists_infinite_torusBundle_pairs_isInvariant_eq := @Manifold3.exists_infinite_torusBundle_pairs_isInvariant_eq_proved
#print axioms Manifold3.exists_infinite_torusBundle_pairs_isInvariant_eq_proved
