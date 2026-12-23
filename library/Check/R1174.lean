/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.TorusBundle.Statements
import Canon.Manifold3.TorusBundle.Proofs.NotHomeomorphic

example : type_of% @Manifold3.not_nonempty_homeomorph_torusBundle_of_not_conj := @Manifold3.not_nonempty_homeomorph_torusBundle_of_not_conj_proved
#print axioms Manifold3.not_nonempty_homeomorph_torusBundle_of_not_conj_proved
