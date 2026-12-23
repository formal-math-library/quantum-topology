/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.Small.Statements
import Canon.Manifold3.Small.Proofs

example : type_of% @Manifold3.finite_skeinModule_of_isSmall := @Manifold3.finite_skeinModule_of_isSmall_proved
#print axioms Manifold3.finite_skeinModule_of_isSmall_proved
