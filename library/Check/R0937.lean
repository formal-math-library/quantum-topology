/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.CassonGordon.Statements
import Canon.Manifold3.CassonGordon.Proofs

example : type_of% @Manifold3.exists_incompressible_of_weaklyReducible := @Manifold3.exists_incompressible_of_weaklyReducible_proved
#print axioms Manifold3.exists_incompressible_of_weaklyReducible_proved
