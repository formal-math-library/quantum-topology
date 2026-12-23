/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.KKTInvariant.Statements
import Canon.Manifold3.KKTInvariant.Proofs.Universality

example : type_of% @Manifold3.kktInvariant_universal := @Manifold3.kktInvariant_universal_proved
#print axioms Manifold3.kktInvariant_universal_proved
