/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.KKTInvariant.Statements
import Canon.Manifold3.KKTInvariant.Proofs

example : type_of% @Manifold3.exists_kktAnomaly := @Manifold3.exists_kktAnomaly_proved
#print axioms Manifold3.exists_kktAnomaly_proved
