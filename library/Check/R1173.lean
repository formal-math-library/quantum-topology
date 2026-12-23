/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.TorusBundle.Statements
import Canon.Manifold3.TorusBundle.Proofs.CongruenceConjugate

example : type_of% @Manifold3.isInvariant_torusBundle_eq_of_rademacherPsi_eq := @Manifold3.isInvariant_torusBundle_eq_of_rademacherPsi_eq_proved
#print axioms Manifold3.isInvariant_torusBundle_eq_of_rademacherPsi_eq_proved
