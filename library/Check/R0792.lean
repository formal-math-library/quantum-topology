/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.WaldhausenSphere.Statements
import Canon.Manifold3.WaldhausenSphere.Proofs.Standard

example : type_of% @Manifold3.exists_isStandardHeegaardSplitting := @Manifold3.exists_isStandardHeegaardSplitting_proved
#print axioms Manifold3.exists_isStandardHeegaardSplitting_proved
