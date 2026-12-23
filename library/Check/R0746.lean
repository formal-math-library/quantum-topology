/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.ThurstonSeminorm.Statements
import Canon.Manifold3.ThurstonSeminorm.Proofs.SeminormExists

example : type_of% @Manifold3.existsUnique_thurstonSeminorm := @Manifold3.existsUnique_thurstonSeminorm_proved
#print axioms Manifold3.existsUnique_thurstonSeminorm_proved
