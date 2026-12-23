/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.ThurstonSeminorm.Statements
import Canon.Manifold3.ThurstonSeminorm.Proofs.FibredFaces

example : type_of% @Manifold3.fibredFaces_thurstonNormBall := @Manifold3.fibredFaces_thurstonNormBall_proved
#print axioms Manifold3.fibredFaces_thurstonNormBall_proved
