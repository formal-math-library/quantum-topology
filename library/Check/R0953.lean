/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.AlexanderNorm.Statements
import Canon.Manifold3.AlexanderNorm.Proofs.RankOne

example : type_of% @Manifold3.alexanderNorm_le_thurstonNormOfHom_add := @Manifold3.alexanderNorm_le_thurstonNormOfHom_add_proved
#print axioms Manifold3.alexanderNorm_le_thurstonNormOfHom_add_proved
