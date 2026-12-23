/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.AlexanderNorm.Statements
import Canon.Manifold3.AlexanderNorm.Proofs.RankTwo

example : type_of% @Manifold3.alexanderNorm_le_thurstonSeminorm := @Manifold3.alexanderNorm_le_thurstonSeminorm_proved
#print axioms Manifold3.alexanderNorm_le_thurstonSeminorm_proved
