/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.Splitting.Statements
import Canon.Skein.Splitting.Proofs.SplittingHomomorphism

example : type_of% @Skein.splitting_homomorphism := @Skein.splitting_homomorphism_proved
#print axioms Skein.splitting_homomorphism_proved
