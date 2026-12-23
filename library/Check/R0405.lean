/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kontsevich.Normalized.Statements
import Canon.Kontsevich.Normalized.Proofs.Rationality

example : type_of% @Kontsevich.normalizedIntegral_isRational := @Kontsevich.normalizedIntegral_isRational_proved
#print axioms Kontsevich.normalizedIntegral_isRational_proved
