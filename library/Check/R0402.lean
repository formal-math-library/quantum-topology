/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kontsevich.Universality.Statements
import Canon.Kontsevich.Universality.Proofs

example : type_of% @Kontsevich.finalIntegral_universal := @Kontsevich.finalIntegral_universal_proved
#print axioms Kontsevich.finalIntegral_universal_proved
