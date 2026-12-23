/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kontsevich.Universality.Statements
import Canon.Kontsevich.Universality.Proofs

example : type_of% @Kontsevich.exists_finalIntegral_degree_isSymbol := @Kontsevich.exists_finalIntegral_degree_isSymbol_proved
#print axioms Kontsevich.exists_finalIntegral_degree_isSymbol_proved
