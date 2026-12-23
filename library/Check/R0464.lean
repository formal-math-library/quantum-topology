/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kontsevich.GradedComponents.Statements
import Canon.Kontsevich.GradedComponents.Proofs

example : type_of% @Kontsevich.isVassilievOfOrderLE_finalIntegral := @Kontsevich.isVassilievOfOrderLE_finalIntegral_proved
#print axioms Kontsevich.isVassilievOfOrderLE_finalIntegral_proved
