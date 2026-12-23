/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.StateIntegral.Statements
import Canon.StateIntegral.Proofs.Evaluation

example : type_of% @StateIntegral.value_rational := @StateIntegral.value_rational_proved
#print axioms StateIntegral.value_rational_proved
