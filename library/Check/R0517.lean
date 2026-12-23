/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.PrTensor.Presentation.Statements
import Canon.PrTensor.Presentation.Proofs.TensBrTens

example : type_of% @PrTensor.exists_tens_isKDualizable_and_exists_brTens_isKDualizable := @PrTensor.exists_tens_isKDualizable_and_exists_brTens_isKDualizable_proved
#print axioms PrTensor.exists_tens_isKDualizable_and_exists_brTens_isKDualizable_proved
