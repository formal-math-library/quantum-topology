/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.HigherCentralCharge.Statements
import Canon.TensorCat.HigherCentralCharge.Proofs.Galois

example : type_of% @TensorCat.higherCentralCharge_eq_signature_mul := @TensorCat.higherCentralCharge_eq_signature_mul_proved
#print axioms TensorCat.higherCentralCharge_eq_signature_mul_proved
