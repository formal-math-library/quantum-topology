/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Burnside.Statements
import Canon.TensorCat.Burnside.Proofs

example : type_of% @TensorCat.isSolvable_of_FPdimCat_eq_prime_pow_mul_prime_pow := @TensorCat.isSolvable_of_FPdimCat_eq_prime_pow_mul_prime_pow_proved
#print axioms TensorCat.isSolvable_of_FPdimCat_eq_prime_pow_mul_prime_pow_proved
