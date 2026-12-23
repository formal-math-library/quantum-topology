/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.PrimeDecomposition.Statements
import Canon.Knot.PrimeDecomposition.Proofs

example : type_of% @Knot.exists_unique_prime_decomposition := @Knot.exists_unique_prime_decomposition_proved
#print axioms Knot.exists_unique_prime_decomposition_proved
