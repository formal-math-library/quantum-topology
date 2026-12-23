/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TopManifold.PrimeDecomposition.Statements
import Canon.TopManifold.PrimeDecomposition.Proofs.Irreducible

example : type_of% @TopManifold.isIrreducible_or_homeomorph_circle_prod_sphere_of_isPrime := @TopManifold.isIrreducible_or_homeomorph_circle_prod_sphere_of_isPrime_proved
#print axioms TopManifold.isIrreducible_or_homeomorph_circle_prod_sphere_of_isPrime_proved
