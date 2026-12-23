/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TopManifold.PrimeDecomposition.Statements
import Canon.TopManifold.PrimeDecomposition.Proofs.Existence

example : type_of% @TopManifold.exists_isIteratedConnectedSum_isPrime := @TopManifold.exists_isIteratedConnectedSum_isPrime_proved
#print axioms TopManifold.exists_isIteratedConnectedSum_isPrime_proved
