/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TopManifold.PrimeDecomposition.Statements
import Canon.TopManifold.PrimeDecomposition.Proofs.Uniqueness

example : type_of% @TopManifold.isIteratedConnectedSum_unique := @TopManifold.isIteratedConnectedSum_unique_proved
#print axioms TopManifold.isIteratedConnectedSum_unique_proved
