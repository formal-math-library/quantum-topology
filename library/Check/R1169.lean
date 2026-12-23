/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.GoldmanTuraev.Statements
import Canon.GoldmanTuraev.Proofs

example : type_of% @GoldmanTuraev.associator_homomorphicExpansion := @GoldmanTuraev.associator_homomorphicExpansion_proved
#print axioms GoldmanTuraev.associator_homomorphicExpansion_proved
