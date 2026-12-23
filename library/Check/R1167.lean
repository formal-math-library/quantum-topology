/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.GoldmanTuraev.Statements
import Canon.GoldmanTuraev.Proofs

example : type_of% @GoldmanTuraev.exists_homomorphicExpansion := @GoldmanTuraev.exists_homomorphicExpansion_proved
#print axioms GoldmanTuraev.exists_homomorphicExpansion_proved
