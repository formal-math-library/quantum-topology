/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Virtual.StableEquivalence.Statements
import Canon.Virtual.StableEquivalence.Proofs.Kuperberg

example : type_of% @Virtual.kuperberg_unique_irreducible_representative := @Virtual.kuperberg_unique_irreducible_representative_proved
#print axioms Virtual.kuperberg_unique_irreducible_representative_proved
