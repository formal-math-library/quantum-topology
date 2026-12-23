/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.SymplecticKhovanov.Invariant.Statements
import Canon.SymplecticKhovanov.Invariant.Proofs

example : type_of% @SymplecticKhovanov.seidelSmith_isLinkInvariant := @SymplecticKhovanov.seidelSmith_isLinkInvariant_proved
#print axioms SymplecticKhovanov.seidelSmith_isLinkInvariant_proved
