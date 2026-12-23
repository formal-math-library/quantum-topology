/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.SymplecticKhovanov.Invariant.Statements
import Canon.SymplecticKhovanov.Invariant.Proofs.AbouzaidSmith

example : type_of% @SymplecticKhovanov.abouzaidSmith_khovanov_charZero := @SymplecticKhovanov.abouzaidSmith_khovanov_charZero_proved
#print axioms SymplecticKhovanov.abouzaidSmith_khovanov_charZero_proved
