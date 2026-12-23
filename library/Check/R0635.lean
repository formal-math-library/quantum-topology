/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Statements
import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.Existence

example : type_of% @CategoryTheory.Centralizer.exists_unique_structure_isHopfMonad := @CategoryTheory.Centralizer.exists_unique_structure_isHopfMonad_proved
#print axioms CategoryTheory.Centralizer.exists_unique_structure_isHopfMonad_proved
