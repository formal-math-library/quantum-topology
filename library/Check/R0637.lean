/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Statements
import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.CentreIso

example : type_of% @CategoryTheory.Centralizer.center_isomorphic_modules := @CategoryTheory.Centralizer.center_isomorphic_modules_proved
#print axioms CategoryTheory.Centralizer.center_isomorphic_modules_proved
