/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Statements
import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.Quasitriangular

example : type_of% @CategoryTheory.Centralizer.isRMatrix_rMatrix := @CategoryTheory.Centralizer.isRMatrix_rMatrix_proved
#print axioms CategoryTheory.Centralizer.isRMatrix_rMatrix_proved
