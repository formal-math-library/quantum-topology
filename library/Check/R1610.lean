/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT.Statements
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT.Proofs.Uniqueness

example : type_of% @UnitalCohFT.rMatrix_unique_of_isSemisimple := @UnitalCohFT.rMatrix_unique_of_isSemisimple_proved
#print axioms UnitalCohFT.rMatrix_unique_of_isSemisimple_proved
