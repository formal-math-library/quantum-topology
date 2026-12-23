/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChainFactorization.GluingFormula.Statements
import Canon.ChainFactorization.GluingFormula.Proofs

example : type_of% @PLBlob.LocalRelations.gluingFormula := @PLBlob.LocalRelations.gluingFormula_proved
#print axioms PLBlob.LocalRelations.gluingFormula_proved
