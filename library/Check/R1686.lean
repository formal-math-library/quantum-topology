/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.HeegaardFloer.Conjugation.Statements
import Canon.HeegaardFloer.Conjugation.Proofs.WellDefined

example : type_of% @FloerAnalysis.conjugationMap_wellDefined := @FloerAnalysis.conjugationMap_wellDefined_proved
#print axioms FloerAnalysis.conjugationMap_wellDefined_proved
