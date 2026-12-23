/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.HeegaardFloer.CorrectionTerm.Statements
import Canon.HeegaardFloer.CorrectionTerm.Proofs

example : type_of% @FloerAnalysis.correctionTerm_wellDefined := @FloerAnalysis.correctionTerm_wellDefined_proved
#print axioms FloerAnalysis.correctionTerm_wellDefined_proved
