/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LanglandsStatement.LanglandsFunctor.Statements
import Canon.LanglandsStatement.LanglandsFunctor.Proofs

example : type_of% @LanglandsStatement.langlandsForTori := @LanglandsStatement.langlandsForTori_proved
#print axioms LanglandsStatement.langlandsForTori_proved
