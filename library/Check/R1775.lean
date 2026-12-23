/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LanglandsStatement.LanglandsFunctor.Statements
import Canon.LanglandsStatement.LanglandsFunctor.Proofs.MainEquivalence

example : type_of% @LanglandsStatement.mainEquivalence := @LanglandsStatement.mainEquivalence_proved
#print axioms LanglandsStatement.mainEquivalence_proved
