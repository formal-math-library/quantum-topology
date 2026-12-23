/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LanglandsStatement.LanglandsFunctor.Statements
import Canon.LanglandsStatement.LanglandsFunctor.Proofs.CoarseFunctor

example : type_of% @LanglandsStatement.coarseFunctor := @LanglandsStatement.coarseFunctor_proved
#print axioms LanglandsStatement.coarseFunctor_proved
