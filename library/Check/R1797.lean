/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LanglandsStatement.SatakeFunctor.Statements
import Canon.LanglandsStatement.SatakeFunctor.Proofs

example : type_of% @LanglandsStatement.satakeFunctor_exists := @LanglandsStatement.satakeFunctor_exists_proved
#print axioms LanglandsStatement.satakeFunctor_exists_proved
