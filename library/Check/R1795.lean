/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LanglandsStatement.SatakeFibreFunctor.Statements
import Canon.LanglandsStatement.SatakeFibreFunctor.Proofs

example : type_of% @LanglandsStatement.satake_fibre_functor := @LanglandsStatement.satake_fibre_functor_proved
#print axioms LanglandsStatement.satake_fibre_functor_proved
