/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LanglandsStatement.RankOne.Statements
import Canon.LanglandsStatement.RankOne.Proofs

example : type_of% @LanglandsStatement.fourierTransform_rankOne := @LanglandsStatement.fourierTransform_rankOne_proved
#print axioms LanglandsStatement.fourierTransform_rankOne_proved
