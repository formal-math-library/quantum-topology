/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LanglandsStatement.SatakeTorus.Statements
import Canon.LanglandsStatement.SatakeTorus.Proofs

example : type_of% @LanglandsStatement.satake_for_a_torus := @LanglandsStatement.satake_for_a_torus_proved
#print axioms LanglandsStatement.satake_for_a_torus_proved
