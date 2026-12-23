/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LanglandsStatement.SatakeWeightFunctors.Statements
import Canon.LanglandsStatement.SatakeWeightFunctors.Proofs

example : type_of% @LanglandsStatement.satake_weight_functors := @LanglandsStatement.satake_weight_functors_proved
#print axioms LanglandsStatement.satake_weight_functors_proved
