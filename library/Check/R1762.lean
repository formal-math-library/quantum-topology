/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LanglandsStatement.HeckeFunctorsAct.Statements
import Canon.LanglandsStatement.HeckeFunctorsAct.Proofs

example : type_of% @LanglandsStatement.hecke_functors_act := @LanglandsStatement.hecke_functors_act_proved
#print axioms LanglandsStatement.hecke_functors_act_proved
