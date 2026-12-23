/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LanglandsStatement.IndCohNilp.Statements
import Canon.LanglandsStatement.IndCohNilp.Proofs

example : type_of% @LanglandsStatement.indCoh_nilpotentSupport := @LanglandsStatement.indCoh_nilpotentSupport_proved
#print axioms LanglandsStatement.indCoh_nilpotentSupport_proved
