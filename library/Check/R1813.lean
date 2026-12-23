/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LanglandsStatement.VacuumCoefficient.Statements
import Canon.LanglandsStatement.VacuumCoefficient.Proofs

example : type_of% @LanglandsStatement.vacuumCoefficient := @LanglandsStatement.vacuumCoefficient_proved
#print axioms LanglandsStatement.vacuumCoefficient_proved
