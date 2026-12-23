/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LanglandsStatement.LocalSystem.Statements
import Canon.LanglandsStatement.LocalSystem.Proofs

example : type_of% @LanglandsStatement.localSystems_geometry := @LanglandsStatement.localSystems_geometry_proved
#print axioms LanglandsStatement.localSystems_geometry_proved
