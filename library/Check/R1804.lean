/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LanglandsStatement.SpectralLocalisation.Statements
import Canon.LanglandsStatement.SpectralLocalisation.Proofs

example : type_of% @LanglandsStatement.spectralLocalisation := @LanglandsStatement.spectralLocalisation_proved
#print axioms LanglandsStatement.spectralLocalisation_proved
