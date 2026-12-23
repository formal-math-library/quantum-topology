/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FloerAnalysis.Naturality.Statements
import Canon.FloerAnalysis.Naturality.Proofs

example : type_of% @FloerAnalysis.heegaard_floer_naturality := @FloerAnalysis.heegaard_floer_naturality_proved
#print axioms FloerAnalysis.heegaard_floer_naturality_proved
