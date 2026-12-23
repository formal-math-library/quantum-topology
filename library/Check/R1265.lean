/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FiniteTypeFoundations.ComplexVolume.Statements
import Canon.FiniteTypeFoundations.ComplexVolume.Proofs

example : type_of% @FiniteTypeFoundations.complexVolume_formula := @FiniteTypeFoundations.complexVolume_formula_proved
#print axioms FiniteTypeFoundations.complexVolume_formula_proved
