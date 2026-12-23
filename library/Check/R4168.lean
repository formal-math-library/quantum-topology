/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FurtherTheorems.TorresFormula.Statements
import Canon.FurtherTheorems.TorresFormula.Proofs

example : type_of% @FurtherTheorems.TorresFormula.torres_formula := @FurtherTheorems.TorresFormula.torres_formula_proved
#print axioms FurtherTheorems.TorresFormula.torres_formula_proved
