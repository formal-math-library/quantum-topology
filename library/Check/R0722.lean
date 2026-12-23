/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.GaussDiagram.Formula.Statements
import Canon.GaussDiagram.Formula.Proofs.Goussarov

example : type_of% @GaussDiagramFormula.exists_pairing_eq_of_isVassilievOfOrderLE := @GaussDiagramFormula.exists_pairing_eq_of_isVassilievOfOrderLE_proved
#print axioms GaussDiagramFormula.exists_pairing_eq_of_isVassilievOfOrderLE_proved
