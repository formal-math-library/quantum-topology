/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.GaussDiagram.Formula.Statements
import Canon.GaussDiagram.Formula.Proofs

example : type_of% @GaussDiagramFormula.gaussDiagram_pairing_longKnot := @GaussDiagramFormula.gaussDiagram_pairing_longKnot_proved
#print axioms GaussDiagramFormula.gaussDiagram_pairing_longKnot_proved
