/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.GaussDiagram.States.Statements
import Canon.GaussDiagram.States.Proofs

example : type_of% @GaussDiagramB.jones_eq_sum_states := @GaussDiagramB.jones_eq_sum_states_proved
#print axioms GaussDiagramB.jones_eq_sum_states_proved
