/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Grid.Complex.Statements
import Canon.Grid.Complex.Proofs

example : type_of% @Grid.Diagram.isFilteredComplex_differential := @Grid.Diagram.isFilteredComplex_differential_proved
#print axioms Grid.Diagram.isFilteredComplex_differential_proved
