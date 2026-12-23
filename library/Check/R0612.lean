/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Virtual.ArrowPolynomial.Statements
import Canon.Virtual.ArrowPolynomial.Proofs.Bounds

example : type_of% @Virtual.OrientedDiagram.one_le_supportingGenus := @Virtual.OrientedDiagram.one_le_supportingGenus_proved
#print axioms Virtual.OrientedDiagram.one_le_supportingGenus_proved
