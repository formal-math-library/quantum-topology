/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Virtual.ArrowPolynomial.Statements
import Canon.Virtual.ArrowPolynomial.Proofs.Bounds

example : type_of% @Virtual.OrientedDiagram.kDegree_arrowPolynomial_le_virtualCrossingNumber := @Virtual.OrientedDiagram.kDegree_arrowPolynomial_le_virtualCrossingNumber_proved
#print axioms Virtual.OrientedDiagram.kDegree_arrowPolynomial_le_virtualCrossingNumber_proved
