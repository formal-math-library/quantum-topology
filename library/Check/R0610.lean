/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Virtual.ArrowPolynomial.Statements
import Canon.Virtual.ArrowPolynomial.Proofs.Specialisation

example : type_of% @Virtual.OrientedDiagram.eval_one_arrowPolynomial := @Virtual.OrientedDiagram.eval_one_arrowPolynomial_proved
#print axioms Virtual.OrientedDiagram.eval_one_arrowPolynomial_proved
