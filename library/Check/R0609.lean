/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Virtual.ArrowPolynomial.Statements
import Canon.Virtual.ArrowPolynomial.Proofs.Invariance

example : type_of% @Virtual.OrientedDiagram.arrowPolynomial_invariant := @Virtual.OrientedDiagram.arrowPolynomial_invariant_proved
#print axioms Virtual.OrientedDiagram.arrowPolynomial_invariant_proved
