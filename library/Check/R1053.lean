/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.MarkedSurface.SnakeGraph.Statements
import Canon.MarkedSurface.SnakeGraph.Proofs

example : type_of% @MarkedSurface.clusterVariable_eq_snakeGraph_sum := @MarkedSurface.clusterVariable_eq_snakeGraph_sum_proved
#print axioms MarkedSurface.clusterVariable_eq_snakeGraph_sum_proved
