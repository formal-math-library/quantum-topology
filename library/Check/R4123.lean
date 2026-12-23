/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FurtherTheorems.SnakeGraph.Statements
import Canon.FurtherTheorems.SnakeGraph.Proofs

example : type_of% @FurtherTheorems.SnakeGraph.loop_eq_snakeGraph_sum := @FurtherTheorems.SnakeGraph.loop_eq_snakeGraph_sum_proved
#print axioms FurtherTheorems.SnakeGraph.loop_eq_snakeGraph_sum_proved
