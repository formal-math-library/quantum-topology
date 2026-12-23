/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ColoredJones.Tail.Statements
import Canon.ColoredJones.Tail.Proofs.AlternatingStability

example : type_of% @ColoredJones.stable_of_isAlternating := @ColoredJones.stable_of_isAlternating_proved
#print axioms ColoredJones.stable_of_isAlternating_proved
