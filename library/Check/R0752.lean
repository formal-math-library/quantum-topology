/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ColoredJones.Tail.Statements
import Canon.ColoredJones.Tail.Proofs.NahmSumLimit

example : type_of% @ColoredJones.tail_eq_nahmSum := @ColoredJones.tail_eq_nahmSum_proved
#print axioms ColoredJones.tail_eq_nahmSum_proved
