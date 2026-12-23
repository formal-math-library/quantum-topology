/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Slope.Adequate.Statements
import Canon.Slope.Adequate.Proofs.Limits

example : type_of% @Slope.tendsto_qDegree_of_adequate := @Slope.tendsto_qDegree_of_adequate_proved
#print axioms Slope.tendsto_qDegree_of_adequate_proved
