/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hopf.FRT.Classical.Quotient.Statements
import Canon.Hopf.FRT.Classical.Quotient.Proofs

example : type_of% @ClassicalSeries.coordinateAlgebra_embeds_restrictedDual := @ClassicalSeries.coordinateAlgebra_embeds_restrictedDual_proved
#print axioms ClassicalSeries.coordinateAlgebra_embeds_restrictedDual_proved
