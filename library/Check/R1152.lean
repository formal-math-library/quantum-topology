/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Diagram.QuandleCocycle.Statements
import Canon.Diagram.QuandleCocycle.Proofs

example : type_of% @Diagram.quandleStateSum_eq_of_areCohomologous := @Diagram.quandleStateSum_eq_of_areCohomologous_proved
#print axioms Diagram.quandleStateSum_eq_of_areCohomologous_proved
