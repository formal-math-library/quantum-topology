/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Diagram.QuandleCocycle.Statements
import Canon.Diagram.QuandleCocycle.Proofs

example : type_of% @Diagram.quandleStateSum_invariant := @Diagram.quandleStateSum_invariant_proved
#print axioms Diagram.quandleStateSum_invariant_proved
