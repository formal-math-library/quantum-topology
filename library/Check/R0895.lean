/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hopf.FRT.Classical.Quotient.Statements
import Canon.Hopf.FRT.Classical.Quotient.Proofs

example : type_of% @ClassicalSeries.existsUnique_hopfPairing := @ClassicalSeries.existsUnique_hopfPairing_proved
#print axioms ClassicalSeries.existsUnique_hopfPairing_proved
