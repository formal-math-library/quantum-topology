/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.HigherFusion.Condensation.Envelope.Statements
import Canon.HigherFusion.Condensation.Envelope.Proofs

example : type_of% @HigherFusion.exists_condensationCompletion := @HigherFusion.exists_condensationCompletion_proved
#print axioms HigherFusion.exists_condensationCompletion_proved
