/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FiniteTypeBound.Statements
import Canon.FiniteTypeBound.Proofs.LowerBound

example : type_of% @ChordDiagram.exists_exp_mul_sqrt_lt_finrank_primitivePart := @ChordDiagram.exists_exp_mul_sqrt_lt_finrank_primitivePart_proved
#print axioms ChordDiagram.exists_exp_mul_sqrt_lt_finrank_primitivePart_proved
