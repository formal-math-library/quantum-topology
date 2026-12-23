/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kontsevich.LoopExpansion.Statements
import Canon.Kontsevich.LoopExpansion.Proofs.Rationality

example : type_of% @Kontsevich.exists_rational_loopPart := @Kontsevich.exists_rational_loopPart_proved
#print axioms Kontsevich.exists_rational_loopPart_proved
