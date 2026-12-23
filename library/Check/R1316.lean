/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kontsevich.LoopExpansion.Statements
import Canon.Kontsevich.LoopExpansion.Proofs.NullMove

example : type_of% @Kontsevich.loopPart_additive_nullType := @Kontsevich.loopPart_additive_nullType_proved
#print axioms Kontsevich.loopPart_additive_nullType_proved
