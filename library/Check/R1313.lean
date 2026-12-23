/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kontsevich.LoopExpansion.Statements
import Canon.Kontsevich.LoopExpansion.Proofs.Existence

example : type_of% @Kontsevich.exists_loopExpansion := @Kontsevich.exists_loopExpansion_proved
#print axioms Kontsevich.exists_loopExpansion_proved
