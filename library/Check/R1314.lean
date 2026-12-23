/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kontsevich.LoopExpansion.Statements
import Canon.Kontsevich.LoopExpansion.Proofs.Wheels

example : type_of% @Kontsevich.loopPart_one_eq_wheels_alexander := @Kontsevich.loopPart_one_eq_wheels_alexander_proved
#print axioms Kontsevich.loopPart_one_eq_wheels_alexander_proved
