/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.Wajnryb.Statements
import Canon.Surface.Wajnryb.Proofs

example : type_of% @Surface.wajnryb_presentation := @Surface.wajnryb_presentation_proved
#print axioms Surface.wajnryb_presentation_proved
