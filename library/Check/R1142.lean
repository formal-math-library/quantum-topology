/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.NielsenThurstonTypes.Statements
import Canon.Surface.NielsenThurstonTypes.Proofs

example : type_of% @Surface.not_isReducibleClass_of_isPseudoAnosovClass := @Surface.not_isReducibleClass_of_isPseudoAnosovClass_proved
#print axioms Surface.not_isReducibleClass_of_isPseudoAnosovClass_proved
