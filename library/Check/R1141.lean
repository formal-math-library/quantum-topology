/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.NielsenThurstonTypes.Statements
import Canon.Surface.NielsenThurstonTypes.Proofs.InfiniteOrder

example : type_of% @Surface.pow_ne_one_of_isPseudoAnosovClass := @Surface.pow_ne_one_of_isPseudoAnosovClass_proved
#print axioms Surface.pow_ne_one_of_isPseudoAnosovClass_proved
