/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.NielsenThurstonTypes.Statements
import Canon.Surface.NielsenThurstonTypes.Proofs.Classification

example : type_of% @Surface.isPeriodicClass_or_isReducibleClass_or_isPseudoAnosovClass := @Surface.isPeriodicClass_or_isReducibleClass_or_isPseudoAnosovClass_proved
#print axioms Surface.isPeriodicClass_or_isReducibleClass_or_isPseudoAnosovClass_proved
