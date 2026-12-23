/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.Finiteness.Statements
import Canon.Skein.Finiteness.Proofs

example : type_of% @Skein.finiteDimensional_skeinModule_ratFunc := @Skein.finiteDimensional_skeinModule_ratFunc_proved
#print axioms Skein.finiteDimensional_skeinModule_ratFunc_proved
