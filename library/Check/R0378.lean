/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.TorusKnotFilling.Statements
import Canon.Skein.TorusKnotFilling.Proofs

example : type_of% @Skein.finrank_skeinModule_torusKnot_surgery := @Skein.finrank_skeinModule_torusKnot_surgery_proved
#print axioms Skein.finrank_skeinModule_torusKnot_surgery_proved
