/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Lasagna.Transport.Statements
import Canon.Lasagna.Transport.Proofs

example : type_of% @Lasagna.skeinModule_diffeomorph_invariance := @Lasagna.skeinModule_diffeomorph_invariance_proved
#print axioms Lasagna.skeinModule_diffeomorph_invariance_proved
