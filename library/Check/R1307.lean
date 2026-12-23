/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Lasagna.Transport.Statements
import Canon.Lasagna.Transport.Proofs.Integral

example : type_of% @Lasagna.skeinModule_unitBall_eq_linkHomology := @Lasagna.skeinModule_unitBall_eq_linkHomology_proved
#print axioms Lasagna.skeinModule_unitBall_eq_linkHomology_proved
