/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotFloer.Statements
import Canon.KnotFloer.Proofs.FibredDetection

example : type_of% @KnotFloer.isFibred_of_top_addEquiv_int := @KnotFloer.isFibred_of_top_addEquiv_int_proved
#print axioms KnotFloer.isFibred_of_top_addEquiv_int_proved
