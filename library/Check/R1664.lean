/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotFloer.FibredDetection.Statements
import Canon.KnotFloer.FibredDetection.Proofs

example : type_of% @KnotFloer.isFibred_iff_top_addEquiv_int := @KnotFloer.isFibred_iff_top_addEquiv_int_proved
#print axioms KnotFloer.isFibred_iff_top_addEquiv_int_proved
