/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotFloer.Statements
import Canon.KnotFloer.Proofs.TopFibred

example : type_of% @KnotFloer.top_addEquiv_int_of_isFibred := @KnotFloer.top_addEquiv_int_of_isFibred_proved
#print axioms KnotFloer.top_addEquiv_int_of_isFibred_proved
