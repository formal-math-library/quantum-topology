/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotFloer.Statements
import Canon.KnotFloer.Proofs.GenusOneFibred

example : type_of% @KnotFloer.isFibred_iff_top_addEquiv_int_of_genus_eq_one := @KnotFloer.isFibred_iff_top_addEquiv_int_of_genus_eq_one_proved
#print axioms KnotFloer.isFibred_iff_top_addEquiv_int_of_genus_eq_one_proved
