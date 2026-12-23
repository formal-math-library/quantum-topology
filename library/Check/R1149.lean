/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotsQuivers.Statements
import Canon.KnotsQuivers.Proofs.LMOV

example : type_of% @KnotsQuivers.lmov_eq_motivicDT := @KnotsQuivers.lmov_eq_motivicDT_proved
#print axioms KnotsQuivers.lmov_eq_motivicDT_proved
