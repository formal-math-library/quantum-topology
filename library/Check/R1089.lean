/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LMOV.Statements
import Canon.LMOV.Proofs.BPSNumbers

example : type_of% @LMOV.bpsNumbers_integral := @LMOV.bpsNumbers_integral_proved
#print axioms LMOV.bpsNumbers_integral_proved
