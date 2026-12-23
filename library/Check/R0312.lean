/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotFloer.Statements
import Canon.KnotFloer.Proofs.GenusDetection

example : type_of% @KnotFloer.isGreatest_genus := @KnotFloer.isGreatest_genus_proved
#print axioms KnotFloer.isGreatest_genus_proved
