/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotFloer.Tau.Statements
import Canon.KnotFloer.Tau.Proofs.TorusKnot

example : type_of% @KnotFloer.isTau_torusKnot := @KnotFloer.isTau_torusKnot_proved
#print axioms KnotFloer.isTau_torusKnot_proved
